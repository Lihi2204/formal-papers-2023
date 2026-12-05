module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Ordered normed spaces of
   functions of bounded variation", arXiv:2302.11811, https://arxiv.org/abs/2302.11811. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2302_11811.Preliminaries

/-!
# Partitions of Ordered Intervals and Variation Sums

This module formalizes endpoints and strictly increasing finite partitions of ordered intervals
`[x, y]` in partially ordered spaces, the refinement partial order on partitions, point insertion,
subinterval splitting, concatenation, common refinement of comparable partitions, general
adjacent-pair sums, and partition variation sums in Karn's absolutely ordered spaces and vector
lattices under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11811.leftPt`, `Papers.arxiv_2302_11811.rightPt`,
  `Papers.arxiv_2302_11811.Partition`: endpoints and strictly increasing finite partitions of
  `[x, y]`, with refinement partial order, `Partition.trivial`, `Partition.three`,
  `Partition.append`, `Partition.insertPoint`, `Partition.splitLeft`, `Partition.splitRight`, and
  `Partition.unionOfComparable`.
- `Papers.arxiv_2302_11811.Partition.pairSum`, `Papers.arxiv_2302_11811.Partition.sum`,
  `Papers.arxiv_2302_11811.Partition.sum_mono`,
  `Papers.arxiv_2302_11811.Partition.abs_sub_endpoints_le_sum`: general adjacent-pair sums,
  partition variation sums $\Sigma_{\mathcal{P}}^{x,y}[f]$, telescoping identities, refinement
  monotonicity, and endpoint variation bounds on vector lattices.

## Source correspondence

- `main.tex`, Section 3 (lines 148–169):
  - Ordered intervals, partitions, and $\Sigma_{\mathcal{P}}^{x,y}[f]$ (lines 148–153).
  - Proposition 3.1 (`\label{10}`, lines 154–169): `Partition.sum_mono` and
    `Partition.abs_sub_endpoints_le_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11811

/-! ### Endpoints and Strictly Increasing Partitions of `[x, y]` -/

section Partitions

variable {X : Type*} [PartialOrder X]

/-- Left endpoint `x` viewed as an element of `Set.Icc x y` when `x ≤ y`. -/
def leftPt {x y : X} (hxy : x ≤ y) : Set.Icc x y := ⟨x, le_rfl, hxy⟩

/-- Right endpoint `y` viewed as an element of `Set.Icc x y` when `x ≤ y`. -/
def rightPt {x y : X} (hxy : x ≤ y) : Set.Icc x y := ⟨y, hxy, le_rfl⟩

lemma leftPt_def {x y : X} (hxy : x ≤ y) : leftPt hxy = ⟨x, le_rfl, hxy⟩ := rfl
lemma rightPt_def {x y : X} (hxy : x ≤ y) : rightPt hxy = ⟨y, hxy, le_rfl⟩ := rfl

@[simp] lemma coe_leftPt {x y : X} (hxy : x ≤ y) : (leftPt hxy : X) = x := rfl
@[simp] lemma coe_rightPt {x y : X} (hxy : x ≤ y) : (rightPt hxy : X) = y := rfl

lemma leftPt_le_apply {x y : X} (hxy : x ≤ y) (z : Set.Icc x y) : leftPt hxy ≤ z := z.2.1
lemma apply_le_rightPt {x y : X} (hxy : x ≤ y) (z : Set.Icc x y) : z ≤ rightPt hxy := z.2.2
lemma leftPt_eq_rightPt_iff {x y : X} (hxy : x ≤ y) : leftPt hxy = rightPt hxy ↔ x = y :=
  Subtype.ext_iff

/-- A partition $\mathcal{P} = \{x = x_0 < x_1 < \cdots < x_n = y\}$ of the ordered interval
`[x, y]` in a partially ordered type `X`. -/
@[ext]
structure Partition (x y : X) where
  /-- Strictly `<`-increasing list of partition points from `x` to `y`. -/
  pts : List X
  /-- Adjacent points in `pts` satisfy strict inequality `<`. -/
  chain : pts.IsChain (· < ·)
  /-- A partition list is nonempty. -/
  nonempty : pts ≠ []
  /-- The initial point of `pts` is `x`. -/
  head_eq : pts.head nonempty = x
  /-- The terminal point of `pts` is `y`. -/
  getLast_eq : pts.getLast nonempty = y

namespace Partition

section Basic

variable {x y z : X}

/-- Points of a partition are pairwise strictly increasing. -/
theorem pts_pairwise (P : Partition x y) : P.pts.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp P.chain

/-- A partition list contains no duplicate points. -/
theorem pts_nodup (P : Partition x y) : P.pts.Nodup := P.pts_pairwise.imp ne_of_lt

private lemma list_eq_of_pairwise_lt {α : Type*} [PartialOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ w, w ∈ l₁ ↔ w ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact False.elim (List.not_mem_nil ((hmem b).mpr (.head _)))
  | cons a s ih =>
    cases l₂ with
    | nil => exact False.elim (List.not_mem_nil ((hmem a).mp (.head _)))
    | cons b t =>
      obtain ⟨has, hs⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hbt, ht⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp (.head _)) with rfl | hat
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr (.head _)) with rfl | hbs
          · rfl
          · exact False.elim ((lt_asymm (has b hbs)) (hbt a hat))
      subst hab
      congr 1
      refine ih hs ht fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · rcases List.mem_cons.mp ((hmem w).mp (List.mem_cons_of_mem a hw)) with rfl | hwt
        · exact False.elim ((lt_irrefl _ (has w hw)))
        · exact hwt
      · rcases List.mem_cons.mp ((hmem w).mpr (List.mem_cons_of_mem a hw)) with rfl | hws
        · exact False.elim ((lt_irrefl _ (hbt w hw)))
        · exact hws

private lemma lt_or_gt_of_pairwise_lt {α : Type*} [PartialOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) {u v : α} (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) :
    u < v ∨ v < u := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hu)
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hu with rfl | hut
    · rcases List.mem_cons.mp hv with rfl | hvt
      · exact False.elim (hne rfl)
      · exact Or.inl (hat v hvt)
    · rcases List.mem_cons.mp hv with rfl | hvt
      · exact Or.inr (hat u hut)
      · exact ih ht hut hvt

/-- Two partitions of `[x, y]` with the same underlying set of points are equal. -/
theorem ext_mem {P₁ P₂ : Partition x y} (h : ∀ w, w ∈ P₁.pts ↔ w ∈ P₂.pts) : P₁ = P₂ :=
  Partition.ext (list_eq_of_pairwise_lt P₁.pts_pairwise P₂.pts_pairwise h)

/-- Left endpoint `x` belongs to `P.pts`. -/
theorem x_mem (P : Partition x y) : x ∈ P.pts := by
  have h := List.head_mem P.nonempty; rwa [P.head_eq] at h

/-- Right endpoint `y` belongs to `P.pts`. -/
theorem y_mem (P : Partition x y) : y ∈ P.pts := by
  have h := List.getLast_mem P.nonempty; rwa [P.getLast_eq] at h

private lemma le_of_pairwise_head_mem {α : Type*} [PartialOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) (hne : l ≠ []) {w : α} (hw : w ∈ l) : l.head hne ≤ w := by
  cases l with
  | nil => contradiction
  | cons a t =>
    simp only [List.head_cons]
    rcases List.mem_cons.mp hw with rfl | hwt
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hl).1 w hwt).le

private lemma le_getLast_of_pairwise_mem {α : Type*} [PartialOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) (hne : l ≠ []) {w : α} (hw : w ∈ l) : w ≤ l.getLast hne := by
  induction l with
  | nil => contradiction
  | cons _ t ih =>
    cases t with
    | nil => rcases List.mem_singleton.mp hw with rfl; exact le_rfl
    | cons b u =>
      obtain ⟨hat, hbu⟩ := List.pairwise_cons.mp hl
      rw [List.getLast_cons (List.cons_ne_nil b u)]
      rcases List.mem_cons.mp hw with rfl | hwt
      · exact (hat _ (List.getLast_mem (List.cons_ne_nil b u))).le
      · exact ih hbu (List.cons_ne_nil b u) hwt

/-- Construct a partition of `[x, y]` from a `<`-pairwise list in `Set.Icc x y` containing `x`
and `y`. -/
def ofPairwise (pts : List X) (hpair : pts.Pairwise (· < ·)) (hx : x ∈ pts) (hy : y ∈ pts)
    (hIcc : ∀ w ∈ pts, w ∈ Set.Icc x y) : Partition x y where
  pts := pts
  chain := by exact List.isChain_iff_pairwise.mpr hpair
  nonempty := by exact List.ne_nil_of_mem hx
  head_eq := by
    have hne := List.ne_nil_of_mem hx
    exact le_antisymm (le_of_pairwise_head_mem hpair hne hx) (hIcc _ (List.head_mem hne)).1
  getLast_eq := by
    have hne := List.ne_nil_of_mem hx
    exact le_antisymm (hIcc _ (List.getLast_mem hne)).2 (le_getLast_of_pairwise_mem hpair hne hy)

@[simp]
lemma ofPairwise_pts (pts : List X) (hpair : pts.Pairwise (· < ·)) (hx : x ∈ pts) (hy : y ∈ pts)
    (hIcc : ∀ w ∈ pts, w ∈ Set.Icc x y) :
    (ofPairwise pts hpair hx hy hIcc).pts = pts := rfl

/-- Every point of a partition of `[x, y]` lies in `Set.Icc x y`. -/
theorem mem_Icc_of_mem (P : Partition x y) {w : X} (hw : w ∈ P.pts) : w ∈ Set.Icc x y := by
  have hlo := le_of_pairwise_head_mem P.pts_pairwise P.nonempty hw
  have hhi := le_getLast_of_pairwise_mem P.pts_pairwise P.nonempty hw
  rw [P.head_eq] at hlo; rw [P.getLast_eq] at hhi; exact ⟨hlo, hhi⟩

/-- Existence of a partition of `[x, y]` implies `x ≤ y`. -/
theorem le_endpoints (P : Partition x y) : x ≤ y := (P.mem_Icc_of_mem P.y_mem).1

/-- When `x = y`, the only partition of `[x, x]` has `pts = [x]`. -/
theorem pts_eq_singleton_of_eq (P : Partition x y) (hxy : x = y) : P.pts = [x] := by
  subst hxy
  refine list_eq_of_pairwise_lt P.pts_pairwise (by simp) fun w ↦ ⟨fun hw ↦ ?_, ?_⟩
  · exact List.mem_singleton.mpr (le_antisymm (P.mem_Icc_of_mem hw).2 (P.mem_Icc_of_mem hw).1)
  · rintro hw; rcases List.mem_singleton.mp hw with rfl; exact P.x_mem

/-- The trivial partition of `[x, y]` for `x ≤ y` (`[x]` when `x = y`, `[x, y]` when `x < y`). -/
noncomputable def trivial (hxy : x ≤ y) : Partition x y where
  pts := by classical exact if x = y then [x] else [x, y]
  chain := by
    classical
    split_ifs with h
    · simp
    · exact List.isChain_pair.mpr (lt_of_le_of_ne hxy h)
  nonempty := by classical split_ifs <;> simp
  head_eq := by classical split_ifs <;> simp
  getLast_eq := by classical split_ifs with h <;> simp [h]

lemma trivial_pts_of_eq (hxy : x ≤ y) (h : x = y) : (trivial hxy).pts = [x] := by
  classical simp [trivial, h]

lemma trivial_pts_of_lt {x y : X} (hxy : x < y) : (trivial hxy.le).pts = [x, y] := by
  classical simp [trivial, hxy.ne]

@[simp]
lemma mem_trivial_iff (hxy : x ≤ y) {w : X} : w ∈ (trivial hxy).pts ↔ w = x ∨ w = y := by
  classical
  by_cases h : x = y
  · simp [trivial_pts_of_eq hxy h, h]
  · simp [trivial_pts_of_lt (lt_of_le_of_ne hxy h)]

/-- A partition of `[x, y]` exists if and only if `x ≤ y`. -/
theorem nonempty_iff : Nonempty (Partition x y) ↔ x ≤ y :=
  ⟨fun ⟨P⟩ ↦ P.le_endpoints, fun hxy ↦ ⟨trivial hxy⟩⟩

/-- Three-point partition `[x, z, y]` when `x < z` and `z < y`. -/
def three (hxz : x < z) (hzy : z < y) : Partition x y where
  pts := [x, z, y]
  chain := by simp [hxz, hzy]
  nonempty := by simp
  head_eq := by simp
  getLast_eq := by simp

@[simp] lemma three_pts (hxz : x < z) (hzy : z < y) : (three hxz hzy).pts = [x, z, y] := rfl

/-- Refinement partial order on `Partition x y`: `P₁ ≤ P₂` iff every point of `P₁` belongs to
`P₂` ($\mathcal{P}_1 \subseteq \mathcal{P}_2$). -/
instance instPartialOrder : PartialOrder (Partition x y) where
  le P₁ P₂ := ∀ ⦃w : X⦄, w ∈ P₁.pts → w ∈ P₂.pts
  le_refl _ _ hw := hw
  le_trans _ _ _ h₁₂ h₂₃ _ hw := h₂₃ (h₁₂ hw)
  le_antisymm _ _ h₁₂ h₂₁ := ext_mem fun w ↦ ⟨@h₁₂ w, @h₂₁ w⟩

lemma le_def {P₁ P₂ : Partition x y} : (P₁ ≤ P₂) = ∀ ⦃w : X⦄, w ∈ P₁.pts → w ∈ P₂.pts := rfl

@[simp, grind =]
lemma le_iff {P₁ P₂ : Partition x y} : P₁ ≤ P₂ ↔ ∀ ⦃w : X⦄, w ∈ P₁.pts → w ∈ P₂.pts := Iff.rfl

/-- Every partition refines `Partition.trivial`. -/
theorem trivial_le (hxy : x ≤ y) (P : Partition x y) : trivial hxy ≤ P := by
  intro w hw
  rcases (mem_trivial_iff hxy).mp hw with rfl | rfl
  · exact P.x_mem
  · exact P.y_mem

private lemma pts_eq_cons_tail (P : Partition x y) : P.pts = x :: P.pts.tail := by
  have h := (List.cons_head_tail P.nonempty).symm; rwa [P.head_eq] at h

private lemma getLast_congr_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (h₁ : l₁ ≠ [])
    (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by subst h; rfl

/-- Concatenation $\mathcal{P}_1 \cup \mathcal{P}_2$ of a partition of `[x, z]` and a partition of
`[z, y]`. -/
def append (P₁ : Partition x z) (P₂ : Partition z y) : Partition x y where
  pts := P₁.pts ++ P₂.pts.tail
  chain := by
    have ht₂ : P₂.pts = z :: P₂.pts.tail := P₂.pts_eq_cons_tail
    have hc₂ : (z :: P₂.pts.tail).IsChain (· < ·) := ht₂ ▸ P₂.chain
    refine P₁.chain.append hc₂.tail fun u hu v hv ↦ ?_
    have hu_eq : u = z := by
      rw [List.getLast?_eq_some_getLast P₁.nonempty, Option.mem_def, Option.some.injEq] at hu
      exact hu.symm.trans P₁.getLast_eq
    subst hu_eq; exact hc₂.rel_head? hv
  nonempty := by exact List.append_ne_nil_of_left_ne_nil P₁.nonempty _
  head_eq := by simp [List.head_append_of_ne_nil P₁.nonempty, P₁.head_eq]
  getLast_eq := by
    have ht₂ : P₂.pts = z :: P₂.pts.tail := P₂.pts_eq_cons_tail
    by_cases h : P₂.pts.tail = []
    · have ht₂' : P₂.pts = [z] := by simpa [h] using ht₂
      have hzy : z = y := by
        have hlast := getLast_congr_eq ht₂' P₂.nonempty (List.cons_ne_nil z [])
        simpa using hlast.symm.trans P₂.getLast_eq
      have happ : P₁.pts ++ P₂.pts.tail = P₁.pts := by simp [h]
      exact (getLast_congr_eq happ _ P₁.nonempty).trans (P₁.getLast_eq.trans hzy)
    · rw [List.getLast_append_of_ne_nil _ h]
      have hlast := getLast_congr_eq ht₂ P₂.nonempty (List.cons_ne_nil z _)
      rw [List.getLast_cons h] at hlast
      exact hlast.symm.trans P₂.getLast_eq

lemma append_pts (P₁ : Partition x z) (P₂ : Partition z y) :
    (P₁.append P₂).pts = P₁.pts ++ P₂.pts.tail := rfl

@[simp]
lemma mem_append_iff (P₁ : Partition x z) (P₂ : Partition z y) {w : X} :
    w ∈ (P₁.append P₂).pts ↔ w ∈ P₁.pts ∨ w ∈ P₂.pts := by
  have ht₂ : P₂.pts = z :: P₂.pts.tail := P₂.pts_eq_cons_tail
  have hmem₂ : w ∈ P₂.pts ↔ w = z ∨ w ∈ P₂.pts.tail := by
    (conv_lhs => rw [ht₂]); exact List.mem_cons
  have hzp₁ : z ∈ P₁.pts := P₁.y_mem
  rw [append_pts, List.mem_append, hmem₂]; grind

end Basic

/-! #### Ordered Point Insertion, Splitting, and Common Refinement -/

section InsertAndSplit

/-- Ordered insertion of `z` into a `<`-sorted list `l`. -/
noncomputable def insertSorted (z : X) (l : List X) : List X := by
  classical
  exact match l with
  | [] => [z]
  | a :: t => if z < a then z :: a :: t else if z = a then a :: t else a :: insertSorted z t

private lemma mem_insertSorted_iff (z : X) (l : List X) (w : X) :
    w ∈ insertSorted z l ↔ w ∈ l ∨ w = z := by
  induction l with
  | nil => simp [insertSorted]
  | cons a t ih =>
    classical
    simp only [insertSorted]
    split_ifs with hlt heq
    · simp; tauto
    · subst heq; simp; tauto
    · simp [ih]; tauto

private lemma pairwise_insertSorted {z : X} {l : List X} (hl : l.Pairwise (· < ·))
    (hz : ∀ w ∈ l, w ≤ z ∨ z ≤ w) : (insertSorted z l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hl
    have hza := hz a (.head _)
    have hzt : ∀ w ∈ t, w ≤ z ∨ z ≤ w := fun w hw ↦ hz w (List.mem_cons_of_mem a hw)
    classical
    simp only [insertSorted]
    split_ifs with hlt heq
    · refine List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, hl⟩
      rcases List.mem_cons.mp hw with rfl | hwt
      · exact hlt
      · exact hlt.trans (hat w hwt)
    · exact hl
    · have hgt : a < z := by
        rcases hza with hle | hge
        · exact lt_of_le_of_ne hle (Ne.symm heq)
        · exact False.elim (hlt (lt_of_le_of_ne hge heq))
      refine List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, ih ht hzt⟩
      rcases (mem_insertSorted_iff z t w).mp hw with hwt | rfl
      · exact hat w hwt
      · exact hgt

/-- Insert a point `z ∈ Set.Icc x y` that is comparable with all points of `P` into `P`. -/
noncomputable def insertPoint {x y : X} (P : Partition x y) (z : Set.Icc x y)
    (hz : ∀ w ∈ P.pts, w ≤ z.1 ∨ z.1 ≤ w) : Partition x y :=
  ofPairwise (insertSorted z.1 P.pts)
    (by exact pairwise_insertSorted P.pts_pairwise hz)
    (by exact (mem_insertSorted_iff z.1 P.pts x).mpr (Or.inl P.x_mem))
    (by exact (mem_insertSorted_iff z.1 P.pts y).mpr (Or.inl P.y_mem))
    (by
      intro w hw
      rcases (mem_insertSorted_iff z.1 P.pts w).mp hw with hmem | rfl
      · exact P.mem_Icc_of_mem hmem
      · exact z.2)

@[simp]
theorem mem_insertPoint_iff {x y : X} (P : Partition x y) (z : Set.Icc x y)
    (hz : ∀ w ∈ P.pts, w ≤ z.1 ∨ z.1 ≤ w) {w : X} :
    w ∈ (P.insertPoint z hz).pts ↔ w ∈ P.pts ∨ w = z.1 :=
  mem_insertSorted_iff z.1 P.pts w

theorem le_insertPoint {x y : X} (P : Partition x y) (z : Set.Icc x y)
    (hz : ∀ w ∈ P.pts, w ≤ z.1 ∨ z.1 ≤ w) : P ≤ P.insertPoint z hz :=
  fun _ hw ↦ (mem_insertPoint_iff P z hz).mpr (Or.inl hw)

theorem point_mem_insertPoint {x y : X} (P : Partition x y) (z : Set.Icc x y)
    (hz : ∀ w ∈ P.pts, w ≤ z.1 ∨ z.1 ≤ w) : z.1 ∈ (P.insertPoint z hz).pts :=
  (mem_insertPoint_iff P z hz).mpr (Or.inr rfl)

/-- Left sub-partition on `[x, z]` obtained by filtering a partition `Q` of `[x, y]` containing
`z`. -/
noncomputable def splitLeftOfMem {x z y : X} (Q : Partition x y) (hz : z ∈ Q.pts) :
    Partition x z :=
  ofPairwise (by classical exact Q.pts.filter fun w ↦ decide (w ≤ z))
    (by classical exact Q.pts_pairwise.filter _)
    (by classical exact List.mem_filter.mpr ⟨Q.x_mem, by simp [(Q.mem_Icc_of_mem hz).1]⟩)
    (by classical exact List.mem_filter.mpr ⟨hz, by simp⟩)
    (by
      classical
      exact fun w hw ↦ ⟨(Q.mem_Icc_of_mem (List.mem_filter.mp hw).1).1,
        of_decide_eq_true (List.mem_filter.mp hw).2⟩)

/-- Right sub-partition on `[z, y]` obtained by filtering a partition `Q` of `[x, y]` containing
`z`. -/
noncomputable def splitRightOfMem {x z y : X} (Q : Partition x y) (hz : z ∈ Q.pts) :
    Partition z y :=
  ofPairwise (by classical exact Q.pts.filter fun w ↦ decide (z ≤ w))
    (by classical exact Q.pts_pairwise.filter _)
    (by classical exact List.mem_filter.mpr ⟨hz, by simp⟩)
    (by classical exact List.mem_filter.mpr ⟨Q.y_mem, by simp [(Q.mem_Icc_of_mem hz).2]⟩)
    (by
      classical
      exact fun w hw ↦ ⟨of_decide_eq_true (List.mem_filter.mp hw).2,
        (Q.mem_Icc_of_mem (List.mem_filter.mp hw).1).2⟩)

@[simp]
lemma mem_splitLeftOfMem_iff {x z y : X} (Q : Partition x y) (hz : z ∈ Q.pts) {w : X} :
    w ∈ (Q.splitLeftOfMem hz).pts ↔ w ∈ Q.pts ∧ w ≤ z := by classical simp [splitLeftOfMem]

@[simp]
lemma mem_splitRightOfMem_iff {x z y : X} (Q : Partition x y) (hz : z ∈ Q.pts) {w : X} :
    w ∈ (Q.splitRightOfMem hz).pts ↔ w ∈ Q.pts ∧ z ≤ w := by classical simp [splitRightOfMem]

/-- Any partition `Q` of `[x, y]` containing `z` equals the concatenation of its `[x, z]` and
`[z, y]` pieces. -/
theorem eq_append_splitOfMem {x z y : X} (Q : Partition x y) (hz : z ∈ Q.pts) :
    Q = (Q.splitLeftOfMem hz).append (Q.splitRightOfMem hz) := by
  refine ext_mem fun w ↦ ?_
  rw [mem_append_iff, mem_splitLeftOfMem_iff, mem_splitRightOfMem_iff]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · rcases eq_or_ne w z with rfl | hne
    · exact Or.inl ⟨hz, le_rfl⟩
    · rcases lt_or_gt_of_pairwise_lt Q.pts_pairwise hw hz hne with hlt | hgt
      · exact Or.inl ⟨hw, hlt.le⟩
      · exact Or.inr ⟨hw, hgt.le⟩
  · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw

/-- Left sub-partition on `[x, z]` obtained after inserting a comparable point `z` into `P`. -/
noncomputable def splitLeft {x y : X} (P : Partition x y) (z : Set.Icc x y)
    (hz : ∀ w ∈ P.pts, w ≤ z.1 ∨ z.1 ≤ w) : Partition x z.1 :=
  (P.insertPoint z hz).splitLeftOfMem (P.point_mem_insertPoint z hz)

/-- Right sub-partition on `[z, y]` obtained after inserting a comparable point `z` into `P`. -/
noncomputable def splitRight {x y : X} (P : Partition x y) (z : Set.Icc x y)
    (hz : ∀ w ∈ P.pts, w ≤ z.1 ∨ z.1 ≤ w) : Partition z.1 y :=
  (P.insertPoint z hz).splitRightOfMem (P.point_mem_insertPoint z hz)

/-- `P.insertPoint z hz` decomposes as `(P.splitLeft z hz).append (P.splitRight z hz)`. -/
theorem insertPoint_eq_append {x y : X} (P : Partition x y) (z : Set.Icc x y)
    (hz : ∀ w ∈ P.pts, w ≤ z.1 ∨ z.1 ≤ w) :
    P.insertPoint z hz = (P.splitLeft z hz).append (P.splitRight z hz) :=
  eq_append_splitOfMem (P.insertPoint z hz) (P.point_mem_insertPoint z hz)

/-- Iterated ordered insertion of a list `l` into `acc`. -/
noncomputable def insertList (l acc : List X) : List X :=
  match l with
  | [] => acc
  | z :: t => insertSorted z (insertList t acc)

private lemma mem_insertList_iff (l acc : List X) (w : X) :
    w ∈ insertList l acc ↔ w ∈ acc ∨ w ∈ l := by
  induction l with
  | nil => simp [insertList]
  | cons z t ih => simp only [insertList, mem_insertSorted_iff, ih, List.mem_cons]; tauto

private lemma pairwise_insertList {l acc : List X} (hl : l.Pairwise (· < ·))
    (hacc : acc.Pairwise (· < ·)) (hcomp : ∀ u ∈ acc, ∀ v ∈ l, u ≤ v ∨ v ≤ u) :
    (insertList l acc).Pairwise (· < ·) := by
  induction l with
  | nil => exact hacc
  | cons z t ih =>
    obtain ⟨hzt, ht⟩ := List.pairwise_cons.mp hl
    have hpair_t := ih ht fun u hu v hv ↦ hcomp u hu v (List.mem_cons_of_mem z hv)
    refine pairwise_insertSorted hpair_t fun w hw ↦ ?_
    rcases (mem_insertList_iff t acc w).mp hw with hw_acc | hw_t
    · exact hcomp w hw_acc z (.head _)
    · exact Or.inr (hzt w hw_t).le

/-- Common refinement $\mathcal{P}_1 \cup \mathcal{P}_2$ of two partitions of `[x, y]` whose points
are mutually comparable. -/
noncomputable def unionOfComparable {x y : X} (P₁ P₂ : Partition x y)
    (hcomp : ∀ u ∈ P₁.pts, ∀ v ∈ P₂.pts, u ≤ v ∨ v ≤ u) : Partition x y :=
  ofPairwise (insertList P₂.pts P₁.pts)
    (by exact pairwise_insertList P₂.pts_pairwise P₁.pts_pairwise hcomp)
    (by exact (mem_insertList_iff P₂.pts P₁.pts x).mpr (Or.inl P₁.x_mem))
    (by exact (mem_insertList_iff P₂.pts P₁.pts y).mpr (Or.inl P₁.y_mem))
    (by
      intro w hw
      rcases (mem_insertList_iff P₂.pts P₁.pts w).mp hw with h₁ | h₂
      · exact P₁.mem_Icc_of_mem h₁
      · exact P₂.mem_Icc_of_mem h₂)

@[simp]
theorem mem_unionOfComparable_iff {x y : X} (P₁ P₂ : Partition x y)
    (hcomp : ∀ u ∈ P₁.pts, ∀ v ∈ P₂.pts, u ≤ v ∨ v ≤ u) {w : X} :
    w ∈ (P₁.unionOfComparable P₂ hcomp).pts ↔ w ∈ P₁.pts ∨ w ∈ P₂.pts :=
  mem_insertList_iff P₂.pts P₁.pts w

theorem le_unionOfComparable_left {x y : X} (P₁ P₂ : Partition x y)
    (hcomp : ∀ u ∈ P₁.pts, ∀ v ∈ P₂.pts, u ≤ v ∨ v ≤ u) :
    P₁ ≤ P₁.unionOfComparable P₂ hcomp :=
  fun _ hw ↦ (mem_unionOfComparable_iff P₁ P₂ hcomp).mpr (Or.inl hw)

theorem le_unionOfComparable_right {x y : X} (P₁ P₂ : Partition x y)
    (hcomp : ∀ u ∈ P₁.pts, ∀ v ∈ P₂.pts, u ≤ v ∨ v ≤ u) :
    P₂ ≤ P₁.unionOfComparable P₂ hcomp :=
  fun _ hw ↦ (mem_unionOfComparable_iff P₁ P₂ hcomp).mpr (Or.inr hw)

end InsertAndSplit

/-! #### General Adjacent-Pair Sums and Variation Sums over Partitions -/

section Sums

/-- Adjacent-pair sum along any list. -/
def adjSum {α Y : Type*} [AddCommMonoid Y] (g : α → α → Y) (l : List α) : Y :=
  match l with
  | [] => 0
  | [_] => 0
  | a :: b :: t => g a b + adjSum g (b :: t)

private lemma adjSum_map {α β Y : Type*} [AddCommMonoid Y] (h : α → β) (g : β → β → Y)
    (l : List α) : adjSum g (l.map h) = adjSum (fun a b ↦ g (h a) (h b)) l := by
  induction l with
  | nil => simp [adjSum]
  | cons a t ih =>
    cases t with
    | nil => simp [adjSum]
    | cons b u => simp only [List.map_cons, adjSum]; rw [← List.map_cons, ih]

private lemma adjSum_append_joint {α Y : Type*} [AddCommMonoid Y] (g : α → α → Y)
    {l₁ t₂ : List α} {z : α} (hne₁ : l₁ ≠ []) (hlast : l₁.getLast hne₁ = z) :
    adjSum g (l₁ ++ t₂) = adjSum g l₁ + adjSum g (z :: t₂) := by
  induction l₁ with
  | nil => contradiction
  | cons a s ih =>
    cases s with
    | nil => simp only [List.getLast_singleton] at hlast; subst hlast; simp [adjSum]
    | cons b u =>
      have hlast' : (b :: u).getLast (List.cons_ne_nil b u) = z := by
        simpa [List.getLast_cons (List.cons_ne_nil b u)] using hlast
      simp only [List.cons_append, adjSum]
      rw [← List.cons_append, ih (List.cons_ne_nil b u) hlast', add_assoc]

private lemma adjSum_sub_telescope {α Y : Type*} [AddCommGroup Y] (f : α → Y) (l : List α) :
    ∀ (hne : l ≠ []),
      adjSum (fun a b ↦ f b - f a) l = f (l.getLast hne) - f (l.head hne) := by
  induction l with
  | nil => intro hne; contradiction
  | cons a t ih =>
    intro _
    cases t with
    | nil => simp [adjSum]
    | cons b u =>
      simp only [adjSum, ih (List.cons_ne_nil b u),
        List.getLast_cons (List.cons_ne_nil b u), List.head_cons]; abel

private lemma adjSum_add {α Y : Type*} [AddCommMonoid Y] (g₁ g₂ : α → α → Y) (l : List α) :
    adjSum (fun a b ↦ g₁ a b + g₂ a b) l = adjSum g₁ l + adjSum g₂ l := by
  induction l with
  | nil => simp [adjSum]
  | cons _ t ih =>
    cases t with
    | nil => simp [adjSum]
    | cons _ _ => simp only [adjSum, ih]; ac_rfl

private lemma adjSum_smul {α R Y : Type*} [Semiring R] [AddCommMonoid Y] [Module R Y]
    (r : R) (g : α → α → Y) (l : List α) :
    adjSum (fun a b ↦ r • g a b) l = r • adjSum g l := by
  induction l with
  | nil => simp [adjSum]
  | cons _ t ih =>
    cases t with
    | nil => simp [adjSum]
    | cons _ _ => simp only [adjSum, ih, smul_add]

private lemma adjSum_le_adjSum_of_isChain {α Y : Type*} [AddCommMonoid Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] {R : α → α → Prop} {g₁ g₂ : α → α → Y}
    (hle : ∀ a b, R a b → g₁ a b ≤ g₂ a b) (l : List α) :
    l.IsChain R → adjSum g₁ l ≤ adjSum g₂ l := by
  induction l with
  | nil => intro _; exact le_rfl
  | cons a t ih =>
    cases t with
    | nil => intro _; exact le_rfl
    | cons b _ =>
      intro hc
      exact add_le_add (hle a b (List.isChain_cons_cons.mp hc).1)
        (ih (List.isChain_cons_cons.mp hc).2)

private lemma single_le_adjSum_of_triangle {α Y : Type*} [Preorder α] [AddCommMonoid Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y] {g : α → α → Y}
    (htri : ∀ a b c, a ≤ b → b ≤ c → g a c ≤ g a b + g b c) :
    ∀ (t : List α) (a b : α), (a :: b :: t).Pairwise (· < ·) →
      g a ((b :: t).getLast (List.cons_ne_nil b t)) ≤ adjSum g (a :: b :: t) := by
  intro t
  induction t with
  | nil => intro _ _ _; simp [adjSum]
  | cons c u ih =>
    intro a b hc
    obtain ⟨habt, hbcu⟩ := List.pairwise_cons.mp hc
    have hab : a ≤ b := (habt b (.head _)).le
    have hblast : b ≤ (c :: u).getLast (List.cons_ne_nil c u) :=
      ((List.pairwise_cons.mp hbcu).1 _ (List.getLast_mem (List.cons_ne_nil c u))).le
    calc g a ((b :: c :: u).getLast (List.cons_ne_nil b _))
      _ = g a ((c :: u).getLast (List.cons_ne_nil c u)) := by
          rw [List.getLast_cons (List.cons_ne_nil c u)]
      _ ≤ g a b + g b ((c :: u).getLast (List.cons_ne_nil c u)) := htri a b _ hab hblast
      _ ≤ g a b + adjSum g (b :: c :: u) := add_le_add le_rfl (ih b c hbcu)
      _ = adjSum g (a :: b :: c :: u) := rfl

private lemma adjSum_mono_sublist_endpoints {α Y : Type*} [PartialOrder α] [AddCommMonoid Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y] {g : α → α → Y}
    (htri : ∀ a b c, a ≤ b → b ≤ c → g a c ≤ g a b + g b c) (l₁ : List α) :
    ∀ {l₂ : List α} (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
      (_ : l₁.Pairwise (· < ·)) (_ : l₂.Pairwise (· < ·)) (_ : ∀ w ∈ l₁, w ∈ l₂)
      (_ : l₁.head hne₁ = l₂.head hne₂) (_ : l₁.getLast hne₁ = l₂.getLast hne₂),
      adjSum g l₁ ≤ adjSum g l₂ := by
  induction l₁ with
  | nil => intro _ hne₁; contradiction
  | cons a s ih =>
    cases s with
    | nil =>
      intro l₂ _ hne₂ _ hp₂ _ hhead hlast
      have ha : l₂.head hne₂ = a := by simpa using hhead.symm
      have hb : l₂.getLast hne₂ = a := by simpa using hlast.symm
      have hsingle : l₂ = [a] := by
        refine list_eq_of_pairwise_lt hp₂ (by simp) fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
        · exact List.mem_singleton.mpr (le_antisymm
            (hb ▸ le_getLast_of_pairwise_mem hp₂ hne₂ hw)
            (ha ▸ le_of_pairwise_head_mem hp₂ hne₂ hw))
        · rcases List.mem_singleton.mp hw with rfl; exact ha ▸ List.head_mem hne₂
      subst hsingle; exact le_rfl
    | cons b s' =>
      intro l₂ _ hne₂ hp₁ hp₂ hsub hhead hlast
      obtain ⟨hab_s, hps⟩ := List.pairwise_cons.mp hp₁
      have hab : a < b := hab_s b (.head _)
      have hl₂ : l₂ = a :: l₂.tail := by
        have h := (List.cons_head_tail hne₂).symm; rwa [← hhead, List.head_cons] at h
      have hbt₂ : b ∈ l₂.tail := by
        have hbm := hsub b (List.mem_cons_of_mem a (.head _)); rw [hl₂] at hbm
        rcases List.mem_cons.mp hbm with rfl | hbt
        · exact False.elim ((lt_irrefl _ hab))
        · exact hbt
      obtain ⟨u₁, u₂, hu⟩ := List.append_of_mem hbt₂
      have hl₂_full : l₂ = (a :: u₁ ++ [b]) ++ u₂ := by rw [hl₂, hu]; simp
      have hne_left : a :: u₁ ++ [b] ≠ [] := by simp
      have hlast_left : (a :: u₁ ++ [b]).getLast hne_left = b := by simp
      have hp_full : ((a :: u₁ ++ [b]) ++ u₂).Pairwise (· < ·) := hl₂_full ▸ hp₂
      have hp_left : (a :: u₁ ++ [b]).Pairwise (· < ·) := (List.pairwise_append.mp hp_full).1
      have hp_right : (b :: u₂).Pairwise (· < ·) := by
        have hp_au : (a :: (u₁ ++ b :: u₂)).Pairwise (· < ·) := by simpa using hp_full
        exact (List.pairwise_append.mp (List.pairwise_cons.mp hp_au).2).2.1
      have hseg : g a b ≤ adjSum g (a :: u₁ ++ [b]) := by
        cases u₁ with
        | nil => simp [adjSum]
        | cons c u₁' =>
          have hEq : a :: c :: u₁' ++ [b] = a :: c :: (u₁' ++ [b]) := rfl
          simpa using single_le_adjSum_of_triangle htri (u₁' ++ [b]) a c (hEq ▸ hp_left)
      have hsub_right : ∀ w ∈ b :: s', w ∈ b :: u₂ := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hws
        · exact .head _
        · have hbw : b < w := (List.pairwise_cons.mp hps).1 w hws
          have hw_mem := hsub w (List.mem_cons_of_mem a (List.mem_cons_of_mem b hws))
          rw [hl₂, hu] at hw_mem
          rcases List.mem_cons.mp hw_mem with rfl | hw_t
          · exact False.elim ((lt_asymm hab) hbw)
          · rcases List.mem_append.mp hw_t with hw_u1 | hw_bu2
            · have hp_u1b : (u₁ ++ [b]).Pairwise (· < ·) :=
                (List.pairwise_cons.mp (by simpa using hp_left)).2
              exact False.elim ((lt_asymm hbw)
                ((List.pairwise_append.mp hp_u1b).2.2 w hw_u1 b (List.mem_singleton_self b)))
            · exact hw_bu2
      have hlast_right :
          (b :: s').getLast (List.cons_ne_nil b s') =
            (b :: u₂).getLast (List.cons_ne_nil b u₂) := by
        have hl₁ := List.getLast_cons (a := a) (List.cons_ne_nil b s')
        have h_eq : l₂ = a :: (u₁ ++ b :: u₂) := by rw [hl₂, hu]
        have hl₂_last : l₂.getLast hne₂ = (b :: u₂).getLast (List.cons_ne_nil b u₂) := by
          rw [← getLast_congr_eq h_eq.symm (List.cons_ne_nil a _) hne₂,
            List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (List.cons_ne_nil b u₂)]
        exact hl₁.symm.trans (hlast.trans hl₂_last)
      have htail := ih (List.cons_ne_nil b s') (List.cons_ne_nil b u₂) hps hp_right
        hsub_right rfl hlast_right
      rw [hl₂_full, adjSum_append_joint g hne_left hlast_left]
      exact add_le_add hseg htail

private lemma head_map_eq {α β : Type*} (f : α → β) {l : List α} (hne : l ≠ [])
    (hmne : l.map f ≠ []) : (l.map f).head hmne = f (l.head hne) := by
  cases l with | nil => contradiction | cons _ _ => rfl

private lemma getLast_map_eq {α β : Type*} (f : α → β) {l : List α} (hne : l ≠ [])
    (hmne : l.map f ≠ []) : (l.map f).getLast hmne = f (l.getLast hne) := by
  induction l with
  | nil => contradiction
  | cons _ t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [List.map_cons, List.getLast_cons (List.cons_ne_nil b u),
        List.getLast_cons (List.cons_ne_nil (f b) (u.map f))]
      exact ih (List.cons_ne_nil b u) (List.cons_ne_nil (f b) (u.map f))

/-- Points of `P : Partition x y` bundled in `Set.Icc x y`. -/
def iccPts {x y : X} (P : Partition x y) : List (Set.Icc x y) :=
  P.pts.attach.map fun ⟨w, hw⟩ ↦ ⟨w, P.mem_Icc_of_mem hw⟩

lemma map_coe_iccPts {x y : X} (P : Partition x y) : P.iccPts.map Subtype.val = P.pts := by
  simp [iccPts, List.map_attach_eq_pmap]

lemma iccPts_ne_nil {x y : X} (P : Partition x y) : P.iccPts ≠ [] := by
  intro h; exact P.nonempty (by simpa [h] using (map_coe_iccPts P).symm)

lemma iccPts_head {x y : X} (hxy : x ≤ y) (P : Partition x y) :
    P.iccPts.head P.iccPts_ne_nil = leftPt hxy := by
  apply Subtype.ext
  have hmne : P.iccPts.map Subtype.val ≠ [] := by rw [map_coe_iccPts]; exact P.nonempty
  have hhead : (P.iccPts.map Subtype.val).head hmne = x := by
    simpa [map_coe_iccPts P] using P.head_eq
  exact (head_map_eq Subtype.val P.iccPts_ne_nil hmne).symm.trans hhead

lemma iccPts_getLast {x y : X} (hxy : x ≤ y) (P : Partition x y) :
    P.iccPts.getLast P.iccPts_ne_nil = rightPt hxy := by
  apply Subtype.ext
  have hmne : P.iccPts.map Subtype.val ≠ [] := by rw [map_coe_iccPts]; exact P.nonempty
  have hlast : (P.iccPts.map Subtype.val).getLast hmne = y := by
    simpa [map_coe_iccPts P] using P.getLast_eq
  exact (getLast_map_eq Subtype.val P.iccPts_ne_nil hmne).symm.trans hlast

lemma iccPts_isChain {x y : X} (P : Partition x y) : P.iccPts.IsChain (· < ·) := by
  refine List.isChain_of_isChain_map Subtype.val (fun _ _ h ↦ h) ?_
  rw [map_coe_iccPts]; exact P.chain

lemma iccPts_pairwise {x y : X} (P : Partition x y) : P.iccPts.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp P.iccPts_isChain

@[simp]
lemma mem_iccPts_iff {x y : X} (P : Partition x y) {w : Set.Icc x y} :
    w ∈ P.iccPts ↔ w.1 ∈ P.pts := by
  simp only [iccPts, List.mem_map, List.mem_attach, true_and, Subtype.ext_iff]
  exact ⟨fun ⟨⟨u, hu⟩, heq⟩ ↦ heq ▸ hu, fun hw ↦ ⟨⟨w.1, hw⟩, rfl⟩⟩

/-- Sum $\sum_{i=1}^{n_{\mathcal{P}}} g(x_{i-1}, x_i)$ of a step function `g` over adjacent points
of a partition `P : Partition x y`. -/
def pairSum {x y : X} {Y : Type*} [AddCommMonoid Y] (_hxy : x ≤ y)
    (g : Set.Icc x y → Set.Icc x y → Y) (P : Partition x y) : Y :=
  adjSum g P.iccPts

lemma pairSum_def {x y : X} {Y : Type*} [AddCommMonoid Y] (hxy : x ≤ y)
    (g : Set.Icc x y → Set.Icc x y → Y) (P : Partition x y) :
    P.pairSum hxy g = adjSum g P.iccPts := rfl

/-- When `x = y`, every partition sum over `[x, x]` vanishes. -/
theorem pairSum_eq_zero_of_eq {x y : X} {Y : Type*} [AddCommMonoid Y] (hxy : x ≤ y)
    (h : x = y) (g : Set.Icc x y → Set.Icc x y → Y) (P : Partition x y) :
    P.pairSum hxy g = 0 := by
  have hsingle := P.pts_eq_singleton_of_eq h
  have hicc : P.iccPts = [leftPt hxy] := by
    cases hpts : P.iccPts with
    | nil => exact False.elim (P.iccPts_ne_nil hpts)
    | cons a t =>
      have hlen : P.iccPts.length = 1 := by
        rw [← List.length_map Subtype.val, map_coe_iccPts, hsingle, List.length_singleton]
      rw [hpts, List.length_cons, Nat.add_right_cancel_iff, List.length_eq_zero_iff] at hlen
      subst hlen
      have ha : a = leftPt hxy := by simpa [hpts] using P.iccPts_head hxy
      rw [ha]
  rw [pairSum_def, hicc]; rfl

/-- `pairSum` on `Partition.trivial hxy` when `x < y`. -/
theorem pairSum_trivial_of_lt {x y : X} {Y : Type*} [AddCommMonoid Y] (hxy : x < y)
    (g : Set.Icc x y → Set.Icc x y → Y) :
    (trivial hxy.le).pairSum hxy.le g = g (leftPt hxy.le) (rightPt hxy.le) := by
  have hlt_pt : leftPt hxy.le < rightPt hxy.le := Subtype.mk_lt_mk.mpr hxy
  have hicc : (trivial hxy.le).iccPts = [leftPt hxy.le, rightPt hxy.le] := by
    refine list_eq_of_pairwise_lt (trivial hxy.le).iccPts_pairwise
      (List.pairwise_pair.mpr hlt_pt) fun w ↦ ?_
    rw [mem_iccPts_iff, mem_trivial_iff, List.mem_cons, List.mem_singleton]
    simp [Subtype.ext_iff, leftPt, rightPt]
  rw [pairSum_def, hicc]; simp [adjSum]

/-- `pairSum` on `Partition.trivial hxy` equals `g (leftPt hxy) (rightPt hxy)` whenever `g`
vanishes on the diagonal. -/
theorem pairSum_trivial {x y : X} {Y : Type*} [AddCommMonoid Y] (hxy : x ≤ y)
    {g : Set.Icc x y → Set.Icc x y → Y} (hdiag : ∀ a, g a a = 0) :
    (trivial hxy).pairSum hxy g = g (leftPt hxy) (rightPt hxy) := by
  rcases hxy.eq_or_lt with heq | hlt
  · rw [pairSum_eq_zero_of_eq hxy heq, (leftPt_eq_rightPt_iff hxy).mpr heq, hdiag]
  · exact pairSum_trivial_of_lt hlt g

/-- `pairSum` on `Partition.three hxz hzy`. -/
@[simp]
theorem pairSum_three {x z y : X} {Y : Type*} [AddCommMonoid Y] (hxz : x < z) (hzy : z < y)
    (g : Set.Icc x y → Set.Icc x y → Y) :
    (three hxz hzy).pairSum (hxz.trans hzy).le g =
      g (leftPt (hxz.trans hzy).le) ⟨z, hxz.le, hzy.le⟩ +
        g ⟨z, hxz.le, hzy.le⟩ (rightPt (hxz.trans hzy).le) := by
  let hxy := (hxz.trans hzy).le
  let zPt : Set.Icc x y := ⟨z, hxz.le, hzy.le⟩
  have h1 : leftPt hxy < zPt := Subtype.mk_lt_mk.mpr hxz
  have h2 : zPt < rightPt hxy := Subtype.mk_lt_mk.mpr hzy
  have hpair3 : [leftPt hxy, zPt, rightPt hxy].Pairwise (· < ·) := by simp [h1, h2, h1.trans h2]
  have hicc : (three hxz hzy).iccPts = [leftPt hxy, zPt, rightPt hxy] := by
    refine list_eq_of_pairwise_lt (three hxz hzy).iccPts_pairwise hpair3 fun w ↦ ?_
    rw [mem_iccPts_iff, three_pts]; simp [Subtype.ext_iff, leftPt, rightPt, zPt]
  rw [pairSum_def, hicc]; simp [adjSum, zPt]

/-- Additivity of `pairSum` across concatenated partitions `P₁.append P₂`. -/
theorem pairSum_append {x z y : X} {Y : Type*} [AddCommMonoid Y] (hxz : x ≤ z) (hzy : z ≤ y)
    (g : Set.Icc x y → Set.Icc x y → Y) (P₁ : Partition x z) (P₂ : Partition z y) :
    (P₁.append P₂).pairSum (hxz.trans hzy) g =
      P₁.pairSum hxz (fun a b ↦ g ⟨a.1, a.2.1, a.2.2.trans hzy⟩ ⟨b.1, b.2.1, b.2.2.trans hzy⟩) +
        P₂.pairSum hzy
          (fun a b ↦ g ⟨a.1, hxz.trans a.2.1, a.2.2⟩ ⟨b.1, hxz.trans b.2.1, b.2.2⟩) := by
  let emb₁ : Set.Icc x z → Set.Icc x y := fun a ↦ ⟨a.1, a.2.1, a.2.2.trans hzy⟩
  let emb₂ : Set.Icc z y → Set.Icc x y := fun a ↦ ⟨a.1, hxz.trans a.2.1, a.2.2⟩
  let l₁ := P₁.iccPts.map emb₁
  let l₂ := P₂.iccPts.map emb₂
  let zPt : Set.Icc x y := ⟨z, hxz, hzy⟩
  have hne₁ : l₁ ≠ [] := by simp [l₁, P₁.iccPts_ne_nil]
  have hne₂ : l₂ ≠ [] := by simp [l₂, P₂.iccPts_ne_nil]
  have hlast₁ : l₁.getLast hne₁ = zPt := by
    rw [getLast_map_eq emb₁ P₁.iccPts_ne_nil hne₁, P₁.iccPts_getLast hxz]; rfl
  have hhead₂ : l₂.head hne₂ = zPt := by
    rw [head_map_eq emb₂ P₂.iccPts_ne_nil hne₂, P₂.iccPts_head hzy]; rfl
  have hl₂_eq : zPt :: l₂.tail = l₂ := by rw [← hhead₂, List.cons_head_tail hne₂]
  have hicc_eq : (P₁.append P₂).iccPts = l₁ ++ l₂.tail := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [map_coe_iccPts, append_pts, List.map_append]
    have hm₁ : l₁.map Subtype.val = P₁.pts := by
      have hcomp : Subtype.val ∘ emb₁ = Subtype.val := rfl
      rw [List.map_map, hcomp, map_coe_iccPts]
    have hm₂ : l₂.tail.map Subtype.val = P₂.pts.tail := by
      have hm_all : l₂.map Subtype.val = P₂.pts := by
        have hcomp : Subtype.val ∘ emb₂ = Subtype.val := rfl
        rw [List.map_map, hcomp, map_coe_iccPts]
      rw [← hm_all]
      cases hl₂_c : l₂ with
      | nil => exact False.elim (hne₂ hl₂_c)
      | cons _ _ => rfl
    rw [hm₁, hm₂]
  rw [pairSum_def, hicc_eq, adjSum_append_joint g hne₁ hlast₁, hl₂_eq,
    adjSum_map emb₁ g, adjSum_map emb₂ g, ← pairSum_def hxz, ← pairSum_def hzy]

/-- Telescoping identity $\sum_{i=1}^n (f(x_i) - f(x_{i-1})) = f(y) - f(x)$ for any partition. -/
@[simp]
theorem pairSum_sub_telescope {x y : X} {Y : Type*} [AddCommGroup Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (P : Partition x y) :
    P.pairSum hxy (fun a b ↦ f b - f a) = f (rightPt hxy) - f (leftPt hxy) := by
  rw [pairSum_def, adjSum_sub_telescope f P.iccPts P.iccPts_ne_nil, P.iccPts_getLast hxy,
    P.iccPts_head hxy]

@[simp]
theorem pairSum_zero {x y : X} {Y : Type*} [AddCommMonoid Y] (hxy : x ≤ y) (P : Partition x y) :
    P.pairSum hxy (fun _ _ ↦ (0 : Y)) = 0 := by
  simpa [pairSum_def] using (adjSum_smul (0 : ℕ) (fun _ _ ↦ (0 : Y)) P.iccPts)

theorem pairSum_add {x y : X} {Y : Type*} [AddCommMonoid Y] (hxy : x ≤ y)
    (g₁ g₂ : Set.Icc x y → Set.Icc x y → Y) (P : Partition x y) :
    P.pairSum hxy (fun a b ↦ g₁ a b + g₂ a b) = P.pairSum hxy g₁ + P.pairSum hxy g₂ :=
  adjSum_add g₁ g₂ P.iccPts

theorem pairSum_sub {x y : X} {Y : Type*} [AddCommGroup Y] (hxy : x ≤ y)
    (g₁ g₂ : Set.Icc x y → Set.Icc x y → Y) (P : Partition x y) :
    P.pairSum hxy (fun a b ↦ g₁ a b - g₂ a b) = P.pairSum hxy g₁ - P.pairSum hxy g₂ := by
  simp only [sub_eq_add_neg, pairSum_add]
  congr 1; rw [pairSum_def, pairSum_def]
  simpa [neg_one_zsmul] using adjSum_smul (-1 : ℤ) g₂ P.iccPts

theorem pairSum_smul {x y : X} {R Y : Type*} [Semiring R] [AddCommMonoid Y] [Module R Y]
    (hxy : x ≤ y) (r : R) (g : Set.Icc x y → Set.Icc x y → Y) (P : Partition x y) :
    P.pairSum hxy (fun a b ↦ r • g a b) = r • P.pairSum hxy g :=
  adjSum_smul r g P.iccPts

theorem pairSum_le_pairSum {x y : X} {Y : Type*} [AddCommMonoid Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] (hxy : x ≤ y) {g₁ g₂ : Set.Icc x y → Set.Icc x y → Y}
    (P : Partition x y) (hle : ∀ a b, a < b → g₁ a b ≤ g₂ a b) :
    P.pairSum hxy g₁ ≤ P.pairSum hxy g₂ :=
  adjSum_le_adjSum_of_isChain hle P.iccPts P.iccPts_isChain

theorem pairSum_nonneg {x y : X} {Y : Type*} [AddCommMonoid Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] (hxy : x ≤ y) {g : Set.Icc x y → Set.Icc x y → Y}
    (P : Partition x y) (hnonneg : ∀ a b, a < b → 0 ≤ g a b) :
    0 ≤ P.pairSum hxy g := by
  rw [← P.pairSum_zero hxy]; exact P.pairSum_le_pairSum hxy hnonneg

/-- Refinement monotonicity of `pairSum` for any triangle-subadditive step function `g`
(`a ≤ b → b ≤ c → g a c ≤ g a b + g b c`). -/
theorem pairSum_mono {x y : X} {Y : Type*} [AddCommMonoid Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] (hxy : x ≤ y) {g : Set.Icc x y → Set.Icc x y → Y}
    (htri : ∀ a b c, a ≤ b → b ≤ c → g a c ≤ g a b + g b c)
    {P₁ P₂ : Partition x y} (hP : P₁ ≤ P₂) :
    P₁.pairSum hxy g ≤ P₂.pairSum hxy g :=
  adjSum_mono_sublist_endpoints htri P₁.iccPts P₁.iccPts_ne_nil P₂.iccPts_ne_nil
    P₁.iccPts_pairwise P₂.iccPts_pairwise
    (fun _ hw ↦ (mem_iccPts_iff P₂).mpr (hP ((mem_iccPts_iff P₁).mp hw)))
    ((P₁.iccPts_head hxy).trans (P₂.iccPts_head hxy).symm)
    ((P₁.iccPts_getLast hxy).trans (P₂.iccPts_getLast hxy).symm)

/-- Partition variation sum $\Sigma_{\mathcal{P}}^{x,y}[f] := \sum_{i=1}^{n_{\mathcal{P}}}
|f(x_i) - f(x_{i-1})|$. -/
def sum {x y : X} {Y : Type*} [AddCommGroup Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (P : Partition x y) : Y :=
  P.pairSum hxy (fun a b ↦ |f b - f a|)

lemma sum_def {x y : X} {Y : Type*} [AddCommGroup Y] [Abs Y] (hxy : x ≤ y)
    (f : Set.Icc x y → Y) (P : Partition x y) :
    P.sum hxy f = P.pairSum hxy (fun a b ↦ |f b - f a|) := rfl

theorem sum_eq_zero_of_eq {x y : X} {Y : Type*} [AddCommGroup Y] [Abs Y] (hxy : x ≤ y)
    (h : x = y) (f : Set.Icc x y → Y) (P : Partition x y) : P.sum hxy f = 0 :=
  P.pairSum_eq_zero_of_eq hxy h _

@[simp]
theorem sum_trivial {x y : X} {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) :
    (trivial hxy).sum hxy f = |f (rightPt hxy) - f (leftPt hxy)| :=
  pairSum_trivial hxy fun _ ↦ by simp [abs_zero_aos]

@[simp]
theorem sum_three {x z y : X} {Y : Type*} [AddCommGroup Y] [Abs Y] (hxz : x < z) (hzy : z < y)
    (f : Set.Icc x y → Y) :
    (three hxz hzy).sum (hxz.trans hzy).le f =
      |f ⟨z, hxz.le, hzy.le⟩ - f (leftPt (hxz.trans hzy).le)| +
        |f (rightPt (hxz.trans hzy).le) - f ⟨z, hxz.le, hzy.le⟩| :=
  pairSum_three hxz hzy _

theorem sum_nonneg {x y : X} {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) : 0 ≤ P.sum hxy f :=
  P.pairSum_nonneg hxy fun _ _ _ ↦ AbsolutelyOrderedSpace.abs_nonneg _

@[simp]
theorem sum_const {x y : X} {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (hxy : x ≤ y) (c : Y) (P : Partition x y) : P.sum hxy (fun _ ↦ c) = 0 := by
  simp [sum_def, abs_zero_aos]

theorem sum_smul {x y : X} {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (hxy : x ≤ y) (α : ℝ) (f : Set.Icc x y → Y) (P : Partition x y) :
    P.sum hxy (α • f) = _root_.abs α • P.sum hxy f := by
  simp only [sum_def, Pi.smul_apply, ← smul_sub, AbsolutelyOrderedSpace.abs_smul, Abs.abs_eq_abs]
  exact P.pairSum_smul hxy (_root_.abs α) _

@[simp]
theorem sum_neg {x y : X} {Y : Type*} [AddCommGroup Y] [PartialOrder Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [Abs Y] [AbsolutelyOrderedSpace Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) : P.sum hxy (-f) = P.sum hxy f := by
  have hEq : -f = (-1 : ℝ) • f := by ext z; simp
  rw [hEq, sum_smul, abs_neg, abs_one, one_smul]

theorem sum_add_le {x y : X} {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    (hxy : x ≤ y) (f g : Set.Icc x y → Y) (P : Partition x y) :
    P.sum hxy (f + g) ≤ P.sum hxy f + P.sum hxy g := by
  rw [sum_def, sum_def, sum_def, ← P.pairSum_add hxy]
  refine P.pairSum_le_pairSum hxy fun a b _ ↦ ?_
  simp only [Pi.add_apply, Abs.abs_eq_abs]
  calc _root_.abs (f b + g b - (f a + g a))
    _ = _root_.abs ((f b - f a) + (g b - g a)) := by congr 1; abel
    _ ≤ _root_.abs (f b - f a) + _root_.abs (g b - g a) := abs_add_le _ _

theorem sum_abs_le {x y : X} {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    P.sum hxy (fun z ↦ |f z|) ≤ P.sum hxy f :=
  P.pairSum_le_pairSum hxy fun a b _ ↦ abs_abs_sub_abs_le_lattice (f b) (f a)

/-- On a vector lattice `Y`, refining a partition $\mathcal{P}_1 \subseteq \mathcal{P}_2$ increases
$\Sigma_{\mathcal{P}}[f]$. -/
theorem sum_mono {x y : X} {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) {P₁ P₂ : Partition x y} (hP : P₁ ≤ P₂) :
    P₁.sum hxy f ≤ P₂.sum hxy f := by
  refine pairSum_mono hxy (fun a b c _ _ ↦ ?_) hP
  simp only [Abs.abs_eq_abs]
  calc _root_.abs (f c - f a)
    _ = _root_.abs ((f b - f a) + (f c - f b)) := by congr 1; abel
    _ ≤ _root_.abs (f b - f a) + _root_.abs (f c - f b) := abs_add_le _ _

/-- On a vector lattice `Y`, $|f(y) - f(x)| \le \Sigma_{\mathcal{P}}[f]$ for every partition `P`. -/
theorem abs_sub_endpoints_le_sum {x y : X} {Y : Type*} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    (hxy : x ≤ y) (f : Set.Icc x y → Y) (P : Partition x y) :
    |f (rightPt hxy) - f (leftPt hxy)| ≤ P.sum hxy f := by
  simpa only [sum_trivial] using sum_mono hxy f (trivial_le hxy P)

end Sums

end Partition

end Partitions

end Papers.arxiv_2302_11811
