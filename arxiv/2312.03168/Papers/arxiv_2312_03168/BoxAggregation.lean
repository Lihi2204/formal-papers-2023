module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Rozhkovskaya, "Lattice aggregations of boxes and symmetric functions", arXiv:2312.03168
(v1), https://arxiv.org/abs/2312.03168. Original paper copyright (c) 2023 Natasha Rozhkovskaya,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Lattice Aggregations of Boxes

This file formalizes the lattice box aggregation model, its boundary lattice parameter set, basic
properties of transitional probability distributions, and explicit two- and three-dimensional
formulas.

## Main declarations

* `Papers.arxiv_2312_03168.unitBox`, `Papers.arxiv_2312_03168.box2`,
  `Papers.arxiv_2312_03168.box3`: constructors for the
  $l$-dimensional unit box and explicit two- and three-dimensional boxes in `Fin l → ℕ+`.
* `Papers.arxiv_2312_03168.placedBoxSet`: axis-aligned Euclidean box $\prod_i [o_i, o_i + x_i]
  \subseteq
  \mathbb{R}^l$ placed at lattice vertex $o \in \mathbb{Z}^l$.
* `Papers.arxiv_2312_03168.IsBoxAttachment`, `Papers.arxiv_2312_03168.attachmentFinset`: lattice
  translations $t \in
  \mathbb{Z}^l$ placing $y$ in interior-disjoint, boundary-sharing attachment with $x$ at $0$.
* `Papers.arxiv_2312_03168.inscribedBoxLengths`: side lengths of the minimal axis-aligned bounding
  box
  inscribing $x$ (at $0$) and $y$ (at $t$), together with `placedBoxSet_union_subset_inscribed`
  and `inscribedBoxLengths_le_of_union_subset`.
* `Papers.arxiv_2312_03168.BoxAggregatesTo`, `Papers.arxiv_2312_03168.boxProb`: aggregation
  relation $x + y \to z$
  and uniform transition probability $P^z_{x,y}$.
* `Papers.arxiv_2312_03168.paramBoxSet`, `Papers.arxiv_2312_03168.paramBoundaryFinset`,
  `Papers.arxiv_2312_03168.attachmentEquivParamBoundary`,
  `Papers.arxiv_2312_03168.totalAttachments`,
  `Papers.arxiv_2312_03168.paramResult`, `Papers.arxiv_2312_03168.attachmentCount`,
  `Papers.arxiv_2312_03168.boxSupport`:
  parameterization of attachments by $T = \mathbb{Z}^l \cap \partial R_{x+y}$, explicit counting
  formula `totalAttachments_eq`, and coordinate size formula `inscribedBoxLengths_eq_paramResult`.
* `Papers.arxiv_2312_03168.hasSum_boxProb`, `Papers.arxiv_2312_03168.tsum_boxProb`,
  `Papers.arxiv_2312_03168.boxProb_comm`,
  `Papers.arxiv_2312_03168.boxProb_swap_coord`,
  `Papers.arxiv_2312_03168.boxProb_ne_zero_imp_bounds`,
  `Papers.arxiv_2312_03168.boxProb_bounds_counterexample`,
  `Papers.arxiv_2312_03168.boxProb_ne_zero_iff`:
  fundamental properties of transition probabilities and sharp support characterization.
* `Papers.arxiv_2312_03168.totalAttachments_two`,
  `Papers.arxiv_2312_03168.totalAttachments_three`,
  `Papers.arxiv_2312_03168.attachmentCount_two_add_add`,
  `Papers.arxiv_2312_03168.attachmentCount_two_sub_first`,
  `Papers.arxiv_2312_03168.attachmentCount_two_sub_second`,
  `Papers.arxiv_2312_03168.attachmentCount_two_add_max`,
  `Papers.arxiv_2312_03168.attachmentCount_two_max_add`: explicit formulas in dimensions $2$ and
  $3$,
  including the full two-dimensional rectangle aggregation distribution.

## Source correspondence

* Section 3.2 (Definitions 3.1–3.2, Example 3.1 `\label{13+12}`, Tables `\label{table:1}` and
  `\label{table:2}`): `placedBoxSet`, `IsBoxAttachment`, `inscribedBoxLengths`, `BoxAggregatesTo`,
  `boxProb`, and two-dimensional benchmark evaluations for $(1, 3) + (1, 2)$ and $(1, 3) + (2, 1)$.
* Section 3.3 (Table `\label{table:3}`): `attachmentCount_two_add_add`,
  `attachmentCount_two_sub_first`, `attachmentCount_two_sub_second`,
  `attachmentCount_two_add_max`, `attachmentCount_two_max_add`, and their `boxProb` counterparts.
* Section 3.4: `hasSum_boxProb`, `tsum_boxProb`, `boxProb_comm`,
  `boxProb_swap_coord`, `boxProb_ne_zero_imp_bounds`, `boxProb_ne_zero_iff`.
* Section 3.5 (`\label{prop_parameter}`, Examples 3.2–3.3):
  `attachmentEquivParamBoundary`, `totalAttachments_eq`, `inscribedBoxLengths_eq_paramResult`,
  `totalAttachments_box3_one_one_four`, `totalAttachments_two`, `totalAttachments_three`.

## Formalization Notes

* In `arXiv:2312.03168v1`, Section 3.4, item (4) of `\label{basic_prop}` states as an equivalence
  that $P^z_{x,y} \ne 0$ if and only if $\max(x_i, y_i) \le z_i \le x_i + y_i$ for all
  $i \in \{1, \dots, l\}$. The forward implication holds (`boxProb_ne_zero_imp_bounds`), whereas
  the converse requires in addition that $z_j = x_j + y_j$ for at least one coordinate $j$,
  because an attachment places $y$ outside the interior of $x$ along at least one axis. For
  instance, with $x = (1, 3)$, $y = (1, 2)$, and $z = (1, 3)$ (matching the `"otherwise: 0"` column
  of Table 1), $\max(x_i, y_i) \le z_i \le x_i + y_i$ holds in every coordinate while
  $P^z_{x,y} = 0$ (`boxProb_bounds_counterexample`). The sharp equivalence adding
  $\exists j,\, z_j = x_j + y_j$ is proved in `boxAggregatesTo_iff` and `boxProb_ne_zero_iff`.
-/

public section

namespace Papers.arxiv_2312_03168

/-! ### Convenience constructors and unit box -/

/-- The $l$-dimensional unit box $(1, \dots, 1) \in \mathbb{Z}_{>0}^l$. -/
def unitBox (l : ℕ) : Fin l → ℕ+ := fun _ ↦ 1

theorem unitBox_def (l : ℕ) : unitBox l = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem unitBox_apply {l : ℕ} (i : Fin l) : unitBox l i = 1 := by rfl

/-- Constructor for a two-dimensional box $(a, b) \in \mathbb{Z}_{>0}^2$. -/
def box2 (a b : ℕ+) : Fin 2 → ℕ+ := ![a, b]

theorem box2_def (a b : ℕ+) : box2 a b = ![a, b] := by rfl

@[simp, grind =]
theorem box2_zero (a b : ℕ+) : box2 a b 0 = a := by rfl

@[simp, grind =]
theorem box2_one (a b : ℕ+) : box2 a b 1 = b := by rfl

@[simp, grind =]
theorem box2_eq_iff {a b c d : ℕ+} : box2 a b = box2 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Constructor for a three-dimensional box $(a, b, c) \in \mathbb{Z}_{>0}^3$. -/
def box3 (a b c : ℕ+) : Fin 3 → ℕ+ := ![a, b, c]

theorem box3_def (a b c : ℕ+) : box3 a b c = ![a, b, c] := by rfl

@[simp, grind =]
theorem box3_zero (a b c : ℕ+) : box3 a b c 0 = a := by rfl

@[simp, grind =]
theorem box3_one (a b c : ℕ+) : box3 a b c 1 = b := by rfl

@[simp, grind =]
theorem box3_two (a b c : ℕ+) : box3 a b c 2 = c := by rfl

@[simp, grind =]
theorem box3_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ+} :
    box3 a₁ b₁ c₁ = box3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1,
      by simpa using congr_fun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-! ### Geometric placement and lattice attachments in $\mathbb{R}^l$ -/

/-- The axis-aligned closed Euclidean box $\prod_i [o_i, o_i + x_i] \subseteq \mathbb{R}^l$ with
lattice corner $o \in \mathbb{Z}^l$ and positive integer side lengths $x \in \mathbb{Z}_{>0}^l$. -/
def placedBoxSet {l : ℕ} (o : Fin l → ℤ) (x : Fin l → ℕ+) : Set (Fin l → ℝ) :=
  Set.pi Set.univ (fun i ↦ Set.Icc (o i : ℝ) ((o i : ℝ) + (x i : ℕ)))

theorem placedBoxSet_def {l : ℕ} (o : Fin l → ℤ) (x : Fin l → ℕ+) :
    placedBoxSet o x = Set.pi Set.univ (fun i ↦ Set.Icc (o i : ℝ) ((o i : ℝ) + (x i : ℕ))) := by
  rfl

@[simp, grind =]
theorem mem_placedBoxSet {l : ℕ} {o : Fin l → ℤ} {x : Fin l → ℕ+} {p : Fin l → ℝ} :
    p ∈ placedBoxSet o x ↔ ∀ i, (o i : ℝ) ≤ p i ∧ p i ≤ (o i : ℝ) + (x i : ℕ) := by
  rw [placedBoxSet, Set.mem_pi]
  simp

/-- Every placed axis-aligned box is a closed subset of $\mathbb{R}^l$. -/
theorem isClosed_placedBoxSet {l : ℕ} (o : Fin l → ℤ) (x : Fin l → ℕ+) :
    IsClosed (placedBoxSet o x) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- The topological interior of a placed box is the product of the open intervals
$(o_i, o_i + x_i)$. -/
theorem interior_placedBoxSet {l : ℕ} (o : Fin l → ℤ) (x : Fin l → ℕ+) :
    interior (placedBoxSet o x) =
      Set.pi Set.univ (fun i ↦ Set.Ioo (o i : ℝ) ((o i : ℝ) + (x i : ℕ))) := by
  rw [placedBoxSet, interior_pi_set Set.finite_univ]
  ext p
  simp [interior_Icc]

/-- The topological frontier of a placed box is the box minus its open interior product. -/
theorem frontier_placedBoxSet {l : ℕ} (o : Fin l → ℤ) (x : Fin l → ℕ+) :
    frontier (placedBoxSet o x) =
      placedBoxSet o x \ Set.pi Set.univ (fun i ↦ Set.Ioo (o i : ℝ) ((o i : ℝ) + (x i : ℕ))) := by
  rw [frontier, (isClosed_placedBoxSet o x).closure_eq, interior_placedBoxSet]

/-- Coordinate characterization of membership in the frontier of a placed box. -/
theorem mem_frontier_placedBoxSet {l : ℕ} {o : Fin l → ℤ} {x : Fin l → ℕ+} {p : Fin l → ℝ} :
    p ∈ frontier (placedBoxSet o x) ↔
      (∀ i, (o i : ℝ) ≤ p i ∧ p i ≤ (o i : ℝ) + (x i : ℕ)) ∧
        ∃ i, p i = (o i : ℝ) ∨ p i = (o i : ℝ) + (x i : ℕ) := by
  rw [frontier_placedBoxSet, Set.mem_sdiff, mem_placedBoxSet]
  refine and_congr_right fun hp ↦ ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_const, not_forall]
  refine exists_congr fun i ↦ ?_
  have h1 := (hp i).1
  have h2 := (hp i).2
  constructor
  · intro h
    rcases eq_or_lt_of_le h1 with heq1 | hlt1
    · exact Or.inl heq1.symm
    · rcases eq_or_lt_of_le h2 with heq2 | hlt2
      · exact Or.inr heq2
      · exact False.elim (h ⟨hlt1, hlt2⟩)
  · rintro (heq | heq) ⟨hlt1, hlt2⟩ <;> linarith

/-- A lattice vector $t \in \mathbb{Z}^l$ places box $y$ in attachment with box $x$ (at the origin)
when the two placed boxes have disjoint interiors and share at least one integer lattice point on
their boundaries. -/
def IsBoxAttachment {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) : Prop :=
  Disjoint (interior (placedBoxSet 0 x)) (interior (placedBoxSet t y)) ∧
    ∃ p : Fin l → ℤ,
      (fun i ↦ (p i : ℝ)) ∈ frontier (placedBoxSet 0 x) ∩ frontier (placedBoxSet t y)

theorem isBoxAttachment_def {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) :
    IsBoxAttachment x y t =
      (Disjoint (interior (placedBoxSet 0 x)) (interior (placedBoxSet t y)) ∧
        ∃ p : Fin l → ℤ,
          (fun i ↦ (p i : ℝ)) ∈ frontier (placedBoxSet 0 x) ∩ frontier (placedBoxSet t y)) := by
  rfl

/-- Explicit coordinate characterization of lattice attachments: $t$ attaches $y$ to $x$ if and
only if $-y_i \le t_i \le x_i$ for every coordinate $i$ and $t_i \in \{-y_i, x_i\}$ for at least
one coordinate $i$. -/
theorem isBoxAttachment_iff {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) :
    IsBoxAttachment x y t ↔
      (∀ i, -(y i : ℤ) ≤ t i ∧ t i ≤ (x i : ℤ)) ∧
        ∃ i, t i = -(y i : ℤ) ∨ t i = (x i : ℤ) := by
  constructor
  · rintro ⟨hdisj, p, hp0, hpt⟩
    rw [mem_frontier_placedBoxSet] at hp0 hpt
    have hbounds : ∀ i, -(y i : ℤ) ≤ t i ∧ t i ≤ (x i : ℤ) := by
      intro i
      have h0 := hp0.1 i
      have ht := hpt.1 i
      simp only [Pi.zero_apply, Int.cast_zero, zero_add] at h0
      have h0_le : (0 : ℤ) ≤ p i := by exact_mod_cast h0.1
      have hp_le_x : p i ≤ (x i : ℤ) := by exact_mod_cast h0.2
      have ht_le_p : t i ≤ p i := by exact_mod_cast ht.1
      have hp_le_ty : p i ≤ t i + (y i : ℤ) := by
        have hcast : (p i : ℝ) ≤ ((t i + (y i : ℤ) : ℤ) : ℝ) := by push_cast; exact ht.2
        exact_mod_cast hcast
      omega
    refine ⟨hbounds, ?_⟩
    by_contra! hstrict
    have hstrict_real :
        ∀ i, (0 : ℝ) < (t i : ℝ) + (y i : ℕ) ∧ (t i : ℝ) < (x i : ℕ) := by
      intro i
      have hti1 : -(y i : ℤ) < t i := lt_of_le_of_ne (hbounds i).1 (hstrict i).1.symm
      have hti2 : t i < (x i : ℤ) := lt_of_le_of_ne (hbounds i).2 (hstrict i).2
      have h1 : ((0 : ℤ) : ℝ) < ((t i + (y i : ℤ) : ℤ) : ℝ) := Int.cast_lt.mpr (by omega)
      have h2 : ((t i : ℤ) : ℝ) < (((x i : ℕ) : ℤ) : ℝ) := Int.cast_lt.mpr hti2
      exact ⟨by simpa using h1, by simpa using h2⟩
    let q : Fin l → ℝ := fun i ↦
      (max 0 (t i : ℝ) + min ((x i : ℕ) : ℝ) ((t i : ℝ) + (y i : ℕ))) / 2
    have hq0 : q ∈ interior (placedBoxSet 0 x) := by
      rw [interior_placedBoxSet, Set.mem_pi]
      intro i _
      simp only [Pi.zero_apply, Int.cast_zero, zero_add, Set.mem_Ioo, q]
      have hxpos : (0 : ℝ) < (x i : ℕ) := Nat.cast_pos.mpr (x i).pos
      have ⟨hti1_r, hti2_r⟩ := hstrict_real i
      have hmin_pos : 0 < min ((x i : ℕ) : ℝ) ((t i : ℝ) + (y i : ℕ)) := lt_min hxpos hti1_r
      have hmax_lt : max 0 (t i : ℝ) < (x i : ℕ) := max_lt hxpos hti2_r
      constructor
      · have := le_max_left 0 (t i : ℝ); linarith
      · have := min_le_left ((x i : ℕ) : ℝ) ((t i : ℝ) + (y i : ℕ)); linarith
    have hqt : q ∈ interior (placedBoxSet t y) := by
      rw [interior_placedBoxSet, Set.mem_pi]
      intro i _
      simp only [Set.mem_Ioo, q]
      have hypos : (0 : ℝ) < (y i : ℕ) := Nat.cast_pos.mpr (y i).pos
      have ⟨hti1_r, hti2_r⟩ := hstrict_real i
      have hmin_gt : (t i : ℝ) < min ((x i : ℕ) : ℝ) ((t i : ℝ) + (y i : ℕ)) :=
        lt_min hti2_r (by linarith)
      have hmax_lt : max 0 (t i : ℝ) < (t i : ℝ) + (y i : ℕ) := max_lt hti1_r (by linarith)
      constructor
      · have := le_max_right 0 (t i : ℝ); linarith
      · have := min_le_right ((x i : ℕ) : ℝ) ((t i : ℝ) + (y i : ℕ)); linarith
    exact Set.disjoint_left.mp hdisj hq0 hqt
  · rintro ⟨hbounds, i₀, hi₀⟩
    constructor
    · rw [Set.disjoint_left]
      intro q hq0 hqt
      rw [interior_placedBoxSet, Set.mem_pi] at hq0 hqt
      have h0 := hq0 i₀ (Set.mem_univ i₀)
      have ht := hqt i₀ (Set.mem_univ i₀)
      simp only [Pi.zero_apply, Int.cast_zero, zero_add, Set.mem_Ioo] at h0 ht
      rcases hi₀ with hneg | hpos
      · have hsum : (t i₀ : ℝ) + (y i₀ : ℕ) = 0 := by
          have hcast : ((t i₀ + (y i₀ : ℤ) : ℤ) : ℝ) = 0 := by rw [hneg]; simp
          simpa using hcast
        linarith
      · have heq : (t i₀ : ℝ) = (x i₀ : ℕ) := by
          have hcast : ((t i₀ : ℤ) : ℝ) = (((x i₀ : ℕ) : ℤ) : ℝ) := by rw [hpos]
          simpa using hcast
        linarith
    · refine ⟨fun i ↦ max 0 (t i), ?_⟩
      rw [Set.mem_inter_iff, mem_frontier_placedBoxSet, mem_frontier_placedBoxSet]
      refine ⟨⟨?_, i₀, ?_⟩, ⟨?_, i₀, ?_⟩⟩
      · intro i
        simp only [Pi.zero_apply, Int.cast_zero, zero_add]
        have hxpos : (0 : ℤ) < (x i : ℤ) := Nat.cast_pos.mpr (x i).pos
        have h1 : (0 : ℤ) ≤ max 0 (t i) := le_max_left _ _
        have h2 : max 0 (t i) ≤ (x i : ℤ) := max_le hxpos.le (hbounds i).2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · simp only [Pi.zero_apply, Int.cast_zero, zero_add]
        have hxpos : (0 : ℤ) < (x i₀ : ℤ) := Nat.cast_pos.mpr (x i₀).pos
        have hypos : (0 : ℤ) < (y i₀ : ℤ) := Nat.cast_pos.mpr (y i₀).pos
        rcases hi₀ with hneg | hpos
        · left
          have hmax : max 0 (t i₀) = 0 := max_eq_left (by omega)
          exact_mod_cast hmax
        · right
          have hmax : max 0 (t i₀) = (x i₀ : ℤ) := by rw [hpos, max_eq_right hxpos.le]
          exact_mod_cast hmax
      · intro i
        have hypos : (0 : ℤ) < (y i : ℤ) := Nat.cast_pos.mpr (y i).pos
        have hbi := hbounds i
        have h1 : t i ≤ max 0 (t i) := le_max_right _ _
        have h2 : max 0 (t i) ≤ t i + (y i : ℤ) := max_le (by omega) (by omega)
        refine ⟨by exact_mod_cast h1, ?_⟩
        have hcast : ((max 0 (t i) : ℤ) : ℝ) ≤ ((t i + (y i : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr h2
        simpa using hcast
      · dsimp only
        have hxpos : (0 : ℤ) < (x i₀ : ℤ) := Nat.cast_pos.mpr (x i₀).pos
        have hypos : (0 : ℤ) < (y i₀ : ℤ) := Nat.cast_pos.mpr (y i₀).pos
        rcases hi₀ with hneg | hpos
        · right
          have hmax : max 0 (t i₀) = 0 := max_eq_left (by omega)
          have hsum : (t i₀ : ℝ) + (y i₀ : ℕ) = 0 := by
            have hcast : ((t i₀ + (y i₀ : ℤ) : ℤ) : ℝ) = 0 := by rw [hneg]; simp
            simpa using hcast
          rw [hmax, Int.cast_zero, hsum]
        · left
          have hmax : max 0 (t i₀) = t i₀ := max_eq_right (by omega)
          exact_mod_cast hmax

/-- Finite set of all lattice translation vectors $t \in \mathbb{Z}^l$ placing $y$ in attachment
with $x$. -/
def attachmentFinset {l : ℕ} (x y : Fin l → ℕ+) : Finset (Fin l → ℤ) :=
  Fintype.piFinset (fun i ↦ Finset.Icc (-(y i : ℤ)) (x i : ℤ)) \
    Fintype.piFinset (fun i ↦ Finset.Ioo (-(y i : ℤ)) (x i : ℤ))

theorem attachmentFinset_def {l : ℕ} (x y : Fin l → ℕ+) :
    attachmentFinset x y =
      Fintype.piFinset (fun i ↦ Finset.Icc (-(y i : ℤ)) (x i : ℤ)) \
        Fintype.piFinset (fun i ↦ Finset.Ioo (-(y i : ℤ)) (x i : ℤ)) := by
  rfl

@[simp, grind =]
theorem mem_attachmentFinset {l : ℕ} {x y : Fin l → ℕ+} {t : Fin l → ℤ} :
    t ∈ attachmentFinset x y ↔ IsBoxAttachment x y t := by
  rw [attachmentFinset, Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset,
    isBoxAttachment_iff]
  simp only [Finset.mem_Icc, Finset.mem_Ioo, not_forall]
  refine and_congr_right fun hb ↦ exists_congr fun i ↦ ?_
  have h1 := (hb i).1
  have h2 := (hb i).2
  omega

/-- Side lengths of the minimal axis-aligned bounding box inscribing $x$ (placed at $0$) and $y$
(placed at $t$). -/
def inscribedBoxLengths {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) : Fin l → ℕ+ :=
  fun i ↦ ⟨(max (x i : ℤ) (t i + (y i : ℤ)) - min 0 (t i)).toNat, by have := (x i).pos; omega⟩

theorem inscribedBoxLengths_def {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) :
    inscribedBoxLengths x y t =
      fun i ↦ ⟨(max (x i : ℤ) (t i + (y i : ℤ)) - min 0 (t i)).toNat, by
        have := (x i).pos; omega⟩ := by rfl

theorem coe_inscribedBoxLengths_nat {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) (i : Fin l) :
    (inscribedBoxLengths x y t i : ℕ) =
      (max (x i : ℤ) (t i + (y i : ℤ)) - min 0 (t i)).toNat := by rfl

@[simp, grind =]
theorem coe_inscribedBoxLengths_int {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) (i : Fin l) :
    ((inscribedBoxLengths x y t i : ℕ) : ℤ) = max (x i : ℤ) (t i + (y i : ℤ)) - min 0 (t i) := by
  rw [coe_inscribedBoxLengths_nat, Int.toNat_of_nonneg]; have := (x i).pos; omega

/-- The axis-aligned box of side lengths `inscribedBoxLengths x y t` placed at lattice corner
$\min(0, t)$ contains the union of $x$ (placed at $0$) and $y$ (placed at $t$). -/
theorem placedBoxSet_union_subset_inscribed {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) :
    placedBoxSet 0 x ∪ placedBoxSet t y ⊆
      placedBoxSet (fun i ↦ min 0 (t i)) (inscribedBoxLengths x y t) := by
  intro p hp
  rw [mem_placedBoxSet]
  intro i
  have hlen : ((min 0 (t i) : ℤ) : ℝ) + (inscribedBoxLengths x y t i : ℕ) =
      max ((x i : ℕ) : ℝ) ((t i : ℝ) + (y i : ℕ)) := by
    have hint : min 0 (t i) + ((inscribedBoxLengths x y t i : ℕ) : ℤ) =
        max (x i : ℤ) (t i + (y i : ℤ)) := by
      rw [coe_inscribedBoxLengths_int]
      omega
    have hreal : ((min 0 (t i) + ((inscribedBoxLengths x y t i : ℕ) : ℤ) : ℤ) : ℝ) =
        ((max (x i : ℤ) (t i + (y i : ℤ)) : ℤ) : ℝ) := by rw [hint]
    push_cast at hreal ⊢
    exact hreal
  rw [hlen]
  rcases hp with hp0 | hpt
  · have h := (mem_placedBoxSet.mp hp0) i
    simp only [Pi.zero_apply, Int.cast_zero, zero_add] at h
    refine ⟨?_, h.2.trans (le_max_left _ _)⟩
    have hmin : ((min 0 (t i) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast min_le_left 0 (t i)
    linarith
  · have h := (mem_placedBoxSet.mp hpt) i
    refine ⟨?_, h.2.trans (le_max_right _ _)⟩
    have hmin : ((min 0 (t i) : ℤ) : ℝ) ≤ (t i : ℝ) := by exact_mod_cast min_le_right 0 (t i)
    linarith

/-- Geometric minimality of `inscribedBoxLengths`: any placed lattice box containing both $x$
(placed at $0$) and $y$ (placed at $t$) has side lengths coordinatewise at least
`inscribedBoxLengths x y t`. -/
theorem inscribedBoxLengths_le_of_union_subset {l : ℕ} {x y z' : Fin l → ℕ+} {t o' : Fin l → ℤ}
    (hsub : placedBoxSet 0 x ∪ placedBoxSet t y ⊆ placedBoxSet o' z') (i : Fin l) :
    inscribedBoxLengths x y t i ≤ z' i := by
  have hp00 : (0 : Fin l → ℝ) ∈ placedBoxSet o' z' :=
    hsub (Or.inl (mem_placedBoxSet.mpr fun j ↦ by simp [Nat.cast_nonneg]))
  have hp0x : (fun j ↦ ((x j : ℕ) : ℝ)) ∈ placedBoxSet o' z' :=
    hsub (Or.inl (mem_placedBoxSet.mpr fun j ↦ by simp [Nat.cast_nonneg]))
  have hpt0 : (fun j ↦ (t j : ℝ)) ∈ placedBoxSet o' z' :=
    hsub (Or.inr (mem_placedBoxSet.mpr fun j ↦ by simp [Nat.cast_nonneg]))
  have hpty : (fun j ↦ (t j : ℝ) + (y j : ℕ)) ∈ placedBoxSet o' z' :=
    hsub (Or.inr (mem_placedBoxSet.mpr fun j ↦ by simp))
  have ho0 : o' i ≤ 0 := by
    have hp := ((mem_placedBoxSet.mp hp00) i).1; simp only [Pi.zero_apply] at hp
    exact_mod_cast hp
  have hot : o' i ≤ t i := by exact_mod_cast ((mem_placedBoxSet.mp hpt0) i).1
  have hxo : (x i : ℤ) ≤ o' i + (z' i : ℤ) := by
    have h := ((mem_placedBoxSet.mp hp0x) i).2
    have hcast : (((x i : ℕ) : ℤ) : ℝ) ≤ ((o' i + (z' i : ℤ) : ℤ) : ℝ) := by push_cast; exact h
    exact_mod_cast hcast
  have htyo : t i + (y i : ℤ) ≤ o' i + (z' i : ℤ) := by
    have h := ((mem_placedBoxSet.mp hpty) i).2
    have hcast : ((t i + (y i : ℤ) : ℤ) : ℝ) ≤ ((o' i + (z' i : ℤ) : ℤ) : ℝ) := by
      push_cast; exact h
    exact_mod_cast hcast
  rw [← PNat.coe_le_coe, ← Int.ofNat_le, coe_inscribedBoxLengths_int]
  omega

/-- Box $z$ is a result of lattice aggregation of boxes $x$ and $y$ ($x + y \to z$) if there
exists an attachment vector $t \in \mathbb{Z}^l$ whose minimal inscribed bounding box has side
lengths $z$. -/
def BoxAggregatesTo {l : ℕ} (x y z : Fin l → ℕ+) : Prop :=
  ∃ t : Fin l → ℤ, IsBoxAttachment x y t ∧ inscribedBoxLengths x y t = z

theorem boxAggregatesTo_def {l : ℕ} (x y z : Fin l → ℕ+) :
    BoxAggregatesTo x y z =
      (∃ t : Fin l → ℤ, IsBoxAttachment x y t ∧ inscribedBoxLengths x y t = z) := by
  rfl

/-- Uniform transition probability $P^z_{x,y} = P(x + y \to z)$ of obtaining box $z$ among all
lattice attachments of $x$ and $y$. -/
noncomputable def boxProb {l : ℕ} (x y z : Fin l → ℕ+) : ℝ :=
  (((attachmentFinset x y).filter (fun t ↦ inscribedBoxLengths x y t = z)).card : ℝ) /
    ((attachmentFinset x y).card : ℝ)

theorem boxProb_def {l : ℕ} (x y z : Fin l → ℕ+) :
    boxProb x y z =
      (((attachmentFinset x y).filter (fun t ↦ inscribedBoxLengths x y t = z)).card : ℝ) /
        ((attachmentFinset x y).card : ℝ) := by
  rfl

/-! ### Parameter set $T = \mathbb{Z}^l \cap \partial R_{x+y}$ and counting formulas -/

/-- The parameter box $R_{x+y} = \prod_i [0, x_i + y_i] \subseteq \mathbb{R}^l$ placed with one
vertex at the origin. -/
def paramBoxSet {l : ℕ} (x y : Fin l → ℕ+) : Set (Fin l → ℝ) :=
  Set.pi Set.univ (fun i ↦ Set.Icc 0 ((x i : ℝ) + (y i : ℝ)))

theorem paramBoxSet_def {l : ℕ} (x y : Fin l → ℕ+) :
    paramBoxSet x y = Set.pi Set.univ (fun i ↦ Set.Icc 0 ((x i : ℝ) + (y i : ℝ))) := by
  rfl

@[simp, grind =]
theorem mem_paramBoxSet {l : ℕ} {x y : Fin l → ℕ+} {p : Fin l → ℝ} :
    p ∈ paramBoxSet x y ↔ ∀ i, 0 ≤ p i ∧ p i ≤ (x i : ℝ) + (y i : ℝ) := by
  rw [paramBoxSet, Set.mem_pi]
  simp

/-- The parameter box $R_{x+y}$ coincides with `placedBoxSet 0 (x + y)`. -/
theorem paramBoxSet_eq_placedBoxSet {l : ℕ} (x y : Fin l → ℕ+) :
    paramBoxSet x y = placedBoxSet 0 (x + y) := by
  ext p
  simp [mem_paramBoxSet, mem_placedBoxSet]

/-- Finite parameter set $T = \mathbb{Z}^l \cap \partial R_{x+y}$ of integer lattice points on the
boundary of $R_{x+y}$. -/
def paramBoundaryFinset {l : ℕ} (x y : Fin l → ℕ+) : Finset (Fin l → ℤ) :=
  Fintype.piFinset (fun i ↦ Finset.Icc 0 ((x i : ℤ) + (y i : ℤ))) \
    Fintype.piFinset (fun i ↦ Finset.Ioo 0 ((x i : ℤ) + (y i : ℤ)))

theorem paramBoundaryFinset_def {l : ℕ} (x y : Fin l → ℕ+) :
    paramBoundaryFinset x y =
      Fintype.piFinset (fun i ↦ Finset.Icc 0 ((x i : ℤ) + (y i : ℤ))) \
        Fintype.piFinset (fun i ↦ Finset.Ioo 0 ((x i : ℤ) + (y i : ℤ))) := by
  rfl

/-- Explicit coordinate characterization of membership in `paramBoundaryFinset x y`. -/
theorem mem_paramBoundaryFinset_iff {l : ℕ} {x y : Fin l → ℕ+} {s : Fin l → ℤ} :
    s ∈ paramBoundaryFinset x y ↔
      (∀ i, 0 ≤ s i ∧ s i ≤ (x i : ℤ) + (y i : ℤ)) ∧
        ∃ i, s i = 0 ∨ s i = (x i : ℤ) + (y i : ℤ) := by
  rw [paramBoundaryFinset, Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, Finset.mem_Ioo, not_forall]
  refine and_congr_right fun hb ↦ exists_congr fun i ↦ ?_
  have h1 := (hb i).1
  have h2 := (hb i).2
  omega

@[simp, grind =]
theorem mem_paramBoundaryFinset {l : ℕ} {x y : Fin l → ℕ+} {s : Fin l → ℤ} :
    s ∈ paramBoundaryFinset x y ↔ (fun i ↦ (s i : ℝ)) ∈ frontier (paramBoxSet x y) := by
  rw [mem_paramBoundaryFinset_iff, paramBoxSet_eq_placedBoxSet, mem_frontier_placedBoxSet]
  simp only [Pi.zero_apply, Int.cast_zero, zero_add, Pi.add_apply, PNat.add_coe, Nat.cast_add]
  refine and_congr (forall_congr' fun i ↦ ?_) (exists_congr fun i ↦ ?_)
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by exact_mod_cast h1, ?_⟩
      have hcast : ((s i : ℤ) : ℝ) ≤ ((((x i : ℕ) : ℤ) + ((y i : ℕ) : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr h2
      simpa using hcast
    · rintro ⟨h1, h2⟩
      refine ⟨by exact_mod_cast h1, ?_⟩
      have hcast : ((s i : ℤ) : ℝ) ≤ ((((x i : ℕ) : ℤ) + ((y i : ℕ) : ℤ) : ℤ) : ℝ) := by
        simpa using h2
      exact_mod_cast hcast
  · constructor
    · rintro (h0 | hsum)
      · exact Or.inl (by exact_mod_cast h0)
      · right
        have hcast : ((s i : ℤ) : ℝ) = ((((x i : ℕ) : ℤ) + ((y i : ℕ) : ℤ) : ℤ) : ℝ) := by
          rw [hsum]
        simpa using hcast
    · rintro (h0 | hsum)
      · exact Or.inl (by exact_mod_cast h0)
      · right
        have hcast : ((s i : ℤ) : ℝ) = ((((x i : ℕ) : ℤ) + ((y i : ℕ) : ℤ) : ℤ) : ℝ) := by
          simpa using hsum
        exact_mod_cast hcast

/-- Explicit bijection $t \mapsto t + y$ from lattice attachments of $x$ and $y$ onto the integer
boundary parameter set $T = \mathbb{Z}^l \cap \partial R_{x+y}$. -/
def attachmentEquivParamBoundary {l : ℕ} (x y : Fin l → ℕ+) :
    {t : Fin l → ℤ // IsBoxAttachment x y t} ≃
      {s : Fin l → ℤ // (fun i ↦ (s i : ℝ)) ∈ frontier (paramBoxSet x y)} where
  toFun t := ⟨fun i ↦ t.1 i + (y i : ℤ), by
    rw [← mem_paramBoundaryFinset, mem_paramBoundaryFinset_iff]
    obtain ⟨hb, i₀, hi₀⟩ := (isBoxAttachment_iff x y t.1).mp t.2
    refine ⟨fun i ↦ ?_, i₀, ?_⟩
    · have := hb i; omega
    · omega⟩
  invFun s := ⟨fun i ↦ s.1 i - (y i : ℤ), by
    rw [isBoxAttachment_iff]
    obtain ⟨hb, i₀, hi₀⟩ := mem_paramBoundaryFinset_iff.mp (mem_paramBoundaryFinset.mpr s.2)
    refine ⟨fun i ↦ ?_, i₀, ?_⟩
    · have := hb i; omega
    · omega⟩
  left_inv t := by ext i; simp
  right_inv s := by ext i; simp

@[simp, grind =]
theorem attachmentEquivParamBoundary_apply {l : ℕ} (x y : Fin l → ℕ+)
    (t : {t : Fin l → ℤ // IsBoxAttachment x y t}) (i : Fin l) :
    (attachmentEquivParamBoundary x y t : Fin l → ℤ) i = t.1 i + (y i : ℤ) := by rfl

@[simp, grind =]
theorem attachmentEquivParamBoundary_symm_apply {l : ℕ} (x y : Fin l → ℕ+)
    (s : {s : Fin l → ℤ // (fun i ↦ (s i : ℝ)) ∈ frontier (paramBoxSet x y)}) (i : Fin l) :
    ((attachmentEquivParamBoundary x y).symm s : Fin l → ℤ) i = s.1 i - (y i : ℤ) := by rfl

/-- Total number $|T|$ of lattice attachments of $x$ and $y$ counted with multiplicity. -/
def totalAttachments {l : ℕ} (x y : Fin l → ℕ+) : ℕ :=
  (paramBoundaryFinset x y).card

theorem totalAttachments_def {l : ℕ} (x y : Fin l → ℕ+) :
    totalAttachments x y = (paramBoundaryFinset x y).card := by rfl

/-- The cardinality of `attachmentFinset x y` equals `totalAttachments x y`. -/
theorem card_attachmentFinset_eq_totalAttachments {l : ℕ} (x y : Fin l → ℕ+) :
    (attachmentFinset x y).card = totalAttachments x y := by
  rw [totalAttachments]
  refine Finset.card_bij (fun t _ i ↦ t i + (y i : ℤ)) ?_ ?_ ?_
  · intro t ht
    rw [mem_attachmentFinset, isBoxAttachment_iff] at ht
    rw [mem_paramBoundaryFinset_iff]
    obtain ⟨hb, i₀, hi₀⟩ := ht
    exact ⟨fun i ↦ by have := hb i; omega, i₀, by omega⟩
  · intro t₁ _ t₂ _ h
    funext i
    have hi := congr_fun h i
    omega
  · intro s hs
    rw [mem_paramBoundaryFinset_iff] at hs
    obtain ⟨hb, i₀, hi₀⟩ := hs
    refine ⟨fun i ↦ s i - (y i : ℤ), ?_, ?_⟩
    · rw [mem_attachmentFinset, isBoxAttachment_iff]
      exact ⟨fun i ↦ by have := hb i; omega, i₀, by omega⟩
    · funext i
      dsimp only
      omega

/-- Explicit product-difference formula for the total number of lattice attachments:
$|T| = \prod_i (x_i + y_i + 1) - \prod_i (x_i + y_i - 1)$. -/
theorem totalAttachments_eq {l : ℕ} (x y : Fin l → ℕ+) :
    totalAttachments x y =
      (∏ i, ((x i : ℕ) + (y i : ℕ) + 1)) - (∏ i, ((x i : ℕ) + (y i : ℕ) - 1)) := by
  rw [totalAttachments, paramBoundaryFinset]
  have hsub :
      Fintype.piFinset (fun i ↦ Finset.Ioo (0 : ℤ) ((x i : ℤ) + (y i : ℤ))) ⊆
        Fintype.piFinset (fun i ↦ Finset.Icc (0 : ℤ) ((x i : ℤ) + (y i : ℤ))) :=
    Fintype.piFinset_subset _ _ fun _ ↦ Finset.Ioo_subset_Icc_self
  rw [Finset.card_sdiff_of_subset hsub, Fintype.card_piFinset, Fintype.card_piFinset]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Icc]
    omega
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Ioo]
    have hx := (x i).pos
    have hy := (y i).pos
    omega

/-- In positive dimension $l \ge 1$, two boxes have at least one lattice attachment. -/
theorem totalAttachments_pos {l : ℕ} [NeZero l] (x y : Fin l → ℕ+) :
    0 < totalAttachments x y := by
  rw [totalAttachments, Finset.card_pos]
  refine ⟨0, ?_⟩
  rw [mem_paramBoundaryFinset_iff]
  refine ⟨fun i ↦ ⟨le_rfl, ?_⟩, ⟨0, NeZero.pos l⟩, Or.inl rfl⟩
  simp only [Pi.zero_apply]
  have hx := (x i).pos
  have hy := (y i).pos
  omega

/-- Side lengths $z(s)$ of the aggregated box corresponding to parameter vector
$s \in \mathbb{Z}^l$, with coordinates $z_{x_i,y_i}(s_i) = \max(x_i, y_i, x_i + y_i - s_i, s_i)$. -/
def paramResult {l : ℕ} (x y : Fin l → ℕ+) (s : Fin l → ℤ) : Fin l → ℕ+ :=
  fun i ↦
    ⟨(max (max (x i : ℤ) (y i : ℤ)) (max ((x i : ℤ) + (y i : ℤ) - s i) (s i))).toNat, by
      have := (x i).pos
      omega⟩

theorem paramResult_def {l : ℕ} (x y : Fin l → ℕ+) (s : Fin l → ℤ) :
    paramResult x y s =
      fun i ↦
        ⟨(max (max (x i : ℤ) (y i : ℤ)) (max ((x i : ℤ) + (y i : ℤ) - s i) (s i))).toNat, by
          have := (x i).pos; omega⟩ := by rfl

theorem coe_paramResult_nat {l : ℕ} (x y : Fin l → ℕ+) (s : Fin l → ℤ) (i : Fin l) :
    (paramResult x y s i : ℕ) =
      (max (max (x i : ℤ) (y i : ℤ)) (max ((x i : ℤ) + (y i : ℤ) - s i) (s i))).toNat := by rfl

@[simp, grind =]
theorem coe_paramResult_int {l : ℕ} (x y : Fin l → ℕ+) (s : Fin l → ℤ) (i : Fin l) :
    ((paramResult x y s i : ℕ) : ℤ) =
      max (max (x i : ℤ) (y i : ℤ)) (max ((x i : ℤ) + (y i : ℤ) - s i) (s i)) := by
  rw [coe_paramResult_nat, Int.toNat_of_nonneg]; have := (x i).pos; omega

/-- Under the shift $s = t + y$, the minimal bounding box side lengths `inscribedBoxLengths x y t`
equal `paramResult x y (t + y)`. -/
theorem inscribedBoxLengths_eq_paramResult {l : ℕ} (x y : Fin l → ℕ+) (t : Fin l → ℤ) :
    inscribedBoxLengths x y t = paramResult x y (fun i ↦ t i + (y i : ℤ)) := by
  funext i
  rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_inscribedBoxLengths_int, coe_paramResult_int]
  omega

/-- Number of lattice attachments of $x$ and $y$ whose aggregated bounding box equals $z$. -/
def attachmentCount {l : ℕ} (x y z : Fin l → ℕ+) : ℕ :=
  ((paramBoundaryFinset x y).filter (fun s ↦ paramResult x y s = z)).card

theorem attachmentCount_def {l : ℕ} (x y z : Fin l → ℕ+) :
    attachmentCount x y z =
      ((paramBoundaryFinset x y).filter (fun s ↦ paramResult x y s = z)).card := by
  rfl

private theorem card_filter_attachmentFinset_eq_attachmentCount {l : ℕ} (x y z : Fin l → ℕ+) :
    ((attachmentFinset x y).filter (fun t ↦ inscribedBoxLengths x y t = z)).card =
      attachmentCount x y z := by
  rw [attachmentCount]
  refine Finset.card_bij (fun t _ i ↦ t i + (y i : ℤ)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_attachmentFinset, isBoxAttachment_iff] at ht
    rw [Finset.mem_filter, mem_paramBoundaryFinset_iff]
    obtain ⟨⟨hb, i₀, hi₀⟩, hlen⟩ := ht
    refine ⟨⟨fun i ↦ by have := hb i; omega, i₀, by omega⟩, ?_⟩
    rwa [← inscribedBoxLengths_eq_paramResult]
  · intro t₁ _ t₂ _ h
    funext i
    have hi := congr_fun h i
    omega
  · intro s hs
    rw [Finset.mem_filter, mem_paramBoundaryFinset_iff] at hs
    obtain ⟨⟨hb, i₀, hi₀⟩, hlen⟩ := hs
    refine ⟨fun i ↦ s i - (y i : ℤ), ?_, ?_⟩
    · rw [Finset.mem_filter, mem_attachmentFinset, isBoxAttachment_iff,
        inscribedBoxLengths_eq_paramResult]
      refine ⟨⟨fun i ↦ by have := hb i; omega, i₀, by omega⟩, ?_⟩
      convert hlen using 2
      funext i
      omega
    · funext i
      dsimp only
      omega

/-- Transition probability expressed in terms of `attachmentCount` and `totalAttachments`. -/
theorem boxProb_eq_div {l : ℕ} (x y z : Fin l → ℕ+) :
    boxProb x y z = (attachmentCount x y z : ℝ) / (totalAttachments x y : ℝ) := by
  rw [boxProb, card_filter_attachmentFinset_eq_attachmentCount,
    card_attachmentFinset_eq_totalAttachments]

/-- Every box aggregation transition probability is nonnegative. -/
theorem boxProb_nonneg {l : ℕ} (x y z : Fin l → ℕ+) : 0 ≤ boxProb x y z := by
  rw [boxProb_eq_div]
  positivity

/-- Every box aggregation transition probability is at most $1$. -/
theorem boxProb_le_one {l : ℕ} (x y z : Fin l → ℕ+) : boxProb x y z ≤ 1 := by
  rw [boxProb_eq_div]
  have hle : attachmentCount x y z ≤ totalAttachments x y := Finset.card_filter_le _ _
  rcases eq_or_lt_of_le (Nat.zero_le (totalAttachments x y)) with h0 | hpos
  · rw [← h0]
    simp
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast hle

/-- Box $z$ arises from an attachment of $x$ and $y$ if and only if `attachmentCount x y z > 0`. -/
theorem boxAggregatesTo_iff_attachmentCount_pos {l : ℕ} (x y z : Fin l → ℕ+) :
    BoxAggregatesTo x y z ↔ 0 < attachmentCount x y z := by
  rw [← card_filter_attachmentFinset_eq_attachmentCount, Finset.card_pos, Finset.Nonempty]
  simp [BoxAggregatesTo]

/-- In positive dimension, $P^z_{x,y} \ne 0$ if and only if $x + y \to z$. -/
theorem boxProb_ne_zero_iff_boxAggregatesTo {l : ℕ} [NeZero l] (x y z : Fin l → ℕ+) :
    boxProb x y z ≠ 0 ↔ BoxAggregatesTo x y z := by
  rw [boxProb_eq_div, boxAggregatesTo_iff_attachmentCount_pos,
    div_ne_zero_iff]
  have hpos : (totalAttachments x y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (totalAttachments_pos x y).ne'
  constructor
  · rintro ⟨hc, _⟩
    exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hc)
  · intro hc
    exact ⟨Nat.cast_ne_zero.mpr hc.ne', hpos⟩

/-! ### Symmetry, permutation equivariance, and finite support -/

/-- The boundary parameter set $T$ is symmetric in $x$ and $y$. -/
theorem paramBoundaryFinset_comm {l : ℕ} (x y : Fin l → ℕ+) :
    paramBoundaryFinset x y = paramBoundaryFinset y x := by
  ext s
  simp only [mem_paramBoundaryFinset_iff, add_comm]

/-- The parameter result map $z(s)$ is symmetric in $x$ and $y$. -/
theorem paramResult_comm {l : ℕ} (x y : Fin l → ℕ+) (s : Fin l → ℤ) :
    paramResult x y s = paramResult y x s := by
  funext i
  rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int, coe_paramResult_int]
  omega

/-- Symmetry of the total attachment count: $|T_{x,y}| = |T_{y,x}|$. -/
theorem totalAttachments_comm {l : ℕ} (x y : Fin l → ℕ+) :
    totalAttachments x y = totalAttachments y x := by
  rw [totalAttachments, totalAttachments, paramBoundaryFinset_comm]

/-- Symmetry of multiplicity counts: `attachmentCount x y z = attachmentCount y x z`. -/
theorem attachmentCount_comm {l : ℕ} (x y z : Fin l → ℕ+) :
    attachmentCount x y z = attachmentCount y x z := by
  rw [attachmentCount, attachmentCount, paramBoundaryFinset_comm]
  simp_rw [paramResult_comm x y]

/-- Symmetry of the aggregation relation: $x + y \to z \iff y + x \to z$. -/
theorem boxAggregatesTo_comm {l : ℕ} (x y z : Fin l → ℕ+) :
    BoxAggregatesTo x y z ↔ BoxAggregatesTo y x z := by
  rw [boxAggregatesTo_iff_attachmentCount_pos, boxAggregatesTo_iff_attachmentCount_pos,
    attachmentCount_comm]

/-- Permutation invariance of `totalAttachments` under simultaneous coordinate permutation. -/
theorem totalAttachments_comp_equiv {l : ℕ} (x y : Fin l → ℕ+) (σ : Equiv.Perm (Fin l)) :
    totalAttachments (x ∘ σ) (y ∘ σ) = totalAttachments x y := by
  rw [totalAttachments_eq, totalAttachments_eq]
  congr 1
  · exact Equiv.prod_comp σ fun i ↦ (x i : ℕ) + (y i : ℕ) + 1
  · exact Equiv.prod_comp σ fun i ↦ (x i : ℕ) + (y i : ℕ) - 1

/-- Coordinate permutation equivariance of `paramResult`. -/
theorem paramResult_comp_equiv {l : ℕ} (x y : Fin l → ℕ+) (s : Fin l → ℤ)
    (σ : Equiv.Perm (Fin l)) :
    paramResult (x ∘ σ) (y ∘ σ) (s ∘ σ) = paramResult x y s ∘ σ := by
  rfl

/-- Invariance of `attachmentCount` under simultaneous permutation of coordinates of $x, y, z$. -/
theorem attachmentCount_comp_equiv {l : ℕ} (x y z : Fin l → ℕ+) (σ : Equiv.Perm (Fin l)) :
    attachmentCount (x ∘ σ) (y ∘ σ) (z ∘ σ) = attachmentCount x y z := by
  rw [attachmentCount, attachmentCount]
  refine Finset.card_bij (fun s _ ↦ s ∘ σ.symm) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, mem_paramBoundaryFinset_iff] at hs ⊢
    obtain ⟨⟨hb, i₀, hi₀⟩, hres⟩ := hs
    refine ⟨⟨fun i ↦ ?_, σ i₀, ?_⟩, ?_⟩
    · simpa [Function.comp_apply] using hb (σ.symm i)
    · simpa [Function.comp_apply] using hi₀
    · funext i
      have hi := congr_fun hres (σ.symm i)
      simpa [paramResult, Function.comp_apply] using hi
  · intro s₁ _ s₂ _ h
    funext i
    have hi := congr_fun h (σ i)
    simpa [Function.comp_apply] using hi
  · intro s hs
    rw [Finset.mem_filter, mem_paramBoundaryFinset_iff] at hs
    obtain ⟨⟨hb, i₀, hi₀⟩, hres⟩ := hs
    refine ⟨s ∘ σ, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_paramBoundaryFinset_iff]
      refine ⟨⟨fun i ↦ hb (σ i), σ.symm i₀, ?_⟩, ?_⟩
      · simpa [Function.comp_apply] using hi₀
      · rw [paramResult_comp_equiv, hres]
    · funext i
      simp [Function.comp_apply]

/-- Invariance of `boxProb` under simultaneous permutation of coordinates of $x, y, z$. -/
theorem boxProb_comp_equiv {l : ℕ} (x y z : Fin l → ℕ+) (σ : Equiv.Perm (Fin l)) :
    boxProb (x ∘ σ) (y ∘ σ) (z ∘ σ) = boxProb x y z := by
  rw [boxProb_eq_div, boxProb_eq_div, attachmentCount_comp_equiv, totalAttachments_comp_equiv]

/-- Equivariance of `BoxAggregatesTo` under simultaneous coordinate permutation. -/
theorem boxAggregatesTo_comp_equiv {l : ℕ} (x y z : Fin l → ℕ+) (σ : Equiv.Perm (Fin l)) :
    BoxAggregatesTo (x ∘ σ) (y ∘ σ) (z ∘ σ) ↔ BoxAggregatesTo x y z := by
  rw [boxAggregatesTo_iff_attachmentCount_pos, boxAggregatesTo_iff_attachmentCount_pos,
    attachmentCount_comp_equiv]

/-- Finite support of the aggregation distribution of $x$ and $y$, consisting of all resulting
boxes $z(s)$ for $s \in T$. -/
def boxSupport {l : ℕ} (x y : Fin l → ℕ+) : Finset (Fin l → ℕ+) :=
  (paramBoundaryFinset x y).image (paramResult x y)

theorem boxSupport_def {l : ℕ} (x y : Fin l → ℕ+) :
    boxSupport x y = (paramBoundaryFinset x y).image (paramResult x y) := by
  rfl

@[simp, grind =]
theorem mem_boxSupport_iff {l : ℕ} {x y z : Fin l → ℕ+} :
    z ∈ boxSupport x y ↔ BoxAggregatesTo x y z := by
  rw [boxSupport, Finset.mem_image, boxAggregatesTo_iff_attachmentCount_pos, attachmentCount,
    Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter]

/-- Outside `boxSupport x y`, the transition probability `boxProb x y z` vanishes. -/
theorem boxProb_eq_zero_of_notMem_boxSupport {l : ℕ} {x y z : Fin l → ℕ+}
    (hz : z ∉ boxSupport x y) : boxProb x y z = 0 := by
  rw [mem_boxSupport_iff, boxAggregatesTo_iff_attachmentCount_pos, not_lt, Nat.le_zero] at hz
  rw [boxProb_eq_div, hz, Nat.cast_zero, zero_div]

/-- Summing `attachmentCount x y z` over all $z \in \mathrm{boxSupport}(x, y)$ recovers
`totalAttachments x y`. -/
theorem sum_attachmentCount_boxSupport {l : ℕ} (x y : Fin l → ℕ+) :
    ∑ z ∈ boxSupport x y, attachmentCount x y z = totalAttachments x y := by
  rw [boxSupport, totalAttachments,
    Finset.card_eq_sum_card_image (paramResult x y) (paramBoundaryFinset x y)]
  rfl

/-- Summing `attachmentCount x y z` over `boxSupport x y` filtered by a predicate $P$ counts the
boundary parameters $s \in T$ whose aggregated box `paramResult x y s` satisfies $P$. -/
theorem sum_filter_boxSupport_attachmentCount {l : ℕ} (x y : Fin l → ℕ+)
    (P : (Fin l → ℕ+) → Prop) [DecidablePred P] :
    ∑ z ∈ (boxSupport x y).filter P, attachmentCount x y z =
      ((paramBoundaryFinset x y).filter (fun s ↦ P (paramResult x y s))).card := by
  have himg : (boxSupport x y).filter P =
      ((paramBoundaryFinset x y).filter (fun s ↦ P (paramResult x y s))).image
        (paramResult x y) := by
    ext z
    simp only [Finset.mem_filter, boxSupport, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hP⟩
      exact ⟨s, ⟨hs, hP⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hP⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, hP⟩
  rw [himg, Finset.card_eq_sum_card_image (paramResult x y)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Finset.mem_image] at hz
  obtain ⟨s₀, hs₀, rfl⟩ := hz
  have hP : P (paramResult x y s₀) := (Finset.mem_filter.mp hs₀).2
  rw [attachmentCount]
  congr 1
  ext s
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hs, heq⟩ ↦ ⟨⟨hs, heq.symm ▸ hP⟩, heq⟩, fun ⟨⟨hs, _⟩, heq⟩ ↦ ⟨hs, heq⟩⟩

/-- Event probability over `boxSupport x y` expressed directly as the fraction of boundary
parameters $s \in T$ for which `paramResult x y s` satisfies $P$. -/
theorem sum_filter_boxSupport_boxProb {l : ℕ} (x y : Fin l → ℕ+)
    (P : (Fin l → ℕ+) → Prop) [DecidablePred P] :
    ∑ z ∈ (boxSupport x y).filter P, boxProb x y z =
      (((paramBoundaryFinset x y).filter (fun s ↦ P (paramResult x y s))).card : ℝ) /
        (totalAttachments x y : ℝ) := by
  simp_rw [boxProb_eq_div]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_filter_boxSupport_attachmentCount]

/-! ### Basic properties of transition probabilities and range characterization -/

/-- The family `boxProb x y` has finite support and is therefore unconditionally summable. -/
theorem summable_boxProb {l : ℕ} (x y : Fin l → ℕ+) : Summable (boxProb x y) :=
  summable_of_ne_finset_zero fun _ hz ↦ boxProb_eq_zero_of_notMem_boxSupport hz

/-- In positive dimension $l \ge 1$, the transition probabilities over `boxSupport x y` sum to
$1$. -/
theorem sum_boxSupport_boxProb {l : ℕ} [NeZero l] (x y : Fin l → ℕ+) :
    ∑ z ∈ boxSupport x y, boxProb x y z = 1 := by
  simp_rw [boxProb_eq_div]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_attachmentCount_boxSupport]
  exact div_self (Nat.cast_ne_zero.mpr (totalAttachments_pos x y).ne')

/-- In positive dimension $l \ge 1$, the transition probabilities $P^z_{x,y}$ sum to $1$ over all
$z \in \mathbb{Z}_{>0}^l$. -/
theorem hasSum_boxProb {l : ℕ} [NeZero l] (x y : Fin l → ℕ+) : HasSum (boxProb x y) 1 := by
  rw [← sum_boxSupport_boxProb x y]
  exact hasSum_sum_of_ne_finset_zero fun _ hz ↦ boxProb_eq_zero_of_notMem_boxSupport hz

/-- In positive dimension $l \ge 1$, $\sum_{z \in \mathbb{Z}_{>0}^l} P^z_{x,y} = 1$. -/
theorem tsum_boxProb {l : ℕ} [NeZero l] (x y : Fin l → ℕ+) : (∑' z, boxProb x y z) = 1 :=
  (hasSum_boxProb x y).tsum_eq

/-- Symmetry of transition probabilities: $P^z_{x,y} = P^z_{y,x}$. -/
theorem boxProb_comm {l : ℕ} (x y z : Fin l → ℕ+) : boxProb x y z = boxProb y x z := by
  rw [boxProb_eq_div, boxProb_eq_div, attachmentCount_comm, totalAttachments_comm]

private theorem paramBoundaryFinset_swap_coord {l : ℕ} (x y : Fin l → ℕ+) (i : Fin l) :
    paramBoundaryFinset (Function.update x i (y i)) (Function.update y i (x i)) =
      paramBoundaryFinset x y := by
  have hsum : ∀ j,
      ((Function.update x i (y i) j : ℕ) : ℤ) + ((Function.update y i (x i) j : ℕ) : ℤ) =
        (x j : ℤ) + (y j : ℤ) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [add_comm]
    · simp [hj]
  ext s
  simp only [mem_paramBoundaryFinset_iff, hsum]

private theorem paramResult_swap_coord {l : ℕ} (x y : Fin l → ℕ+) (s : Fin l → ℤ) (i : Fin l) :
    paramResult (Function.update x i (y i)) (Function.update y i (x i)) s =
      paramResult x y s := by
  funext j
  rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int, coe_paramResult_int]
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    omega
  · simp [hj]

/-- Swapping the $i$-th side lengths $x_i \leftrightarrow y_i$ preserves `attachmentCount`. -/
theorem attachmentCount_swap_coord {l : ℕ} (x y z : Fin l → ℕ+) (i : Fin l) :
    attachmentCount x y z =
      attachmentCount (Function.update x i (y i)) (Function.update y i (x i)) z := by
  rw [attachmentCount, attachmentCount, paramBoundaryFinset_swap_coord]
  simp_rw [paramResult_swap_coord]

/-- Swapping the $i$-th side lengths $x_i \leftrightarrow y_i$ preserves transition probabilities:
$P^z_{x,y} = P^z_{x',y'}$. -/
theorem boxProb_swap_coord {l : ℕ} (x y z : Fin l → ℕ+) (i : Fin l) :
    boxProb x y z = boxProb (Function.update x i (y i)) (Function.update y i (x i)) z := by
  rw [boxProb_eq_div, boxProb_eq_div, ← attachmentCount_swap_coord, totalAttachments,
    totalAttachments, paramBoundaryFinset_swap_coord]

/-- Exact coordinate characterization of box aggregation: $x + y \to z$ holds if and only if
$\max(x_i, y_i) \le z_i \le x_i + y_i$ for every coordinate $i$ and $z_j = x_j + y_j$ for at least
one coordinate $j$. -/
theorem boxAggregatesTo_iff {l : ℕ} (x y z : Fin l → ℕ+) :
    BoxAggregatesTo x y z ↔
      (∀ i, max (x i) (y i) ≤ z i ∧ z i ≤ x i + y i) ∧ ∃ j, z j = x j + y j := by
  rw [← mem_boxSupport_iff, boxSupport, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_paramBoundaryFinset_iff] at hs
    obtain ⟨hb, j, hj⟩ := hs
    refine ⟨fun i ↦ ?_, j, ?_⟩
    · have hbi := hb i
      constructor
      · rw [max_le_iff]
        constructor
        · rw [← PNat.coe_le_coe, ← Int.ofNat_le, coe_paramResult_int]
          omega
        · rw [← PNat.coe_le_coe, ← Int.ofNat_le, coe_paramResult_int]
          omega
      · rw [← PNat.coe_le_coe, ← Int.ofNat_le, coe_paramResult_int, PNat.add_coe]
        push_cast
        omega
    · rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int, PNat.add_coe]
      push_cast
      omega
  · rintro ⟨hbounds, j, hj⟩
    refine ⟨fun i ↦ (x i : ℤ) + (y i : ℤ) - (z i : ℤ), ?_, ?_⟩
    · rw [mem_paramBoundaryFinset_iff]
      refine ⟨fun i ↦ ?_, j, Or.inl ?_⟩
      · have ⟨h1, h2⟩ := hbounds i
        have h2z : ((z i : ℕ) : ℤ) ≤ (x i : ℤ) + (y i : ℤ) := by
          have : (z i : ℕ) ≤ (x i : ℕ) + (y i : ℕ) := h2
          omega
        have hpos : (0 : ℤ) < (z i : ℤ) := Nat.cast_pos.mpr (z i).pos
        omega
      · have hjz : (z j : ℕ) = (x j : ℕ) + (y j : ℕ) := by
          rw [hj, PNat.add_coe]
        omega
    · funext i
      have ⟨h1, h2⟩ := hbounds i
      have hx_le : (x i : ℕ) ≤ (z i : ℕ) := (le_max_left (x i) (y i)).trans h1
      have hy_le : (y i : ℕ) ≤ (z i : ℕ) := (le_max_right (x i) (y i)).trans h1
      have hz_le : (z i : ℕ) ≤ (x i : ℕ) + (y i : ℕ) := h2
      rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int]
      omega

/-- Forward coordinate range bound: if $P^z_{x,y} \ne 0$, then
$\max(x_i, y_i) \le z_i \le x_i + y_i$ for every coordinate $i$. -/
theorem boxProb_ne_zero_imp_bounds {l : ℕ} {x y z : Fin l → ℕ+} (h : boxProb x y z ≠ 0)
    (i : Fin l) : max (x i) (y i) ≤ z i ∧ z i ≤ x i + y i := by
  have hc : 0 < attachmentCount x y z := by
    rw [boxProb_eq_div] at h
    have hne : attachmentCount x y z ≠ 0 := by
      intro h0
      apply h
      simp [h0]
    exact Nat.pos_of_ne_zero hne
  have hagg : BoxAggregatesTo x y z := (boxAggregatesTo_iff_attachmentCount_pos x y z).mpr hc
  exact ((boxAggregatesTo_iff x y z).mp hagg).1 i

/-- Counterexample showing that the coordinate bounds $\max(x_i, y_i) \le z_i \le x_i + y_i$ alone
do not imply $P^z_{x,y} \ne 0$: for $x = (1, 3)$, $y = (1, 2)$, and $z = (1, 3)$, the coordinate
bounds hold in both directions whereas $P^z_{x,y} = 0$. -/
theorem boxProb_bounds_counterexample :
    let x := box2 1 3
    let y := box2 1 2
    let z := box2 1 3
    (∀ i, max (x i) (y i) ≤ z i ∧ z i ≤ x i + y i) ∧ boxProb x y z = 0 := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, box2_zero]; decide
    · simp only [Fin.mk_one, box2_one]; decide
  · apply boxProb_eq_zero_of_notMem_boxSupport
    rw [mem_boxSupport_iff, boxAggregatesTo_iff]
    rintro ⟨_, j, hj⟩
    fin_cases j
    · simp only [Fin.zero_eta, box2_zero] at hj; revert hj; decide
    · simp only [Fin.mk_one, box2_one] at hj; revert hj; decide

/-- Sharp characterization of nonzero transition probabilities in positive dimension:
$P^z_{x,y} \ne 0$ if and only if $\max(x_i, y_i) \le z_i \le x_i + y_i$ for all $i$ and
$z_j = x_j + y_j$ for at least one coordinate $j$. -/
theorem boxProb_ne_zero_iff {l : ℕ} [NeZero l] (x y z : Fin l → ℕ+) :
    boxProb x y z ≠ 0 ↔
      (∀ i, max (x i) (y i) ≤ z i ∧ z i ≤ x i + y i) ∧ ∃ j, z j = x j + y j := by
  rw [boxProb_ne_zero_iff_boxAggregatesTo, boxAggregatesTo_iff]

/-! ### Explicit two- and three-dimensional formulas and benchmark distributions -/

/-- For two-dimensional rectangles $x = (x_0, x_1)$ and $y = (y_0, y_1)$, the total number of
attachments is $|T| = 2 (x_0 + x_1 + y_0 + y_1)$. -/
theorem totalAttachments_two (x y : Fin 2 → ℕ+) :
    totalAttachments x y = 2 * ((x 0 : ℕ) + (x 1 : ℕ) + (y 0 : ℕ) + (y 1 : ℕ)) := by
  rw [totalAttachments_eq, Fin.prod_univ_two, Fin.prod_univ_two]
  have hx0 := (x 0).pos; have hy0 := (y 0).pos
  have hx1 := (x 1).pos; have hy1 := (y 1).pos
  zify [show 1 ≤ (x 0 : ℕ) + (y 0 : ℕ) by omega, show 1 ≤ (x 1 : ℕ) + (y 1 : ℕ) by omega,
    show ((x 0 : ℕ) + (y 0 : ℕ) - 1) * ((x 1 : ℕ) + (y 1 : ℕ) - 1) ≤
      ((x 0 : ℕ) + (y 0 : ℕ) + 1) * ((x 1 : ℕ) + (y 1 : ℕ) + 1) by gcongr <;> omega]
  ring

/-- For three-dimensional boxes $x$ and $y$, the total number of attachments is
$|T| = 2 + 2(x_0+y_0)(x_1+y_1) + 2(x_0+y_0)(x_2+y_2) + 2(x_1+y_1)(x_2+y_2)$. -/
theorem totalAttachments_three (x y : Fin 3 → ℕ+) :
    totalAttachments x y =
      2 + 2 * ((x 0 : ℕ) + (y 0 : ℕ)) * ((x 1 : ℕ) + (y 1 : ℕ)) +
        2 * ((x 0 : ℕ) + (y 0 : ℕ)) * ((x 2 : ℕ) + (y 2 : ℕ)) +
        2 * ((x 1 : ℕ) + (y 1 : ℕ)) * ((x 2 : ℕ) + (y 2 : ℕ)) := by
  rw [totalAttachments_eq, Fin.prod_univ_three, Fin.prod_univ_three]
  have hx0 := (x 0).pos; have hy0 := (y 0).pos
  have hx1 := (x 1).pos; have hy1 := (y 1).pos
  have hx2 := (x 2).pos; have hy2 := (y 2).pos
  have hle : ((x 0 : ℕ) + (y 0 : ℕ) - 1) * ((x 1 : ℕ) + (y 1 : ℕ) - 1) *
      ((x 2 : ℕ) + (y 2 : ℕ) - 1) ≤
      ((x 0 : ℕ) + (y 0 : ℕ) + 1) * ((x 1 : ℕ) + (y 1 : ℕ) + 1) *
      ((x 2 : ℕ) + (y 2 : ℕ) + 1) := by gcongr <;> omega
  zify [show 1 ≤ (x 0 : ℕ) + (y 0 : ℕ) by omega, show 1 ≤ (x 1 : ℕ) + (y 1 : ℕ) by omega,
    show 1 ≤ (x 2 : ℕ) + (y 2 : ℕ) by omega, hle]
  ring

/-- The parameter box for $(1, 1, 4) + (5, 2, 3)$ is the origin-placed box of dimensions
$(6, 3, 7)$. -/
theorem paramBoxSet_box3_one_one_four :
    paramBoxSet (box3 1 1 4) (box3 5 2 3) = placedBoxSet 0 (box3 6 3 7) := by
  rw [paramBoxSet_eq_placedBoxSet]
  congr 1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, box3_zero]; rfl
  · simp only [Fin.mk_one, Pi.add_apply, box3_one]; rfl
  · simp only [Fin.reduceFinMk, Pi.add_apply, box3_two]; rfl

/-- Total number of lattice attachments of $(1, 1, 4)$ and $(5, 2, 3)$:
$7 \cdot 4 \cdot 8 - 5 \cdot 2 \cdot 6 = 164$. -/
theorem totalAttachments_box3_one_one_four :
    totalAttachments (box3 1 1 4) (box3 5 2 3) = 164 := by
  rw [totalAttachments_three]
  simp

/-! #### One-dimensional coordinate preimages for two-dimensional rectangle counts -/

private theorem coord_eq_add_iff {a b : ℕ+} {s : ℤ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ (a : ℤ) + (b : ℤ)) :
    max (max (a : ℤ) (b : ℤ)) (max ((a : ℤ) + (b : ℤ) - s) s) = (a : ℤ) + (b : ℤ) ↔
      s = 0 ∨ s = (a : ℤ) + (b : ℤ) := by
  have ha := a.pos
  have hb := b.pos
  omega

private theorem coord_eq_mid_iff {a b w : ℕ+} (hw1 : max a b < w) (hw2 : w < a + b)
    {s : ℤ} :
    max (max (a : ℤ) (b : ℤ)) (max ((a : ℤ) + (b : ℤ) - s) s) = (w : ℤ) ↔
      s = (a : ℤ) + (b : ℤ) - (w : ℤ) ∨ s = (w : ℤ) := by
  have ha : (a : ℕ) < (w : ℕ) := (le_max_left a b).trans_lt hw1
  have hb : (b : ℕ) < (w : ℕ) := (le_max_right a b).trans_lt hw1
  have hwab : (w : ℕ) < (a : ℕ) + (b : ℕ) := hw2
  omega

private theorem coord_eq_max_iff {a b : ℕ+} {s : ℤ} :
    max (max (a : ℤ) (b : ℤ)) (max ((a : ℤ) + (b : ℤ) - s) s) = (max a b : ℕ+) ↔
      (min (a : ℤ) (b : ℤ) ≤ s ∧ s ≤ max (a : ℤ) (b : ℤ)) := by
  have hmax : (((max a b : ℕ+) : ℕ) : ℤ) = max (a : ℤ) (b : ℤ) := by
    rcases le_total a b with h | h
    · simp [max_eq_right h, max_eq_right (show (a : ℤ) ≤ (b : ℤ) by exact_mod_cast h)]
    · simp [max_eq_left h, max_eq_left (show (b : ℤ) ≤ (a : ℤ) by exact_mod_cast h)]
  rw [hmax]
  omega

private theorem pair_vec_injective :
    Function.Injective (fun p : ℤ × ℤ ↦ (![p.1, p.2] : Fin 2 → ℤ)) := fun p₁ p₂ h ↦
  Prod.ext (by simpa using congr_fun h 0) (by simpa using congr_fun h 1)

private theorem filter_two_eq_product_right_boundary (x y : Fin 2 → ℕ+) (A : Finset ℤ)
    (z₀ : ℕ+)
    (hA_bounds : ∀ s₀ ∈ A, 0 ≤ s₀ ∧ s₀ ≤ (x 0 : ℤ) + (y 0 : ℤ))
    (hA_iff : ∀ s₀, 0 ≤ s₀ → s₀ ≤ (x 0 : ℤ) + (y 0 : ℤ) →
      (paramResult x y ![s₀, 0] 0 = z₀ ↔ s₀ ∈ A)) :
    (paramBoundaryFinset x y).filter (fun s ↦ paramResult x y s = box2 z₀ (x 1 + y 1)) =
      (A ×ˢ ({0, (x 1 : ℤ) + (y 1 : ℤ)} : Finset ℤ)).image (fun p ↦ ![p.1, p.2]) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hres⟩
    rw [mem_paramBoundaryFinset_iff] at hs
    have hs0 := hs.1 0
    have hs1 := hs.1 1
    have hr0 : paramResult x y s 0 = z₀ := by rw [hres, box2_zero]
    have hr1 : paramResult x y s 1 = x 1 + y 1 := by rw [hres, box2_one]
    have hs0_eq : paramResult x y ![s 0, 0] 0 = paramResult x y s 0 := by
      rw [← PNat.coe_inj, coe_paramResult_nat, coe_paramResult_nat]
      rfl
    have hs0A : s 0 ∈ A := (hA_iff (s 0) hs0.1 hs0.2).mp (hs0_eq.trans hr0)
    have hs1B : s 1 = 0 ∨ s 1 = (x 1 : ℤ) + (y 1 : ℤ) := by
      apply (coord_eq_add_iff hs1.1 hs1.2).mp
      have := congr_arg (fun p : ℕ+ ↦ ((p : ℕ) : ℤ)) hr1
      simpa [coe_paramResult_int, PNat.add_coe] using this
    refine ⟨(s 0, s 1), ⟨hs0A, hs1B⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    have hab0 := hA_bounds a ha
    have hx1 := (x 1).pos
    have hy1 := (y 1).pos
    refine ⟨?_, ?_⟩
    · rw [mem_paramBoundaryFinset_iff]
      refine ⟨fun i ↦ ?_, 1, ?_⟩
      · fin_cases i
        · exact hab0
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rcases hb with rfl | rfl <;> omega
      · simpa using hb
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, box2_zero]
        have hr0 : paramResult x y ![a, 0] 0 = z₀ := (hA_iff a hab0.1 hab0.2).mpr ha
        have hs0_eq : paramResult x y ![a, b] 0 = paramResult x y ![a, 0] 0 := by
          rw [← PNat.coe_inj, coe_paramResult_nat, coe_paramResult_nat]
          rfl
        exact hs0_eq.trans hr0
      · simp only [Fin.mk_one, box2_one]
        rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int, PNat.add_coe]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add]
        rcases hb with rfl | rfl <;> omega

/-- Corner attachment count for two-dimensional rectangles:
`attachmentCount x y (x₀ + y₀, x₁ + y₁) = 4`. -/
theorem attachmentCount_two_add_add (x y : Fin 2 → ℕ+) :
    attachmentCount x y (box2 (x 0 + y 0) (x 1 + y 1)) = 4 := by
  rw [attachmentCount,
    filter_two_eq_product_right_boundary x y ({0, (x 0 : ℤ) + (y 0 : ℤ)} : Finset ℤ) (x 0 + y 0)]
  · rw [Finset.card_image_of_injective _ pair_vec_injective, Finset.card_product]
    have hx0 := (x 0).pos; have hy0 := (y 0).pos
    have hx1 := (x 1).pos; have hy1 := (y 1).pos
    rw [Finset.card_pair (by omega), Finset.card_pair (by omega)]
  · intro s₀ hs₀
    have hx0 := (x 0).pos; have hy0 := (y 0).pos
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs₀
    rcases hs₀ with rfl | rfl <;> omega
  · intro s₀ hs01 hs02
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int, PNat.add_coe]
    simpa [Nat.cast_add] using coord_eq_add_iff hs01 hs02

/-- Side-overlap attachment count in the first coordinate: for $\max(x_0, y_0) < z_0 < x_0 + y_0$,
`attachmentCount x y (z₀, x₁ + y₁) = 4`. -/
theorem attachmentCount_two_sub_first (x y : Fin 2 → ℕ+) {z₀ : ℕ+}
    (h₁ : max (x 0) (y 0) < z₀) (h₂ : z₀ < x 0 + y 0) :
    attachmentCount x y (box2 z₀ (x 1 + y 1)) = 4 := by
  rw [attachmentCount,
    filter_two_eq_product_right_boundary x y
      ({(x 0 : ℤ) + (y 0 : ℤ) - (z₀ : ℤ), (z₀ : ℤ)} : Finset ℤ) z₀]
  · rw [Finset.card_image_of_injective _ pair_vec_injective, Finset.card_product]
    have hx0 : (x 0 : ℕ) < (z₀ : ℕ) := (le_max_left (x 0) (y 0)).trans_lt h₁
    have hy0 : (y 0 : ℕ) < (z₀ : ℕ) := (le_max_right (x 0) (y 0)).trans_lt h₁
    have hx1 := (x 1).pos; have hy1 := (y 1).pos
    rw [Finset.card_pair (by omega), Finset.card_pair (by omega)]
  · intro s₀ hs₀
    have hz : (z₀ : ℕ) < (x 0 : ℕ) + (y 0 : ℕ) := h₂
    have hzpos := z₀.pos
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs₀
    rcases hs₀ with rfl | rfl <;> omega
  · intro s₀ _ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int]
    simpa using coord_eq_mid_iff h₁ h₂

/-- Absorption-plus-attachment count in the first coordinate:
`attachmentCount x y (max(x₀, y₀), x₁ + y₁) = 2 |y₀ - x₀| + 2`. -/
theorem attachmentCount_two_max_add (x y : Fin 2 → ℕ+) :
    attachmentCount x y (box2 (max (x 0) (y 0)) (x 1 + y 1)) =
      2 * Int.natAbs ((y 0 : ℤ) - (x 0 : ℤ)) + 2 := by
  rw [attachmentCount,
    filter_two_eq_product_right_boundary x y
      (Finset.Icc (min (x 0 : ℤ) (y 0 : ℤ)) (max (x 0 : ℤ) (y 0 : ℤ))) (max (x 0) (y 0))]
  · rw [Finset.card_image_of_injective _ pair_vec_injective, Finset.card_product, Int.card_Icc]
    have hx0 := (x 0).pos; have hy0 := (y 0).pos
    have hx1 := (x 1).pos; have hy1 := (y 1).pos
    rw [Finset.card_pair (by omega)]
    omega
  · intro s₀ hs₀
    rw [Finset.mem_Icc] at hs₀
    have hx0 := (x 0).pos; have hy0 := (y 0).pos
    omega
  · intro s₀ _ _
    rw [Finset.mem_Icc, ← PNat.coe_inj, ← Int.ofNat_inj, coe_paramResult_int]
    simpa using coord_eq_max_iff

private theorem box2_comp_swap (a b : ℕ+) : box2 a b ∘ Equiv.swap 0 1 = box2 b a := by
  ext i
  fin_cases i <;> simp

/-- Side-overlap attachment count in the second coordinate: for $\max(x_1, y_1) < z_1 < x_1 + y_1$,
`attachmentCount x y (x₀ + y₀, z₁) = 4`. -/
theorem attachmentCount_two_sub_second (x y : Fin 2 → ℕ+) {z₁ : ℕ+}
    (h₁ : max (x 1) (y 1) < z₁) (h₂ : z₁ < x 1 + y 1) :
    attachmentCount x y (box2 (x 0 + y 0) z₁) = 4 := by
  have hswap := attachmentCount_comp_equiv x y (box2 (x 0 + y 0) z₁) (Equiv.swap 0 1)
  rw [← hswap, box2_comp_swap]
  exact attachmentCount_two_sub_first (x ∘ Equiv.swap 0 1) (y ∘ Equiv.swap 0 1) h₁ h₂

/-- Attachment-plus-absorption count in the second coordinate:
`attachmentCount x y (x₀ + y₀, max(x₁, y₁)) = 2 |y₁ - x₁| + 2`. -/
theorem attachmentCount_two_add_max (x y : Fin 2 → ℕ+) :
    attachmentCount x y (box2 (x 0 + y 0) (max (x 1) (y 1))) =
      2 * Int.natAbs ((y 1 : ℤ) - (x 1 : ℤ)) + 2 := by
  have hswap := attachmentCount_comp_equiv x y (box2 (x 0 + y 0) (max (x 1) (y 1))) (Equiv.swap 0 1)
  rw [← hswap, box2_comp_swap]
  exact attachmentCount_two_max_add (x ∘ Equiv.swap 0 1) (y ∘ Equiv.swap 0 1)

/-- Exhaustive `"otherwise: 0"` count for two-dimensional rectangle aggregation: if $z$ is none
of the five aggregation shapes, then `attachmentCount x y z = 0`. -/
theorem attachmentCount_two_otherwise (x y z : Fin 2 → ℕ+)
    (h_add_add : z ≠ box2 (x 0 + y 0) (x 1 + y 1))
    (h_sub_first : ∀ z₀, max (x 0) (y 0) < z₀ → z₀ < x 0 + y 0 → z ≠ box2 z₀ (x 1 + y 1))
    (h_sub_second : ∀ z₁, max (x 1) (y 1) < z₁ → z₁ < x 1 + y 1 → z ≠ box2 (x 0 + y 0) z₁)
    (h_add_max : z ≠ box2 (x 0 + y 0) (max (x 1) (y 1)))
    (h_max_add : z ≠ box2 (max (x 0) (y 0)) (x 1 + y 1)) :
    attachmentCount x y z = 0 := by
  have hz_eta : z = box2 (z 0) (z 1) := by
    ext i
    fin_cases i <;> simp
  by_contra hne
  have hpos : 0 < attachmentCount x y z := Nat.pos_of_ne_zero hne
  obtain ⟨hb, j, hj⟩ :=
    (boxAggregatesTo_iff x y z).mp ((boxAggregatesTo_iff_attachmentCount_pos x y z).mpr hpos)
  have hb0 := hb 0
  have hb1 := hb 1
  fin_cases j
  · simp only [Fin.zero_eta] at hj
    rcases eq_or_lt_of_le hb1.1 with hmin1 | hgt1
    · exact h_add_max (hz_eta.trans (by rw [hj, ← hmin1]))
    · rcases eq_or_lt_of_le hb1.2 with hmax1 | hlt1
      · exact h_add_add (hz_eta.trans (by rw [hj, hmax1]))
      · exact h_sub_second (z 1) hgt1 hlt1 (hz_eta.trans (by rw [hj]))
  · simp only [Fin.mk_one] at hj
    rcases eq_or_lt_of_le hb0.1 with hmin0 | hgt0
    · exact h_max_add (hz_eta.trans (by rw [hj, ← hmin0]))
    · rcases eq_or_lt_of_le hb0.2 with hmax0 | hlt0
      · exact h_add_add (hz_eta.trans (by rw [hj, hmax0]))
      · exact h_sub_first (z 0) hgt0 hlt0 (hz_eta.trans (by rw [hj]))

/-- Corner transition probability for two-dimensional rectangles:
$P^{(x_0+y_0, x_1+y_1)}_{x,y} = 4 / |T|$. -/
theorem boxProb_two_add_add (x y : Fin 2 → ℕ+) :
    boxProb x y (box2 (x 0 + y 0) (x 1 + y 1)) = 4 / (totalAttachments x y : ℝ) := by
  rw [boxProb_eq_div, attachmentCount_two_add_add]
  norm_num

/-- Side-overlap transition probability in the first coordinate:
$P^{(z_0, x_1+y_1)}_{x,y} = 4 / |T|$ for $\max(x_0, y_0) < z_0 < x_0 + y_0$. -/
theorem boxProb_two_sub_first (x y : Fin 2 → ℕ+) {z₀ : ℕ+}
    (h₁ : max (x 0) (y 0) < z₀) (h₂ : z₀ < x 0 + y 0) :
    boxProb x y (box2 z₀ (x 1 + y 1)) = 4 / (totalAttachments x y : ℝ) := by
  rw [boxProb_eq_div, attachmentCount_two_sub_first x y h₁ h₂]
  norm_num

/-- Side-overlap transition probability in the second coordinate:
$P^{(x_0+y_0, z_1)}_{x,y} = 4 / |T|$ for $\max(x_1, y_1) < z_1 < x_1 + y_1$. -/
theorem boxProb_two_sub_second (x y : Fin 2 → ℕ+) {z₁ : ℕ+}
    (h₁ : max (x 1) (y 1) < z₁) (h₂ : z₁ < x 1 + y 1) :
    boxProb x y (box2 (x 0 + y 0) z₁) = 4 / (totalAttachments x y : ℝ) := by
  rw [boxProb_eq_div, attachmentCount_two_sub_second x y h₁ h₂]
  norm_num

/-- Attachment-plus-absorption transition probability in the second coordinate:
$P^{(x_0+y_0, \max(x_1,y_1))}_{x,y} = (2 |y_1 - x_1| + 2) / |T|$. -/
theorem boxProb_two_add_max (x y : Fin 2 → ℕ+) :
    boxProb x y (box2 (x 0 + y 0) (max (x 1) (y 1))) =
      ((2 * Int.natAbs ((y 1 : ℤ) - (x 1 : ℤ)) + 2 : ℕ) : ℝ) / (totalAttachments x y : ℝ) := by
  rw [boxProb_eq_div, attachmentCount_two_add_max]

/-- Absorption-plus-attachment transition probability in the first coordinate:
$P^{(\max(x_0,y_0), x_1+y_1)}_{x,y} = (2 |y_0 - x_0| + 2) / |T|$. -/
theorem boxProb_two_max_add (x y : Fin 2 → ℕ+) :
    boxProb x y (box2 (max (x 0) (y 0)) (x 1 + y 1)) =
      ((2 * Int.natAbs ((y 0 : ℤ) - (x 0 : ℤ)) + 2 : ℕ) : ℝ) / (totalAttachments x y : ℝ) := by
  rw [boxProb_eq_div, attachmentCount_two_max_add]

/-- Exhaustive `"otherwise: 0"` clause for two-dimensional rectangle aggregation: if $z$ is none
of the five aggregation shapes, then `boxProb x y z = 0`. -/
theorem boxProb_two_otherwise (x y z : Fin 2 → ℕ+)
    (h_add_add : z ≠ box2 (x 0 + y 0) (x 1 + y 1))
    (h_sub_first : ∀ z₀, max (x 0) (y 0) < z₀ → z₀ < x 0 + y 0 → z ≠ box2 z₀ (x 1 + y 1))
    (h_sub_second : ∀ z₁, max (x 1) (y 1) < z₁ → z₁ < x 1 + y 1 → z ≠ box2 (x 0 + y 0) z₁)
    (h_add_max : z ≠ box2 (x 0 + y 0) (max (x 1) (y 1)))
    (h_max_add : z ≠ box2 (max (x 0) (y 0)) (x 1 + y 1)) :
    boxProb x y z = 0 := by
  rw [boxProb_eq_div,
    attachmentCount_two_otherwise x y z h_add_add h_sub_first h_sub_second h_add_max h_max_add]
  simp

/-! #### Benchmark distributions for $(1, 3) + (1, 2)$ and $(1, 3) + (2, 1)$ -/

/-- Total number of attachments of $(1, 3)$ and $(1, 2)$ is $14$. -/
theorem totalAttachments_box2_one_three_one_two :
    totalAttachments (box2 1 3) (box2 1 2) = 14 := by
  rw [totalAttachments_two]
  simp

/-- Exact probability distribution for $(1, 3) + (1, 2)$: $(2, 5), (2, 4), (2, 3)$ each occur with
probability $2/7$, $(1, 5)$ occurs with probability $1/7$, and all other boxes have probability
$0$. -/
theorem boxProb_box2_one_three_one_two :
    boxProb (box2 1 3) (box2 1 2) (box2 2 5) = 2 / 7 ∧
      boxProb (box2 1 3) (box2 1 2) (box2 2 4) = 2 / 7 ∧
      boxProb (box2 1 3) (box2 1 2) (box2 2 3) = 2 / 7 ∧
      boxProb (box2 1 3) (box2 1 2) (box2 1 5) = 1 / 7 ∧
      ∀ z, z ≠ box2 2 5 → z ≠ box2 2 4 → z ≠ box2 2 3 → z ≠ box2 1 5 →
        boxProb (box2 1 3) (box2 1 2) z = 0 := by
  have htot : (totalAttachments (box2 1 3) (box2 1 2) : ℝ) = 14 := by
    exact_mod_cast totalAttachments_box2_one_three_one_two
  have hb1 : box2 ((box2 1 3) 0 + (box2 1 2) 0) ((box2 1 3) 1 + (box2 1 2) 1) = box2 2 5 := by
    simp only [box2_zero, box2_one, box2_eq_iff]; decide
  have hb2 : box2 ((box2 1 3) 0 + (box2 1 2) 0) 4 = box2 2 4 := by
    simp only [box2_zero, box2_eq_iff]; decide
  have hb3 : box2 ((box2 1 3) 0 + (box2 1 2) 0) (max ((box2 1 3) 1) ((box2 1 2) 1)) =
      box2 2 3 := by
    simp only [box2_zero, box2_one, box2_eq_iff]; decide
  have hb4 : box2 (max ((box2 1 3) 0) ((box2 1 2) 0)) ((box2 1 3) 1 + (box2 1 2) 1) =
      box2 1 5 := by
    simp only [box2_zero, box2_one, box2_eq_iff]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := boxProb_two_add_add (box2 1 3) (box2 1 2)
    rw [hb1, htot] at h; linarith
  · have h := boxProb_two_sub_second (box2 1 3) (box2 1 2) (z₁ := 4)
      (by simp only [box2_one]; decide) (by simp only [box2_one]; decide)
    rw [hb2, htot] at h; linarith
  · have h := boxProb_two_add_max (box2 1 3) (box2 1 2)
    rw [hb3, htot] at h; norm_num at h ⊢; exact h
  · have h := boxProb_two_max_add (box2 1 3) (box2 1 2)
    rw [hb4, htot] at h; norm_num at h ⊢; exact h
  · intro z hz1 hz2 hz3 hz4
    apply boxProb_two_otherwise (box2 1 3) (box2 1 2) z
    · rwa [hb1]
    · intro z₀ h1 h2
      simp only [box2_zero, ← PNat.coe_lt_coe, PNat.add_coe] at h1 h2
      have h1' : 1 < (z₀ : ℕ) := by simpa using h1
      have h2' : (z₀ : ℕ) < 2 := by simpa using h2
      omega
    · intro z₁ h1 h2
      simp only [box2_one, ← PNat.coe_lt_coe, PNat.add_coe] at h1 h2
      have h1' : 3 < (z₁ : ℕ) := by simpa using h1
      have h2' : (z₁ : ℕ) < 5 := by simpa using h2
      have hz1_eq : z₁ = 4 := by
        rw [← PNat.coe_inj]
        change (z₁ : ℕ) = 4
        omega
      subst hz1_eq
      rwa [hb2]
    · rwa [hb3]
    · rwa [hb4]

/-- Total number of attachments of $(1, 3)$ and $(2, 1)$ is $14$. -/
theorem totalAttachments_box2_one_three_two_one :
    totalAttachments (box2 1 3) (box2 2 1) = 14 := by
  rw [totalAttachments_two]
  simp

/-- Exact probability distribution for $(1, 3) + (2, 1)$: $(3, 4)$ and $(2, 4)$ each occur with
probability $2/7$, $(3, 3)$ occurs with probability $3/7$, and all other boxes have probability
$0$. -/
theorem boxProb_box2_one_three_two_one :
    boxProb (box2 1 3) (box2 2 1) (box2 3 4) = 2 / 7 ∧
      boxProb (box2 1 3) (box2 2 1) (box2 3 3) = 3 / 7 ∧
      boxProb (box2 1 3) (box2 2 1) (box2 2 4) = 2 / 7 ∧
      ∀ z, z ≠ box2 3 4 → z ≠ box2 3 3 → z ≠ box2 2 4 →
        boxProb (box2 1 3) (box2 2 1) z = 0 := by
  have htot : (totalAttachments (box2 1 3) (box2 2 1) : ℝ) = 14 := by
    exact_mod_cast totalAttachments_box2_one_three_two_one
  have hb1 : box2 ((box2 1 3) 0 + (box2 2 1) 0) ((box2 1 3) 1 + (box2 2 1) 1) = box2 3 4 := by
    simp only [box2_zero, box2_one, box2_eq_iff]; decide
  have hb2 : box2 ((box2 1 3) 0 + (box2 2 1) 0) (max ((box2 1 3) 1) ((box2 2 1) 1)) =
      box2 3 3 := by
    simp only [box2_zero, box2_one, box2_eq_iff]; decide
  have hb3 : box2 (max ((box2 1 3) 0) ((box2 2 1) 0)) ((box2 1 3) 1 + (box2 2 1) 1) =
      box2 2 4 := by
    simp only [box2_zero, box2_one, box2_eq_iff]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := boxProb_two_add_add (box2 1 3) (box2 2 1)
    rw [hb1, htot] at h; linarith
  · have h := boxProb_two_add_max (box2 1 3) (box2 2 1)
    rw [hb2, htot] at h; norm_num at h ⊢; exact h
  · have h := boxProb_two_max_add (box2 1 3) (box2 2 1)
    rw [hb3, htot] at h; norm_num at h ⊢; exact h
  · intro z hz1 hz2 hz3
    apply boxProb_two_otherwise (box2 1 3) (box2 2 1) z
    · rwa [hb1]
    · intro z₀ h1 h2
      simp only [box2_zero, ← PNat.coe_lt_coe, PNat.add_coe] at h1 h2
      have h1' : 2 < (z₀ : ℕ) := by simpa using h1
      have h2' : (z₀ : ℕ) < 3 := by simpa using h2
      omega
    · intro z₁ h1 h2
      simp only [box2_one, ← PNat.coe_lt_coe, PNat.add_coe] at h1 h2
      have h1' : 3 < (z₁ : ℕ) := by simpa using h1
      have h2' : (z₁ : ℕ) < 4 := by simpa using h2
      omega
    · rwa [hb2]
    · rwa [hb3]

end Papers.arxiv_2312_03168
