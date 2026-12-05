module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mella, "A solution to the
   7-prince's tour problem", arXiv:2307.16868 (v1), https://arxiv.org/abs/2307.16868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.PrinceGraph
public import PaperLib.Combinatorics.SimpleGraph.CycleMerging

/-!
# Sequence Tour Definitions, Hamiltonian Bridges, Obstructions, and $1$-Prince Tours

Sequence-based open and closed tour definitions following `arXiv:2307.16868v1`, bridges to
`SimpleGraph.IsHamiltonian` and `SimpleGraph.IsCycleFactorOn`, decidable `Bool`-list validators
for finite square boards, general connectedness/parity/isolation obstructions, and an explicit
closed $1$-prince tour on `squareBoard (2 * n)` for all `1 ≤ n`. Proved under standard Lean
axioms.

## Main declarations

- **Sequence tour definitions**: `IsOpenTourSeq`, `IsClosedTourSeq`, `ExistsOpenTourSeq`,
  `ExistsClosedTourSeq` (with `_def`, `_iff`, `.bijective`, `.mono`, `.of_iso`, and rectangular
  board equivalences `existsOpenTourSeq_rectBoard_iff`, `existsClosedTourSeq_rectBoard_iff`).
- **Graph bridges**: `existsClosedTourSeq_of_isCycleFactorOn`,
  `existsClosedTourSeq_iff_isHamiltonian`.
- **List validators**: `princeAdjBool`, `knightAdjBool`, `isValidClosedAdjList`,
  `isValidClosedPrinceList`, `isValidClosedKnightList`,
  `existsClosedTourSeq_princeGraph_of_list`, `existsClosedTourSeq_knightGraph_of_list`.
- **Obstructions & $1$-prince tours**: `not_existsOpenTourSeq_of_isolated`,
  `not_existsOpenTourSeq_princeGraph_of_even`,
  `not_existsOpenTourSeq_princeGraph_eight_of_gt_seven`,
  `existsClosedTourSeq_onePrince_two_mul`, `isHamiltonian_onePrince_two_mul`.

## Source correspondence (`main.tex`, `arXiv:2307.16868v1`)

- Section 1 (`main.tex:54-68`, `main.tex:91`): $k$-prince attack relation, open and closed
  tour sequence definitions over $m \times n$ boards, admissibility of $k \in \{1, 3, 5, 7\}$ on
  $8 \times 8$, and the $1$-prince closed tour on $2n \times 2n$ chessboards for $n \ge 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16868

open Combinatorics.Chessboard

/-! ### Open and closed sequence tour definitions -/

section TourDefinitions

/-- An open tour sequence on a finite graph `G` is a surjective enumeration
`c : Fin (Fintype.card V) → V` such that consecutive terms are adjacent in `G`. -/
def IsOpenTourSeq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Fin (Fintype.card V) → V) : Prop :=
  Set.range c = Set.univ ∧
    ∀ i : ℕ, (hi : i + 1 < Fintype.card V) → G.Adj (c ⟨i, by omega⟩) (c ⟨i + 1, hi⟩)

/-- A closed tour sequence on a finite graph `G` is an open tour sequence together with the
closing edge from the final vertex back to the initial vertex whenever `V` is nonempty. -/
def IsClosedTourSeq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Fin (Fintype.card V) → V) : Prop :=
  IsOpenTourSeq G c ∧
    ∀ (hpos : 0 < Fintype.card V),
      G.Adj (c ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩) (c ⟨0, hpos⟩)

/-- Existence of an open tour sequence in a finite simple graph `G`. -/
def ExistsOpenTourSeq {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ c, IsOpenTourSeq G c

/-- Existence of a closed tour sequence in a finite simple graph `G`. -/
def ExistsClosedTourSeq {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ c, IsClosedTourSeq G c

/-- Definitional unfolding of `IsOpenTourSeq`. -/
theorem isOpenTourSeq_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Fin (Fintype.card V) → V) :
    IsOpenTourSeq G c =
      (Set.range c = Set.univ ∧
        ∀ i : ℕ, (hi : i + 1 < Fintype.card V) → G.Adj (c ⟨i, by omega⟩) (c ⟨i + 1, hi⟩)) := by
  rfl

/-- Logical equivalence unfolding `IsOpenTourSeq`. -/
@[simp] theorem isOpenTourSeq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} :
    IsOpenTourSeq G c ↔
      Set.range c = Set.univ ∧
        ∀ i : ℕ, (hi : i + 1 < Fintype.card V) → G.Adj (c ⟨i, by omega⟩) (c ⟨i + 1, hi⟩) := by
  rfl

/-- Definitional unfolding of `IsClosedTourSeq`. -/
theorem isClosedTourSeq_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Fin (Fintype.card V) → V) :
    IsClosedTourSeq G c =
      (IsOpenTourSeq G c ∧
        ∀ (hpos : 0 < Fintype.card V),
          G.Adj (c ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩) (c ⟨0, hpos⟩)) := by
  rfl

/-- Logical equivalence unfolding `IsClosedTourSeq`. -/
@[simp] theorem isClosedTourSeq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} :
    IsClosedTourSeq G c ↔
      IsOpenTourSeq G c ∧
        ∀ (hpos : 0 < Fintype.card V),
          G.Adj (c ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩) (c ⟨0, hpos⟩) := by
  rfl

/-- Definitional unfolding of `ExistsOpenTourSeq`. -/
theorem existsOpenTourSeq_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ExistsOpenTourSeq G = (∃ c, IsOpenTourSeq G c) := by
  rfl

/-- Logical equivalence unfolding `ExistsOpenTourSeq`. -/
theorem existsOpenTourSeq_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    ExistsOpenTourSeq G ↔ ∃ c, IsOpenTourSeq G c := by
  rfl

/-- Definitional unfolding of `ExistsClosedTourSeq`. -/
theorem existsClosedTourSeq_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ExistsClosedTourSeq G = (∃ c, IsClosedTourSeq G c) := by
  rfl

/-- Logical equivalence unfolding `ExistsClosedTourSeq`. -/
theorem existsClosedTourSeq_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    ExistsClosedTourSeq G ↔ ∃ c, IsClosedTourSeq G c := by
  rfl

/-- An open tour sequence has full range `Set.univ`. -/
theorem IsOpenTourSeq.range_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) : Set.range c = Set.univ :=
  (isOpenTourSeq_iff.mp hc).1

/-- Consecutive elements of an open tour sequence are adjacent in `G`. -/
theorem IsOpenTourSeq.adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) {i : ℕ}
    (hi : i + 1 < Fintype.card V) : G.Adj (c ⟨i, by omega⟩) (c ⟨i + 1, hi⟩) :=
  (isOpenTourSeq_iff.mp hc).2 i hi

/-- An open tour sequence is surjective onto `V`. -/
theorem IsOpenTourSeq.surjective {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) : Function.Surjective c :=
  Set.range_eq_univ.mp hc.range_eq

/-- Since `Fin (Fintype.card V)` and `V` have equal finite cardinality, every open tour sequence
is bijective (visits each vertex exactly once). -/
theorem IsOpenTourSeq.bijective {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) : Function.Bijective c :=
  (Fintype.bijective_iff_surjective_and_card c).mpr ⟨hc.surjective, by simp⟩

/-- Every open tour sequence is injective. -/
theorem IsOpenTourSeq.injective {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) : Function.Injective c :=
  hc.bijective.injective

/-- The list `List.ofFn c` associated with an open tour sequence is duplicate-free. -/
theorem IsOpenTourSeq.nodup_ofFn {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) : (List.ofFn c).Nodup :=
  List.nodup_ofFn.mpr hc.injective

/-- Every closed tour sequence is in particular an open tour sequence. -/
theorem IsClosedTourSeq.isOpenTourSeq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsClosedTourSeq G c) : IsOpenTourSeq G c :=
  (isClosedTourSeq_iff.mp hc).1

/-- A closed tour sequence links the last vertex back to the first vertex. -/
theorem IsClosedTourSeq.adj_last_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsClosedTourSeq G c) (hpos : 0 < Fintype.card V) :
    G.Adj (c ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩) (c ⟨0, hpos⟩) :=
  (isClosedTourSeq_iff.mp hc).2 hpos

/-- Existence of a closed tour sequence implies existence of an open tour sequence. -/
theorem existsOpenTourSeq_of_existsClosedTourSeq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ExistsClosedTourSeq G) : ExistsOpenTourSeq G :=
  let ⟨c, hc⟩ := existsClosedTourSeq_iff.mp h; existsOpenTourSeq_iff.mpr ⟨c, hc.isOpenTourSeq⟩

/-- An open tour sequence in `G` remains an open tour sequence in any supergraph `H ≥ G`. -/
theorem IsOpenTourSeq.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) : IsOpenTourSeq H c :=
  isOpenTourSeq_iff.mpr ⟨hc.range_eq, fun _ hi ↦ hle (hc.adj hi)⟩

/-- A closed tour sequence in `G` remains a closed tour sequence in any supergraph `H ≥ G`. -/
theorem IsClosedTourSeq.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    {c : Fin (Fintype.card V) → V} (hc : IsClosedTourSeq G c) : IsClosedTourSeq H c :=
  isClosedTourSeq_iff.mpr ⟨hc.isOpenTourSeq.mono hle, fun hpos ↦ hle (hc.adj_last_zero hpos)⟩

/-- Existence of an open tour sequence is monotone under graph inclusion `G ≤ H`. -/
theorem ExistsOpenTourSeq.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : ExistsOpenTourSeq G) : ExistsOpenTourSeq H :=
  let ⟨c, hc⟩ := existsOpenTourSeq_iff.mp hG; existsOpenTourSeq_iff.mpr ⟨c, hc.mono hle⟩

/-- Existence of a closed tour sequence is monotone under graph inclusion `G ≤ H`. -/
theorem ExistsClosedTourSeq.mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : ExistsClosedTourSeq G) : ExistsClosedTourSeq H :=
  let ⟨c, hc⟩ := existsClosedTourSeq_iff.mp hG; existsClosedTourSeq_iff.mpr ⟨c, hc.mono hle⟩

/-- Transporting `ExistsOpenTourSeq` forward along a graph isomorphism `G ≃g H`. -/
theorem ExistsOpenTourSeq.of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : ExistsOpenTourSeq G) : ExistsOpenTourSeq H := by
  obtain ⟨c, hc⟩ := existsOpenTourSeq_iff.mp hG
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  refine existsOpenTourSeq_iff.mpr ⟨fun i ↦ e (c (Fin.cast hcard i)),
    isOpenTourSeq_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun w ↦ ?_, fun i hi ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := hc.surjective (e.symm w)
    exact ⟨Fin.cast hcard.symm j, by simp [hj]⟩
  · exact e.map_adj_iff.mpr (hc.adj (i := i) (by omega))

/-- Transporting `ExistsClosedTourSeq` forward along a graph isomorphism `G ≃g H`. -/
theorem ExistsClosedTourSeq.of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : ExistsClosedTourSeq G) : ExistsClosedTourSeq H := by
  obtain ⟨c, hc⟩ := existsClosedTourSeq_iff.mp hG
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  refine existsClosedTourSeq_iff.mpr ⟨fun i ↦ e (c (Fin.cast hcard i)),
    isClosedTourSeq_iff.mpr ⟨⟨Set.eq_univ_iff_forall.mpr fun w ↦ ?_, fun i hi ↦ ?_⟩,
      fun hpos ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := hc.isOpenTourSeq.surjective (e.symm w)
    exact ⟨Fin.cast hcard.symm j, by simp [hj]⟩
  · exact e.map_adj_iff.mpr (hc.isOpenTourSeq.adj (i := i) (by omega))
  · have hlast : (Fin.cast hcard ⟨Fintype.card W - 1, Nat.sub_lt hpos zero_lt_one⟩ :
        Fin (Fintype.card V)) = ⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
      Fin.ext (by simp [hcard])
    have hzero : (Fin.cast hcard ⟨0, hpos⟩ : Fin (Fintype.card V)) = ⟨0, by omega⟩ := Fin.ext rfl
    rw [hlast, hzero]; exact e.map_adj_iff.mpr (hc.adj_last_zero (by omega))

/-- Equivalence of `ExistsOpenTourSeq` under graph isomorphism `G ≃g H`. -/
theorem existsOpenTourSeq_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : ExistsOpenTourSeq G ↔ ExistsOpenTourSeq H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Equivalence of `ExistsClosedTourSeq` under graph isomorphism `G ≃g H`. -/
theorem existsClosedTourSeq_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : ExistsClosedTourSeq G ↔ ExistsClosedTourSeq H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- On an `m × n` rectangular board, `ExistsOpenTourSeq G` is equivalent to an `m * n`-indexed
surjective tour sequence `Fin (m * n) → rectBoard m n`. -/
theorem existsOpenTourSeq_rectBoard_iff {m n : ℕ} {G : SimpleGraph (rectBoard m n)} :
    ExistsOpenTourSeq G ↔
      ∃ c : Fin (m * n) → rectBoard m n,
        Set.range c = Set.univ ∧
          ∀ i : ℕ, (hi : i + 1 < m * n) → G.Adj (c ⟨i, by omega⟩) (c ⟨i + 1, hi⟩) := by
  have hcard : Fintype.card (rectBoard m n) = m * n := card_rectBoard m n
  rw [existsOpenTourSeq_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ c (Fin.cast hcard.symm i), Set.eq_univ_iff_forall.mpr fun v ↦ ?_,
      fun i hi ↦ hc.adj (i := i) (by omega)⟩
    obtain ⟨j, hj⟩ := hc.surjective v; exact ⟨Fin.cast hcard j, by simp [hj]⟩
  · rintro ⟨c, hrange, hadj⟩
    refine ⟨fun i ↦ c (Fin.cast hcard i), isOpenTourSeq_iff.mpr
      ⟨Set.eq_univ_iff_forall.mpr fun v ↦ ?_, fun i hi ↦ hadj i (by omega)⟩⟩
    obtain ⟨j, hj⟩ := Set.range_eq_univ.mp hrange v; exact ⟨Fin.cast hcard.symm j, by simp [hj]⟩

/-- On an `m × n` rectangular board, `ExistsClosedTourSeq G` is equivalent to an `m * n`-indexed
closed tour sequence `Fin (m * n) → rectBoard m n`. -/
theorem existsClosedTourSeq_rectBoard_iff {m n : ℕ} {G : SimpleGraph (rectBoard m n)} :
    ExistsClosedTourSeq G ↔
      ∃ c : Fin (m * n) → rectBoard m n,
        Set.range c = Set.univ ∧
          (∀ i : ℕ, (hi : i + 1 < m * n) → G.Adj (c ⟨i, by omega⟩) (c ⟨i + 1, hi⟩)) ∧
          ∀ (hpos : 0 < m * n),
            G.Adj (c ⟨m * n - 1, Nat.sub_lt hpos zero_lt_one⟩) (c ⟨0, hpos⟩) := by
  have hcard : Fintype.card (rectBoard m n) = m * n := card_rectBoard m n
  rw [existsClosedTourSeq_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ c (Fin.cast hcard.symm i), Set.eq_univ_iff_forall.mpr fun v ↦ ?_,
      fun i hi ↦ hc.isOpenTourSeq.adj (i := i) (by omega), fun hpos ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hc.isOpenTourSeq.surjective v; exact ⟨Fin.cast hcard j, by simp [hj]⟩
    · have hlast : (Fin.cast hcard.symm ⟨m * n - 1, Nat.sub_lt hpos zero_lt_one⟩ :
          Fin (Fintype.card (rectBoard m n))) =
          ⟨Fintype.card (rectBoard m n) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
        Fin.ext (by simp [hcard])
      have hzero : (Fin.cast hcard.symm ⟨0, hpos⟩ :
          Fin (Fintype.card (rectBoard m n))) = ⟨0, by omega⟩ := Fin.ext rfl
      dsimp only; rw [hlast, hzero]; exact hc.adj_last_zero (by omega)
  · rintro ⟨c, hrange, hadj, hwrap⟩
    refine ⟨fun i ↦ c (Fin.cast hcard i), isClosedTourSeq_iff.mpr
      ⟨⟨Set.eq_univ_iff_forall.mpr fun v ↦ ?_, fun i hi ↦ hadj i (by omega)⟩, fun hpos ↦ ?_⟩⟩
    · obtain ⟨j, hj⟩ := Set.range_eq_univ.mp hrange v; exact ⟨Fin.cast hcard.symm j, by simp [hj]⟩
    · have hlast : (Fin.cast hcard
          ⟨Fintype.card (rectBoard m n) - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin (m * n)) =
          ⟨m * n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext (by simp [hcard])
      have hzero : (Fin.cast hcard ⟨0, hpos⟩ : Fin (m * n)) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [hlast, hzero]; exact hwrap (by omega)

end TourDefinitions

/-! ### Bridges to `SimpleGraph.IsCycleFactorOn` and `SimpleGraph.IsHamiltonian` -/

section Bridges

/-- Any spanning cycle factor `G.IsCycleFactorOn Finset.univ σ` yields a closed tour sequence. -/
theorem existsClosedTourSeq_of_isCycleFactorOn {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Equiv.Perm V} (h : G.IsCycleFactorOn Finset.univ σ) : ExistsClosedTourSeq G := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · refine existsClosedTourSeq_iff.mpr
      ⟨fun i ↦ Fin.elim0 (i.cast (@Fintype.card_eq_zero V _ hempty)),
      isClosedTourSeq_iff.mpr ⟨⟨Set.eq_univ_of_forall fun v ↦ IsEmpty.elim' hempty v,
        fun i hi ↦ by rw [@Fintype.card_eq_zero V _ hempty] at hi; omega⟩,
        fun hpos ↦ by rw [@Fintype.card_eq_zero V _ hempty] at hpos; omega⟩⟩
  · obtain ⟨v₀⟩ := hne
    refine existsClosedTourSeq_iff.mpr ⟨fun i ↦ (σ ^ i.val) v₀,
      isClosedTourSeq_iff.mpr ⟨⟨Set.eq_univ_iff_forall.mpr fun v ↦ ?_, fun i hi ↦ ?_⟩,
        fun hpos ↦ ?_⟩⟩
    · obtain ⟨k, hk_lt, rfl⟩ :=
        h.isCycleOn.exists_pow_eq (Finset.mem_univ v₀) (Finset.mem_univ v)
      exact ⟨⟨k, by simpa using hk_lt⟩, rfl⟩
    · dsimp only; rw [pow_succ', Equiv.Perm.mul_apply]; exact h.adj (Finset.mem_univ _)
    · have hadj := h.adj (Finset.mem_univ ((σ ^ (Fintype.card V - 1)) v₀))
      have hpow : σ ((σ ^ (Fintype.card V - 1)) v₀) = v₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos]
        simpa using h.isCycleOn.pow_card_apply (Finset.mem_univ v₀)
      rwa [hpow] at hadj

/-- On finite graphs with at least `3` vertices, existence of a closed tour sequence is
equivalent to Hamiltonicity `G.IsHamiltonian`. -/
theorem existsClosedTourSeq_iff_isHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) :
    ExistsClosedTourSeq G ↔ G.IsHamiltonian := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := existsClosedTourSeq_iff.mp h
    let L : List V := List.ofFn c
    have hnd : L.Nodup := hc.isOpenTourSeq.nodup_ofFn
    have hlen : L.length = Fintype.card V := List.length_ofFn
    have hfin : L.toFinset = Finset.univ := by
      ext v; simp only [Finset.mem_univ, iff_true, List.mem_toFinset, L, List.mem_ofFn]
      exact hc.isOpenTourSeq.surjective v
    have hadj : ∀ (i : ℕ) (hi : i < L.length),
        G.Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
      intro i hi
      have hi' : i < Fintype.card V := hlen ▸ hi
      by_cases hlt : i + 1 < Fintype.card V
      · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [L, hmod, List.getElem_ofFn]
        exact hc.isOpenTourSeq.adj hlt
      · have hmod : (i + 1) % L.length = 0 := by
          rw [hlen, show i + 1 = Fintype.card V by omega, Nat.mod_self]
        simp only [L, hmod, List.getElem_ofFn]
        have hlast : (⟨i, hi'⟩ : Fin (Fintype.card V)) =
            ⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        rw [hlast]; exact hc.adj_last_zero (by omega)
    have hcf := SimpleGraph.isCycleFactorOn_formPerm_of_list hnd hadj
    rw [hfin] at hcf; exact hcf.isHamiltonian hcard
  · intro hG
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
    obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle v₀
    refine existsClosedTourSeq_iff.mpr ⟨fun i ↦ p.getVert i.val,
      isClosedTourSeq_iff.mpr ⟨⟨Set.eq_univ_iff_forall.mpr fun v ↦ ?_, fun i hi ↦ ?_⟩,
        fun hpos ↦ ?_⟩⟩
    · obtain ⟨j, hj⟩ := hp.isHamiltonian_dropLast.getVertEquiv.surjective v
      have hj_lt : j.val < Fintype.card V := by
        simpa [hp.isHamiltonian_dropLast.length_support] using j.isLt
      exact ⟨⟨j.val, hj_lt⟩,
        ((SimpleGraph.Walk.getVert_dropLast (by rw [hp.length_eq]; exact hj_lt)).symm).trans hj⟩
    · exact p.adj_getVert_succ (by rw [hp.length_eq]; omega)
    · have hadj := p.adj_getVert_succ
        (show Fintype.card V - 1 < p.length by rw [hp.length_eq]; omega)
      have hlen : (Fintype.card V - 1) + 1 = p.length := by rw [hp.length_eq]; omega
      rw [hlen, SimpleGraph.Walk.getVert_length] at hadj
      change G.Adj (p.getVert (Fintype.card V - 1)) (p.getVert 0)
      rwa [SimpleGraph.Walk.getVert_zero]

end Bridges

/-! ### Decidable `Bool`-list validators for finite boards -/

section ListValidators

/-- Computational `Bool` check for `k`-prince adjacency on `ℤ × ℤ`. -/
@[expose] def princeAdjBool (k : ℕ) (u v : ℤ × ℤ) : Bool :=
  (u != v) && ((u.1 - v.1).natAbs + (u.2 - v.2).natAbs == k)

/-- Computational `Bool` check for standard knight adjacency on `ℤ × ℤ`. -/
@[expose] def knightAdjBool (u v : ℤ × ℤ) : Bool :=
  let dx := (u.1 - v.1).natAbs
  let dy := (u.2 - v.2).natAbs
  (dx == 1 && dy == 2) || (dx == 2 && dy == 1)

/-- Definitional unfolding of `princeAdjBool`. -/
theorem princeAdjBool_def (k : ℕ) (u v : ℤ × ℤ) :
    princeAdjBool k u v = ((u != v) && ((u.1 - v.1).natAbs + (u.2 - v.2).natAbs == k)) := rfl

/-- `princeAdjBool k u v = true` if and only if `princeAdj k u v`. -/
@[simp] theorem princeAdjBool_eq_true {k : ℕ} {u v : ℤ × ℤ} :
    princeAdjBool k u v = true ↔ princeAdj k u v := by
  rw [princeAdjBool_def, princeAdj_def]
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, Prod.ext_iff]
  have h1 : |u.1 - v.1| = ((u.1 - v.1).natAbs : ℤ) := (Int.natCast_natAbs _).symm
  have h2 : |u.2 - v.2| = ((u.2 - v.2).natAbs : ℤ) := (Int.natCast_natAbs _).symm
  omega

/-- Definitional unfolding of `knightAdjBool`. -/
theorem knightAdjBool_def (u v : ℤ × ℤ) :
    knightAdjBool u v =
      (((u.1 - v.1).natAbs == 1 && (u.2 - v.2).natAbs == 2) ||
        ((u.1 - v.1).natAbs == 2 && (u.2 - v.2).natAbs == 1)) := rfl

/-- `knightAdjBool u v = true` if and only if `knightAdj u v`. -/
@[simp] theorem knightAdjBool_eq_true {u v : ℤ × ℤ} :
    knightAdjBool u v = true ↔ knightAdj u v := by
  rw [knightAdjBool_def, knightAdj_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  have h1 : |u.1 - v.1| = ((u.1 - v.1).natAbs : ℤ) := (Int.natCast_natAbs _).symm
  have h2 : |u.2 - v.2| = ((u.2 - v.2).natAbs : ℤ) := (Int.natCast_natAbs _).symm
  omega

/-- Computational `Bool` validator checking whether `L` lists all `n * n` cells of `squareBoard n`
without duplicates and with consecutive cyclic steps satisfying `adj`. -/
@[expose] def isValidClosedAdjList (adj : ℤ × ℤ → ℤ × ℤ → Bool) (n : ℕ)
    (L : List (ℤ × ℤ)) : Bool :=
  (L.length == n * n) && decide L.Nodup &&
    L.all (fun z ↦ decide (1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n)) &&
    (L.zip (L.rotate 1)).all (fun p ↦ adj p.1 p.2)

/-- Specialization of `isValidClosedAdjList` to `k`-prince adjacency on `squareBoard n`. -/
@[expose] def isValidClosedPrinceList (k n : ℕ) (L : List (ℤ × ℤ)) : Bool :=
  isValidClosedAdjList (princeAdjBool k) n L

/-- Specialization of `isValidClosedAdjList` to standard knight adjacency on `squareBoard n`. -/
@[expose] def isValidClosedKnightList (n : ℕ) (L : List (ℤ × ℤ)) : Bool :=
  isValidClosedAdjList knightAdjBool n L

/-- Definitional unfolding of `isValidClosedAdjList`. -/
theorem isValidClosedAdjList_def (adj : ℤ × ℤ → ℤ × ℤ → Bool) (n : ℕ) (L : List (ℤ × ℤ)) :
    isValidClosedAdjList adj n L =
      ((L.length == n * n) && decide L.Nodup &&
        L.all (fun z ↦ decide (1 ≤ z.1 ∧ z.1 ≤ n ∧ 1 ≤ z.2 ∧ z.2 ≤ n)) &&
        (L.zip (L.rotate 1)).all (fun p ↦ adj p.1 p.2)) := rfl

/-- Logical characterization of `isValidClosedAdjList adj n L = true`. -/
theorem isValidClosedAdjList_eq_true {adj : ℤ × ℤ → ℤ × ℤ → Bool} {n : ℕ} {L : List (ℤ × ℤ)} :
    isValidClosedAdjList adj n L = true ↔
      L.length = n * n ∧ L.Nodup ∧ (∀ z ∈ L, z ∈ squareBoard n) ∧
        ∀ p ∈ L.zip (L.rotate 1), adj p.1 p.2 = true := by
  rw [isValidClosedAdjList_def]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    mem_squareBoard_iff, and_assoc]

/-- Definitional unfolding of `isValidClosedPrinceList`. -/
theorem isValidClosedPrinceList_def (k n : ℕ) (L : List (ℤ × ℤ)) :
    isValidClosedPrinceList k n L = isValidClosedAdjList (princeAdjBool k) n L := rfl

/-- Logical characterization of `isValidClosedPrinceList k n L = true`. -/
theorem isValidClosedPrinceList_eq_true {k n : ℕ} {L : List (ℤ × ℤ)} :
    isValidClosedPrinceList k n L = true ↔
      L.length = n * n ∧ L.Nodup ∧ (∀ z ∈ L, z ∈ squareBoard n) ∧
        ∀ p ∈ L.zip (L.rotate 1), princeAdj k p.1 p.2 := by
  rw [isValidClosedPrinceList_def, isValidClosedAdjList_eq_true]
  simp only [princeAdjBool_eq_true]

/-- Definitional unfolding of `isValidClosedKnightList`. -/
theorem isValidClosedKnightList_def (n : ℕ) (L : List (ℤ × ℤ)) :
    isValidClosedKnightList n L = isValidClosedAdjList knightAdjBool n L := rfl

/-- Logical characterization of `isValidClosedKnightList n L = true`. -/
theorem isValidClosedKnightList_eq_true {n : ℕ} {L : List (ℤ × ℤ)} :
    isValidClosedKnightList n L = true ↔
      L.length = n * n ∧ L.Nodup ∧ (∀ z ∈ L, z ∈ squareBoard n) ∧
        ∀ p ∈ L.zip (L.rotate 1), knightAdj p.1 p.2 := by
  rw [isValidClosedKnightList_def, isValidClosedAdjList_eq_true]
  simp only [knightAdjBool_eq_true]

/-- A duplicate-free list of length `Fintype.card B` inside `B ⊆ ℤ × ℤ` whose cyclic steps are
adjacent in `G : SimpleGraph B` produces a closed tour sequence on `G`. -/
theorem existsClosedTourSeq_board_of_list {B : Set (ℤ × ℤ)} [Fintype B] {G : SimpleGraph B}
    {L : List (ℤ × ℤ)} (hlen : L.length = Fintype.card B) (hnodup : L.Nodup)
    (hmem : ∀ z ∈ L, z ∈ B)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length),
      G.Adj ⟨L[i]'(by omega), hmem _ (List.getElem_mem _)⟩
        ⟨L[i + 1]'hi, hmem _ (List.getElem_mem _)⟩)
    (hwrap : ∀ hpos : 0 < L.length,
      G.Adj ⟨L[L.length - 1]'(Nat.sub_lt hpos zero_lt_one), hmem _ (List.getElem_mem _)⟩
        ⟨L[0]'hpos, hmem _ (List.getElem_mem _)⟩) :
    ExistsClosedTourSeq G := by
  let c : Fin (Fintype.card B) → B := fun i ↦ ⟨L[i.val]'(by omega), hmem _ (List.getElem_mem _)⟩
  have hinj : Function.Injective c := fun i j hij ↦
    Fin.ext (Fin.mk.inj ((@List.nodup_iff_injective_getElem _ L).mp hnodup
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) (congrArg Subtype.val hij)))
  have hbij : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨hinj, by simp⟩
  refine existsClosedTourSeq_iff.mpr ⟨c, isClosedTourSeq_iff.mpr ⟨⟨Set.range_eq_univ.mpr
    hbij.surjective, fun i hi ↦ hadj i (by omega)⟩, fun hpos ↦ ?_⟩⟩
  have hc1 : c ⟨Fintype.card B - 1, Nat.sub_lt (by omega) zero_lt_one⟩ =
      ⟨L[L.length - 1]'(Nat.sub_lt (by omega) zero_lt_one), hmem _ (List.getElem_mem _)⟩ :=
    Subtype.ext (by simp [c, hlen])
  have hc0 : c ⟨0, by omega⟩ = ⟨L[0]'(by omega), hmem _ (List.getElem_mem _)⟩ := rfl
  rw [hc1, hc0]; exact hwrap (by omega)

/-- Specialization of `existsClosedTourSeq_board_of_list` to `rectBoard m n`. -/
theorem existsClosedTourSeq_rectBoard_of_list {m n : ℕ} {G : SimpleGraph (rectBoard m n)}
    {L : List (ℤ × ℤ)} (hlen : L.length = m * n) (hnodup : L.Nodup)
    (hmem : ∀ z ∈ L, z ∈ rectBoard m n)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length),
      G.Adj ⟨L[i]'(by omega), hmem _ (List.getElem_mem _)⟩
        ⟨L[i + 1]'hi, hmem _ (List.getElem_mem _)⟩)
    (hwrap : ∀ hpos : 0 < L.length,
      G.Adj ⟨L[L.length - 1]'(Nat.sub_lt hpos zero_lt_one), hmem _ (List.getElem_mem _)⟩
        ⟨L[0]'hpos, hmem _ (List.getElem_mem _)⟩) :
    ExistsClosedTourSeq G :=
  existsClosedTourSeq_board_of_list (hlen.trans (card_rectBoard m n).symm) hnodup hmem hadj hwrap

/-- Any list passing `isValidClosedAdjList adj n L = true` for a sound adjacency checker `adj`
certifies `ExistsClosedTourSeq G` on `squareBoard n`. -/
theorem existsClosedTourSeq_of_isValidClosedAdjList {n : ℕ} {adj : ℤ × ℤ → ℤ × ℤ → Bool}
    {G : SimpleGraph (squareBoard n)}
    (hG : ∀ u v : squareBoard n, adj u.1 v.1 = true → G.Adj u v) {L : List (ℤ × ℤ)}
    (hvalid : isValidClosedAdjList adj n L = true) : ExistsClosedTourSeq G := by
  obtain ⟨hlen, hnodup, hmem, hzip⟩ := isValidClosedAdjList_eq_true.mp hvalid
  have hcard : L.length = Fintype.card (squareBoard n) := by rw [card_squareBoard, sq]; exact hlen
  refine existsClosedTourSeq_board_of_list hcard hnodup hmem ?_ ?_
  · intro i hi
    have hiz : i < (L.zip (L.rotate 1)).length := by
      rw [List.length_zip, List.length_rotate, min_self]; omega
    have hmem_zip : (L[i]'(by omega), L[i + 1]'hi) ∈ L.zip (L.rotate 1) := by
      have hp := List.getElem_mem hiz
      rw [List.getElem_zip, List.getElem_rotate] at hp
      simpa [Nat.mod_eq_of_lt hi] using hp
    exact hG _ _ (hzip _ hmem_zip)
  · intro hpos
    have hiz : L.length - 1 < (L.zip (L.rotate 1)).length := by
      rw [List.length_zip, List.length_rotate, min_self]; omega
    have hmem_zip :
        (L[L.length - 1]'(Nat.sub_lt hpos zero_lt_one), L[0]'hpos) ∈ L.zip (L.rotate 1) := by
      have hp := List.getElem_mem hiz
      rw [List.getElem_zip, List.getElem_rotate] at hp
      have hmod : ((L.length - 1 + 1) % L.length) = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      simpa [hmod] using hp
    exact hG _ _ (hzip _ hmem_zip)

/-- Any list passing `isValidClosedPrinceList k n L = true` yields a closed `k`-prince tour on
`squareBoard n`. -/
theorem existsClosedTourSeq_princeGraph_of_list {k n : ℕ} {L : List (ℤ × ℤ)}
    (hvalid : isValidClosedPrinceList k n L = true) :
    ExistsClosedTourSeq (princeGraph k (squareBoard n)) :=
  existsClosedTourSeq_of_isValidClosedAdjList
    (fun _ _ h ↦ princeGraph_adj.mpr (princeAdjBool_eq_true.mp h)) hvalid

/-- Any list passing `isValidClosedKnightList n L = true` yields a closed knight tour on
`squareBoard n`. -/
theorem existsClosedTourSeq_knightGraph_of_list {n : ℕ} {L : List (ℤ × ℤ)}
    (hvalid : isValidClosedKnightList n L = true) :
    ExistsClosedTourSeq (knightGraph (squareBoard n)) :=
  existsClosedTourSeq_of_isValidClosedAdjList
    (fun _ _ h ↦ knightGraph_adj.mpr (knightAdjBool_eq_true.mp h)) hvalid

end ListValidators

/-! ### General obstructions to open and closed tours -/

section Obstructions

private lemma isOpenTourSeq_reachable_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) :
    ∀ (i : ℕ) (hi : i < Fintype.card V), G.Reachable (c ⟨0, by omega⟩) (c ⟨i, hi⟩)
  | 0, _ => SimpleGraph.Reachable.refl _
  | i + 1, hi => (isOpenTourSeq_reachable_zero hc i (by omega)).trans (hc.adj hi).reachable

/-- Every pair of vertices in a graph admitting an open tour sequence is mutually reachable. -/
theorem IsOpenTourSeq.reachable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Fin (Fintype.card V) → V} (hc : IsOpenTourSeq G c) (u v : V) : G.Reachable u v := by
  obtain ⟨⟨i, hi⟩, rfl⟩ := hc.surjective u
  obtain ⟨⟨j, hj⟩, rfl⟩ := hc.surjective v
  exact (isOpenTourSeq_reachable_zero hc i hi).symm.trans (isOpenTourSeq_reachable_zero hc j hj)

/-- Every nonempty graph admitting an open tour sequence is connected. -/
theorem ExistsOpenTourSeq.connected {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (h : ExistsOpenTourSeq G) : G.Connected :=
  ⟨let ⟨_, hc⟩ := existsOpenTourSeq_iff.mp h; hc.reachable⟩

/-- A finite graph with at least `2` vertices and an isolated vertex admits no open tour
sequence. -/
theorem not_existsOpenTourSeq_of_isolated {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w) :
    ¬ ExistsOpenTourSeq G := by
  rintro ⟨c, hc⟩; obtain ⟨v, hv⟩ := hiso
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v; obtain ⟨p⟩ := hc.reachable v w
  cases p with
  | nil => exact hw rfl
  | cons hadj _ => exact hv _ hadj

/-- A finite graph with at least `2` vertices and an isolated vertex admits no closed tour
sequence. -/
theorem not_existsClosedTourSeq_of_isolated {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) (hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w) :
    ¬ ExistsClosedTourSeq G :=
  fun h ↦ not_existsOpenTourSeq_of_isolated hcard hiso
    (existsOpenTourSeq_of_existsClosedTourSeq h)

/-- No `1`-vertex simple graph admits a closed tour sequence (looplessness). -/
theorem not_existsClosedTourSeq_of_card_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 1) : ¬ ExistsClosedTourSeq G := by
  rintro ⟨c, hc⟩
  have hadj := hc.adj_last_zero (by omega)
  have hidx : (⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin (Fintype.card V)) =
      ⟨0, by omega⟩ := Fin.ext (by omega)
  rw [hidx] at hadj; exact G.loopless.irrefl _ hadj

/-- An edgeless graph on at least `2` vertices admits no open tour sequence. -/
theorem not_existsOpenTourSeq_bot {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    ¬ ExistsOpenTourSeq (⊥ : SimpleGraph V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact not_existsOpenTourSeq_of_isolated hcard ⟨Classical.arbitrary V, fun _ h ↦ h⟩

/-- An edgeless graph on at least `2` vertices admits no closed tour sequence. -/
theorem not_existsClosedTourSeq_bot {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    ¬ ExistsClosedTourSeq (⊥ : SimpleGraph V) :=
  fun h ↦ not_existsOpenTourSeq_bot hcard (existsOpenTourSeq_of_existsClosedTourSeq h)

/-- For even `k` on a nonempty rectangular board with at least `2` cells, there is no open
`k`-prince tour. -/
theorem not_existsOpenTourSeq_princeGraph_of_even {m n k : ℕ} (hk : Even k) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : 2 ≤ m * n) :
    ¬ ExistsOpenTourSeq (princeGraph k (rectBoard m n)) := by
  intro h
  have : Nonempty (rectBoard m n) := ⟨⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩⟩
  have hconn := h.connected
  have h2 : 2 ≤ m ∨ 2 ≤ n := by
    by_contra hnot
    have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    subst hm1 hn1; omega
  rcases h2 with hm2 | hn2
  · exact not_connected_princeGraph_of_even hk
      ⟨⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩,
        ⟨(2, 1), by rw [mem_rectBoard_iff]; omega⟩, by dsimp; omega⟩ hconn
  · exact not_connected_princeGraph_of_even hk
      ⟨⟨(1, 1), by rw [mem_rectBoard_iff]; omega⟩,
        ⟨(1, 2), by rw [mem_rectBoard_iff]; omega⟩, by dsimp; omega⟩ hconn

/-- For even `k` on a nonempty rectangular board with at least `2` cells, there is no closed
`k`-prince tour. -/
theorem not_existsClosedTourSeq_princeGraph_of_even {m n k : ℕ} (hk : Even k) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : 2 ≤ m * n) :
    ¬ ExistsClosedTourSeq (princeGraph k (rectBoard m n)) :=
  fun h ↦ not_existsOpenTourSeq_princeGraph_of_even hk hm hn hmn
    (existsOpenTourSeq_of_existsClosedTourSeq h)

/-- For even `k` and `2 ≤ n`, `princeGraph k (squareBoard n)` admits no open tour sequence. -/
theorem not_existsOpenTourSeq_princeGraph_squareBoard_of_even {n k : ℕ} (hk : Even k)
    (hn : 2 ≤ n) : ¬ ExistsOpenTourSeq (princeGraph k (squareBoard n)) :=
  not_existsOpenTourSeq_princeGraph_of_even hk (by omega) (by omega) (by nlinarith)

/-- For even `k` and `2 ≤ n`, `princeGraph k (squareBoard n)` admits no closed tour sequence. -/
theorem not_existsClosedTourSeq_princeGraph_squareBoard_of_even {n k : ℕ} (hk : Even k)
    (hn : 2 ≤ n) : ¬ ExistsClosedTourSeq (princeGraph k (squareBoard n)) :=
  fun h ↦ not_existsOpenTourSeq_princeGraph_squareBoard_of_even hk hn
    (existsOpenTourSeq_of_existsClosedTourSeq h)

/-- On the `1 × 1` board, there is no closed `k`-prince tour for any `k`. -/
theorem not_existsClosedTourSeq_princeGraph_one_one (k : ℕ) :
    ¬ ExistsClosedTourSeq (princeGraph k (squareBoard 1)) :=
  not_existsClosedTourSeq_of_card_eq_one (card_squareBoard 1)

/-- For `2 ≤ n`, the `0`-prince graph on `squareBoard n` admits no open tour sequence. -/
theorem not_existsOpenTourSeq_princeGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    ¬ ExistsOpenTourSeq (princeGraph 0 (squareBoard n)) := by
  rw [princeGraph_zero]; exact not_existsOpenTourSeq_bot (by rw [card_squareBoard, sq]; nlinarith)

/-- For `2 ≤ n`, the `0`-prince graph on `squareBoard n` admits no closed tour sequence. -/
theorem not_existsClosedTourSeq_princeGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    ¬ ExistsClosedTourSeq (princeGraph 0 (squareBoard n)) :=
  fun h ↦ not_existsOpenTourSeq_princeGraph_zero hn (existsOpenTourSeq_of_existsClosedTourSeq h)

/-- If `2 ≤ n` and `2 * (n / 2) < k`, the central cell `((n + 1) / 2, (n + 1) / 2)` is isolated in
`princeGraph k (squareBoard n)`, so no open `k`-prince tour exists. -/
theorem not_existsOpenTourSeq_princeGraph_of_large {n k : ℕ} (hn : 2 ≤ n)
    (hk : 2 * (n / 2) < k) : ¬ ExistsOpenTourSeq (princeGraph k (squareBoard n)) := by
  have hcard : 2 ≤ Fintype.card (squareBoard n) := by rw [card_squareBoard, sq]; nlinarith
  refine not_existsOpenTourSeq_of_isolated hcard
    ⟨⟨((((n + 1) / 2 : ℕ) : ℤ), (((n + 1) / 2 : ℕ) : ℤ)), by rw [mem_squareBoard_iff]; omega⟩,
      fun w hadj ↦ ?_⟩
  rw [princeGraph_adj, princeAdj_def] at hadj
  have hw := mem_squareBoard_iff.mp w.2
  have h1 := Nat.div_add_mod n 2
  have h2 := Nat.div_add_mod (n + 1) 2
  dsimp only at hadj
  rcases abs_cases ((((n + 1) / 2 : ℕ) : ℤ) - w.1.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases ((((n + 1) / 2 : ℕ) : ℤ) - w.1.2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    omega

/-- If `1 ≤ n` and `2 * (n / 2) < k`, no closed `k`-prince tour exists on `squareBoard n`. -/
theorem not_existsClosedTourSeq_princeGraph_of_large {n k : ℕ} (hn : 1 ≤ n)
    (hk : 2 * (n / 2) < k) : ¬ ExistsClosedTourSeq (princeGraph k (squareBoard n)) := by
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · exact not_existsClosedTourSeq_princeGraph_one_one k
  · exact fun h ↦ not_existsOpenTourSeq_princeGraph_of_large hn2 hk
      (existsOpenTourSeq_of_existsClosedTourSeq h)

/-- On the `8 × 8` chessboard, no open `k`-prince tour exists for any `k > 7`. -/
theorem not_existsOpenTourSeq_princeGraph_eight_of_gt_seven {k : ℕ} (hk : 7 < k) :
    ¬ ExistsOpenTourSeq (princeGraph k (squareBoard 8)) := by
  rcases (by omega : k = 8 ∨ 9 ≤ k) with rfl | hk9
  · exact not_existsOpenTourSeq_princeGraph_squareBoard_of_even (by decide) (by omega)
  · exact not_existsOpenTourSeq_princeGraph_of_large (by omega) (by omega)

/-- On the `8 × 8` chessboard, no closed `k`-prince tour exists for any `k > 7`. -/
theorem not_existsClosedTourSeq_princeGraph_eight_of_gt_seven {k : ℕ} (hk : 7 < k) :
    ¬ ExistsClosedTourSeq (princeGraph k (squareBoard 8)) :=
  fun h ↦ not_existsOpenTourSeq_princeGraph_eight_of_gt_seven hk
    (existsOpenTourSeq_of_existsClosedTourSeq h)

end Obstructions

/-! ### Explicit $1$-prince closed tour on `squareBoard (2 * n)` -/

section OnePrinceTour

private def snakeCoord (n idx : ℕ) : ℤ × ℤ :=
  let w := 2 * n
  if idx < w then ((idx : ℤ) + 1, 1)
  else
    let t := idx - w
    let q := t / (w - 1)
    let s := t % (w - 1)
    ((w : ℤ) - q, if q % 2 = 0 then (s : ℤ) + 2 else (w : ℤ) - s)

private lemma snake_div_lt {n idx : ℕ} (hn : 1 ≤ n) (hidx : idx < (2 * n) * (2 * n)) :
    (idx - 2 * n) / (2 * n - 1) < 2 * n :=
  Nat.div_lt_of_lt_mul (by
    have hlt : 2 * n < (2 * n) * (2 * n) := by nlinarith
    have hmul : (2 * n - 1) * (2 * n) = (2 * n) * (2 * n) - 2 * n := by
      rw [Nat.mul_sub_right_distrib, one_mul]
    omega)

private lemma snakeCoord_mem {n idx : ℕ} (hn : 1 ≤ n) (hidx : idx < (2 * n) * (2 * n)) :
    snakeCoord n idx ∈ squareBoard (2 * n) := by
  rw [mem_squareBoard_iff]
  dsimp only [snakeCoord]
  by_cases hlt : idx < 2 * n
  · simp only [hlt, ↓reduceIte]; omega
  · have hq : (idx - 2 * n) / (2 * n - 1) < 2 * n := snake_div_lt hn hidx
    have hs : (idx - 2 * n) % (2 * n - 1) < 2 * n - 1 := Nat.mod_lt _ (by omega)
    generalize (idx - 2 * n) / (2 * n - 1) = q at hq ⊢
    generalize (idx - 2 * n) % (2 * n - 1) = s at hs ⊢
    simp only [hlt, ↓reduceIte]
    split_ifs <;> omega

private lemma snakeCoord_injOn {n : ℕ} (hn : 1 ≤ n) {i j : ℕ}
    (heq : snakeCoord n i = snakeCoord n j) : i = j := by
  have hs_lt : ∀ k : ℕ, (k - 2 * n) % (2 * n - 1) < 2 * n - 1 :=
    fun _ ↦ Nat.mod_lt _ (by omega)
  by_cases hiw : i < 2 * n <;> by_cases hjw : j < 2 * n
  · dsimp only [snakeCoord] at heq; simp only [hiw, hjw, ↓reduceIte] at heq
    have := Prod.mk.inj heq; omega
  · exfalso
    have hsj := hs_lt j
    dsimp only [snakeCoord] at heq; simp only [hiw, hjw, ↓reduceIte] at heq
    have h2 := (Prod.mk.inj heq).2
    generalize (j - 2 * n) % (2 * n - 1) = sj at hsj h2
    split_ifs at h2 <;> omega
  · exfalso
    have hsi := hs_lt i
    dsimp only [snakeCoord] at heq; simp only [hiw, hjw, ↓reduceIte] at heq
    have h2 := (Prod.mk.inj heq).2
    generalize (i - 2 * n) % (2 * n - 1) = si at hsi h2
    split_ifs at h2 <;> omega
  · dsimp only [snakeCoord] at heq; simp only [hiw, hjw, ↓reduceIte] at heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hqeq : (i - 2 * n) / (2 * n - 1) = (j - 2 * n) / (2 * n - 1) := by omega
    rw [hqeq] at h2
    have hseq : (i - 2 * n) % (2 * n - 1) = (j - 2 * n) % (2 * n - 1) := by
      split_ifs at h2 <;> omega
    have hti := Nat.div_add_mod (i - 2 * n) (2 * n - 1)
    have htj := Nat.div_add_mod (j - 2 * n) (2 * n - 1)
    have hteq : i - 2 * n = j - 2 * n := by rw [← hti, ← htj, hqeq, hseq]
    omega

private lemma snakeCoord_adj_succ {n : ℕ} (hn : 1 ≤ n) {i : ℕ}
    (hi : i + 1 < (2 * n) * (2 * n)) : princeAdj 1 (snakeCoord n i) (snakeCoord n (i + 1)) := by
  rw [princeAdj_iff_of_pos Nat.one_pos]
  by_cases hi1 : i + 1 < 2 * n
  · have hiw : i < 2 * n := by omega
    dsimp only [snakeCoord]; simp only [hiw, hi1, ↓reduceIte]
    rw [Nat.cast_add, Nat.cast_one]; simp
  · by_cases hiw : i < 2 * n
    · have hi_eq : i = 2 * n - 1 := by omega
      subst hi_eq
      have hsucc : 2 * n - 1 + 1 = 2 * n := by omega
      dsimp only [snakeCoord]
      simp only [hiw, hsucc, lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_div, Nat.zero_mod]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      norm_num
    · have hd : 0 < 2 * n - 1 := by omega
      dsimp only [snakeCoord]
      simp only [hiw, show ¬ i + 1 < 2 * n by omega, ↓reduceIte]
      rw [show i + 1 - 2 * n = (i - 2 * n) + 1 by omega]
      set t := i - 2 * n with ht
      set q := t / (2 * n - 1) with hq
      set s := t % (2 * n - 1) with hs_def
      have hs : s < 2 * n - 1 := Nat.mod_lt t hd
      have hdm : s + (2 * n - 1) * q = t := by
        rw [hq, hs_def, Nat.add_comm]; exact Nat.div_add_mod t (2 * n - 1)
      by_cases hs1 : s + 1 < 2 * n - 1
      · have hdm1 : (t + 1) / (2 * n - 1) = q ∧ (t + 1) % (2 * n - 1) = s + 1 :=
          (Nat.div_mod_unique hd).mpr ⟨by omega, hs1⟩
        rw [hdm1.1, hdm1.2]
        split_ifs <;> push_cast <;> simp only [sub_self, abs_zero, zero_add]
        · rw [show ((s : ℤ) + 2) - ((s : ℤ) + 1 + 2) = -1 by ring]; norm_num
        · rw [show (2 * (n : ℤ) - s) - (2 * (n : ℤ) - (s + 1)) = 1 by ring]; norm_num
      · have hs_eq : s + 1 = 2 * n - 1 := by omega
        have hdm2 : (t + 1) / (2 * n - 1) = q + 1 ∧ (t + 1) % (2 * n - 1) = 0 :=
          (Nat.div_mod_unique hd).mpr ⟨by rw [Nat.mul_add, mul_one]; omega, hd⟩
        rw [hdm2.1, hdm2.2]
        have hrow : (2 * (n : ℤ) - q) - (2 * (n : ℤ) - ((q + 1 : ℕ) : ℤ)) = 1 := by
          push_cast; ring
        have hs_cast : (s : ℤ) = 2 * n - 2 := by omega
        split_ifs with hp1 hp2 hp2
        · exfalso; omega
        · rw [Nat.cast_mul, Nat.cast_ofNat, hrow, hs_cast, Nat.cast_zero,
            show (2 * (n : ℤ) - 2 + 2) - (2 * (n : ℤ) - 0) = 0 by ring]
          norm_num
        · rw [Nat.cast_mul, Nat.cast_ofNat, hrow, hs_cast, Nat.cast_zero,
            show (2 * (n : ℤ) - (2 * (n : ℤ) - 2)) - (0 + 2) = 0 by ring]
          norm_num
        · exfalso; omega

private lemma snakeCoord_adj_last_zero {n : ℕ} (hn : 1 ≤ n) :
    princeAdj 1 (snakeCoord n ((2 * n) * (2 * n) - 1)) (snakeCoord n 0) := by
  rw [princeAdj_iff_of_pos Nat.one_pos]
  have hd : 0 < 2 * n - 1 := by omega
  have h1 : 1 ≤ 2 * n := by omega
  have h2 : 2 ≤ 2 * n := by omega
  have h3 : 1 ≤ (2 * n) * (2 * n) := by nlinarith
  have h4 : 2 * n + 1 ≤ (2 * n) * (2 * n) := by nlinarith
  have h5 : 2 * n ≤ (2 * n) * (2 * n) - 1 := by omega
  have hid : (2 * n - 2) + (2 * n - 1) * (2 * n - 1) = (2 * n) * (2 * n) - 1 - 2 * n := by
    zify [h1, h2, h3, h5]; ring
  have hdm : ((2 * n) * (2 * n) - 1 - 2 * n) / (2 * n - 1) = 2 * n - 1 ∧
      ((2 * n) * (2 * n) - 1 - 2 * n) % (2 * n - 1) = 2 * n - 2 :=
    (Nat.div_mod_unique hd).mpr ⟨hid, by omega⟩
  have hpar : (2 * n - 1) % 2 = 1 := by omega
  dsimp only [snakeCoord]
  simp only [show ¬ (2 * n) * (2 * n) - 1 < 2 * n by omega, show (0 : ℕ) < 2 * n by omega,
    ↓reduceIte, hdm.1, hdm.2, hpar, one_ne_zero]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  norm_num

/-- For every `n ≥ 1`, the `1`-prince graph on `squareBoard (2 * n)` admits a closed tour
sequence. -/
theorem existsClosedTourSeq_onePrince_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ExistsClosedTourSeq (princeGraph 1 (squareBoard (2 * n))) := by
  have hcard : Fintype.card (squareBoard (2 * n)) = (2 * n) * (2 * n) := by
    rw [card_squareBoard, sq]
  let c : Fin (Fintype.card (squareBoard (2 * n))) → squareBoard (2 * n) :=
    fun i ↦ ⟨snakeCoord n i.val, snakeCoord_mem hn (hcard ▸ i.isLt)⟩
  have hinj : Function.Injective c := fun i j hij ↦
    Fin.ext (snakeCoord_injOn hn (congrArg Subtype.val hij))
  have hbij : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨hinj, by simp⟩
  refine existsClosedTourSeq_iff.mpr ⟨c, isClosedTourSeq_iff.mpr ⟨⟨Set.range_eq_univ.mpr
    hbij.surjective, fun i hi ↦ princeGraph_adj.mpr (snakeCoord_adj_succ hn (hcard ▸ hi))⟩,
    fun hpos ↦ ?_⟩⟩
  have hlast : Fintype.card (squareBoard (2 * n)) - 1 = (2 * n) * (2 * n) - 1 := by rw [hcard]
  rw [princeGraph_adj]; dsimp only [c]; rw [hlast]; exact snakeCoord_adj_last_zero hn

/-- For every `n ≥ 1`, the `1`-prince graph on `squareBoard (2 * n)` is Hamiltonian. -/
theorem isHamiltonian_onePrince_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (princeGraph 1 (squareBoard (2 * n))).IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card (squareBoard (2 * n)) := by rw [card_squareBoard, sq]; nlinarith
  exact (existsClosedTourSeq_iff_isHamiltonian hcard).mp
    (existsClosedTourSeq_onePrince_two_mul hn)

end OnePrinceTour

end Papers.arxiv_2307_16868
