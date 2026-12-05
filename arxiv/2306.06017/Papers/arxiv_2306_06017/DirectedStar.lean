module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Elise Dettling, Darren B. Parker, "The
   Lights Out Game on Directed Graphs", arXiv:2306.06017, https://arxiv.org/abs/2306.06017v1, DOI:
   https://doi.org/10.2140/involve.2026.19.33. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06017.PrefixToggling

/-!
# Directed-Star Digraphs, Lower-Triangular Row Reduction, and Feedback Intervals

This module formalizes the directed-star definitions, lower-triangular all-ones row reduction,
feedback-interval definitions, and non-tournament star counterexample from Section 5 of T. Elise
Dettling and Darren B. Parker, *The Lights Out Game on Directed
Graphs* (`arXiv:2306.06017v1`), verified under standard Lean axioms inside
`namespace Papers.arxiv_2306_06017`:

1. **Directed-star digraphs**:
   `IsDirectedStarOf` and `IsDirectedStar` characterizing digraphs isomorphic to an
   `(s, t)`-directed star on `Unit ⊕ Fin s ⊕ Fin t`, together with orientation
   (`IsDirectedStar.isOriented`), looplessness (`IsDirectedStar.isLoopless`), isomorphism
   invariance (`isDirectedStarOf_iff_of_iso`, `isDirectedStar_iff_of_iso`), and arc-set
   nonemptiness (`nonempty_of_isDirectedStar_arcInduced`).
2. **Lower-triangular all-ones matrix and upward adjacent row reduction**:
   `lowerOnesMatrix` defining the `n × n` lower-triangular matrix `L_n` of `1`'s, the upward
   adjacent row-subtraction procedure `rowReduceAdjacentUpAux` and `rowReduceAdjacentUp`,
   determinant preservation `det_rowReduceAdjacentUp`, reduction to the identity
   `rowReduceAdjacentUp_lowerOnesMatrix`, and `det_lowerOnesMatrix` (`det(L_n) = 1`).
3. **Feedback intervals and interval count**:
   `IsHeadFeedbackInterval`, `IsTailFeedbackInterval`, `IsFeedbackInterval`, and
   `feedbackIntervalCount` counting maximal contiguous runs of head or tail feedback vertices along
   a vertex ordering `σ`.
4. **Strongly connected non-tournament counterexample on `Fin 4`**:
   `errataThmFiveFourDigraph` (the directed $4$-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`),
   `errata_thm_five_four_counterexample`, and
   `not_forall_isStronglyConnected_isAlwaysWinnable_iff_gcd_eq_one`, refuting the literal
   non-tournament wording of the directed-star winnability claim.

## Main declarations

- `Papers.arxiv_2306_06017.IsDirectedStarOf`, `Papers.arxiv_2306_06017.IsDirectedStar`,
  `Papers.arxiv_2306_06017.IsDirectedStarOf.isDirectedStar`,
  `Papers.arxiv_2306_06017.IsDirectedStar.isOriented`,
  `Papers.arxiv_2306_06017.IsDirectedStar.isLoopless`,
  `Papers.arxiv_2306_06017.isDirectedStarOf_iff_of_iso`,
  `Papers.arxiv_2306_06017.isDirectedStar_iff_of_iso`,
  `Papers.arxiv_2306_06017.nonempty_of_isDirectedStar_arcInduced`
- `Papers.arxiv_2306_06017.lowerOnesMatrix`,
  `Papers.arxiv_2306_06017.rowReduceAdjacentUpAux`,
  `Papers.arxiv_2306_06017.rowReduceAdjacentUp`,
  `Papers.arxiv_2306_06017.det_rowReduceAdjacentUp`,
  `Papers.arxiv_2306_06017.rowReduceAdjacentUp_lowerOnesMatrix`,
  `Papers.arxiv_2306_06017.det_lowerOnesMatrix`
- `Papers.arxiv_2306_06017.IsHeadFeedbackInterval`,
  `Papers.arxiv_2306_06017.IsTailFeedbackInterval`,
  `Papers.arxiv_2306_06017.IsFeedbackInterval`,
  `Papers.arxiv_2306_06017.feedbackIntervalCount`
- `Papers.arxiv_2306_06017.errataThmFiveFourDigraph`,
  `Papers.arxiv_2306_06017.errata_thm_five_four_counterexample`,
  `Papers.arxiv_2306_06017.not_forall_isStronglyConnected_isAlwaysWinnable_iff_gcd_eq_one`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 5, Definition (`line 227`): `IsDirectedStarOf`, `IsDirectedStar`.
  - Section 5, Lemma 5.3 (`\label{lowertriangular}`, `lines 328–339`): `lowerOnesMatrix`,
    `rowReduceAdjacentUpAux`, `rowReduceAdjacentUp`, `det_rowReduceAdjacentUp`,
    `rowReduceAdjacentUp_lowerOnesMatrix`, `det_lowerOnesMatrix`.
  - Section 5, Definition (`lines 343–347`): `IsHeadFeedbackInterval`, `IsTailFeedbackInterval`,
    `IsFeedbackInterval`, `feedbackIntervalCount`.

## Formalization Notes

1. **Theorem 5.4 (`Dettling-Parker_arXiv.tex`, lines 351–353, `arXiv:2306.06017v1`) tournament
   hypothesis omission**:
   Line 351 states "Let $D$ be a strongly connected digraph" rather than "Let $D$ be a strongly
   connected tournament", even though Section 5 studies strongly connected tournaments and line 358
   uses tournament adjacency ("the vertices in $H_1$ dominate every vertex after $H_1$ besides
   $v$"). On the directed $4$-cycle `errataThmFiveFourDigraph` (`0 → 1 → 2 → 3 → 0` on `Fin 4`),
   `errata_thm_five_four_counterexample` shows that `D` is strongly connected, oriented, and
   loopless with minimum feedback arc set `S = {(3, 0)}` inducing a `(1, 0)`-directed star and
   `m = 2` feedback intervals, and `Nat.gcd 3 2 = 1`, yet `D` fails to be `3`-Always Winnable.
   The sharp tournament characterization in `Papers/arxiv_2306_06017/StarTournament.lean` restores
   `D.IsTournament`.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function Relation
open scoped Matrix

/-! ### 1. Directed-Star Digraphs -/

section DirectedStar
variable {V W : Type*}

/-- A digraph `D` on `V` is an `(s, t)`-directed star (`IsDirectedStarOf D s t`) if `V` is
bijectively parametrized by `Unit ⊕ Fin s ⊕ Fin t` with central vertex `Sum.inl ()`, `s` in-leaves
`Sum.inr (Sum.inl i)`, and `t` out-leaves `Sum.inr (Sum.inr j)` so that the arcs of `D` are
precisely `(in-leaf, center)` and `(center, out-leaf)`. -/
def IsDirectedStarOf (D : Digraph V) (s t : ℕ) : Prop :=
  ∃ e : Unit ⊕ Fin s ⊕ Fin t ≃ V,
    ∀ a b : Unit ⊕ Fin s ⊕ Fin t,
      D.Adj (e a) (e b) ↔
        ((∃ i : Fin s, a = Sum.inr (Sum.inl i)) ∧ b = Sum.inl ()) ∨
          (a = Sum.inl () ∧ ∃ j : Fin t, b = Sum.inr (Sum.inr j))

/-- Definitional unfolding of `IsDirectedStarOf`. -/
lemma isDirectedStarOf_def (D : Digraph V) (s t : ℕ) :
    IsDirectedStarOf D s t =
      ∃ e : Unit ⊕ Fin s ⊕ Fin t ≃ V,
        ∀ a b : Unit ⊕ Fin s ⊕ Fin t,
          D.Adj (e a) (e b) ↔
            ((∃ i : Fin s, a = Sum.inr (Sum.inl i)) ∧ b = Sum.inl ()) ∨
              (a = Sum.inl () ∧ ∃ j : Fin t, b = Sum.inr (Sum.inr j)) := by rfl

@[grind =] theorem isDirectedStarOf_iff {D : Digraph V} {s t : ℕ} :
    IsDirectedStarOf D s t ↔
      ∃ e : Unit ⊕ Fin s ⊕ Fin t ≃ V,
        ∀ a b : Unit ⊕ Fin s ⊕ Fin t,
          D.Adj (e a) (e b) ↔
            ((∃ i : Fin s, a = Sum.inr (Sum.inl i)) ∧ b = Sum.inl ()) ∨
              (a = Sum.inl () ∧ ∃ j : Fin t, b = Sum.inr (Sum.inr j)) := by rfl

/-- A digraph `D` on `V` is a directed star (`IsDirectedStar D`) if it is an `(s, t)`-directed star
for some `s, t : ℕ`. -/
def IsDirectedStar (D : Digraph V) : Prop :=
  ∃ s t : ℕ, IsDirectedStarOf D s t

/-- Definitional unfolding of `IsDirectedStar`. -/
lemma isDirectedStar_def (D : Digraph V) :
    IsDirectedStar D = ∃ s t : ℕ, IsDirectedStarOf D s t := by rfl

@[grind =] theorem isDirectedStar_iff {D : Digraph V} :
    IsDirectedStar D ↔ ∃ s t : ℕ, IsDirectedStarOf D s t := by rfl

/-- An `(s, t)`-directed star is a directed star. -/
theorem IsDirectedStarOf.isDirectedStar {D : Digraph V} {s t : ℕ} (h : IsDirectedStarOf D s t) :
    IsDirectedStar D :=
  ⟨s, t, h⟩

/-- Every directed star is oriented (asymmetric). -/
theorem IsDirectedStar.isOriented {D : Digraph V} (h : IsDirectedStar D) :
    D.IsOriented := by
  rw [isOriented_iff]
  obtain ⟨s, t, hst⟩ := isDirectedStar_iff.mp h
  obtain ⟨e, he⟩ := isDirectedStarOf_iff.mp hst
  intro x y hxy hyx
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rcases (he a b).mp hxy with ⟨⟨i, rfl⟩, rfl⟩ | ⟨rfl, ⟨j, rfl⟩⟩ <;>
    rcases (he _ _).mp hyx with ⟨⟨_, h1⟩, h2⟩ | ⟨h1, ⟨_, h2⟩⟩
  · cases h1
  · cases h2
  · cases h1
  · cases h2

/-- Every directed star is loopless. -/
theorem IsDirectedStar.isLoopless {D : Digraph V} (h : IsDirectedStar D) :
    D.IsLoopless :=
  h.isOriented.isLoopless

private lemma isDirectedStarOf_imp_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {s t : ℕ} (h : IsDirectedStarOf D s t) : IsDirectedStarOf E s t := by
  obtain ⟨e, he⟩ := isDirectedStarOf_iff.mp h
  refine isDirectedStarOf_iff.mpr ⟨e.trans φ.toEquiv, fun a b ↦ ?_⟩
  simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  exact φ.map_rel_iff.trans (he a b)

/-- Digraph isomorphisms preserve and reflect `IsDirectedStarOf`. -/
theorem isDirectedStarOf_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (s t : ℕ) :
    IsDirectedStarOf D s t ↔ IsDirectedStarOf E s t :=
  ⟨isDirectedStarOf_imp_of_iso φ, isDirectedStarOf_imp_of_iso φ.symm⟩

/-- Digraph isomorphisms preserve and reflect `IsDirectedStar`. -/
theorem isDirectedStar_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsDirectedStar D ↔ IsDirectedStar E :=
  ⟨fun h ↦ let ⟨s, t, hst⟩ := isDirectedStar_iff.mp h
      isDirectedStar_iff.mpr ⟨s, t, (isDirectedStarOf_iff_of_iso φ s t).mp hst⟩,
    fun h ↦ let ⟨s, t, hst⟩ := isDirectedStar_iff.mp h
      isDirectedStar_iff.mpr ⟨s, t, (isDirectedStarOf_iff_of_iso φ s t).mpr hst⟩⟩

/-- If `arcInduced D S` is a directed star, then `S` is nonempty (since `Unit ⊕ Fin s ⊕ Fin t` has
a central vertex `.inl ()`, forcing `arcIncidentVerts S` and hence `S` to be nonempty). -/
theorem nonempty_of_isDirectedStar_arcInduced {D : Digraph V} {S : Set (V × V)}
    (h : IsDirectedStar (arcInduced D S)) : S.Nonempty := by
  obtain ⟨s, t, hst⟩ := isDirectedStar_iff.mp h
  obtain ⟨e, -⟩ := isDirectedStarOf_iff.mp hst
  rcases mem_arcIncidentVerts_iff.mp (e (.inl ())).2 with ⟨w, hleft | hright⟩
  · exact ⟨_, hleft⟩
  · exact ⟨_, hright⟩

end DirectedStar

/-! ### 2. Lower-Triangular All-Ones Matrix and Upward Adjacent Row Reduction -/

section LowerOnesMatrix

/-- The `n × n` lower-triangular all-ones matrix `L_n` over `R`, having entry `1` whenever `j ≤ i`
and `0` otherwise. -/
def lowerOnesMatrix (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦ if j ≤ i then 1 else 0

/-- Definitional unfolding of `lowerOnesMatrix`. -/
lemma lowerOnesMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    lowerOnesMatrix n R = Matrix.of fun i j : Fin n ↦ if j ≤ i then 1 else 0 := by rfl

@[simp] theorem lowerOnesMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    lowerOnesMatrix n R i j = if j ≤ i then 1 else 0 := by rfl

/-- Auxiliary downward-indexed recursion for upward adjacent row subtraction: starting at row
`k + 1` and working upwards to row `1`, subtract row `r - 1` from row `r`. -/
noncomputable def rowReduceAdjacentUpAux {n : ℕ} {m : Type*} {R : Type*} [Ring R] (k : ℕ)
    (A : Matrix (Fin n) m R) : Matrix (Fin n) m R :=
  match k with
  | 0 => A
  | k' + 1 =>
    if hk : k' + 1 < n then
      rowReduceAdjacentUpAux k' (addRowMultiple A ⟨k' + 1, hk⟩ ⟨k', by omega⟩ (-1 : R))
    else rowReduceAdjacentUpAux k' A

/-- Upward adjacent row-subtraction procedure starting from row `n - 1` and working upwards to row
`1`, subtracting row `r - 1` from row `r` for each `1 ≤ r < n`. -/
noncomputable def rowReduceAdjacentUp {n : ℕ} {m : Type*} {R : Type*} [Ring R]
    (A : Matrix (Fin n) m R) : Matrix (Fin n) m R :=
  rowReduceAdjacentUpAux (n - 1) A

/-- Definitional unfolding of `rowReduceAdjacentUp`. -/
lemma rowReduceAdjacentUp_def {n : ℕ} {m R : Type*} [Ring R] (A : Matrix (Fin n) m R) :
    rowReduceAdjacentUp A = rowReduceAdjacentUpAux (n - 1) A := by rfl

@[simp] theorem rowReduceAdjacentUpAux_zero {n : ℕ} {m R : Type*} [Ring R]
    (A : Matrix (Fin n) m R) :
    rowReduceAdjacentUpAux 0 A = A := by rfl

/-- Step unfolding of `rowReduceAdjacentUpAux` when `k + 1 < n`. -/
theorem rowReduceAdjacentUpAux_succ_of_lt {n : ℕ} {m R : Type*} [Ring R] {k : ℕ}
    (hk : k + 1 < n) (A : Matrix (Fin n) m R) :
    rowReduceAdjacentUpAux (k + 1) A =
      rowReduceAdjacentUpAux k (addRowMultiple A ⟨k + 1, hk⟩ ⟨k, by omega⟩ (-1 : R)) := by
  simp [rowReduceAdjacentUpAux, hk]

/-- Step unfolding of `rowReduceAdjacentUpAux` when `¬ (k + 1 < n)`. -/
theorem rowReduceAdjacentUpAux_succ_of_not_lt {n : ℕ} {m R : Type*} [Ring R] {k : ℕ}
    (hk : ¬ k + 1 < n) (A : Matrix (Fin n) m R) :
    rowReduceAdjacentUpAux (k + 1) A = rowReduceAdjacentUpAux k A := by
  simp [rowReduceAdjacentUpAux, hk]

/-- Determinant preservation for `rowReduceAdjacentUpAux`. -/
theorem det_rowReduceAdjacentUpAux {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    (rowReduceAdjacentUpAux k A).det = A.det := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k + 1 < n
    · rw [rowReduceAdjacentUpAux_succ_of_lt hk, ih, det_addRowMultiple]
      intro heq
      have hv : (⟨k + 1, hk⟩ : Fin n).1 = (⟨k, by omega⟩ : Fin n).1 := congrArg Fin.val heq
      dsimp only at hv; omega
    · rw [rowReduceAdjacentUpAux_succ_of_not_lt hk, ih]

/-- Subtracting each row from the row below it, working upwards from the bottom row, preserves the
determinant of any `n × n` matrix over a commutative ring. -/
theorem det_rowReduceAdjacentUp {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (rowReduceAdjacentUp A).det = A.det := by
  rw [rowReduceAdjacentUp_def, det_rowReduceAdjacentUpAux]

private lemma rowReduceAdjacentUpAux_apply {n : ℕ} {m R : Type*} [Ring R] (k : ℕ)
    (A : Matrix (Fin n) m R) (i : Fin n) (j : m) :
    rowReduceAdjacentUpAux k A i j =
      if (i : ℕ) = 0 ∨ k < (i : ℕ) then A i j
      else A i j - A ⟨(i : ℕ) - 1, by omega⟩ j := by
  induction k generalizing A with
  | zero =>
    have h0 : (i : ℕ) = 0 ∨ 0 < (i : ℕ) := Nat.eq_zero_or_pos i.1
    simp [h0]
  | succ k ih =>
    by_cases hk : k + 1 < n
    · rw [rowReduceAdjacentUpAux_succ_of_lt hk, ih]
      rcases lt_trichotomy (i : ℕ) (k + 1) with hlt | heq | hgt
      · have hne1 : i ≠ ⟨k + 1, hk⟩ := fun h ↦ by
          have hv : (i : ℕ) = (⟨k + 1, hk⟩ : Fin n).1 := congrArg Fin.val h
          dsimp only at hv; omega
        by_cases hi0 : (i : ℕ) = 0
        · simp [hi0, addRowMultiple_apply_of_ne _ hne1]
        · have hi_lt : ¬ k < (i : ℕ) := by omega
          have hi_succ : ¬ k + 1 < (i : ℕ) := by omega
          have hne2 : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
            have hv : (⟨(i : ℕ) - 1, by omega⟩ : Fin n).1 = (⟨k + 1, hk⟩ : Fin n).1 :=
              congrArg Fin.val h
            simp only at hv; omega
          simp [hi0, hi_lt, hi_succ, hne1, hne2]
      · have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hi_eq
        have hpred : (⟨(⟨k + 1, hk⟩ : Fin n).1 - 1, by simp; omega⟩ : Fin n) = ⟨k, by omega⟩ :=
          Fin.ext (by simp)
        have hL : (⟨k + 1, hk⟩ : Fin n).1 = 0 ∨ k < (⟨k + 1, hk⟩ : Fin n).1 := .inr (by simp)
        have hR : ¬ ((⟨k + 1, hk⟩ : Fin n).1 = 0 ∨ k + 1 < (⟨k + 1, hk⟩ : Fin n).1) := by simp
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hL).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hR h).elim),
          hpred, addRowMultiple_apply_same, neg_one_smul, sub_eq_add_neg, add_comm]
      · have hL : (i : ℕ) = 0 ∨ k < (i : ℕ) := .inr (by omega)
        have hR : (i : ℕ) = 0 ∨ k + 1 < (i : ℕ) := .inr hgt
        have hne : i ≠ ⟨k + 1, hk⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hL).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hR).elim),
          addRowMultiple_apply_of_ne _ hne]
    · rw [rowReduceAdjacentUpAux_succ_of_not_lt hk, ih]
      have hilt := i.isLt
      have hiff : ((i : ℕ) = 0 ∨ k < (i : ℕ)) ↔ ((i : ℕ) = 0 ∨ k + 1 < (i : ℕ)) := by omega
      simp only [hiff]

/-- Upward adjacent row subtraction reduces `lowerOnesMatrix n R` to the identity matrix `1`. -/
theorem rowReduceAdjacentUp_lowerOnesMatrix (n : ℕ) (R : Type*) [Ring R] :
    rowReduceAdjacentUp (lowerOnesMatrix n R) = 1 := by
  ext i j
  rw [rowReduceAdjacentUp_def, rowReduceAdjacentUpAux_apply]
  have hi_le : ¬ (n - 1 < (i : ℕ)) := by have := i.isLt; omega
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi_pos
  · simp only [hi0, true_or, ↓reduceIte, lowerOnesMatrix_apply, Matrix.one_apply]
    have hj_le : j ≤ i ↔ i = j := by rw [Fin.le_def, Fin.ext_iff, hi0]; omega
    simp [hj_le]
  · simp only [hi_pos, hi_le, or_self, ↓reduceIte, lowerOnesMatrix_apply, Matrix.one_apply]
    by_cases hji : (j : ℕ) ≤ (i : ℕ)
    · have hj_le_i : j ≤ i := hji
      rcases eq_or_ne i j with rfl | hij
      · have hnot : ¬ (i ≤ (⟨(i : ℕ) - 1, by omega⟩ : Fin n)) := by
          rw [Fin.le_def]; dsimp only; omega
        simp [hnot]
      · have hj_le_pred : j ≤ (⟨(i : ℕ) - 1, by omega⟩ : Fin n) := by
          rw [Fin.le_def]; dsimp only
          have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_iff.mpr hij
          omega
        simp [hj_le_i, hj_le_pred, hij]
    · have hnot1 : ¬ j ≤ i := hji
      have hnot2 : ¬ (j ≤ (⟨(i : ℕ) - 1, by omega⟩ : Fin n)) := by
        rw [Fin.le_def]; dsimp only; omega
      have hij : i ≠ j := fun h ↦ by subst h; exact hji le_rfl
      simp [hnot1, hnot2, hij]

/-- The determinant of the `n × n` lower-triangular all-ones matrix `L_n` over any commutative ring
`R` equals `1`. -/
theorem det_lowerOnesMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (lowerOnesMatrix n R).det = 1 := by
  rw [← det_rowReduceAdjacentUp (lowerOnesMatrix n R), rowReduceAdjacentUp_lowerOnesMatrix,
    Matrix.det_one]

end LowerOnesMatrix

/-! ### 3. Head and Tail Feedback Intervals -/

section FeedbackIntervals
variable {V : Type*} [Fintype V]

/-- A subset `I : Set V` is a head feedback interval of `(D, σ)` if `I` is a nonempty contiguous
block `{σ t | i ≤ t ∧ t ≤ j}` (`i ≤ j`) of head feedback vertices of `feedbackArcSetOf D σ`
bounded immediately before `i` and immediately after `j` (whenever such adjacent indices exist)
by non-head feedback vertices. -/
def IsHeadFeedbackInterval (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) (I : Set V) : Prop :=
  ∃ i j : Fin (Fintype.card V), i ≤ j ∧
    I = {w | ∃ t : Fin (Fintype.card V), i ≤ t ∧ t ≤ j ∧ σ t = w} ∧
    (∀ t : Fin (Fintype.card V), i ≤ t → t ≤ j →
      IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ t)) ∧
    (∀ k : Fin (Fintype.card V), (k : ℕ) + 1 = (i : ℕ) →
      ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ k)) ∧
    (∀ k : Fin (Fintype.card V), (j : ℕ) + 1 = (k : ℕ) →
      ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ k))

/-- Definitional unfolding of `IsHeadFeedbackInterval`. -/
lemma isHeadFeedbackInterval_def (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) (I : Set V) :
    IsHeadFeedbackInterval D σ I =
      (∃ i j : Fin (Fintype.card V), i ≤ j ∧
        I = {w | ∃ t : Fin (Fintype.card V), i ≤ t ∧ t ≤ j ∧ σ t = w} ∧
        (∀ t : Fin (Fintype.card V), i ≤ t → t ≤ j →
          IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ t)) ∧
        (∀ k : Fin (Fintype.card V), (k : ℕ) + 1 = (i : ℕ) →
          ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ k)) ∧
        (∀ k : Fin (Fintype.card V), (j : ℕ) + 1 = (k : ℕ) →
          ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ k))) := by rfl

@[grind =] theorem isHeadFeedbackInterval_iff {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {I : Set V} :
    IsHeadFeedbackInterval D σ I ↔
      ∃ i j : Fin (Fintype.card V), i ≤ j ∧
        I = {w | ∃ t : Fin (Fintype.card V), i ≤ t ∧ t ≤ j ∧ σ t = w} ∧
        (∀ t : Fin (Fintype.card V), i ≤ t → t ≤ j →
          IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ t)) ∧
        (∀ k : Fin (Fintype.card V), (k : ℕ) + 1 = (i : ℕ) →
          ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ k)) ∧
        (∀ k : Fin (Fintype.card V), (j : ℕ) + 1 = (k : ℕ) →
          ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ k)) := by rfl

/-- A subset `I : Set V` is a tail feedback interval of `(D, σ)` if `I` is a nonempty contiguous
block `{σ t | i ≤ t ∧ t ≤ j}` (`i ≤ j`) of tail feedback vertices of `feedbackArcSetOf D σ`
bounded immediately before `i` and immediately after `j` (whenever such adjacent indices exist)
by non-tail feedback vertices. -/
def IsTailFeedbackInterval (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) (I : Set V) : Prop :=
  ∃ i j : Fin (Fintype.card V), i ≤ j ∧
    I = {w | ∃ t : Fin (Fintype.card V), i ≤ t ∧ t ≤ j ∧ σ t = w} ∧
    (∀ t : Fin (Fintype.card V), i ≤ t → t ≤ j →
      IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ t)) ∧
    (∀ k : Fin (Fintype.card V), (k : ℕ) + 1 = (i : ℕ) →
      ¬ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ k)) ∧
    (∀ k : Fin (Fintype.card V), (j : ℕ) + 1 = (k : ℕ) →
      ¬ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ k))

/-- Definitional unfolding of `IsTailFeedbackInterval`. -/
lemma isTailFeedbackInterval_def (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) (I : Set V) :
    IsTailFeedbackInterval D σ I =
      (∃ i j : Fin (Fintype.card V), i ≤ j ∧
        I = {w | ∃ t : Fin (Fintype.card V), i ≤ t ∧ t ≤ j ∧ σ t = w} ∧
        (∀ t : Fin (Fintype.card V), i ≤ t → t ≤ j →
          IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ t)) ∧
        (∀ k : Fin (Fintype.card V), (k : ℕ) + 1 = (i : ℕ) →
          ¬ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ k)) ∧
        (∀ k : Fin (Fintype.card V), (j : ℕ) + 1 = (k : ℕ) →
          ¬ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ k))) := by rfl

@[grind =] theorem isTailFeedbackInterval_iff {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {I : Set V} :
    IsTailFeedbackInterval D σ I ↔
      ∃ i j : Fin (Fintype.card V), i ≤ j ∧
        I = {w | ∃ t : Fin (Fintype.card V), i ≤ t ∧ t ≤ j ∧ σ t = w} ∧
        (∀ t : Fin (Fintype.card V), i ≤ t → t ≤ j →
          IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ t)) ∧
        (∀ k : Fin (Fintype.card V), (k : ℕ) + 1 = (i : ℕ) →
          ¬ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ k)) ∧
        (∀ k : Fin (Fintype.card V), (j : ℕ) + 1 = (k : ℕ) →
          ¬ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ k)) := by rfl

/-- A subset `I : Set V` is a feedback interval of `(D, σ)` if it is either a head feedback
interval or a tail feedback interval (or both). -/
def IsFeedbackInterval (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) (I : Set V) : Prop :=
  IsHeadFeedbackInterval D σ I ∨ IsTailFeedbackInterval D σ I

/-- Definitional unfolding of `IsFeedbackInterval`. -/
lemma isFeedbackInterval_def (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) (I : Set V) :
    IsFeedbackInterval D σ I = (IsHeadFeedbackInterval D σ I ∨ IsTailFeedbackInterval D σ I) := by
  rfl

@[simp, grind =] theorem isFeedbackInterval_iff {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {I : Set V} :
    IsFeedbackInterval D σ I ↔ IsHeadFeedbackInterval D σ I ∨ IsTailFeedbackInterval D σ I := by
  rfl

/-- The number of feedback intervals of `D` with respect to the vertex ordering `σ`. -/
noncomputable def feedbackIntervalCount (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) : ℕ :=
  {I : Set V | IsFeedbackInterval D σ I}.ncard

/-- Definitional unfolding of `feedbackIntervalCount`. -/
lemma feedbackIntervalCount_def (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) :
    feedbackIntervalCount D σ = {I : Set V | IsFeedbackInterval D σ I}.ncard := by rfl

end FeedbackIntervals

/-! ### 4. Strongly Connected Non-Tournament Counterexample on `Fin 4` -/

section NonTournamentStarCounterexample

/-- The directed $4$-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`, serving as the strongly connected
non-tournament counterexample to the unqualified directed-star winnability characterization. -/
def errataThmFiveFourDigraph : Digraph (Fin 4) :=
  ofArcSet {(0, 1), (1, 2), (2, 3), (3, 0)}

/-- Definitional unfolding of `errataThmFiveFourDigraph`. -/
lemma errataThmFiveFourDigraph_def :
    errataThmFiveFourDigraph = ofArcSet {(0, 1), (1, 2), (2, 3), (3, 0)} := by rfl

@[simp, grind =] theorem errataThmFiveFourDigraph_adj (u v : Fin 4) :
    errataThmFiveFourDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) := by
  simp only [errataThmFiveFourDigraph_def, ofArcSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]

/-- Decidable adjacency instance for `errataThmFiveFourDigraph`. -/
instance instDecidableRelErrataThmFiveFourDigraphAdj :
    DecidableRel errataThmFiveFourDigraph.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
    (errataThmFiveFourDigraph_adj u v).symm

/-- `errataThmFiveFourDigraph` is loopless. -/
theorem isLoopless_errataThmFiveFourDigraph : errataThmFiveFourDigraph.IsLoopless := by
  rw [isLoopless_iff]; decide

/-- `errataThmFiveFourDigraph` is oriented (asymmetric). -/
theorem isOriented_errataThmFiveFourDigraph : errataThmFiveFourDigraph.IsOriented := by
  rw [isOriented_iff]; decide

/-- `errataThmFiveFourDigraph` is strongly connected. -/
theorem isStronglyConnected_errataThmFiveFourDigraph :
    errataThmFiveFourDigraph.IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  have h01 : ReflTransGen errataThmFiveFourDigraph.Adj 0 1 := .single (by decide)
  have h12 : ReflTransGen errataThmFiveFourDigraph.Adj 1 2 := .single (by decide)
  have h23 : ReflTransGen errataThmFiveFourDigraph.Adj 2 3 := .single (by decide)
  have h30 : ReflTransGen errataThmFiveFourDigraph.Adj 3 0 := .single (by decide)
  have h0v : ∀ v : Fin 4, ReflTransGen errataThmFiveFourDigraph.Adj 0 v := fun v ↦ by
    fin_cases v
    exacts [.refl, h01, h01.trans h12, (h01.trans h12).trans h23]
  have hu0 : ∀ u : Fin 4, ReflTransGen errataThmFiveFourDigraph.Adj u 0 := fun u ↦ by
    fin_cases u
    exacts [.refl, (h12.trans h23).trans h30, h23.trans h30, h30]
  exact fun u v ↦ (hu0 u).trans (h0v v)

/-- Counterexample on the strongly connected directed $4$-cycle `errataThmFiveFourDigraph`:
for `σ = finCongr (Fintype.card_fin 4)` and `S = {(3, 0)}`, `errataThmFiveFourDigraph` is loopless,
oriented, and strongly connected, `S` is a minimum feedback arc set whose arc-induced subdigraph is
a `(1, 0)`-directed star with `feedbackIntervalCount errataThmFiveFourDigraph σ = 2`, and
`Nat.gcd 3 2 = 1`, yet `errataThmFiveFourDigraph` is not `3`-Always Winnable. -/
theorem errata_thm_five_four_counterexample :
    let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
    let S : Set (Fin 4 × Fin 4) := {(3, 0)}
    errataThmFiveFourDigraph.IsLoopless ∧
      errataThmFiveFourDigraph.IsOriented ∧
      errataThmFiveFourDigraph.IsStronglyConnected ∧
      feedbackArcSetOf errataThmFiveFourDigraph σ = S ∧
      IsMinFeedbackArcSet errataThmFiveFourDigraph S ∧
      IsDirectedStarOf (arcInduced errataThmFiveFourDigraph S) 1 0 ∧
      IsDirectedStar (arcInduced errataThmFiveFourDigraph S) ∧
      feedbackIntervalCount errataThmFiveFourDigraph σ = 2 ∧
      2 ≤ 3 ∧
      Nat.gcd 3 2 = 1 ∧
      ¬ IsAlwaysWinnable errataThmFiveFourDigraph 3 := by
  dsimp only
  let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  let S : Set (Fin 4 × Fin 4) := {(3, 0)}
  have hfas : feedbackArcSetOf errataThmFiveFourDigraph σ = S := by
    ext ⟨u, v⟩
    rw [mem_feedbackArcSetOf_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    fin_cases u <;> fin_cases v <;> decide
  have hnacyc : ¬ errataThmFiveFourDigraph.IsAcyclic := by
    intro hacyc
    have h01 : TransGen errataThmFiveFourDigraph.Adj 0 1 := .single (by decide)
    have h12 : TransGen errataThmFiveFourDigraph.Adj 1 2 := .single (by decide)
    have h23 : TransGen errataThmFiveFourDigraph.Adj 2 3 := .single (by decide)
    have h30 : TransGen errataThmFiveFourDigraph.Adj 3 0 := .single (by decide)
    exact hacyc 0 (((h01.trans h12).trans h23).trans h30)
  have hmin : IsMinFeedbackArcSet errataThmFiveFourDigraph S := by
    rw [isMinFeedbackArcSet_iff, isFeedbackArcSet_iff]
    refine ⟨⟨σ, hfas⟩, fun τ ↦ ?_⟩
    rw [Set.ncard_singleton]
    exact one_le_ncard_feedbackArcSetOf_of_not_isAcyclic
      isLoopless_errataThmFiveFourDigraph hnacyc τ
  have hinc_mem : ∀ u : Fin 4, u ∈ arcIncidentVerts S ↔ u = 0 ∨ u = 3 := fun u ↦ by
    simp only [S, mem_arcIncidentVerts_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    fin_cases u <;> decide
  let e : Unit ⊕ Fin 1 ⊕ Fin 0 ≃ arcIncidentVerts S :=
    { toFun := fun x ↦ match x with
        | .inl () => ⟨0, (hinc_mem 0).mpr (.inl rfl)⟩
        | .inr (.inl _) => ⟨3, (hinc_mem 3).mpr (.inr rfl)⟩
        | .inr (.inr j) => j.elim0
      invFun := fun ⟨u, _⟩ ↦ if u = 0 then .inl () else .inr (.inl 0)
      left_inv := fun x ↦ match x with
        | .inl () => rfl
        | .inr (.inl 0) => rfl
        | .inr (.inr j) => j.elim0
      right_inv := fun ⟨u, hu⟩ ↦ by rcases (hinc_mem u).mp hu with rfl | rfl <;> rfl }
  have hstarOf : IsDirectedStarOf (arcInduced errataThmFiveFourDigraph S) 1 0 := by
    rw [isDirectedStarOf_iff]
    refine ⟨e, fun a b ↦ ?_⟩
    rcases a with ⟨⟩ | ⟨i | j⟩ <;> rcases b with ⟨⟩ | ⟨i' | j'⟩
    · simp [e]
    · simp [e]
    · exact j'.elim0
    · fin_cases i; simp [e, S]
    · fin_cases i; fin_cases i'; simp [e, S]
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
  have hstar : IsDirectedStar (arcInduced errataThmFiveFourDigraph S) := hstarOf.isDirectedStar
  have hhead_iff : ∀ u : Fin 4,
      IsHeadFeedbackVertex (feedbackArcSetOf errataThmFiveFourDigraph σ) u ↔ u = 0 := fun u ↦ by
    rw [hfas, isHeadFeedbackVertex_iff]; simp [S]
  have htail_iff : ∀ u : Fin 4,
      IsTailFeedbackVertex (feedbackArcSetOf errataThmFiveFourDigraph σ) u ↔ u = 3 := fun u ↦ by
    rw [hfas, isTailFeedbackVertex_iff]; simp [S]
  have hset_eq : {I : Set (Fin 4) | IsFeedbackInterval errataThmFiveFourDigraph σ I} =
      {({0} : Set (Fin 4)), ({3} : Set (Fin 4))} := by
    ext I
    simp only [Set.mem_ofPred_eq, isFeedbackInterval_iff, isHeadFeedbackInterval_iff,
      isTailFeedbackInterval_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, j, hij, rfl, hmem, -, -⟩ | ⟨i, j, hij, rfl, hmem, -, -⟩)
      · have hi0 : i = 0 := σ.injective ((hhead_iff (σ i)).mp (hmem i le_rfl hij))
        have hj0 : j = 0 := σ.injective ((hhead_iff (σ j)).mp (hmem j hij le_rfl))
        left; ext w
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hi0, hj0]
        exact ⟨fun ⟨t, ht0, h0t, htw⟩ ↦ htw ▸ by rw [le_antisymm h0t ht0]; rfl,
          fun hw ↦ ⟨0, le_rfl, le_rfl, hw.symm⟩⟩
      · have hi3 : i = 3 := σ.injective ((htail_iff (σ i)).mp (hmem i le_rfl hij))
        have hj3 : j = 3 := σ.injective ((htail_iff (σ j)).mp (hmem j hij le_rfl))
        right; ext w
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hi3, hj3]
        exact ⟨fun ⟨t, ht3, h3t, htw⟩ ↦ htw ▸ by rw [le_antisymm h3t ht3]; rfl,
          fun hw ↦ ⟨3, le_rfl, le_rfl, hw.symm⟩⟩
    · rintro (rfl | rfl)
      · left
        refine ⟨0, 0, le_rfl, ?_, fun t ht0 h0t ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · ext w; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun hw ↦ ⟨0, le_rfl, le_rfl, hw.symm⟩,
            fun ⟨t, ht0, h0t, htw⟩ ↦ htw ▸ by rw [le_antisymm h0t ht0]; rfl⟩
        · rw [le_antisymm h0t ht0, hhead_iff]; rfl
        · exfalso; exact Nat.succ_ne_zero k.1 hk
        · rw [hhead_iff]; intro h0
          have hk_eq : k = 0 := σ.injective h0
          have hk_val : (k : ℕ) = 0 := congrArg Fin.val hk_eq
          omega
      · right
        refine ⟨3, 3, le_rfl, ?_, fun t ht3 h3t ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · ext w; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun hw ↦ ⟨3, le_rfl, le_rfl, hw.symm⟩,
            fun ⟨t, ht3, h3t, htw⟩ ↦ htw ▸ by rw [le_antisymm h3t ht3]; rfl⟩
        · rw [le_antisymm h3t ht3, htail_iff]; rfl
        · rw [htail_iff]; intro h3
          have hk_eq : k = ⟨3, by decide⟩ := σ.injective h3
          have hk_val : (k : ℕ) = 3 := congrArg Fin.val hk_eq
          have hk2 : (k : ℕ) + 1 = 3 := by simpa using hk
          omega
        · exfalso
          have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
          have hk_lt : (k : ℕ) < Fintype.card (Fin 4) := k.isLt
          have hk4 : (k : ℕ) = 4 := by simpa using hk.symm
          omega
  have hcount : feedbackIntervalCount errataThmFiveFourDigraph σ = 2 := by
    rw [feedbackIntervalCount_def, hset_eq, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    simp only [Set.mem_singleton_iff]
    intro heq
    have h0mem : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) := heq ▸ Set.mem_singleton 0
    simp at h0mem
  have hnot_aw : ¬ IsAlwaysWinnable errataThmFiveFourDigraph 3 := by
    rw [isAlwaysWinnable_iff]
    intro hAW
    obtain ⟨x, hx⟩ := isWinnable_iff.mp (hAW ![1, 0, 0, 0])
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    have h3 := congrFun hx 3
    simp only [applyToggles_apply, Fin.sum_univ_four, errataThmFiveFourDigraph_adj,
      Pi.zero_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    have hsum : (1 + (x 0 + x 3)) + (x 1 + x 2) - (x 0 + x 1) - (x 2 + x 3) =
        (0 : ZMod 3) + 0 - 0 - 0 := by rw [h0, h2, h1, h3]
    ring_nf at hsum
    exact one_ne_zero hsum
  exact ⟨isLoopless_errataThmFiveFourDigraph, isOriented_errataThmFiveFourDigraph,
    isStronglyConnected_errataThmFiveFourDigraph, hfas, hmin, hstarOf, hstar, hcount,
    by decide, by decide, hnot_aw⟩

/-- Universal negation of the unqualified non-tournament directed-star winnability claim on
strongly connected digraphs on `Fin 4` at `k = 3`. -/
theorem not_forall_isStronglyConnected_isAlwaysWinnable_iff_gcd_eq_one :
    ¬ ∀ (D : Digraph (Fin 4)), D.IsStronglyConnected →
      ∀ (σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4) (S : Set (Fin 4 × Fin 4)),
        feedbackArcSetOf D σ = S → IsMinFeedbackArcSet D S →
        IsDirectedStar (arcInduced D S) →
        (IsAlwaysWinnable D 3 ↔ Nat.gcd 3 (feedbackIntervalCount D σ) = 1) := by
  intro h
  obtain ⟨_, _, hsc, hfas, hmin, _, hstar, hcount, _, hgcd, hnot⟩ :=
    errata_thm_five_four_counterexample
  have hiff := h errataThmFiveFourDigraph hsc (finCongr (Fintype.card_fin 4)) {(3, 0)}
    hfas hmin hstar
  rw [hcount] at hiff
  exact hnot (hiff.mpr hgcd)

end NonTournamentStarCounterexample

end Papers.arxiv_2306_06017
