module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennesaret Tjusila, Mathieu Besançon, Mark
   Turner, Thorsten Koch, "How Many Clues To Give? A Bilevel Formulation For The Minimum Sudoku
   Clue Problem", arXiv:2305.01697, https://arxiv.org/abs/2305.01697v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01697.Defs
public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.Bilevel.DualReformulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Bilevel Linear Formulation of the Minimum Sudoku Clue Problem (MSCP)

Formalization of Section 3 (*Integer Bilevel Linear Formulations of Minimum Sudoku Clue Problem*)
of Tjusila, Besançon, Turner, and Koch (`arXiv:2305.01697`):

1. **Follower feasibility `(G0)–(G3)`, `(F1)`, `(N1)` and optimal response set `S(y)`**:
   `IsFollowerFeasibleMSCP`, `followerOptSetMSCP`, `IsBilevelFeasibleMSCP`, and the canonical
   `Optimization.Bilevel.ParamProgram` bridge `mscpParamProgram`.
2. **Exactness of the binary bilevel formulation**:
   * `isFollowerFeasibleMSCP_gridIndicatorVar_one`: the target grid `G` is always follower-feasible
     with penalty `z = 1`;
   * `isFollowerFeasibleMSCP_zero_iff`: follower feasibility with `z = 0` holds iff the clue
     puzzle `puzzleOfGridMask G y` admits an alternative Sudoku grid solution `G' ≠ G`;
   * `exists_isBilevelFeasibleMSCP_iff_isValidPuzzleFor`: a binary clue mask `y` extends to a
     bilevel-feasible triple `(y, x, z)` iff `puzzleOfGridMask G y` is a valid puzzle for `G`;
   * `mscp_bilevel_optVal_eq_mscpMinClues` and `exists_isBilevelFeasibleMSCP_optVal`: the bilevel
     optimal objective value equals `mscpMinClues G` and is attained.
3. **Canonical `Optimization.Bilevel.MixedIntBilevelProgram` bridge**:
   `mscpMixedIntBilevelProgram` packages the MSCP model with purely affine constraints and
   `upperInt = lowerInt = Set.univ`, matching `followerOptSetMSCP`, `IsBilevelFeasibleMSCP`, and
   `Optimization.Bilevel.IsMixedIntOptimisticOptimum`.
4. **Triviality and global optimality of the high-point relaxation**:
   `IsHighPointFeasibleMSCP`, `zero_le_sum_of_isHighPointFeasibleMSCP`,
   `exists_highPointFeasibleMSCP_zero_clues`, and `isMin_highPointFeasibleMSCP_zero_clues` (for
   `s ≥ 2`, `(0, gridIndicatorVar G', 1)` for a distinct Sudoku grid `G' ≠ G` is high-point
   feasible and achieves the global minimum objective `0`).
-/

@[expose] public section

namespace Papers.arxiv_2305_01697

open scoped BigOperators

/-! ### 1. Follower Feasibility `(F1)`, `(N1)`, Optimal Response `S(y)`, and Bilevel Feasibility -/

/-- Follower feasibility constraints `(G0)–(G3)`, `(F1)`, `(N1)`, and `z ∈ {0, 1}` in the
$y$-parameterized lower-level problem of Section 3 (`arXiv:2305.01697`). -/
def IsFollowerFeasibleMSCP {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) : Prop :=
  IsSudokuILPFeasible x ∧
    (∀ i j, y i j ≤ x i j (G i j)) ∧
    ((∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), x i j (G i j)) - z ≤ ((s ^ 4 : ℕ) : ℝ) - 1) ∧
    (z = 0 ∨ z = 1)

theorem isFollowerFeasibleMSCP_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    IsFollowerFeasibleMSCP G y x z =
      (IsSudokuILPFeasible x ∧
        (∀ i j, y i j ≤ x i j (G i j)) ∧
        ((∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), x i j (G i j)) - z ≤ ((s ^ 4 : ℕ) : ℝ) - 1) ∧
        (z = 0 ∨ z = 1)) :=
  rfl

@[simp] theorem isFollowerFeasibleMSCP_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} {z : ℝ} :
    IsFollowerFeasibleMSCP G y x z ↔
      IsSudokuILPFeasible x ∧
        (∀ i j, y i j ≤ x i j (G i j)) ∧
        ((∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), x i j (G i j)) - z ≤ ((s ^ 4 : ℕ) : ℝ) - 1) ∧
        (z = 0 ∨ z = 1) :=
  Iff.rfl

/-- The optimal response set `S(y) = argmin {z | (x, z) follower-feasible for y}` of the
$y$-parameterized follower problem in Section 3 (`arXiv:2305.01697`). -/
def followerOptSetMSCP {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) :
    Set ((Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) × ℝ) :=
  {xz | IsFollowerFeasibleMSCP G y xz.1 xz.2 ∧
    ∀ x' z', IsFollowerFeasibleMSCP G y x' z' → xz.2 ≤ z'}

theorem followerOptSetMSCP_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) :
    followerOptSetMSCP G y =
      {xz | IsFollowerFeasibleMSCP G y xz.1 xz.2 ∧
        ∀ x' z', IsFollowerFeasibleMSCP G y x' z' → xz.2 ≤ z'} :=
  rfl

@[simp] theorem mem_followerOptSetMSCP_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {xz : (Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) × ℝ} :
    xz ∈ followerOptSetMSCP G y ↔
      IsFollowerFeasibleMSCP G y xz.1 xz.2 ∧
        ∀ x' z', IsFollowerFeasibleMSCP G y x' z' → xz.2 ≤ z' :=
  Iff.rfl

/-- Bilevel feasibility `(V1)`, `y_{ij} ∈ {0, 1}`, and `(x, z) ∈ S(y)` for the MSCP binary
bilevel linear program of Section 3 (`arXiv:2305.01697`). -/
def IsBilevelFeasibleMSCP {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) : Prop :=
  IsBinaryGridMask y ∧ z = 1 ∧ (x, z) ∈ followerOptSetMSCP G y

theorem isBilevelFeasibleMSCP_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    IsBilevelFeasibleMSCP G y x z =
      (IsBinaryGridMask y ∧ z = 1 ∧ (x, z) ∈ followerOptSetMSCP G y) :=
  rfl

@[simp] theorem isBilevelFeasibleMSCP_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} {z : ℝ} :
    IsBilevelFeasibleMSCP G y x z ↔
      IsBinaryGridMask y ∧ z = 1 ∧ (x, z) ∈ followerOptSetMSCP G y :=
  Iff.rfl

/-- Index type for the follower equality constraints `(G0)–(G3)`, binary integrality, `(F1)`,
and `z ∈ {0, 1}` in `mscpParamProgram`. -/
abbrev MSCPFollowerEqIdx (s : ℕ) :=
  (Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) ⊕
  (Fin (s ^ 2) × Fin (s ^ 2)) ⊕
  (Fin (s ^ 2) × Fin (s ^ 2)) ⊕
  (Fin (s ^ 2) × Fin (s ^ 2)) ⊕
  (Fin s × Fin s × Fin (s ^ 2)) ⊕
  (Fin (s ^ 2) × Fin (s ^ 2)) ⊕
  Unit

/-- The MSCP lower-level program packaged as a canonical `Optimization.Bilevel.ParamProgram`,
with binary clue masks `y` as upper decisions and `(x, z)` as lower decisions. -/
noncomputable def mscpParamProgram {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    Optimization.Bilevel.ParamProgram
      (Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
      ((Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) × ℝ)
      Unit (MSCPFollowerEqIdx s) where
  upperSet := {y | IsBinaryGridMask y}
  obj xz := xz.2
  ineqCon _ xz :=
    (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), xz.1 i j (G i j)) - xz.2 -
      (((s ^ 4 : ℕ) : ℝ) - 1)
  eqCon y idx xz := match idx with
    | Sum.inl (i, j, k) => xz.1 i j k * (xz.1 i j k - 1)
    | Sum.inr (Sum.inl (i, j)) => (∑ k : Fin (s ^ 2), xz.1 i j k) - 1
    | Sum.inr (Sum.inr (Sum.inl (i, k))) => (∑ j : Fin (s ^ 2), xz.1 i j k) - 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))) => (∑ i : Fin (s ^ 2), xz.1 i j k) - 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q, k))))) =>
      (∑ a : Fin s, ∑ b : Fin s,
        xz.1 (Matrix.sudokuBlockEquiv s (p, a)) (Matrix.sudokuBlockEquiv s (q, b)) k) - 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))) =>
      max (y i j - xz.1 i j (G i j)) 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) =>
      xz.2 * (xz.2 - 1)

theorem mscpParamProgram_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    mscpParamProgram G =
      { upperSet := {y | IsBinaryGridMask y}
        obj := fun xz ↦ xz.2
        ineqCon := fun _ xz ↦
          (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), xz.1 i j (G i j)) - xz.2 -
            (((s ^ 4 : ℕ) : ℝ) - 1)
        eqCon := fun y idx xz ↦ match idx with
          | Sum.inl (i, j, k) => xz.1 i j k * (xz.1 i j k - 1)
          | Sum.inr (Sum.inl (i, j)) => (∑ k : Fin (s ^ 2), xz.1 i j k) - 1
          | Sum.inr (Sum.inr (Sum.inl (i, k))) => (∑ j : Fin (s ^ 2), xz.1 i j k) - 1
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))) => (∑ i : Fin (s ^ 2), xz.1 i j k) - 1
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q, k))))) =>
            (∑ a : Fin s, ∑ b : Fin s,
              xz.1 (Matrix.sudokuBlockEquiv s (p, a)) (Matrix.sudokuBlockEquiv s (q, b)) k) - 1
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))) =>
            max (y i j - xz.1 i j (G i j)) 0
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) =>
            xz.2 * (xz.2 - 1) } :=
  rfl

/-- Follower feasibility in `mscpParamProgram G` coincides with `IsFollowerFeasibleMSCP G`. -/
theorem isFollowerFeasible_mscpParamProgram_iff {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    (mscpParamProgram G).IsFollowerFeasible y (x, z) ↔ IsFollowerFeasibleMSCP G y x z := by
  rw [Optimization.Bilevel.ParamProgram.isFollowerFeasible_iff, mscpParamProgram_def,
    isFollowerFeasibleMSCP_iff, isSudokuILPFeasible_def]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨⟨fun i j k ↦ (mul_eq_zero.mp (heq (Sum.inl (i, j, k)))).imp id sub_eq_zero.mp,
      fun i j ↦ sub_eq_zero.mp (heq (Sum.inr (Sum.inl (i, j)))),
      fun i k ↦ sub_eq_zero.mp (heq (Sum.inr (Sum.inr (Sum.inl (i, k))))),
      fun j k ↦ sub_eq_zero.mp (heq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))))),
      fun p q k ↦ sub_eq_zero.mp (heq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q, k)))))))⟩,
      fun i j ↦ sub_nonpos.mp ((le_max_left _ _).trans_eq
        (heq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))))),
      sub_nonpos.mp (hineq ()),
      (mul_eq_zero.mp (heq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))).imp id
        sub_eq_zero.mp⟩
  · rintro ⟨⟨h01, hG0, hG1, hG2, hG3⟩, hF1, hN1, hz⟩
    refine ⟨fun idx ↦ ?_, fun _ ↦ sub_nonpos.mpr hN1⟩
    rcases idx with ⟨i, j, k⟩ | ⟨i, j⟩ | ⟨i, k⟩ | ⟨j, k⟩ | ⟨p, q, k⟩ | ⟨i, j⟩ | ⟨⟩
    · rcases h01 i j k with h | h <;> simp [h]
    · exact sub_eq_zero.mpr (hG0 i j)
    · exact sub_eq_zero.mpr (hG1 i k)
    · exact sub_eq_zero.mpr (hG2 j k)
    · exact sub_eq_zero.mpr (hG3 p q k)
    · exact max_eq_right (sub_nonpos.mpr (hF1 i j))
    · rcases hz with h | h <;> simp [h]

/-- Optimal follower responses in `mscpParamProgram G` coincide with `followerOptSetMSCP G`. -/
theorem mem_followerResponse_mscpParamProgram_iff {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    (x, z) ∈ (mscpParamProgram G).followerResponse y ↔ (x, z) ∈ followerOptSetMSCP G y := by
  rw [Optimization.Bilevel.ParamProgram.mem_followerResponse_iff, mem_followerOptSetMSCP_iff,
    isFollowerFeasible_mscpParamProgram_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x' z' hfeas
    exact h (x', z') ((isFollowerFeasible_mscpParamProgram_iff G y x' z').mpr hfeas)
  · intro h xz' hfeas
    exact h xz'.1 xz'.2 ((isFollowerFeasible_mscpParamProgram_iff G y xz'.1 xz'.2).mp hfeas)

/-- Bilevel feasibility in `mscpParamProgram G` with leader constraint `(V1)` (`z = 1`) is
equivalent to `IsBilevelFeasibleMSCP G y x z`. -/
theorem mem_bilevelFeasibleSet_mscpParamProgram_iff {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    (y, (x, z)) ∈ (mscpParamProgram G).bilevelFeasibleSet ∧ z = 1 ↔
      IsBilevelFeasibleMSCP G y x z := by
  rw [Optimization.Bilevel.ParamProgram.mem_bilevelFeasibleSet_iff,
    mem_followerResponse_mscpParamProgram_iff, isBilevelFeasibleMSCP_iff]
  have hupper : y ∈ (mscpParamProgram G).upperSet ↔ IsBinaryGridMask y := Iff.rfl
  rw [hupper]
  tauto

/-! ### 2. Exactness of the MSCP Bilevel Formulation -/

/-- For a binary clue mask `y`, constraint `(F1)` holds for `x = gridIndicatorVar G'` if and only
if `G'` agrees with `puzzleOfGridMask G y` on all revealed clues. -/
private theorem followerF1_gridIndicatorVar_iff_agree {s : ℕ}
    (G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y) :
    (∀ i j, y i j ≤ gridIndicatorVar G' i j (G i j)) ↔
      (∀ i j c, puzzleOfGridMask G y i j = some c → G' i j = c) := by
  constructor
  · intro hF1 i j c hc
    rw [puzzleOfGridMask_apply] at hc
    split_ifs at hc with hy1
    have hc' : G i j = c := Option.some.inj hc
    have hle := hF1 i j
    rw [hy1, gridIndicatorVar_apply] at hle
    by_contra hne
    have hne' : G' i j ≠ G i j := hc'.symm ▸ hne
    simp [hne'] at hle
    linarith
  · intro hagree i j
    rcases hy i j with hy0 | hy1
    · rw [hy0, gridIndicatorVar_apply]
      split_ifs <;> linarith
    · have hc : puzzleOfGridMask G y i j = some (G i j) := by
        simp [puzzleOfGridMask_apply, hy1]
      have heq : G' i j = G i j := hagree i j (G i j) hc
      simp [hy1, gridIndicatorVar_apply, heq]

/-- Constraint `(N1)` at `z = 0` holds for `x = gridIndicatorVar G'` if and only if `G' ≠ G`. -/
private theorem followerN1_zero_gridIndicatorVar_iff_ne {s : ℕ}
    (G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    ((∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), gridIndicatorVar G' i j (G i j)) - 0 ≤
      ((s ^ 4 : ℕ) : ℝ) - 1) ↔ G' ≠ G := by
  rw [sum_gridIndicatorVar_diag_eq_card_eq G G']
  set S := Finset.univ.filter fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 = G p.1 p.2
  have huniv : (Finset.univ : Finset (Fin (s ^ 2) × Fin (s ^ 2))).card = s ^ 4 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  have hle : S.card ≤ s ^ 4 := (Finset.card_filter_le _ _).trans_eq huniv
  have hcard_eq : S.card = s ^ 4 ↔ G' = G := by
    rw [← huniv]
    refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ ?_⟩
    · have hmem : (i, j) ∈ S := Finset.eq_univ_of_card S h ▸ Finset.mem_univ (i, j)
      exact (Finset.mem_filter.mp hmem).2
    · rw [show S = Finset.univ by ext ⟨i, j⟩; simp [S, h]]
  constructor
  · intro hN1 heq
    rw [hcard_eq.mpr heq] at hN1; linarith
  · intro hne
    have hlt : S.card < s ^ 4 := lt_of_le_of_ne hle (fun h ↦ hne (hcard_eq.mp h))
    have hreal : ((S.card + 1 : ℕ) : ℝ) ≤ ((s ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hlt
    simp only [Nat.cast_add, Nat.cast_one] at hreal
    linarith

/-- For any Sudoku grid `G` and binary clue mask `y`, the indicator array `gridIndicatorVar G`
with penalty `z = 1` is always follower-feasible. -/
theorem isFollowerFeasibleMSCP_gridIndicatorVar_one {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq)
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y) :
    IsFollowerFeasibleMSCP G y (gridIndicatorVar G) 1 := by
  refine ⟨isSudokuILPFeasible_gridIndicatorVar hG, ?_, ?_, Or.inr rfl⟩
  · intro i j
    simp only [gridIndicatorVar_apply, ↓reduceIte]
    rcases hy i j with hy0 | hy1 <;> linarith
  · have hsum : (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), gridIndicatorVar G i j (G i j)) =
        ((s ^ 4 : ℕ) : ℝ) := by
      simp only [gridIndicatorVar_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_cast
      ring
    linarith

/-- The follower problem parameterized by binary mask `y` admits a zero-penalty feasible solution
`(x, 0)` if and only if `puzzleOfGridMask G y` admits an alternative Sudoku grid solution
`G' ≠ G`. -/
theorem isFollowerFeasibleMSCP_zero_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y) :
    (∃ x, IsFollowerFeasibleMSCP G y x 0) ↔
      ∃ G', IsSolutionOf G' (puzzleOfGridMask G y) ∧ G' ≠ G := by
  constructor
  · rintro ⟨x, hILP, hF1, hN1, _⟩
    rcases (isSudokuILPFeasible_iff_exists_grid.mp hILP) with ⟨G', hG', rfl⟩
    refine ⟨G', ⟨hG', ?_⟩, ?_⟩
    · exact (followerF1_gridIndicatorVar_iff_agree G G' hy).mp hF1
    · exact (followerN1_zero_gridIndicatorVar_iff_ne G G').mp hN1
  · rintro ⟨G', ⟨hG', hagree⟩, hne⟩
    refine ⟨gridIndicatorVar G', isSudokuILPFeasible_gridIndicatorVar hG', ?_, ?_, Or.inl rfl⟩
    · exact (followerF1_gridIndicatorVar_iff_agree G G' hy).mpr hagree
    · exact (followerN1_zero_gridIndicatorVar_iff_ne G G').mpr hne

/-- The follower problem parameterized by binary mask `y` has no zero-penalty feasible solution
if and only if `puzzleOfGridMask G y` is a valid puzzle whose unique solution is `G`. -/
theorem not_isFollowerFeasibleMSCP_zero_iff_isValidPuzzleFor {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq)
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y) :
    (¬ ∃ x, IsFollowerFeasibleMSCP G y x 0) ↔
      IsValidPuzzleFor G (puzzleOfGridMask G y) := by
  rw [isFollowerFeasibleMSCP_zero_iff hy, isValidPuzzleFor_iff]
  push Not
  exact ⟨fun h ↦ ⟨isSolutionOf_puzzleOfGridMask hG y, h⟩, fun h ↦ h.2⟩

/-- `(x, 1)` belongs to the follower optimal response set `S(y)` for some `x` if and only if
`puzzleOfGridMask G y` is a valid puzzle for `G`. -/
theorem exists_one_mem_followerOptSetMSCP_iff_isValidPuzzleFor {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq)
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y) :
    (∃ x, (x, 1) ∈ followerOptSetMSCP G y) ↔
      IsValidPuzzleFor G (puzzleOfGridMask G y) := by
  rw [← not_isFollowerFeasibleMSCP_zero_iff_isValidPuzzleFor hG hy]
  constructor
  · rintro ⟨x, _, hmin⟩ ⟨x₀, hfeas0⟩
    have hle := hmin x₀ 0 hfeas0
    linarith
  · intro hno0
    refine ⟨gridIndicatorVar G, isFollowerFeasibleMSCP_gridIndicatorVar_one hG hy, ?_⟩
    intro x' z' hfeas'
    rcases hfeas'.2.2.2 with hz0 | hz1
    · exfalso
      apply hno0
      exact ⟨x', hz0 ▸ hfeas'⟩
    · linarith

/-- Main exactness theorem for the MSCP binary bilevel formulation (Section 3, `arXiv:2305.01697`):
a clue mask `y` extends to a bilevel-feasible triple `(y, x, z)` if and only if `y` is binary and
`puzzleOfGridMask G y` is a valid puzzle whose unique solution is `G`. -/
theorem exists_isBilevelFeasibleMSCP_iff_isValidPuzzleFor {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq)
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) :
    (∃ x z, IsBilevelFeasibleMSCP G y x z) ↔
      IsBinaryGridMask y ∧ IsValidPuzzleFor G (puzzleOfGridMask G y) := by
  constructor
  · rintro ⟨x, z, hy, rfl, hopt⟩
    exact ⟨hy, (exists_one_mem_followerOptSetMSCP_iff_isValidPuzzleFor hG hy).mp ⟨x, hopt⟩⟩
  · rintro ⟨hy, hval⟩
    rcases (exists_one_mem_followerOptSetMSCP_iff_isValidPuzzleFor hG hy).mpr hval with ⟨x, hopt⟩
    exact ⟨x, 1, hy, rfl, hopt⟩

/-- The set of integer leader objective values `∑ i j, y i j` over all bilevel-feasible triples
`(y, x, z)` equals the set of clue counts of valid puzzles for `G`. -/
theorem setOf_bilevelFeasibleMSCP_clueCount_eq {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) :
    {k : ℕ | ∃ y x z, IsBilevelFeasibleMSCP G y x z ∧
      (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y i j) = (k : ℝ)} =
    {k : ℕ | ∃ P : SudokuPuzzle s, IsValidPuzzleFor G P ∧ clueCount P = k} := by
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, x, z, hbil, hsum⟩
    rcases (exists_isBilevelFeasibleMSCP_iff_isValidPuzzleFor hG y).mp ⟨x, z, hbil⟩ with
      ⟨hy, hval⟩
    refine ⟨puzzleOfGridMask G y, hval, ?_⟩
    apply Nat.cast_injective (R := ℝ)
    rw [← sum_binaryGridMask_eq_clueCount G hy, hsum]
  · rintro ⟨P, hval, hcnt⟩
    have hy : IsBinaryGridMask (maskOfPuzzle P) := isBinaryGridMask_maskOfPuzzle P
    have hval' : IsValidPuzzleFor G (puzzleOfGridMask G (maskOfPuzzle P)) := by
      rwa [puzzleOfGridMask_maskOfPuzzle_of_isSolutionOf hval.1]
    rcases (exists_isBilevelFeasibleMSCP_iff_isValidPuzzleFor hG (maskOfPuzzle P)).mpr
      ⟨hy, hval'⟩ with ⟨x, z, hbil⟩
    refine ⟨maskOfPuzzle P, x, z, hbil, ?_⟩
    rw [sum_maskOfPuzzle_eq_clueCount P, hcnt]

/-- The optimal objective value of the MSCP binary bilevel formulation equals `mscpMinClues G`. -/
theorem mscp_bilevel_optVal_eq_mscpMinClues {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) :
    sInf {k : ℕ | ∃ y x z, IsBilevelFeasibleMSCP G y x z ∧
      (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y i j) = (k : ℝ)} =
      mscpMinClues G := by
  rw [setOf_bilevelFeasibleMSCP_clueCount_eq hG, mscpMinClues_def]

/-- Every Sudoku grid `G` admits a bilevel-feasible triple `(y, x, 1)` attaining the minimum clue
count `mscpMinClues G`. -/
theorem exists_isBilevelFeasibleMSCP_optVal {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) :
    ∃ y x, IsBilevelFeasibleMSCP G y x 1 ∧
      (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y i j) = (mscpMinClues G : ℝ) := by
  rcases exists_isValidPuzzleFor_clueCount_eq_mscpMinClues hG with ⟨P, hval, hcnt⟩
  have hy : IsBinaryGridMask (maskOfPuzzle P) := isBinaryGridMask_maskOfPuzzle P
  have hval' : IsValidPuzzleFor G (puzzleOfGridMask G (maskOfPuzzle P)) := by
    rwa [puzzleOfGridMask_maskOfPuzzle_of_isSolutionOf hval.1]
  rcases (exists_one_mem_followerOptSetMSCP_iff_isValidPuzzleFor hG hy).mpr hval' with ⟨x, hopt⟩
  refine ⟨maskOfPuzzle P, x, ⟨hy, rfl, hopt⟩, ?_⟩
  rw [sum_maskOfPuzzle_eq_clueCount P, hcnt]

/-! ### 3. Canonical `MixedIntBilevelProgram` Bridge -/

/-- Upper affine constraint indices for `mscpMixedIntBilevelProgram`:
`z = 1` and `0 ≤ y_{ij} ≤ 1`. -/
inductive MSCPUpperConIdx (s : ℕ) where
  | zSubOne | oneSubZ
  | yNeg (p : Fin (s ^ 2) × Fin (s ^ 2)) | ySubOne (p : Fin (s ^ 2) × Fin (s ^ 2))

/-- Lower affine constraint indices for `mscpMixedIntBilevelProgram`:
`0 ≤ x_{ijk} ≤ 1`, `0 ≤ z ≤ 1`, `(G0)–(G3)`, `(F1)`, and `(N1)`. -/
inductive MSCPLowerConIdx (s : ℕ) where
  | xNeg (i j k : Fin (s ^ 2)) | xSubOne (i j k : Fin (s ^ 2)) | zNeg | zSubOne
  | g0Upper (i j : Fin (s ^ 2)) | g0Lower (i j : Fin (s ^ 2))
  | g1Upper (i k : Fin (s ^ 2)) | g1Lower (i k : Fin (s ^ 2))
  | g2Upper (j k : Fin (s ^ 2)) | g2Lower (j k : Fin (s ^ 2))
  | g3Upper (p q : Fin s) (k : Fin (s ^ 2)) | g3Lower (p q : Fin s) (k : Fin (s ^ 2))
  | f1 (i j : Fin (s ^ 2)) | n1

/-- Pack clue mask `y` into `(Fin (s ^ 2) × Fin (s ^ 2)) → ℝ`. -/
def packMSCPUpper {s : ℕ} (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) :
    (Fin (s ^ 2) × Fin (s ^ 2)) → ℝ := fun p ↦ y p.1 p.2

@[simp] theorem packMSCPUpper_apply {s : ℕ} (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (p : Fin (s ^ 2) × Fin (s ^ 2)) : packMSCPUpper y p = y p.1 p.2 := rfl

/-- Pack `(x, z)` into `((Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) ⊕ Unit) → ℝ`. -/
def packMSCPLower {s : ℕ} (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    ((Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) ⊕ Unit) → ℝ :=
  Sum.elim (fun p ↦ x p.1 p.2.1 p.2.2) (fun _ ↦ z)

@[simp] theorem packMSCPLower_inl {s : ℕ} (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ)
    (z : ℝ) (p : Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) :
    packMSCPLower x z (Sum.inl p) = x p.1 p.2.1 p.2.2 := rfl

@[simp] theorem packMSCPLower_inr {s : ℕ} (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ)
    (z : ℝ) : packMSCPLower x z (Sum.inr ()) = z := rfl

/-- Canonical `Optimization.Bilevel.MixedIntBilevelProgram` encoding the MSCP binary bilevel
linear program of Section 3 (`arXiv:2305.01697`) via purely affine constraints. -/
noncomputable def mscpMixedIntBilevelProgram {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    Optimization.Bilevel.MixedIntBilevelProgram (Fin (s ^ 2) × Fin (s ^ 2))
      ((Fin (s ^ 2) × Fin (s ^ 2) × Fin (s ^ 2)) ⊕ Unit)
      (MSCPUpperConIdx s) (MSCPLowerConIdx s) where
  base :=
    { upperObj := fun yf _ ↦ ∑ p : Fin (s ^ 2) × Fin (s ^ 2), yf p
      lowerObj := fun _ xzf ↦ xzf (Sum.inr ())
      upperCon := fun idx yf xzf ↦ match idx with
        | .zSubOne => xzf (Sum.inr ()) - 1 | .oneSubZ => 1 - xzf (Sum.inr ())
        | .yNeg p => -yf p | .ySubOne p => yf p - 1
      lowerCon := fun idx yf xzf ↦
        let blk := Matrix.sudokuBlockEquiv s
        match idx with
        | .xNeg i j k => -xzf (Sum.inl (i, j, k)) | .xSubOne i j k => xzf (Sum.inl (i, j, k)) - 1
        | .zNeg => -xzf (Sum.inr ()) | .zSubOne => xzf (Sum.inr ()) - 1
        | .g0Upper i j => (∑ k : Fin (s ^ 2), xzf (Sum.inl (i, j, k))) - 1
        | .g0Lower i j => 1 - ∑ k : Fin (s ^ 2), xzf (Sum.inl (i, j, k))
        | .g1Upper i k => (∑ j : Fin (s ^ 2), xzf (Sum.inl (i, j, k))) - 1
        | .g1Lower i k => 1 - ∑ j : Fin (s ^ 2), xzf (Sum.inl (i, j, k))
        | .g2Upper j k => (∑ i : Fin (s ^ 2), xzf (Sum.inl (i, j, k))) - 1
        | .g2Lower j k => 1 - ∑ i : Fin (s ^ 2), xzf (Sum.inl (i, j, k))
        | .g3Upper p q k =>
            (∑ a : Fin s, ∑ b : Fin s, xzf (Sum.inl (blk (p, a), blk (q, b), k))) - 1
        | .g3Lower p q k => 1 - ∑ a : Fin s, ∑ b : Fin s, xzf (Sum.inl (blk (p, a), blk (q, b), k))
        | .f1 i j => yf (i, j) - xzf (Sum.inl (i, j, G i j))
        | .n1 => (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), xzf (Sum.inl (i, j, G i j))) -
            xzf (Sum.inr ()) - ((s ^ 4 : ℕ) : ℝ) + 1 }
  upperInt := Set.univ
  lowerInt := Set.univ

private theorem zero_le_and_le_one_and_int_iff {r : ℝ} :
    (0 ≤ r ∧ r ≤ 1 ∧ ∃ k : ℤ, (k : ℝ) = r) ↔ r = 0 ∨ r = 1 := by
  refine ⟨fun ⟨h0, h1, k, hk⟩ ↦ ?_, ?_⟩
  · have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hk.symm ▸ h0
    have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast hk.symm ▸ h1
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [← hk]
  · rintro (rfl | rfl) <;> simp [zero_le_one]

private theorem mem_lowerFeasible_and_int_mscpMixedInt_iff {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    (packMSCPLower x z ∈ (mscpMixedIntBilevelProgram G).base.lowerFeasibleSet (packMSCPUpper y) ∧
        packMSCPLower x z ∈ mixedIntPoints (mscpMixedIntBilevelProgram G).lowerInt) ↔
      IsFollowerFeasibleMSCP G y x z := by
  rw [Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff, mem_mixedIntPoints_iff,
    isFollowerFeasibleMSCP_iff, isSudokuILPFeasible_def]
  constructor
  · rintro ⟨hcon, hint⟩
    dsimp only [mscpMixedIntBilevelProgram] at hcon hint
    simp only [packMSCPUpper_apply, packMSCPLower_inl, packMSCPLower_inr] at hcon hint
    refine ⟨⟨fun i j k ↦ zero_le_and_le_one_and_int_iff.mp ⟨by linarith [hcon (.xNeg i j k)],
        by linarith [hcon (.xSubOne i j k)], hint (Sum.inl (i, j, k)) trivial⟩,
      fun i j ↦ by linarith [hcon (.g0Upper i j), hcon (.g0Lower i j)],
      fun i k ↦ by linarith [hcon (.g1Upper i k), hcon (.g1Lower i k)],
      fun j k ↦ by linarith [hcon (.g2Upper j k), hcon (.g2Lower j k)],
      fun p q k ↦ by linarith [hcon (.g3Upper p q k), hcon (.g3Lower p q k)]⟩,
      fun i j ↦ by linarith [hcon (.f1 i j)], by linarith [hcon .n1],
      zero_le_and_le_one_and_int_iff.mp
        ⟨by linarith [hcon .zNeg], by linarith [hcon .zSubOne], hint (Sum.inr ()) trivial⟩⟩
  · rintro ⟨⟨h01, hG0, hG1, hG2, hG3⟩, hF1, hN1, hz⟩
    have hx01 : ∀ i j k, 0 ≤ x i j k ∧ x i j k ≤ 1 := fun i j k ↦ by
      rcases h01 i j k with h | h <;> simp [h, zero_le_one]
    have hz01 : 0 ≤ z ∧ z ≤ 1 := by rcases hz with h | h <;> simp [h, zero_le_one]
    refine ⟨fun q ↦ ?_, fun v _ ↦ ?_⟩
    · cases q <;> dsimp only [mscpMixedIntBilevelProgram] <;>
        simp only [packMSCPUpper_apply, packMSCPLower_inl, packMSCPLower_inr]
      all_goals first
        | exact neg_nonpos.mpr (hx01 _ _ _).1 | exact sub_nonpos.mpr (hx01 _ _ _).2
        | exact neg_nonpos.mpr hz01.1 | exact sub_nonpos.mpr hz01.2
        | exact sub_nonpos.mpr (hG0 _ _).le | exact sub_nonpos.mpr (hG0 _ _).symm.le
        | exact sub_nonpos.mpr (hG1 _ _).le | exact sub_nonpos.mpr (hG1 _ _).symm.le
        | exact sub_nonpos.mpr (hG2 _ _).le | exact sub_nonpos.mpr (hG2 _ _).symm.le
        | exact sub_nonpos.mpr (hG3 _ _ _).le | exact sub_nonpos.mpr (hG3 _ _ _).symm.le
        | exact sub_nonpos.mpr (hF1 _ _) | linarith
    · rcases v with ⟨i, j, k⟩ | ⟨⟩
      · exact (zero_le_and_le_one_and_int_iff.mpr (h01 i j k)).2.2
      · exact (zero_le_and_le_one_and_int_iff.mpr hz).2.2

/-- Mixed-integer lower reaction sets in `mscpMixedIntBilevelProgram G` match
`followerOptSetMSCP G y`. -/
theorem mem_mixedIntReactionSet_mscpMixedIntBilevelProgram_iff {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    packMSCPLower x z ∈ Optimization.Bilevel.mixedIntReactionSet
        (mscpMixedIntBilevelProgram G) (packMSCPUpper y) ↔ (x, z) ∈ followerOptSetMSCP G y := by
  rw [Optimization.Bilevel.mem_mixedIntReactionSet_iff, mem_followerOptSetMSCP_iff,
    ← and_assoc, mem_lowerFeasible_and_int_mscpMixedInt_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x' z' hfeas' ↦ ?_, fun h xzf' hfeas' hint' ↦ ?_⟩
  · have hp := (mem_lowerFeasible_and_int_mscpMixedInt_iff G y x' z').mpr hfeas'
    exact h (packMSCPLower x' z') hp.1 hp.2
  · have hx' : xzf' = packMSCPLower (fun i j k ↦ xzf' (Sum.inl (i, j, k))) (xzf' (Sum.inr ())) :=
      by ext v; rcases v with ⟨i, j, k⟩ | ⟨⟩ <;> rfl
    rw [hx'] at hfeas' hint' ⊢
    exact h _ _ ((mem_lowerFeasible_and_int_mscpMixedInt_iff G y _ _).mp ⟨hfeas', hint'⟩)

/-- Mixed-integer inducible region of `mscpMixedIntBilevelProgram G` coincides with
`IsBilevelFeasibleMSCP G y x z`. -/
theorem mem_mixedIntInducibleRegion_mscpMixedIntBilevelProgram_iff {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    (packMSCPUpper y, packMSCPLower x z) ∈
        Optimization.Bilevel.mixedIntInducibleRegion (mscpMixedIntBilevelProgram G) ↔
      IsBilevelFeasibleMSCP G y x z := by
  rw [Optimization.Bilevel.mem_mixedIntInducibleRegion_iff,
    Optimization.Bilevel.BilevelProgram.mem_constraintSet_iff,
    mem_mixedIntReactionSet_mscpMixedIntBilevelProgram_iff, isBilevelFeasibleMSCP_iff]
  constructor
  · rintro ⟨⟨hup, _⟩, hyint, hopt⟩
    dsimp only [mscpMixedIntBilevelProgram] at hup hyint
    rw [mem_mixedIntPoints_iff] at hyint
    simp only [packMSCPUpper_apply, packMSCPLower_inr] at hup hyint
    exact ⟨fun i j ↦ zero_le_and_le_one_and_int_iff.mp ⟨by linarith [hup (.yNeg (i, j))],
        by linarith [hup (.ySubOne (i, j))], hyint (i, j) trivial⟩,
      by linarith [hup .zSubOne, hup .oneSubZ], hopt⟩
  · rintro ⟨hybin, hz1, hopt⟩
    have hlow := (mem_lowerFeasible_and_int_mscpMixedInt_iff G y x z).mpr hopt.1
    rw [Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff] at hlow
    refine ⟨⟨fun p ↦ ?_, hlow.1⟩, ?_, hopt⟩
    · cases p with
      | zSubOne => dsimp [mscpMixedIntBilevelProgram]; linarith
      | oneSubZ => dsimp [mscpMixedIntBilevelProgram]; linarith
      | yNeg p => rcases hybin p.1 p.2 with h | h <;> simp [mscpMixedIntBilevelProgram, h]
      | ySubOne p => rcases hybin p.1 p.2 with h | h <;> simp [mscpMixedIntBilevelProgram, h]
    · rw [mem_mixedIntPoints_iff]
      exact fun p _ ↦ (zero_le_and_le_one_and_int_iff.mpr (hybin p.1 p.2)).2.2

/-- Optimistic mixed-integer bilevel optimality in `mscpMixedIntBilevelProgram G` coincides with
bilevel feasibility `IsBilevelFeasibleMSCP G y x z` attaining `mscpMinClues G`. -/
theorem isMixedIntOptimisticOptimum_mscpMixedIntBilevelProgram_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} (hG : G.IsSudokuMatrixFinSq)
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    Optimization.Bilevel.IsMixedIntOptimisticOptimum (mscpMixedIntBilevelProgram G)
        (packMSCPUpper y, packMSCPLower x z) ↔
      IsBilevelFeasibleMSCP G y x z ∧
        (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y i j) = (mscpMinClues G : ℝ) := by
  rw [Optimization.Bilevel.isMixedIntOptimisticOptimum_iff,
    mem_mixedIntInducibleRegion_mscpMixedIntBilevelProgram_iff]
  have hobj : ∀ y' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ, ∀ xzf',
      (mscpMixedIntBilevelProgram G).base.upperObj (packMSCPUpper y') xzf' =
        ∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y' i j := fun y' _ ↦
    Fintype.sum_prod_type (fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ y' p.1 p.2)
  have hle_min : ∀ y' x' z', IsBilevelFeasibleMSCP G y' x' z' →
      (mscpMinClues G : ℝ) ≤ ∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y' i j := by
    intro y' x' z' hbil
    have hval := (exists_isBilevelFeasibleMSCP_iff_isValidPuzzleFor hG y').mp ⟨x', z', hbil⟩
    rw [sum_binaryGridMask_eq_clueCount G hval.1]
    exact_mod_cast mscpMinClues_le_of_isValidPuzzleFor hval.2
  rw [hobj]
  constructor
  · rintro ⟨hbil, hopt⟩
    refine ⟨hbil, le_antisymm ?_ (hle_min y x z hbil)⟩
    rcases exists_isBilevelFeasibleMSCP_optVal hG with ⟨yStar, xStar, hbilStar, hsumStar⟩
    have hle := hopt _ ((mem_mixedIntInducibleRegion_mscpMixedIntBilevelProgram_iff
      G yStar xStar 1).mpr hbilStar)
    rw [hobj] at hle
    exact hle.trans_eq hsumStar
  · rintro ⟨hbil, hsum⟩
    refine ⟨hbil, fun ⟨yf', xzf'⟩ hw ↦ ?_⟩
    dsimp only
    have hx' : xzf' = packMSCPLower (fun i j k ↦ xzf' (Sum.inl (i, j, k))) (xzf' (Sum.inr ())) :=
      by ext v; rcases v with ⟨i, j, k⟩ | ⟨⟩ <;> rfl
    have hy' : yf' = packMSCPUpper (Matrix.of fun i j ↦ yf' (i, j)) := rfl
    rw [hy', hx'] at hw ⊢
    rw [hsum, hobj]
    exact hle_min _ _ _ ((mem_mixedIntInducibleRegion_mscpMixedIntBilevelProgram_iff G _ _ _).mp hw)

/-! ### 4. Triviality and Global Optimality of the High-Point Relaxation -/

/-- Feasibility for the high-point relaxation of the MSCP binary bilevel program (Section 3,
`arXiv:2305.01697`): dropping follower optimality `(x, z) ∈ S(y)` and retaining only follower
feasibility `IsFollowerFeasibleMSCP G y x z` alongside `IsBinaryGridMask y` and `z = 1`. -/
def IsHighPointFeasibleMSCP {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) : Prop :=
  IsBinaryGridMask y ∧ z = 1 ∧ IsFollowerFeasibleMSCP G y x z

theorem isHighPointFeasibleMSCP_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    IsHighPointFeasibleMSCP G y x z =
      (IsBinaryGridMask y ∧ z = 1 ∧ IsFollowerFeasibleMSCP G y x z) :=
  rfl

@[simp] theorem isHighPointFeasibleMSCP_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} {z : ℝ} :
    IsHighPointFeasibleMSCP G y x z ↔
      IsBinaryGridMask y ∧ z = 1 ∧ IsFollowerFeasibleMSCP G y x z :=
  Iff.rfl

/-- Every bilevel-feasible solution is feasible for the high-point relaxation. -/
theorem IsBilevelFeasibleMSCP.isHighPointFeasibleMSCP {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} {z : ℝ}
    (h : IsBilevelFeasibleMSCP G y x z) :
    IsHighPointFeasibleMSCP G y x z :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every high-point feasible solution `(y, x, z)` has nonnegative leader objective
`∑ i j, y i j ≥ 0`. -/
theorem zero_le_sum_of_isHighPointFeasibleMSCP {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} {z : ℝ}
    (h : IsHighPointFeasibleMSCP G y x z) :
    (0 : ℝ) ≤ ∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y i j :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    rcases h.1 i j with h0 | h1 <;> linarith

/-- For every `s ≥ 2`, permuting two symbols of an $s^2 \times s^2$ Sudoku grid `G` produces a
distinct Sudoku grid `G' ≠ G`. -/
theorem exists_sudokuMatrixFinSq_ne {s : ℕ} (hs : 2 ≤ s)
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) :
    ∃ G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
      G'.IsSudokuMatrixFinSq ∧ G' ≠ G := by
  have hs2 : 1 < s ^ 2 := by nlinarith
  let d₀ : Fin (s ^ 2) := ⟨0, Nat.zero_lt_of_lt hs2⟩
  let d₁ : Fin (s ^ 2) := ⟨1, hs2⟩
  have hd : d₀ ≠ d₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let σ : Equiv.Perm (Fin (s ^ 2)) := Equiv.swap d₀ d₁
  refine ⟨Matrix.sudokuSymbolRelabel σ G, hG.sudokuSymbolRelabel σ, fun heq ↦ ?_⟩
  rcases Finite.surjective_of_injective (hG.row_injective d₀) d₀ with ⟨j, hj⟩
  have hcell : Matrix.sudokuSymbolRelabel σ G d₀ j = G d₀ j := congrFun (congrFun heq d₀) j
  rw [Matrix.sudokuSymbolRelabel_apply, hj] at hcell
  dsimp only [σ] at hcell
  rw [Equiv.swap_apply_left] at hcell
  exact hd hcell.symm

/-- High-point relaxation triviality (Section 3, `arXiv:2305.01697`): for every `s ≥ 2` and
every Sudoku grid `G`, setting `y = 0` (zero clues), `z = 1`, and `x = gridIndicatorVar G'` for a
distinct Sudoku grid `G' ≠ G` yields a high-point feasible solution with objective value `0`. -/
theorem exists_highPointFeasibleMSCP_zero_clues {s : ℕ} (hs : 2 ≤ s)
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) :
    ∃ G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
      G'.IsSudokuMatrixFinSq ∧ G' ≠ G ∧
      IsHighPointFeasibleMSCP G 0 (gridIndicatorVar G') 1 ∧
      (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2),
        (0 : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) i j) = 0 := by
  rcases exists_sudokuMatrixFinSq_ne hs hG with ⟨G', hG', hne⟩
  refine ⟨G', hG', hne, ⟨fun _ _ ↦ Or.inl rfl, rfl, isSudokuILPFeasible_gridIndicatorVar hG',
    fun i j ↦ by rw [Matrix.zero_apply, gridIndicatorVar_apply]; split_ifs <;> linarith, ?_,
    Or.inr rfl⟩, by simp⟩
  have hsum_le : (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), gridIndicatorVar G' i j (G i j)) ≤
      ∑ _i : Fin (s ^ 2), ∑ _j : Fin (s ^ 2), (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [gridIndicatorVar_apply]; split_ifs <;> linarith
  have huniv : (∑ _i : Fin (s ^ 2), ∑ _j : Fin (s ^ 2), (1 : ℝ)) = ((s ^ 4 : ℕ) : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_cast; ring
  linarith

/-- Global-minimum optimality of the zero-clue high-point relaxation solution (`arXiv:2305.01697`,
Section 3): for every `s ≥ 2` and Sudoku grid `G`, there exists a distinct Sudoku grid `G' ≠ G`
such that `(0, gridIndicatorVar G', 1)` is high-point feasible and achieves the global minimum
leader objective `0` over all `IsHighPointFeasibleMSCP G y x z`. -/
theorem isMin_highPointFeasibleMSCP_zero_clues {s : ℕ} (hs : 2 ≤ s)
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) :
    ∃ G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
      G'.IsSudokuMatrixFinSq ∧ G' ≠ G ∧
      IsHighPointFeasibleMSCP G 0 (gridIndicatorVar G') 1 ∧
      (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2),
        (0 : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) i j) = 0 ∧
      ∀ y x z, IsHighPointFeasibleMSCP G y x z →
        (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2),
          (0 : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) i j) ≤
          ∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y i j := by
  rcases exists_highPointFeasibleMSCP_zero_clues hs hG with ⟨G', hG', hne, hfeas, hsum⟩
  exact ⟨G', hG', hne, hfeas, hsum, fun y x z h ↦
    hsum.symm ▸ zero_le_sum_of_isHighPointFeasibleMSCP h⟩

/-- In contrast to the high-point relaxation, zero clues (`y = 0`) is never bilevel feasible for
`s ≥ 2`. -/
theorem not_isBilevelFeasibleMSCP_zero_clues {s : ℕ} (hs : 2 ≤ s)
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq)
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) (z : ℝ) :
    ¬ IsBilevelFeasibleMSCP G 0 x z := by
  rintro ⟨_, rfl, _, hmin⟩
  rcases exists_sudokuMatrixFinSq_ne hs hG with ⟨G', hG', hne⟩
  have h0mask : IsBinaryGridMask (0 : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) :=
    fun _ _ ↦ Or.inl rfl
  have h0 : ∃ x₀, IsFollowerFeasibleMSCP G 0 x₀ 0 := by
    rw [isFollowerFeasibleMSCP_zero_iff h0mask]
    exact ⟨G', ⟨hG', fun i j c hc ↦ by simp [puzzleOfGridMask_apply] at hc⟩, hne⟩
  rcases h0 with ⟨x₀, hfeas0⟩
  linarith [hmin x₀ 0 hfeas0]

end Papers.arxiv_2305_01697
