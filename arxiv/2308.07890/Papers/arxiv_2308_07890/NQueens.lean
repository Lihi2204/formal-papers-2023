module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Zhao, Ziyan An, Meiyi Ma, Taylor
   Johnson, "EduSAT: A Pedagogical Tool for Theory and Applications of Boolean Satisfiability",
   arXiv:2308.07890, https://arxiv.org/abs/2308.07890. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2308_07890.SMT
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

/-!
# N-Queens Reduction to EduSAT Integer SMT

Formalizes EduSAT's N-Queens SMT reduction from Section 2.2 (`main.tex:84`) of
`arXiv:2308.07890`: placing `n` mutually non-attacking queens on an `n × n` chessboard is
encoded as an equivalent integer SMT problem in which each variable `i : Fin n` represents
column `i`, its integer assignment in `{0, …, n - 1}` represents the row index of the queen in
column `i`, and the constraints prohibit any two queens from sharing a row or a diagonal.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2308_07890.QueensAttack`, `Papers.arxiv_2308_07890.IsValidNQueensBoard`:
  board-level definition of a valid `n`-queens placement on `Fin n × Fin n`.
* `Papers.arxiv_2308_07890.nQueensSMT`, `Papers.arxiv_2308_07890.nQueensDom`,
  `Papers.arxiv_2308_07890.nQueensVars`: EduSAT's integer SMT formula for `n`-queens over
  columns `Fin n` and row domain `{0, …, n - 1}`.

## Main results

* `Papers.arxiv_2308_07890.isValidNQueensBoard_iff_exists_rowFn`: board-level placements
  correspond bijectively to column-to-row functions avoiding row and diagonal conflicts.
* `Papers.arxiv_2308_07890.nQueensSMT_satisfiableIn_iff_exists_board`: exact equivalence
  between satisfiability of `nQueensSMT n` in `{0, …, n - 1}` and existence of a valid
  `n`-queens placement (`main.tex:84`).
* `Papers.arxiv_2308_07890.smtSolveBacktrack_nQueens_isSome_iff`: end-to-end soundness and
  completeness of solving `n`-queens with EduSAT's finite-domain SMT solver.
* `Papers.arxiv_2308_07890.nQueens_not_sat_two`,
  `Papers.arxiv_2308_07890.nQueens_not_sat_three`,
  `Papers.arxiv_2308_07890.nQueens_sat_four`,
  `Papers.arxiv_2308_07890.nQueens_sat_eight`: impossibility for `n = 2, 3` and explicit
  witnesses for `n = 4` and `n = 8`.
-/

public section

namespace Papers.arxiv_2308_07890

/-! ### Board-level N-Queens definition and column-function representation -/

/-- Two chessboard squares `(c₁, r₁)` and `(c₂, r₂)` on an `n × n` board attack each other
if they lie in the same column, same row, or same diagonal (`main.tex:84`). -/
def QueensAttack {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ |(p.1.val : ℤ) - q.1.val| = |(p.2.val : ℤ) - q.2.val|

/-- A valid `n`-queens board placement: a set of exactly `n` squares on the `n × n` board such
that no two distinct queens attack each other (`main.tex:84`). -/
def IsValidNQueensBoard (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  S.card = n ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ QueensAttack p q

/-- Board-level `n`-queens placements correspond precisely to column-to-row functions
`row : Fin n → Fin n` with no shared rows or diagonals (`main.tex:84`). -/
theorem isValidNQueensBoard_iff_exists_rowFn (n : ℕ) (S : Finset (Fin n × Fin n)) :
    IsValidNQueensBoard n S ↔
      ∃ row : Fin n → Fin n,
        S = Finset.univ.image (fun c : Fin n => (c, row c)) ∧
        ∀ i j : Fin n, i ≠ j →
          row i ≠ row j ∧ |((row i).val : ℤ) - (row j).val| ≠ |(i.val : ℤ) - j.val| := by
  classical
  constructor
  · rintro ⟨hcard, hnoatt⟩
    have hinj : Set.InjOn Prod.fst (S : Set (Fin n × Fin n)) := by
      intro p hp q hq heq
      by_contra hne
      exact hnoatt p hp q hq hne (Or.inl heq)
    have hcard_img : (S.image Prod.fst).card = n := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    have himg_univ : S.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard_img, Fintype.card_fin])
    have hex : ∀ c : Fin n, ∃ r : Fin n, (c, r) ∈ S := by
      intro c
      have hc : c ∈ S.image Prod.fst := himg_univ ▸ Finset.mem_univ c
      obtain ⟨⟨c', r⟩, hmem, heq⟩ := Finset.mem_image.mp hc
      dsimp only at heq
      subst heq
      exact ⟨r, hmem⟩
    let row : Fin n → Fin n := fun c => (hex c).choose
    have hrow_mem : ∀ c : Fin n, (c, row c) ∈ S := fun c => (hex c).choose_spec
    refine ⟨row, ?_, ?_⟩
    · ext ⟨c, r⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · intro hcr
        have heq : (c, r) = (c, row c) := hinj hcr (hrow_mem c) rfl
        exact ⟨c, rfl, (Prod.mk.inj heq).2.symm⟩
      · rintro ⟨c', rfl, rfl⟩
        exact hrow_mem c'
    · intro i j hij
      have hne : (i, row i) ≠ (j, row j) := fun h => hij (congrArg Prod.fst h)
      have hna := hnoatt (i, row i) (hrow_mem i) (j, row j) (hrow_mem j) hne
      simp only [QueensAttack, not_or] at hna
      exact ⟨hna.2.1, fun hdiag => hna.2.2 hdiag.symm⟩
  · rintro ⟨row, rfl, hvalid⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ,
        Fintype.card_fin]
    · intro p hp q hq hpq hatt
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      have hij : i ≠ j := fun h => hpq (by subst h; rfl)
      obtain ⟨hrow, hdiag⟩ := hvalid i j hij
      rcases hatt with hcol | hr | hd
      · exact hij hcol
      · exact hrow hr
      · exact hdiag hd.symm

/-! ### EduSAT's N-Queens SMT encoding (`main.tex:84`) -/

/-- Row domain `{0, 1, …, n - 1}` encoded as a list of integers. -/
def nQueensDom (n : ℕ) : List ℤ :=
  (List.range n).map Int.ofNat

/-- Column variable list `[0, 1, …, n - 1]`. -/
def nQueensVars (n : ℕ) : List (Fin n) :=
  List.finRange n

/-- Membership characterization for `nQueensDom n`. -/
theorem mem_nQueensDom_iff (n : ℕ) (z : ℤ) :
    z ∈ nQueensDom n ↔ 0 ≤ z ∧ z < n := by
  simp only [nQueensDom, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr hk⟩
  · rintro ⟨h0, hlt⟩
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg h0⟩
    omega

/-- SMT constraint stating that queens in columns `i` and `j` do not share a row (`q_i ≠ q_j`). -/
def noSameRow {n : ℕ} (i j : Fin n) : SMTFormula (Fin n) :=
  .not (.atom ⟨.eq, .var i, .var j⟩)

/-- SMT constraint stating that queens in columns `i` and `j` do not share a main diagonal
(`q_i - q_j ≠ i - j`). -/
def noSameMainDiag {n : ℕ} (i j : Fin n) : SMTFormula (Fin n) :=
  .not (.atom ⟨.eq, .sub (.var i) (.var j), .const ((i.val : ℤ) - j.val)⟩)

/-- SMT constraint stating that queens in columns `i` and `j` do not share an anti-diagonal
(`q_i - q_j ≠ j - i`). -/
def noSameAntiDiag {n : ℕ} (i j : Fin n) : SMTFormula (Fin n) :=
  .not (.atom ⟨.eq, .sub (.var i) (.var j), .const ((j.val : ℤ) - i.val)⟩)

/-- Pairwise non-attacking SMT clauses for all column pairs `i < j` (`main.tex:84`). -/
def nQueensPairConstraints (n : ℕ) : List (SMTFormula (Fin n)) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i.val < j.val)).map fun j =>
      .and (noSameRow i j) (.and (noSameMainDiag i j) (noSameAntiDiag i j))

/-- **EduSAT's N-Queens SMT formula** (`main.tex:84`): conjunction of row and diagonal
non-attacking constraints over all distinct column pairs `i < j`. -/
def nQueensSMT (n : ℕ) : SMTFormula (Fin n) :=
  SMTFormula.bigAnd (nQueensPairConstraints n)

private theorem abs_sub_ne_iff (a b c : ℤ) :
    |a - b| ≠ |c| ↔ a - b ≠ c ∧ a - b ≠ -c := by
  constructor
  · intro h
    refine ⟨fun h1 => h (by rw [h1]), fun h2 => h (by rw [h2, abs_neg])⟩
  · rintro ⟨h1, h2⟩ heq
    rcases abs_eq_abs.mp heq with h | h
    · exact h1 h
    · exact h2 h

/-- Exact semantic characterization of EduSAT's N-Queens SMT formula (`main.tex:84`). -/
theorem nQueensSMT_eval?_eq_some_true_iff (n : ℕ) (ρ : Fin n → ℤ) :
    (nQueensSMT n).eval? ρ = some true ↔
      ∀ i j : Fin n, i ≠ j → ρ i ≠ ρ j ∧ |ρ i - ρ j| ≠ |(i.val : ℤ) - j.val| := by
  simp only [nQueensSMT, SMTFormula.eval?_bigAnd_eq_some_true_iff, nQueensPairConstraints,
    List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · intro h i j hij
    have hpair : ∀ a b : Fin n, a.val < b.val →
        ρ a ≠ ρ b ∧ |ρ a - ρ b| ≠ |(a.val : ℤ) - b.val| := by
      intro a b hab
      have hclause := h _ ⟨a, b, hab, rfl⟩
      simp only [SMTFormula.eval?_and_eq_some_true_iff, noSameRow, noSameMainDiag, noSameAntiDiag,
        SMTFormula.eval?_not_eq_some_true_iff, SMTFormula.eval?_atom] at hclause
      obtain ⟨hrow, hmain, hanti⟩ := hclause
      rw [ArithAtom.eval?_eq_of_some (ArithExpr.eval?_var ρ a) (ArithExpr.eval?_var ρ b)] at hrow
      rw [ArithAtom.eval?_eq_of_some
        (ArithExpr.eval?_sub_of_some (ArithExpr.eval?_var ρ a) (ArithExpr.eval?_var ρ b))
        (ArithExpr.eval?_const ρ _)] at hmain hanti
      simp only [Option.some.injEq, decide_eq_false_iff_not] at hrow hmain hanti
      refine ⟨hrow, (abs_sub_ne_iff _ _ _).mpr ⟨hmain, ?_⟩⟩
      intro heq
      exact hanti (by omega)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpair i j hlt
    · obtain ⟨hrow, hdiag⟩ := hpair j i hgt
      refine ⟨hrow.symm, ?_⟩
      rwa [abs_sub_comm (ρ i) (ρ j), abs_sub_comm (i.val : ℤ) (j.val : ℤ)]
  · rintro h _ ⟨i, j, hij, rfl⟩
    have hne : i ≠ j := fun heq => Nat.lt_irrefl i.val (heq ▸ hij)
    obtain ⟨hrow, hdiag⟩ := h i j hne
    obtain ⟨hmain, hanti⟩ := (abs_sub_ne_iff _ _ _).mp hdiag
    simp only [SMTFormula.eval?_and_eq_some_true_iff, noSameRow, noSameMainDiag, noSameAntiDiag,
      SMTFormula.eval?_not_eq_some_true_iff, SMTFormula.eval?_atom]
    rw [ArithAtom.eval?_eq_of_some (ArithExpr.eval?_var ρ i) (ArithExpr.eval?_var ρ j)]
    rw [ArithAtom.eval?_eq_of_some
      (ArithExpr.eval?_sub_of_some (ArithExpr.eval?_var ρ i) (ArithExpr.eval?_var ρ j))
      (ArithExpr.eval?_const ρ ((i.val : ℤ) - j.val))]
    rw [ArithAtom.eval?_eq_of_some
      (ArithExpr.eval?_sub_of_some (ArithExpr.eval?_var ρ i) (ArithExpr.eval?_var ρ j))
      (ArithExpr.eval?_const ρ ((j.val : ℤ) - i.val))]
    simp only [Option.some.injEq, decide_eq_false_iff_not]
    exact ⟨hrow, hmain, fun heq => hanti (by omega)⟩

/-- **Faithful N-Queens-to-SMT Reduction Equivalence** (`main.tex:84`): EduSAT's N-Queens SMT
formula `nQueensSMT n` is satisfiable over `{0, …, n - 1}` iff there exists a valid `n`-queens
placement on the `n × n` chessboard. -/
theorem nQueensSMT_satisfiableIn_iff_exists_board (n : ℕ) :
    (nQueensSMT n).SatisfiableIn (nQueensDom n) (nQueensVars n) ↔
      ∃ S : Finset (Fin n × Fin n), IsValidNQueensBoard n S := by
  rw [SMTFormula.satisfiableIn_iff]
  constructor
  · rintro ⟨ρ, hdom, hsat⟩
    have hvalid := (nQueensSMT_eval?_eq_some_true_iff n ρ).mp hsat
    have hbounds : ∀ c : Fin n, 0 ≤ ρ c ∧ ρ c < n := fun c =>
      (mem_nQueensDom_iff n (ρ c)).mp (hdom c (List.mem_finRange c))
    let row : Fin n → Fin n := fun c => ⟨(ρ c).toNat, by have := hbounds c; omega⟩
    have hrow_coe : ∀ c : Fin n, ((row c).val : ℤ) = ρ c := fun c => by
      simp only [row]
      exact Int.toNat_of_nonneg (hbounds c).1
    refine ⟨Finset.univ.image (fun c : Fin n => (c, row c)),
      (isValidNQueensBoard_iff_exists_rowFn n _).mpr ⟨row, rfl, fun i j hij => ?_⟩⟩
    obtain ⟨hneq, hdiag⟩ := hvalid i j hij
    refine ⟨fun heq => hneq (by rw [← hrow_coe i, ← hrow_coe j, heq]), ?_⟩
    simpa only [hrow_coe] using hdiag
  · rintro ⟨S, hS⟩
    obtain ⟨row, -, hvalid⟩ := (isValidNQueensBoard_iff_exists_rowFn n S).mp hS
    let ρ : Fin n → ℤ := fun c => (row c).val
    refine ⟨ρ, fun c _ => (mem_nQueensDom_iff n (ρ c)).mpr
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (row c).isLt⟩, ?_⟩
    rw [nQueensSMT_eval?_eq_some_true_iff]
    intro i j hij
    obtain ⟨hneq, hdiag⟩ := hvalid i j hij
    exact ⟨fun heq => hneq (Fin.ext (Int.ofNat.inj heq)), hdiag⟩

/-- **End-to-end N-Queens solving via EduSAT's backtracking SMT solver** (`main.tex:84`):
`smtSolveBacktrack` succeeds on `nQueensSMT n` over `{0, …, n - 1}` iff the `n`-queens problem
has a valid board solution. -/
theorem smtSolveBacktrack_nQueens_isSome_iff (n : ℕ) :
    (smtSolveBacktrack (nQueensDom n) (nQueensVars n) (nQueensSMT n)).isSome ↔
      ∃ S : Finset (Fin n × Fin n), IsValidNQueensBoard n S := by
  have hnd : (nQueensVars n).Nodup := List.nodup_finRange n
  have hcov : ∀ v ∈ (nQueensSMT n).vars, v ∈ nQueensVars n := fun v _ => List.mem_finRange v
  exact (smtSolveBacktrack_isSome_iff hnd hcov).trans
    (nQueensSMT_satisfiableIn_iff_exists_board n)

/-! ### Concrete impossibility results and non-degenerate witnesses (`n = 2, 3, 4, 8`) -/

/-- No valid `2`-queens placement exists on a `2 × 2` chessboard. -/
theorem nQueens_not_sat_two : ¬ ∃ S : Finset (Fin 2 × Fin 2), IsValidNQueensBoard 2 S := by
  rintro ⟨S, hS⟩
  obtain ⟨row, -, hvalid⟩ := (isValidNQueensBoard_iff_exists_rowFn 2 S).mp hS
  have h01 := hvalid 0 1 (by decide)
  have hr0 := (row 0).isLt
  have hr1 := (row 1).isLt
  have hne : (row 0).val ≠ (row 1).val := fun h => h01.1 (Fin.ext h)
  have ⟨hd1, hd2⟩ := (abs_sub_ne_iff _ _ _).mp h01.2
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at hd1 hd2
  omega

/-- No valid `3`-queens placement exists on a `3 × 3` chessboard. -/
theorem nQueens_not_sat_three : ¬ ∃ S : Finset (Fin 3 × Fin 3), IsValidNQueensBoard 3 S := by
  rintro ⟨S, hS⟩
  obtain ⟨row, -, hvalid⟩ := (isValidNQueensBoard_iff_exists_rowFn 3 S).mp hS
  have h01 := hvalid 0 1 (by decide)
  have h02 := hvalid 0 2 (by decide)
  have h12 := hvalid 1 2 (by decide)
  have hr0 := (row 0).isLt
  have hr1 := (row 1).isLt
  have hr2 := (row 2).isLt
  have hne01 : (row 0).val ≠ (row 1).val := fun h => h01.1 (Fin.ext h)
  have hne02 : (row 0).val ≠ (row 2).val := fun h => h02.1 (Fin.ext h)
  have hne12 : (row 1).val ≠ (row 2).val := fun h => h12.1 (Fin.ext h)
  have ⟨ha1, ha2⟩ := (abs_sub_ne_iff _ _ _).mp h01.2
  have ⟨hb1, hb2⟩ := (abs_sub_ne_iff _ _ _).mp h02.2
  have ⟨hc1, hc2⟩ := (abs_sub_ne_iff _ _ _).mp h12.2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at ha1 ha2 hb1 hb2 hc1 hc2
  omega

/-- Valid `4`-queens placement (`[1, 3, 0, 2]`) and satisfiability of `nQueensSMT 4`. -/
theorem nQueens_sat_four :
    (∃ S : Finset (Fin 4 × Fin 4), IsValidNQueensBoard 4 S) ∧
      (nQueensSMT 4).SatisfiableIn (nQueensDom 4) (nQueensVars 4) := by
  let row : Fin 4 → Fin 4 := ![1, 3, 0, 2]
  have hcheck : ∀ i j : Fin 4, i ≠ j →
      row i ≠ row j ∧ |((row i).val : ℤ) - (row j).val| ≠ |(i.val : ℤ) - j.val| := by
    decide
  have hboard : ∃ S : Finset (Fin 4 × Fin 4), IsValidNQueensBoard 4 S :=
    ⟨Finset.univ.image (fun c => (c, row c)),
      (isValidNQueensBoard_iff_exists_rowFn 4 _).mpr ⟨row, rfl, hcheck⟩⟩
  exact ⟨hboard, (nQueensSMT_satisfiableIn_iff_exists_board 4).mpr hboard⟩

/-- Valid `8`-queens placement on the classical `8 × 8` chessboard (`[0, 4, 7, 5, 2, 6, 1, 3]`)
and satisfiability of `nQueensSMT 8`. -/
theorem nQueens_sat_eight :
    (∃ S : Finset (Fin 8 × Fin 8), IsValidNQueensBoard 8 S) ∧
      (nQueensSMT 8).SatisfiableIn (nQueensDom 8) (nQueensVars 8) := by
  let row : Fin 8 → Fin 8 := ![0, 4, 7, 5, 2, 6, 1, 3]
  have hcheck : ∀ i j : Fin 8, i ≠ j →
      row i ≠ row j ∧ |((row i).val : ℤ) - (row j).val| ≠ |(i.val : ℤ) - j.val| := by
    decide
  have hboard : ∃ S : Finset (Fin 8 × Fin 8), IsValidNQueensBoard 8 S :=
    ⟨Finset.univ.image (fun c => (c, row c)),
      (isValidNQueensBoard_iff_exists_rowFn 8 _).mpr ⟨row, rfl, hcheck⟩⟩
  exact ⟨hboard, (nQueensSMT_satisfiableIn_iff_exists_board 8).mpr hboard⟩

end Papers.arxiv_2308_07890
