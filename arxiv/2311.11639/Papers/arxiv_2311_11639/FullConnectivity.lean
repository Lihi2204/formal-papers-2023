module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Este Jaloveckas, Minh Tham Pham
   Nguyen, Lilly Palackal, Jeanette Miriam Lorenz, Hans Ehm, "Efficient learning of Sparse Pauli
   Lindblad models for fully connected qubit topology", arXiv:2311.11639 (v1),
   https://arxiv.org/abs/2311.11639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2311_11639.Defs
import Mathlib.Data.Nat.Log

/-!
# Logarithmic Measurement-Basis Construction for Fully Connected Qubit Topologies

This module formalizes the divide-and-conquer Pauli-string construction and proof of the
logarithmic upper bound for fully connected `N`-qubit topologies `K_N` (`N ≥ 4`) in Jaloveckas,
Pham Nguyen, Palackal, Lorenz, and Ehm, `arXiv:2311.11639v1`, under standard Lean axioms:

* `divideConquerDepth`, `fullConnectivityBlockRows`, `fullConnectivityStringCount`: tree depth
  `⌈log₂(N - 2)⌉₊`, block-row count `1 + 2 ⌈log₂(N - 2)⌉₊`, and Pauli-string count
  `3 (1 + 2 ⌈log₂(N - 2)⌉₊)`, bridged to `Nat.clog 2 (N - 2)` and evaluated on `N ∈ {4,5,6,7}`.
* `sigmaX`, `sigmaY`, `sigmaZ`, `sigma0`, `sigma1`, `sigma2`, `columnPairProduct`,
  `diagonalPauliPairs`: column substrings, pair product `α ⊙ β`, and `{X, Y, Z}^{⊗ 2}` covers.
* `orangePhase1`, `orangePhase2`, `fullConnectivityBlockTable`, `fullConnectivityPauliStrings`:
  most-significant-bit-first divide-and-conquer orange phases, block table, and flattened
  `N`-qubit Pauli measurement-basis strings.
* `coversPauliPairsOnEdges_fullConnectivityPauliStrings`, `theorem_full_connectivity`,
  `theorem_full_connectivity_singlePauli`, `theorem_full_connectivity_completeGraph`,
  `exists_fullConnectivityBasis_matching_twoLocal`: `{X, Y, Z}^{⊗ 2}` edge-covering theorems
  and two-local SPL cycle-benchmarking sufficiency on `K_N`.

## Source correspondence

* `main.tex`, lines 141–190: Theorem 3
  (`theorem:full_connectivity`), Equations (2)–(3), and Figures 2–3
  (`fig:table_proof_theorem3`, `fig:devide_conquer`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_11639

/-! ### Logarithmic tree depth, block-row count, and Pauli-string count -/

/-- Binary-partition depth `⌈log₂(N - 2)⌉₊` for the `N - 2` orange columns of `K_N`. -/
noncomputable def divideConquerDepth (N : ℕ) : ℕ := ⌈Real.logb 2 ((N : ℝ) - 2)⌉₊
lemma divideConquerDepth_def (N : ℕ) :
    divideConquerDepth N = ⌈Real.logb 2 ((N : ℝ) - 2)⌉₊ := by rfl

/-- Number of three-string block-rows `1 + 2 ⌈log₂(N - 2)⌉₊` in the full-connectivity table. -/
noncomputable def fullConnectivityBlockRows (N : ℕ) : ℕ := 1 + 2 * divideConquerDepth N
lemma fullConnectivityBlockRows_def (N : ℕ) :
    fullConnectivityBlockRows N = 1 + 2 * divideConquerDepth N := by rfl

/-- Total number of `N`-qubit Pauli strings `3 (1 + 2 ⌈log₂(N - 2)⌉₊)` in the arrangement. -/
noncomputable def fullConnectivityStringCount (N : ℕ) : ℕ := 3 * fullConnectivityBlockRows N
lemma fullConnectivityStringCount_def (N : ℕ) :
    fullConnectivityStringCount N = 3 * fullConnectivityBlockRows N := by rfl

/-- Explicit expansion of `fullConnectivityStringCount N` matching `3(1 + 2⌈log₂(N - 2)⌉₊)`. -/
theorem fullConnectivityStringCount_eq_formula (N : ℕ) :
    fullConnectivityStringCount N = 3 * (1 + 2 * ⌈Real.logb 2 ((N : ℝ) - 2)⌉₊) := by rfl

/-- For `N ≥ 2`, `divideConquerDepth N` agrees with `Nat.clog 2 (N - 2)`. -/
theorem divideConquerDepth_eq_clog {N : ℕ} (hN : 2 ≤ N) :
    divideConquerDepth N = Nat.clog 2 (N - 2) := by
  rw [divideConquerDepth_def]
  have hsub : (N : ℝ) - 2 = ((N - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hN]; norm_num
  have htwo : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hsub, htwo, Real.natCeil_logb_natCast]

/-- Discrete `Nat.clog` expression for `fullConnectivityBlockRows N` when `2 ≤ N`. -/
theorem fullConnectivityBlockRows_eq_clog {N : ℕ} (hN : 2 ≤ N) :
    fullConnectivityBlockRows N = 1 + 2 * Nat.clog 2 (N - 2) := by
  rw [fullConnectivityBlockRows_def, divideConquerDepth_eq_clog hN]

/-- Discrete `Nat.clog` expression for `fullConnectivityStringCount N` when `2 ≤ N`. -/
theorem fullConnectivityStringCount_eq_clog {N : ℕ} (hN : 2 ≤ N) :
    fullConnectivityStringCount N = 3 * (1 + 2 * Nat.clog 2 (N - 2)) := by
  rw [fullConnectivityStringCount_def, fullConnectivityBlockRows_eq_clog hN]

/-- Monotonicity of `divideConquerDepth` for `2 ≤ M ≤ N`. -/
theorem divideConquerDepth_mono {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    divideConquerDepth M ≤ divideConquerDepth N := by
  rw [divideConquerDepth_eq_clog hM, divideConquerDepth_eq_clog (le_trans hM hMN)]
  exact Nat.clog_mono_right 2 (Nat.sub_le_sub_right hMN 2)

/-- Monotonicity of `fullConnectivityStringCount` for `2 ≤ M ≤ N`. -/
theorem fullConnectivityStringCount_mono {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    fullConnectivityStringCount M ≤ fullConnectivityStringCount N := by
  have h := divideConquerDepth_mono hM hMN
  rw [fullConnectivityStringCount_def, fullConnectivityStringCount_def,
    fullConnectivityBlockRows_def, fullConnectivityBlockRows_def]; omega

/-- For `N ≥ 4`, the divide-and-conquer depth is at least `1`. -/
theorem one_le_divideConquerDepth {N : ℕ} (hN : 4 ≤ N) : 1 ≤ divideConquerDepth N := by
  have h4 := divideConquerDepth_mono (by decide : 2 ≤ 4) hN
  have hval : divideConquerDepth 4 = 1 := by
    rw [divideConquerDepth_eq_clog (by decide)]; decide
  omega

/-- Every table has at least the initial block-row (`1 ≤ fullConnectivityBlockRows N`). -/
theorem one_le_fullConnectivityBlockRows (N : ℕ) : 1 ≤ fullConnectivityBlockRows N := by
  rw [fullConnectivityBlockRows_def]; omega

/-- For `N ≥ 4`, the table has at least `3` block-rows. -/
theorem three_le_fullConnectivityBlockRows {N : ℕ} (hN : 4 ≤ N) :
    3 ≤ fullConnectivityBlockRows N := by
  have h := one_le_divideConquerDepth hN; rw [fullConnectivityBlockRows_def]; omega

/-- For `N ≥ 4`, the construction uses at least `9` Pauli strings. -/
theorem nine_le_fullConnectivityStringCount {N : ℕ} (hN : 4 ≤ N) :
    9 ≤ fullConnectivityStringCount N := by
  have h := three_le_fullConnectivityBlockRows hN; rw [fullConnectivityStringCount_def]; omega

/-- The `N - 2` orange columns fit into `2 ^ divideConquerDepth N` binary addresses. -/
theorem sub_two_le_two_pow_divideConquerDepth {N : ℕ} (hN : 2 ≤ N) :
    N - 2 ≤ 2 ^ divideConquerDepth N := by
  rw [divideConquerDepth_eq_clog hN]; exact Nat.le_pow_clog (by decide) (N - 2)

@[simp] theorem divideConquerDepth_four : divideConquerDepth 4 = 1 := by
  rw [divideConquerDepth_eq_clog (by decide)]; decide
@[simp] theorem divideConquerDepth_five : divideConquerDepth 5 = 2 := by
  rw [divideConquerDepth_eq_clog (by decide)]; decide
@[simp] theorem divideConquerDepth_six : divideConquerDepth 6 = 2 := by
  rw [divideConquerDepth_eq_clog (by decide)]; decide
@[simp] theorem divideConquerDepth_seven : divideConquerDepth 7 = 3 := by
  rw [divideConquerDepth_eq_clog (by decide)]; decide
@[simp] theorem fullConnectivityBlockRows_seven : fullConnectivityBlockRows 7 = 7 := by
  rw [fullConnectivityBlockRows_def, divideConquerDepth_seven]
@[simp] theorem fullConnectivityStringCount_four : fullConnectivityStringCount 4 = 9 := by
  rw [fullConnectivityStringCount_def, fullConnectivityBlockRows_def, divideConquerDepth_four]
@[simp] theorem fullConnectivityStringCount_five : fullConnectivityStringCount 5 = 15 := by
  rw [fullConnectivityStringCount_def, fullConnectivityBlockRows_def, divideConquerDepth_five]
@[simp] theorem fullConnectivityStringCount_six : fullConnectivityStringCount 6 = 15 := by
  rw [fullConnectivityStringCount_def, fullConnectivityBlockRows_def, divideConquerDepth_six]
@[simp] theorem fullConnectivityStringCount_seven : fullConnectivityStringCount 7 = 21 := by
  rw [fullConnectivityStringCount_def, fullConnectivityBlockRows_seven]

/-! ### Column substrings `σ_X, σ_Y, σ_Z, σ_0, σ_1, σ_2` and element-wise pair product `⊙` -/

/-- A three-element column substring assigning a `NonIdPauli` basis across a block-row. -/
abbrev ColumnTriple : Type := Fin 3 → NonIdPauli

/-- Constant column substring `σ_X = [X, X, X]ᵀ`. -/
def sigmaX : ColumnTriple := ![.X, .X, .X]
/-- Constant column substring `σ_Y = [Y, Y, Y]ᵀ`. -/
def sigmaY : ColumnTriple := ![.Y, .Y, .Y]
/-- Constant column substring `σ_Z = [Z, Z, Z]ᵀ`. -/
def sigmaZ : ColumnTriple := ![.Z, .Z, .Z]
/-- Cyclic column substring `σ_0 = [X, Y, Z]ᵀ`. -/
def sigma0 : ColumnTriple := ![.X, .Y, .Z]
/-- Shifted cyclic column substring `σ_1 = [Y, Z, X]ᵀ`. -/
def sigma1 : ColumnTriple := ![.Y, .Z, .X]
/-- Doubly shifted cyclic column substring `σ_2 = [Z, X, Y]ᵀ`. -/
def sigma2 : ColumnTriple := ![.Z, .X, .Y]

lemma sigmaX_def : sigmaX = ![.X, .X, .X] := by rfl
lemma sigmaY_def : sigmaY = ![.Y, .Y, .Y] := by rfl
lemma sigmaZ_def : sigmaZ = ![.Z, .Z, .Z] := by rfl
lemma sigma0_def : sigma0 = ![.X, .Y, .Z] := by rfl
lemma sigma1_def : sigma1 = ![.Y, .Z, .X] := by rfl
lemma sigma2_def : sigma2 = ![.Z, .X, .Y] := by rfl

@[simp] lemma sigmaX_apply (s : Fin 3) : sigmaX s = .X := by fin_cases s <;> rfl
@[simp] lemma sigmaY_apply (s : Fin 3) : sigmaY s = .Y := by fin_cases s <;> rfl
@[simp] lemma sigmaZ_apply (s : Fin 3) : sigmaZ s = .Z := by fin_cases s <;> rfl
@[simp] lemma sigma0_zero : sigma0 0 = .X := by rfl
@[simp] lemma sigma0_one : sigma0 1 = .Y := by rfl
@[simp] lemma sigma0_two : sigma0 2 = .Z := by rfl
@[simp] lemma sigma1_zero : sigma1 0 = .Y := by rfl
@[simp] lemma sigma1_one : sigma1 1 = .Z := by rfl
@[simp] lemma sigma1_two : sigma1 2 = .X := by rfl
@[simp] lemma sigma2_zero : sigma2 0 = .Z := by rfl
@[simp] lemma sigma2_one : sigma2 1 = .X := by rfl
@[simp] lemma sigma2_two : sigma2 2 = .Y := by rfl

/-- Element-wise tensor/pair product `α ⊙ β` of two column substrings. -/
def columnPairProduct (α β : ColumnTriple) : Fin 3 → NonIdPauli × NonIdPauli :=
  fun s ↦ (α s, β s)
lemma columnPairProduct_def (α β : ColumnTriple) :
    columnPairProduct α β = fun s ↦ (α s, β s) := by rfl
@[simp] lemma columnPairProduct_apply (α β : ColumnTriple) (s : Fin 3) :
    columnPairProduct α β s = (α s, β s) := by rfl

/-- Diagonal two-qubit Pauli pairs `{XX, YY, ZZ}` inside `NonIdPauli × NonIdPauli`. -/
def diagonalPauliPairs : Set (NonIdPauli × NonIdPauli) := {p | p.1 = p.2}
lemma diagonalPauliPairs_def :
    diagonalPauliPairs = {p : NonIdPauli × NonIdPauli | p.1 = p.2} := by rfl
@[simp] lemma mem_diagonalPauliPairs_iff {p : NonIdPauli × NonIdPauli} :
    p ∈ diagonalPauliPairs ↔ p.1 = p.2 := by rfl

/-- Explicit enumeration `diagonalPauliPairs = {(X, X), (Y, Y), (Z, Z)}`. -/
theorem diagonalPauliPairs_eq_pairSet :
    diagonalPauliPairs = {(.X, .X), (.Y, .Y), (.Z, .Z)} := by
  ext ⟨p, q⟩; cases p <;> cases q <;> simp

/-- `sigma0 = [X, Y, Z]ᵀ` is a bijection `Fin 3 → NonIdPauli`. -/
theorem bijective_sigma0 : Function.Bijective sigma0 := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun p ↦ ?_⟩
  cases p <;> first | exact ⟨0, sigma0_zero⟩ | exact ⟨1, sigma0_one⟩ | exact ⟨2, sigma0_two⟩
/-- `sigma1 = [Y, Z, X]ᵀ` is a bijection `Fin 3 → NonIdPauli`. -/
theorem bijective_sigma1 : Function.Bijective sigma1 := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun p ↦ ?_⟩
  cases p <;> first | exact ⟨0, sigma1_zero⟩ | exact ⟨1, sigma1_one⟩ | exact ⟨2, sigma1_two⟩
/-- `sigma2 = [Z, X, Y]ᵀ` is a bijection `Fin 3 → NonIdPauli`. -/
theorem bijective_sigma2 : Function.Bijective sigma2 := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun p ↦ ?_⟩
  cases p <;> first | exact ⟨0, sigma2_zero⟩ | exact ⟨1, sigma2_one⟩ | exact ⟨2, sigma2_two⟩

/-- Pairing `[σ_X, σ_Y, σ_Z]` in Column 1 against any three surjective column triples `α, β, γ`
covers all of `{X, Y, Z}^{⊗ 2}`. -/
theorem cover_col_one_with_cyclic_triples {α β γ : ColumnTriple}
    (hα : Function.Surjective α) (hβ : Function.Surjective β) (hγ : Function.Surjective γ) :
    Set.range (columnPairProduct sigmaX α) ∪ Set.range (columnPairProduct sigmaY β) ∪
      Set.range (columnPairProduct sigmaZ γ) = Set.univ := by
  ext ⟨p, q⟩
  simp only [Set.mem_union, Set.mem_range, columnPairProduct_apply, sigmaX_apply,
    sigmaY_apply, sigmaZ_apply, Set.mem_univ, iff_true]
  cases p
  · obtain ⟨s, rfl⟩ := hα q; exact Or.inl (Or.inl ⟨s, rfl⟩)
  · obtain ⟨s, rfl⟩ := hβ q; exact Or.inl (Or.inr ⟨s, rfl⟩)
  · obtain ⟨s, rfl⟩ := hγ q; exact Or.inr ⟨s, rfl⟩

/-- Pairing `σ_0` with itself in Block-row 1 covers the diagonal `{XX, YY, ZZ}`. -/
theorem range_columnPairProduct_sigma0_self :
    Set.range (columnPairProduct sigma0 sigma0) = diagonalPauliPairs := by
  ext ⟨p, q⟩
  simp only [Set.mem_range, columnPairProduct_apply, Prod.mk.injEq, mem_diagonalPauliPairs_iff]
  refine ⟨fun ⟨_, hp, hq⟩ ↦ hp.symm.trans hq, fun hpq ↦ ?_⟩
  subst hpq; obtain ⟨s, rfl⟩ := bijective_sigma0.surjective p; exact ⟨s, rfl, rfl⟩

/-- Off-diagonal covering identity for Column 2 vs Column `k ≥ 3`:
`{σ_0 ⊙ σ_1, σ_0 ⊙ σ_2}` covers `{X, Y, Z}^{⊗ 2} \ {XX, YY, ZZ}`. -/
theorem cover_sigma0_sigma1_sigma2_compl_diag :
    Set.range (columnPairProduct sigma0 sigma1) ∪
      Set.range (columnPairProduct sigma0 sigma2) = diagonalPauliPairsᶜ := by
  ext ⟨p, q⟩
  simp only [Set.mem_union, Set.mem_range, columnPairProduct_apply, Prod.mk.injEq,
    Set.mem_compl_iff, mem_diagonalPauliPairs_iff]
  cases p <;> cases q <;> decide

/-- Combining `σ_0 ⊙ σ_0` with `σ_0 ⊙ σ_1` and `σ_0 ⊙ σ_2` covers `{X, Y, Z}^{⊗ 2}`. -/
theorem cover_sigma0_with_sigma0_sigma1_sigma2 :
    Set.range (columnPairProduct sigma0 sigma0) ∪
      (Set.range (columnPairProduct sigma0 sigma1) ∪
        Set.range (columnPairProduct sigma0 sigma2)) = Set.univ := by
  rw [range_columnPairProduct_sigma0_self, cover_sigma0_sigma1_sigma2_compl_diag,
    Set.union_compl_self]

/-- Off-diagonal covering identity for distinct orange columns `i, j ≥ 3`:
`{σ_1 ⊙ σ_2, σ_2 ⊙ σ_1}` covers `{X, Y, Z}^{⊗ 2} \ {XX, YY, ZZ}`. -/
theorem cover_sigma1_sigma2_swapped_compl_diag :
    Set.range (columnPairProduct sigma1 sigma2) ∪
      Set.range (columnPairProduct sigma2 sigma1) = diagonalPauliPairsᶜ := by
  ext ⟨p, q⟩
  simp only [Set.mem_union, Set.mem_range, columnPairProduct_apply, Prod.mk.injEq,
    Set.mem_compl_iff, mem_diagonalPauliPairs_iff]
  cases p <;> cases q <;> decide

/-- Combining `σ_0 ⊙ σ_0` with `σ_1 ⊙ σ_2` and `σ_2 ⊙ σ_1` covers `{X, Y, Z}^{⊗ 2}`. -/
theorem cover_sigma0_self_with_sigma1_sigma2_swapped :
    Set.range (columnPairProduct sigma0 sigma0) ∪
      (Set.range (columnPairProduct sigma1 sigma2) ∪
        Set.range (columnPairProduct sigma2 sigma1)) = Set.univ := by
  rw [range_columnPairProduct_sigma0_self, cover_sigma1_sigma2_swapped_compl_diag,
    Set.union_compl_self]

/-! ### Divide-and-conquer orange phases and full block/string tables -/

/-- Phase 1 of the divide-and-conquer orange assignment (most-significant bit first). -/
noncomputable def orangePhase1 (N : ℕ) (b : Fin (divideConquerDepth N))
    (c : Fin (N - 2)) : ColumnTriple :=
  if c.val.testBit (divideConquerDepth N - 1 - b.val) then sigma2 else sigma1
lemma orangePhase1_def (N : ℕ) (b : Fin (divideConquerDepth N)) (c : Fin (N - 2)) :
    orangePhase1 N b c =
      if c.val.testBit (divideConquerDepth N - 1 - b.val) then sigma2 else sigma1 := by rfl

/-- Phase 2 of the divide-and-conquer orange assignment, swapping `σ_1 ↔ σ_2`. -/
noncomputable def orangePhase2 (N : ℕ) (b : Fin (divideConquerDepth N))
    (c : Fin (N - 2)) : ColumnTriple :=
  if c.val.testBit (divideConquerDepth N - 1 - b.val) then sigma1 else sigma2
lemma orangePhase2_def (N : ℕ) (b : Fin (divideConquerDepth N)) (c : Fin (N - 2)) :
    orangePhase2 N b c =
      if c.val.testBit (divideConquerDepth N - 1 - b.val) then sigma1 else sigma2 := by rfl

/-- Every cell of `orangePhase1` is bijective `Fin 3 → NonIdPauli`. -/
theorem bijective_orangePhase1 (N : ℕ) (b : Fin (divideConquerDepth N)) (c : Fin (N - 2)) :
    Function.Bijective (orangePhase1 N b c) := by
  rw [orangePhase1_def]; split_ifs; exacts [bijective_sigma2, bijective_sigma1]
/-- Every cell of `orangePhase2` is bijective `Fin 3 → NonIdPauli`. -/
theorem bijective_orangePhase2 (N : ℕ) (b : Fin (divideConquerDepth N)) (c : Fin (N - 2)) :
    Function.Bijective (orangePhase2 N b c) := by
  rw [orangePhase2_def]; split_ifs; exacts [bijective_sigma1, bijective_sigma2]

/-- At any `(b, c)`, `orangePhase1` and `orangePhase2` take opposite values `{σ_1, σ_2}`. -/
theorem orangePhase1_phase2_opposite (N : ℕ) (b : Fin (divideConquerDepth N))
    (c : Fin (N - 2)) :
    (orangePhase1 N b c = sigma1 ∧ orangePhase2 N b c = sigma2) ∨
      (orangePhase1 N b c = sigma2 ∧ orangePhase2 N b c = sigma1) := by
  rw [orangePhase1_def, orangePhase2_def]
  by_cases hbit : c.val.testBit (divideConquerDepth N - 1 - b.val) <;> simp [hbit]

private lemma exists_bit_lt_ne_of_lt_two_pow {L x y : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (hxy : x ≠ y) : ∃ k < L, x.testBit k ≠ y.testBit k := by
  by_contra h; push Not at h; refine hxy (Nat.eq_of_testBit_eq fun k ↦ ?_)
  by_cases hk : k < L
  · exact h k hk
  · have hpow : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hpow)]

/-- Divide-and-conquer separation on orange columns: for any `c₁ ≠ c₂ : Fin (N - 2)` (`2 ≤ N`),
some level `b` yields `(σ_1, σ_2)` in one phase and `(σ_2, σ_1)` in the swapped phase. -/
theorem exists_level_separating_orange_columns {N : ℕ} (hN : 2 ≤ N)
    {c₁ c₂ : Fin (N - 2)} (hc : c₁ ≠ c₂) :
    ∃ b : Fin (divideConquerDepth N),
      (orangePhase1 N b c₁ = sigma1 ∧ orangePhase1 N b c₂ = sigma2 ∧
        orangePhase2 N b c₁ = sigma2 ∧ orangePhase2 N b c₂ = sigma1) ∨
      (orangePhase1 N b c₁ = sigma2 ∧ orangePhase1 N b c₂ = sigma1 ∧
        orangePhase2 N b c₁ = sigma1 ∧ orangePhase2 N b c₂ = sigma2) := by
  have hpow := sub_two_le_two_pow_divideConquerDepth hN
  obtain ⟨k, hk, hbit⟩ := exists_bit_lt_ne_of_lt_two_pow (lt_of_lt_of_le c₁.isLt hpow)
    (lt_of_lt_of_le c₂.isLt hpow) (fun h ↦ hc (Fin.ext h))
  let b : Fin (divideConquerDepth N) := ⟨divideConquerDepth N - 1 - k, by omega⟩
  have hbk : divideConquerDepth N - 1 - b.val = k := by dsimp only [b]; omega
  refine ⟨b, ?_⟩
  rw [orangePhase1_def, orangePhase1_def, orangePhase2_def, orangePhase2_def, hbk]
  cases hb₁ : c₁.val.testBit k <;> cases hb₂ : c₂.val.testBit k <;>
    first | exact (hbit (hb₁.trans hb₂.symm)).elim | simp

private lemma phase2_idx_lt {N r : ℕ} (hr1 : ¬ r ≤ divideConquerDepth N)
    (hrlt : r < fullConnectivityBlockRows N) :
    r - 1 - divideConquerDepth N < divideConquerDepth N := by
  rw [fullConnectivityBlockRows_def] at hrlt; omega
lemma div_three_lt_blockRows {N k : ℕ} (hk : k < fullConnectivityStringCount N) :
    k / 3 < fullConnectivityBlockRows N := by
  rw [fullConnectivityStringCount_def] at hk; omega

/-- Full block-table assignment of column triples for `K_N`: `[σ_X, σ_Y, σ_Z]` in Column 0,
`σ_0` in Column 1 and Row 0 (`q ≥ 1`), and `orangePhase1`/`orangePhase2` in `q ≥ 2, r ≥ 1`. -/
noncomputable def fullConnectivityBlockTable (N : ℕ)
    (r : Fin (fullConnectivityBlockRows N)) (q : Fin N) : ColumnTriple :=
  if hq0 : q.val = 0 then
    if r.val % 3 = 0 then sigmaX else if r.val % 3 = 1 then sigmaY else sigmaZ
  else if hq1 : q.val = 1 then sigma0
  else if hr0 : r.val = 0 then sigma0
  else if hr1 : r.val ≤ divideConquerDepth N then
    orangePhase1 N ⟨r.val - 1, by omega⟩ ⟨q.val - 2, by omega⟩
  else
    orangePhase2 N ⟨r.val - 1 - divideConquerDepth N, phase2_idx_lt hr1 r.isLt⟩
      ⟨q.val - 2, by omega⟩

@[simp] lemma fullConnectivityBlockTable_col_zero {N : ℕ}
    (r : Fin (fullConnectivityBlockRows N)) {q : Fin N} (hq : q.val = 0) :
    fullConnectivityBlockTable N r q =
      if r.val % 3 = 0 then sigmaX else if r.val % 3 = 1 then sigmaY else sigmaZ := by
  simp [fullConnectivityBlockTable, hq]
@[simp] lemma fullConnectivityBlockTable_col_one {N : ℕ}
    (r : Fin (fullConnectivityBlockRows N)) {q : Fin N} (hq : q.val = 1) :
    fullConnectivityBlockTable N r q = sigma0 := by
  simp [fullConnectivityBlockTable, hq]
@[simp] lemma fullConnectivityBlockTable_row_zero_of_one_le {N : ℕ}
    {r : Fin (fullConnectivityBlockRows N)} (hr : r.val = 0) {q : Fin N} (hq : 1 ≤ q.val) :
    fullConnectivityBlockTable N r q = sigma0 := by
  have hq0 : q.val ≠ 0 := by omega
  by_cases hq1 : q.val = 1 <;> simp [fullConnectivityBlockTable, hq0, hq1, hr]

/-- Row index of level `b` in Phase 1 inside `Fin (fullConnectivityBlockRows N)`. -/
noncomputable def phase1RowIndex (N : ℕ) (b : Fin (divideConquerDepth N)) :
    Fin (fullConnectivityBlockRows N) :=
  ⟨1 + b.val, by rw [fullConnectivityBlockRows_def]; omega⟩
/-- Row index of level `b` in Phase 2 inside `Fin (fullConnectivityBlockRows N)`. -/
noncomputable def phase2RowIndex (N : ℕ) (b : Fin (divideConquerDepth N)) :
    Fin (fullConnectivityBlockRows N) :=
  ⟨1 + divideConquerDepth N + b.val, by rw [fullConnectivityBlockRows_def]; omega⟩

@[simp] lemma fullConnectivityBlockTable_phase1RowIndex {N : ℕ}
    (b : Fin (divideConquerDepth N)) {q : Fin N} (hq : 2 ≤ q.val) :
    fullConnectivityBlockTable N (phase1RowIndex N b) q =
      orangePhase1 N b ⟨q.val - 2, by omega⟩ := by
  have hq0 : q.val ≠ 0 := by omega
  have hq1 : q.val ≠ 1 := by omega
  have hr0 : (phase1RowIndex N b).val ≠ 0 := by simp [phase1RowIndex]
  have hr1 : (phase1RowIndex N b).val ≤ divideConquerDepth N := by
    simp [phase1RowIndex]; omega
  simp only [fullConnectivityBlockTable, hq0, hq1, hr0, hr1, ↓reduceDIte]
  congr 1; ext; simp [phase1RowIndex]

@[simp] lemma fullConnectivityBlockTable_phase2RowIndex {N : ℕ}
    (b : Fin (divideConquerDepth N)) {q : Fin N} (hq : 2 ≤ q.val) :
    fullConnectivityBlockTable N (phase2RowIndex N b) q =
      orangePhase2 N b ⟨q.val - 2, by omega⟩ := by
  have hq0 : q.val ≠ 0 := by omega
  have hq1 : q.val ≠ 1 := by omega
  have hr0 : (phase2RowIndex N b).val ≠ 0 := by simp [phase2RowIndex]
  have hr1 : ¬ (phase2RowIndex N b).val ≤ divideConquerDepth N := by
    simp [phase2RowIndex]; omega
  simp only [fullConnectivityBlockTable, hq0, hq1, hr0, hr1, ↓reduceDIte]
  congr 1; ext; simp [phase2RowIndex]; omega

/-- Every entry of `fullConnectivityBlockTable` in Columns `q ≥ 1` is bijective. -/
theorem bijective_fullConnectivityBlockTable_of_one_le {N : ℕ}
    (r : Fin (fullConnectivityBlockRows N)) {q : Fin N} (hq : 1 ≤ q.val) :
    Function.Bijective (fullConnectivityBlockTable N r q) := by
  have hq0 : q.val ≠ 0 := by omega
  by_cases hq1 : q.val = 1
  · rw [fullConnectivityBlockTable_col_one r hq1]; exact bijective_sigma0
  · by_cases hr0 : r.val = 0
    · rw [fullConnectivityBlockTable_row_zero_of_one_le hr0 hq]; exact bijective_sigma0
    · by_cases hr1 : r.val ≤ divideConquerDepth N <;>
        simp only [fullConnectivityBlockTable, hq0, hq1, hr0, hr1, ↓reduceDIte]
      · exact bijective_orangePhase1 N _ _
      · exact bijective_orangePhase2 N _ _

/-- Flattened string index `3 * r + s` in `Fin (fullConnectivityStringCount N)`. -/
noncomputable def blockRowSubIndex (N : ℕ) (r : Fin (fullConnectivityBlockRows N))
    (s : Fin 3) : Fin (fullConnectivityStringCount N) :=
  ⟨3 * r.val + s.val, by have hr := r.isLt; rw [fullConnectivityStringCount_def]; omega⟩

/-- Flattened family of `3 (1 + 2 ⌈log₂(N - 2)⌉₊)` `N`-qubit Pauli measurement-basis strings. -/
noncomputable def fullConnectivityPauliStrings (N : ℕ)
    (k : Fin (fullConnectivityStringCount N)) (q : Fin N) : NonIdPauli :=
  fullConnectivityBlockTable N ⟨k.val / 3, div_three_lt_blockRows k.isLt⟩ q
    ⟨k.val % 3, by omega⟩
lemma fullConnectivityPauliStrings_def (N : ℕ) (k : Fin (fullConnectivityStringCount N))
    (q : Fin N) :
    fullConnectivityPauliStrings N k q =
      fullConnectivityBlockTable N ⟨k.val / 3, div_three_lt_blockRows k.isLt⟩ q
        ⟨k.val % 3, by omega⟩ := by rfl

@[simp] lemma fullConnectivityPauliStrings_blockRowSubIndex (N : ℕ)
    (r : Fin (fullConnectivityBlockRows N)) (s : Fin 3) (q : Fin N) :
    fullConnectivityPauliStrings N (blockRowSubIndex N r s) q =
      fullConnectivityBlockTable N r q s := by
  rw [fullConnectivityPauliStrings_def]
  have hr : (⟨(blockRowSubIndex N r s).val / 3,
      div_three_lt_blockRows (blockRowSubIndex N r s).isLt⟩ :
      Fin (fullConnectivityBlockRows N)) = r := by ext; dsimp [blockRowSubIndex]; omega
  have hs : (⟨(blockRowSubIndex N r s).val % 3, by omega⟩ : Fin 3) = s := by
    ext; dsimp [blockRowSubIndex]; omega
  rw [hr, hs]

/-- Every pair produced by `columnPairProduct` in block-row `r` at `(u, v)` appears in
`fullConnectivityPauliStrings N`. -/
theorem range_columnPairProduct_subset_pauliStrings {N : ℕ}
    (r : Fin (fullConnectivityBlockRows N)) (u v : Fin N) :
    Set.range (columnPairProduct (fullConnectivityBlockTable N r u)
      (fullConnectivityBlockTable N r v)) ⊆
      Set.range (fun k ↦
        (fullConnectivityPauliStrings N k u, fullConnectivityPauliStrings N k v)) := by
  rintro _ ⟨s, rfl⟩; exact ⟨blockRowSubIndex N r s, by simp⟩

/-! ### Edge-covering proof and main upper-bound theorems for `K_N` -/

/-- On the first `9` Pauli strings (the first three block-rows), Column `0` and any Column
`v` with `1 ≤ v.val` bijectively ("exactly") cover `{X, Y, Z}^{⊗ 2}`. -/
theorem bijective_first_nine_col_zero {N : ℕ} (hN : 4 ≤ N) {u v : Fin N}
    (hu : u.val = 0) (hv : 1 ≤ v.val) :
    Function.Bijective (fun k : Fin 9 ↦
      (fullConnectivityPauliStrings N
          ⟨k.val, lt_of_lt_of_le k.isLt (nine_le_fullConnectivityStringCount hN)⟩ u,
        fullConnectivityPauliStrings N
          ⟨k.val, lt_of_lt_of_le k.isLt (nine_le_fullConnectivityStringCount hN)⟩ v)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simp⟩
  have hrows : 3 ≤ fullConnectivityBlockRows N := three_le_fullConnectivityBlockRows hN
  let r₀ : Fin (fullConnectivityBlockRows N) := ⟨0, by omega⟩
  let r₁ : Fin (fullConnectivityBlockRows N) := ⟨1, by omega⟩
  let r₂ : Fin (fullConnectivityBlockRows N) := ⟨2, by omega⟩
  rw [← Set.range_eq_univ, ← Set.univ_subset_iff, ← cover_col_one_with_cyclic_triples
    (bijective_fullConnectivityBlockTable_of_one_le r₀ hv).surjective
    (bijective_fullConnectivityBlockTable_of_one_le r₁ hv).surjective
    (bijective_fullConnectivityBlockTable_of_one_le r₂ hv).surjective]
  have hsub : ∀ (r : Fin (fullConnectivityBlockRows N)), r.val < 3 →
      Set.range (columnPairProduct (fullConnectivityBlockTable N r u)
        (fullConnectivityBlockTable N r v)) ⊆
      Set.range (fun k : Fin 9 ↦
        (fullConnectivityPauliStrings N
            ⟨k.val, lt_of_lt_of_le k.isLt (nine_le_fullConnectivityStringCount hN)⟩ u,
          fullConnectivityPauliStrings N
            ⟨k.val, lt_of_lt_of_le k.isLt (nine_le_fullConnectivityStringCount hN)⟩ v)) := by
    rintro r hr _ ⟨s, rfl⟩; refine ⟨⟨3 * r.val + s.val, by omega⟩, ?_⟩
    exact congrArg₂ Prod.mk
      (fullConnectivityPauliStrings_blockRowSubIndex N r s u)
      (fullConnectivityPauliStrings_blockRowSubIndex N r s v)
  refine Set.union_subset (Set.union_subset ?_ ?_) ?_
  · simpa [r₀, hu] using hsub r₀ (by simp [r₀])
  · simpa [r₁, hu] using hsub r₁ (by simp [r₁])
  · simpa [r₂, hu] using hsub r₂ (by simp [r₂])

private lemma surjective_of_three_rows_cover {N : ℕ} {u v : Fin N}
    (r₁ r₂ r₃ : Fin (fullConnectivityBlockRows N))
    (hcov : Set.range (columnPairProduct (fullConnectivityBlockTable N r₁ u)
        (fullConnectivityBlockTable N r₁ v)) ∪
      (Set.range (columnPairProduct (fullConnectivityBlockTable N r₂ u)
        (fullConnectivityBlockTable N r₂ v)) ∪
      Set.range (columnPairProduct (fullConnectivityBlockTable N r₃ u)
        (fullConnectivityBlockTable N r₃ v))) = Set.univ) :
    Function.Surjective (fun k ↦
      (fullConnectivityPauliStrings N k u, fullConnectivityPauliStrings N k v)) := by
  rw [← Set.range_eq_univ, ← Set.univ_subset_iff, ← hcov]
  exact Set.union_subset (range_columnPairProduct_subset_pauliStrings r₁ u v)
    (Set.union_subset (range_columnPairProduct_subset_pauliStrings r₂ u v)
      (range_columnPairProduct_subset_pauliStrings r₃ u v))

private theorem surjective_fullConnectivityPauliStrings_of_lt {N : ℕ} (hN : 4 ≤ N)
    {u v : Fin N} (huv : u.val < v.val) :
    Function.Surjective (fun k ↦
      (fullConnectivityPauliStrings N k u, fullConnectivityPauliStrings N k v)) := by
  by_cases hu0 : u.val = 0
  · intro p
    obtain ⟨k, hk⟩ := (bijective_first_nine_col_zero (v := v) hN hu0 (by omega)).surjective p
    exact ⟨⟨k.val, lt_of_lt_of_le k.isLt (nine_le_fullConnectivityStringCount hN)⟩, hk⟩
  · let r₀ : Fin (fullConnectivityBlockRows N) := ⟨0, one_le_fullConnectivityBlockRows N⟩
    by_cases hu1 : u.val = 1
    · have hv2 : 2 ≤ v.val := by omega
      let b₀ : Fin (divideConquerDepth N) := ⟨0, one_le_divideConquerDepth hN⟩
      rcases orangePhase1_phase2_opposite N b₀ ⟨v.val - 2, by omega⟩ with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine surjective_of_three_rows_cover r₀ (phase1RowIndex N b₀)
          (phase2RowIndex N b₀) ?_
        simpa [r₀, hu1, hv2, h1, h2, (by omega : 1 ≤ v.val)] using
          cover_sigma0_with_sigma0_sigma1_sigma2
      · refine surjective_of_three_rows_cover r₀ (phase2RowIndex N b₀)
          (phase1RowIndex N b₀) ?_
        simpa [r₀, hu1, hv2, h1, h2, (by omega : 1 ≤ v.val)] using
          cover_sigma0_with_sigma0_sigma1_sigma2
    · have hu2 : 2 ≤ u.val := by omega
      have hv2 : 2 ≤ v.val := by omega
      have hc : (⟨u.val - 2, by omega⟩ : Fin (N - 2)) ≠ ⟨v.val - 2, by omega⟩ := fun h ↦ by
        have hval : u.val - 2 = v.val - 2 := congrArg Fin.val h; omega
      obtain ⟨b, ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩⟩ :=
        exists_level_separating_orange_columns (by omega) hc
      · refine surjective_of_three_rows_cover r₀ (phase1RowIndex N b)
          (phase2RowIndex N b) ?_
        simpa [r₀, hu2, hv2, h11, h12, h21, h22, (by omega : 1 ≤ u.val),
          (by omega : 1 ≤ v.val)] using cover_sigma0_self_with_sigma1_sigma2_swapped
      · refine surjective_of_three_rows_cover r₀ (phase2RowIndex N b)
          (phase1RowIndex N b) ?_
        simpa [r₀, hu2, hv2, h11, h12, h21, h22, (by omega : 1 ≤ u.val),
          (by omega : 1 ≤ v.val)] using cover_sigma0_self_with_sigma1_sigma2_swapped

/-- For every `N ≥ 4`, the explicit `3(1 + 2⌈log₂(N - 2)⌉₊)`-string family
`fullConnectivityPauliStrings N` covers `{X, Y, Z}^{⊗ 2}` on every edge of `K_N`. -/
theorem coversPauliPairsOnEdges_fullConnectivityPauliStrings {N : ℕ} (hN : 4 ≤ N) :
    CoversPauliPairsOnEdges (SimpleGraph.completeGraph (Fin N))
      (fullConnectivityPauliStrings N) := by
  rw [coversPauliPairsOnEdges_iff]; intro u v hadj ⟨a, b⟩
  have hne : u.val ≠ v.val := fun h ↦ hadj (Fin.ext h)
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact surjective_fullConnectivityPauliStrings_of_lt hN huv (a, b)
  · obtain ⟨k, hk⟩ := surjective_fullConnectivityPauliStrings_of_lt hN hvu (b, a)
    exact ⟨k, Prod.ext (congrArg Prod.snd hk) (congrArg Prod.fst hk)⟩

/-- `SinglePauli`-valued `{X, Y, Z}^{⊗ 2}` edge-covering guarantee for
`fullConnectivityPauliStrings N` on `K_N` (`N ≥ 4`). -/
theorem singlePauliCoversEdges_fullConnectivityPauliStrings {N : ℕ} (hN : 4 ≤ N) :
    SinglePauliCoversEdges (SimpleGraph.completeGraph (Fin N))
      (fun k q ↦ (fullConnectivityPauliStrings N k q).toSinglePauli) := by
  exact (coversPauliPairsOnEdges_fullConnectivityPauliStrings hN).singlePauliCoversEdges

/-- Main upper-bound theorem for fully connected qubit topology `K_N` (`N ≥ 4`): there exists
an arrangement of `3(1 + 2⌈log₂(N - 2)⌉₊)` `N`-qubit Pauli strings covering `{X, Y, Z}^{⊗ 2}`
on every edge of `SimpleGraph.completeGraph (Fin N)`. -/
theorem theorem_full_connectivity {N : ℕ} (hN : 4 ≤ N) :
    ∃ B : Fin (3 * (1 + 2 * ⌈Real.logb 2 ((N : ℝ) - 2)⌉₊)) → Fin N → NonIdPauli,
      CoversPauliPairsOnEdges (SimpleGraph.completeGraph (Fin N)) B := by
  exact ⟨fullConnectivityPauliStrings N,
    coversPauliPairsOnEdges_fullConnectivityPauliStrings hN⟩

/-- `SinglePauli` formulation of the `K_N` logarithmic upper bound (`N ≥ 4`). -/
theorem theorem_full_connectivity_singlePauli {N : ℕ} (hN : 4 ≤ N) :
    ∃ B : Fin (3 * (1 + 2 * ⌈Real.logb 2 ((N : ℝ) - 2)⌉₊)) → Fin N → SinglePauli,
      SinglePauliCoversEdges (SimpleGraph.completeGraph (Fin N)) B := by
  exact ⟨fun k q ↦ (fullConnectivityPauliStrings N k q).toSinglePauli,
    singlePauliCoversEdges_fullConnectivityPauliStrings hN⟩

/-- Vertex-type-polymorphic formulation of the `K_N` logarithmic upper bound for any finite
qubit set `V` of cardinality `Fintype.card V ≥ 4`. -/
theorem theorem_full_connectivity_completeGraph {V : Type*} [Fintype V]
    (hV : 4 ≤ Fintype.card V) :
    ∃ B : Fin (3 * (1 + 2 * ⌈Real.logb 2 ((Fintype.card V : ℝ) - 2)⌉₊)) → V → NonIdPauli,
      CoversPauliPairsOnEdges (SimpleGraph.completeGraph V) B := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun k v ↦ fullConnectivityPauliStrings (Fintype.card V) k (e v), ?_⟩
  exact (coversPauliPairsOnEdges_fullConnectivityPauliStrings hV).comap
    (SimpleGraph.Iso.completeGraph e).toHom

/-- Cycle-benchmarking consequence on `K_N` (`N ≥ 4`): every two-local Pauli string `P` on the
complete `N`-qubit graph agrees on all of `pauliSupport P` with at least one of the
`3(1 + 2⌈log₂(N - 2)⌉₊)` measurement bases in `fullConnectivityPauliStrings N`. -/
theorem exists_fullConnectivityBasis_matching_twoLocal {N : ℕ} (hN : 4 ≤ N)
    {P : Fin N → SinglePauli}
    (hP : IsTwoLocalOnGraph (SimpleGraph.completeGraph (Fin N)) P) :
    ∃ k : Fin (fullConnectivityStringCount N),
      ∀ w ∈ pauliSupport P, (fullConnectivityPauliStrings N k w).toSinglePauli = P w := by
  have hcov := coversPauliPairsOnEdges_fullConnectivityPauliStrings hN
  refine hcov.exists_basis_matching_twoLocal (fun u ↦ ?_) hP
  by_cases hu : u.val = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hval : u.val = 1 := congrArg Fin.val h; omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
    have hval : u.val = 0 := congrArg Fin.val h; omega

end Papers.arxiv_2311_11639
