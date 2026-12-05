module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Damljanović, Miroslav Ćirić, Jelena
   Ignjatović, "Weighted Automata over Vector Spaces", arXiv:2309.02751,
   https://arxiv.org/abs/2309.02751, DOI: https://doi.org/10.4204/EPTCS.386.7. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2309_02751.Equivalence
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot

/-!
# Rank-Based Linearity Test and Nonlinear Example (Theorem 4.3 and Example 4.4)

This module formalizes Theorem 4.3 (`\label{th:lin}`, `main.tex:378-447`) and Example 4.4
(`\label{ex:non.lin}`, `main.tex:450-517`) of *Weighted Automata over Vector Spaces*
(`arXiv:2309.02751`), reusing `TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce`
(`TauCeti.rowReduceMatrix`) and `Mathlib.LinearAlgebra.Matrix.Rank`.

## Main definitions

* `Papers.arxiv_2309_02751.rref`: the canonical `m × n` reduced row echelon form `RREF(N)`
  obtained by padding `TauCeti.rowReduceMatrix` with zero rows (`main.tex:169`).
* `Papers.arxiv_2309_02751.VectorSpaceAutomaton.stateMatrix`, `destMatrix`, `terminalVector`,
  `augmentedMatrix`: the state matrix `N`, destination matrices `N_x`, terminal vector `ϑ`, and
  augmented matrix `N* = [N | N_{x₁} | ⋯ | N_{xₛ} | ϑ]` (`main.tex:378-385`).
* `Papers.arxiv_2309_02751.VectorSpaceAutomaton.finStateMatrix`, `finAugmentedMatrix`:
  explicit `Fin`-indexed matrix versions for reduced row echelon form computation.
* `Papers.arxiv_2309_02751.ExampleAlphabet` and `Papers.arxiv_2309_02751.exampleAutomaton`:
  the three-state nonlinear weighted automaton over `ℝ^2` from Example 4.4 (`fig:tr.gr`).

## Main results

* `Papers.arxiv_2309_02751.exists_mul_eq_iff_rank_fromCols_eq`: Rouché–Capelli rank criterion
  for solvability of a matrix equation `N · X = B`.
* `Papers.arxiv_2309_02751.leftBlockFin_rref_fromColsFin` and
  `Papers.arxiv_2309_02751.rank_eq_rank_fromColsFin_iff_rref_zero_rows`: the reduced row
  echelon form block structure and zero-row criterion (`main.tex:428-437`).
* `Papers.arxiv_2309_02751.VectorSpaceAutomaton.isLinear_iff_rank_augmentedMatrix_eq` and
  `Papers.arxiv_2309_02751.VectorSpaceAutomaton.isLinear_submodule_iff_rank_augmentedMatrix_eq`:
  **Theorem 4.3**.
* `Papers.arxiv_2309_02751.exampleAutomaton_rref_augmentedMatrix`,
  `Papers.arxiv_2309_02751.exampleAutomaton_not_isLinear`, and
  `Papers.arxiv_2309_02751.exampleAutomaton_equations_unsolvable`: full verification of
  **Example 4.4**.
-/

public section

namespace Papers.arxiv_2309_02751

open scoped Matrix

/-! ### Reduced row echelon form (`RREF(N)`) built on `TauCeti.rowReduceMatrix` -/

/-- The canonical `m × n` reduced row echelon form `RREF(N)` of a real matrix `N`, obtained by
taking the nonzero pivot rows of `TauCeti.rowReduceMatrix (List.ofFn N)` and padding the bottom
with zero rows (`main.tex:169`). -/
noncomputable def rref {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if h : i.1 < (TauCeti.rowReduce (List.ofFn N)).length then
      TauCeti.rowReduceMatrix (List.ofFn N) ⟨i.1, h⟩ j
    else 0

private theorem rref_row_of_lt {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) {i : Fin m}
    (hi : i.1 < (TauCeti.rowReduce (List.ofFn N)).length) :
    rref N i = TauCeti.rowReduceMatrix (List.ofFn N) ⟨i.1, hi⟩ := by
  classical
  ext j
  unfold rref
  dsimp only [Matrix.of_apply]
  split_ifs
  rfl

private theorem rref_row_of_le {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) {i : Fin m}
    (hi : (TauCeti.rowReduce (List.ofFn N)).length ≤ i.1) :
    rref N i = 0 := by
  classical
  ext j
  unfold rref
  dsimp only [Matrix.of_apply, Pi.zero_apply]
  split_ifs with h
  · exact (not_lt_of_ge hi h).elim
  · rfl

private noncomputable def pivotMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Fin m → WithTop (Fin n) := by
  classical
  exact fun i ↦
    if h : ∃ c : Fin n, A.IsLeadingEntry i c then WithTop.some (Classical.choose h) else ⊤

private theorem isPivotedBy_pivotMap {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsRowEchelon) :
    A.IsPivotedBy (pivotMap A) := by
  classical
  refine ⟨hA, fun i ↦ ?_⟩
  unfold pivotMap
  split_ifs with h
  · exact ⟨fun j hj ↦ (Classical.choose_spec h).1 j (WithTop.coe_lt_coe.mp hj),
      fun c hc ↦ WithTop.coe_inj.mp hc ▸ (Classical.choose_spec h).2⟩
  · have h0 : A i = 0 := by
      by_contra hne
      exact h (Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp hne)
    exact ⟨fun j _ ↦ congrFun h0 j, fun _ hc ↦ (WithTop.top_ne_coe hc).elim⟩

/-- `rref N` is in reduced row echelon form (`main.tex:165-169`). -/
theorem isReducedRowEchelon_rref {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) :
    (rref N).IsReducedRowEchelon := by
  classical
  have hred := TauCeti.isReducedRowEchelon_rowReduceMatrix (List.ofFn N)
  have hlead_lt : ∀ {i : Fin m} {c : Fin n},
      (rref N).IsLeadingEntry i c →
        ∃ hi : i.1 < (TauCeti.rowReduce (List.ofFn N)).length,
          (TauCeti.rowReduceMatrix (List.ofFn N)).IsLeadingEntry ⟨i.1, hi⟩ c := by
    intro i c hc
    by_cases hi : i.1 < (TauCeti.rowReduce (List.ofFn N)).length
    · refine ⟨hi, ?_⟩
      simpa [Matrix.IsLeadingEntry, rref_row_of_lt N hi] using hc
    · exfalso
      have h0 : rref N i = 0 := rref_row_of_le N (not_lt.mp hi)
      exact hc.row_ne_zero h0
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hlt c hzero
    by_cases h₂ : i₂.1 < (TauCeti.rowReduce (List.ofFn N)).length
    · have h₁ : i₁.1 < (TauCeti.rowReduce (List.ofFn N)).length := lt_trans hlt h₂
      have hzero' : ∀ j : Fin n, j < c →
          TauCeti.rowReduceMatrix (List.ofFn N) ⟨i₁.1, h₁⟩ j = 0 := by
        intro j hj
        simpa [rref_row_of_lt N h₁] using hzero j hj
      have hres := hred.isRowEchelon (i₁ := ⟨i₁.1, h₁⟩) (i₂ := ⟨i₂.1, h₂⟩) hlt hzero'
      simpa [rref_row_of_lt N h₂] using hres
    · rw [rref_row_of_le N (not_lt.mp h₂)]
      rfl
  · intro i c hc
    obtain ⟨hi, hc'⟩ := hlead_lt hc
    have h1 := hred.eq_one hc'
    simpa [rref_row_of_lt N hi] using h1
  · intro i₁ i₂ c hlt hc
    obtain ⟨h₂, hc'⟩ := hlead_lt hc
    have h₁ : i₁.1 < (TauCeti.rowReduce (List.ofFn N)).length := lt_trans hlt h₂
    have h0 := hred.eq_zero (i₁ := ⟨i₁.1, h₁⟩) (i₂ := ⟨i₂.1, h₂⟩) hlt hc'
    simpa [rref_row_of_lt N h₁] using h0

/-- `rref N` has the same row space as `N` (`main.tex:169`). -/
theorem rowSpan_rref {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) :
    Submodule.span ℝ (Set.range (rref N).row) = Submodule.span ℝ (Set.range N.row) := by
  classical
  have hlen : (TauCeti.rowReduce (List.ofFn N)).length ≤ m := by
    rw [TauCeti.length_rowReduce_ofFn]
    exact Matrix.rank_le_height N
  have hrange : Set.range N.row = {v | v ∈ List.ofFn N} :=
    Set.ext fun v ↦ (List.mem_ofFn' N v).symm
  rw [hrange, ← TauCeti.span_rowReduce (List.ofFn N), ← TauCeti.range_row_rowReduceMatrix]
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.1 < (TauCeti.rowReduce (List.ofFn N)).length
    · have hrow : (rref N).row i = (TauCeti.rowReduceMatrix (List.ofFn N)).row ⟨i.1, hi⟩ :=
        rref_row_of_lt N hi
      rw [hrow]
      exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
    · have hrow : (rref N).row i = 0 := rref_row_of_le N (not_lt.mp hi)
      rw [hrow]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hk : k.1 < m := lt_of_lt_of_le k.2 hlen
    have hrow : (rref N).row ⟨k.1, hk⟩ = (TauCeti.rowReduceMatrix (List.ofFn N)).row k :=
      rref_row_of_lt N k.2
    rw [← hrow]
    exact Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩

/-- `rank(RREF(N)) = rank(N)` (`main.tex:169`). -/
theorem rank_rref {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) :
    (rref N).rank = N.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, rowSpan_rref]

/-- Uniqueness of reduced row echelon form (`main.tex:169`): two `m × n` matrices in reduced row
echelon form with the same row space are identical. -/
theorem eq_of_isReducedRowEchelon_of_rowSpan_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsReducedRowEchelon) (hB : B.IsReducedRowEchelon)
    (hspan : Submodule.span ℝ (Set.range A.row) = Submodule.span ℝ (Set.range B.row)) :
    A = B := by
  classical
  have hlead_sub : ∀ {M₁ M₂ : Matrix (Fin m) (Fin n) ℝ},
      M₁.IsReducedRowEchelon → M₂.IsReducedRowEchelon →
      Submodule.span ℝ (Set.range M₁.row) ≤ Submodule.span ℝ (Set.range M₂.row) →
      ∀ i c, M₁.IsLeadingEntry i c → ∃ j, M₂.IsLeadingEntry j c := by
    intro M₁ M₂ _ hM₂ hle i c hc
    have hmem : M₁ i ∈ Submodule.span ℝ (Set.range M₂.row) :=
      hle (Submodule.subset_span ⟨i, rfl⟩)
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨r, hr⟩
    have hsum : M₁ i = ∑ j : Fin m, r j • M₂ j := by
      rw [← hr]
      simp only [Finsupp.sum_fintype, zero_smul, implies_true]
      rfl
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ r j ≠ 0 ∧ M₂ j ≠ 0
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : M₁ i = 0 := by
        rw [hsum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : j ∉ S := hempty ▸ Finset.notMem_empty j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_not] at hnot
        rcases hnot with hr0 | hM0
        · simp [hr0]
        · simp [hM0]
      exact hc.row_ne_zero h0
    let j₀ : Fin m := S.min' hSne
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hSne
    have hrj₀ : r j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2.1
    have hM₂j₀ : M₂ j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2.2
    obtain ⟨c₀, hc₀⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp hM₂j₀
    have hM₁_zero_lt : ∀ d : Fin n, d < c₀ → M₁ i d = 0 := by
      intro d hd
      rw [hsum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ S
      · have hle_j : j₀ ≤ j := Finset.min'_le S j hj
        rcases eq_or_lt_of_le hle_j with rfl | hlt_j
        · simp [hc₀.1 d hd]
        · have h0 : M₂ j d = 0 :=
            hM₂.isRowEchelon hlt_j (fun k hk ↦ hc₀.1 k (lt_trans hk hd))
          simp [h0]
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hj
        rcases hj with hr0 | hM0
        · simp [hr0]
        · simp [hM0]
    have hM₁_c₀ : M₁ i c₀ ≠ 0 := by
      rw [hsum, Finset.sum_apply]
      have hterm : (∑ j : Fin m, (r j • M₂ j) c₀) = r j₀ * M₂ j₀ c₀ := by
        rw [Finset.sum_eq_single j₀]
        · rfl
        · intro j _ hne
          by_cases hj : j ∈ S
          · have hlt_j : j₀ < j := lt_of_le_of_ne (Finset.min'_le S j hj) hne.symm
            have h0 : M₂ j c₀ = 0 := hM₂.isRowEchelon hlt_j hc₀.1
            simp [h0]
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_not] at hj
            rcases hj with hr0 | hM0
            · simp [hr0]
            · simp [hM0]
        · intro h
          exact (h (Finset.mem_univ j₀)).elim
      rw [hterm, hM₂.eq_one hc₀, mul_one]
      exact hrj₀
    have hc_eq : c = c₀ := hc.unique ⟨hM₁_zero_lt, hM₁_c₀⟩
    exact ⟨j₀, hc_eq ▸ hc₀⟩
  let pivA : Fin m → WithTop (Fin n) := pivotMap A
  let pivB : Fin m → WithTop (Fin n) := pivotMap B
  have hpivA : A.IsPivotedBy pivA := isPivotedBy_pivotMap hA.isRowEchelon
  have hpivB : B.IsPivotedBy pivB := isPivotedBy_pivotMap hB.isRowEchelon
  have hpiv_range : Set.range pivA = Set.range pivB := by
    ext x
    cases x with
    | top =>
      have hrank : A.rank = B.rank := by
        rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hspan]
      rw [hpivA.rank_eq, hpivB.rank_eq] at hrank
      have hcard : (Finset.univ.filter fun i : Fin m ↦ pivA i = ⊤).card =
          (Finset.univ.filter fun i : Fin m ↦ pivB i = ⊤).card := by
        have hA_tot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin m ↦ pivA i = ⊤)
        have hB_tot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin m ↦ pivB i = ⊤)
        simp only [← ne_eq] at hA_tot hB_tot
        omega
      constructor
      · rintro ⟨i, hi⟩
        have hpos : 0 < (Finset.univ.filter fun j : Fin m ↦ pivB j = ⊤).card := by
          rw [← hcard]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      · rintro ⟨j, hj⟩
        have hpos : 0 < (Finset.univ.filter fun i : Fin m ↦ pivA i = ⊤).card := by
          rw [hcard]
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    | coe c =>
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := hlead_sub hA hB hspan.le i c (hpivA.isLeadingEntry hi)
        refine ⟨j, ?_⟩
        have hne : pivB j ≠ ⊤ := fun htop ↦ hj.row_ne_zero (hpivB.eq_top_iff.mp htop)
        obtain ⟨c', hc'⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hc', hj.unique (hpivB.isLeadingEntry hc'.symm)]
      · rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := hlead_sub hB hA hspan.ge j c (hpivB.isLeadingEntry hj)
        refine ⟨i, ?_⟩
        have hne : pivA i ≠ ⊤ := fun htop ↦ hi.row_ne_zero (hpivA.eq_top_iff.mp htop)
        obtain ⟨c', hc'⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hc', hi.unique (hpivA.isLeadingEntry hc'.symm)]
  have hpiv_eq : pivA = pivB := by
    funext i
    refine WellFoundedLT.induction (motive := fun i ↦ pivA i = pivB i) i fun i ih ↦ ?_
    have hle_ab : pivA i ≤ pivB i := by
      by_contra hlt
      push Not at hlt
      have hmem : pivB i ∈ Set.range pivA := hpiv_range.symm ▸ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := hmem
      have hk_lt : k < i := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hlt (hk ▸ hpivA.monotone hge)
      have hne : pivB k ≠ ⊤ := by
        intro htop
        have htop' : pivB i = ⊤ := top_unique (htop ▸ hpivB.monotone hk_lt.le)
        exact not_top_lt (htop' ▸ hlt)
      have hstrict : pivB k < pivB i := hpivB.lt_of_lt_of_ne_top hk_lt hne
      rw [← ih k hk_lt, hk] at hstrict
      exact lt_irrefl _ hstrict
    have hle_ba : pivB i ≤ pivA i := by
      by_contra hlt
      push Not at hlt
      have hmem : pivA i ∈ Set.range pivB := hpiv_range ▸ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := hmem
      have hk_lt : k < i := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hlt (hk ▸ hpivB.monotone hge)
      have hne : pivA k ≠ ⊤ := by
        intro htop
        have htop' : pivA i = ⊤ := top_unique (htop ▸ hpivA.monotone hk_lt.le)
        exact not_top_lt (htop' ▸ hlt)
      have hstrict : pivA k < pivA i := hpivA.lt_of_lt_of_ne_top hk_lt hne
      rw [ih k hk_lt, hk] at hstrict
      exact lt_irrefl _ hstrict
    exact le_antisymm hle_ab hle_ba
  ext i j
  by_cases htop : pivA i = ⊤
  · have hA0 : A i = 0 := hpivA.eq_top_iff.mp htop
    have hB0 : B i = 0 := hpivB.eq_top_iff.mp (hpiv_eq ▸ htop)
    simp [hA0, hB0]
  · have hmem : A i ∈ Submodule.span ℝ (Set.range B.row) :=
      hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨r, hr⟩
    have hsum : A i = ∑ k : Fin m, r k • B k := by
      rw [← hr]
      simp only [Finsupp.sum_fintype, zero_smul, implies_true]
      rfl
    have hcoeff : ∀ k : Fin m, B k ≠ 0 → r k = if k = i then 1 else 0 := by
      intro k hk
      have hneB : pivB k ≠ ⊤ := fun ht ↦ hk (hpivB.eq_top_iff.mp ht)
      obtain ⟨ck, hck⟩ := WithTop.ne_top_iff_exists.mp hneB
      have hleadB : B.IsLeadingEntry k ck := hpivB.isLeadingEntry hck.symm
      have hleadA : A.IsLeadingEntry k ck := hpivA.isLeadingEntry (hpiv_eq.symm ▸ hck.symm)
      have heval : A i ck = r k := by
        rw [hsum, Finset.sum_apply, Finset.sum_eq_single k]
        · simp [hB.eq_one hleadB]
        · intro l _ hlk
          simp [hB.eq_zero_of_ne_of_isLeadingEntry hlk hleadB]
        · intro h
          exact (h (Finset.mem_univ k)).elim
      rw [← heval]
      split_ifs with hki
      · subst hki
        exact hA.eq_one hleadA
      · exact hA.eq_zero_of_ne_of_isLeadingEntry (Ne.symm hki) hleadA
    rw [hsum, Finset.sum_apply, Finset.sum_eq_single i]
    · have hBi : B i ≠ 0 := fun h0 ↦ htop (hpiv_eq ▸ hpivB.eq_top_iff.mpr h0)
      simp [hcoeff i hBi]
    · intro k _ hki
      by_cases hk : B k = 0
      · simp [hk]
      · simp [hcoeff k hk, hki]
    · intro h
      exact (h (Finset.mem_univ i)).elim

/-- `rref` fixes any matrix already in reduced row echelon form (`main.tex:169`). -/
theorem rref_eq_self_of_isReducedRowEchelon {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsReducedRowEchelon) :
    rref A = A :=
  eq_of_isReducedRowEchelon_of_rowSpan_eq (isReducedRowEchelon_rref A) hA (rowSpan_rref A)

/-- Left multiplication by an invertible matrix leaves `rref` invariant (`main.tex:169`). -/
theorem rref_mul_left_of_isUnit {m n : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsUnit S)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    rref (S * A) = rref A := by
  obtain ⟨U, rfl⟩ := hS
  apply eq_of_isReducedRowEchelon_of_rowSpan_eq (isReducedRowEchelon_rref _)
    (isReducedRowEchelon_rref _)
  rw [rowSpan_rref, rowSpan_rref]
  have hmul_le : ∀ (P : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin m) (Fin n) ℝ),
      Submodule.span ℝ (Set.range (P * M).row) ≤ Submodule.span ℝ (Set.range M.row) := by
    intro P M
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hrow : (P * M).row i = ∑ k : Fin m, P i k • M.row k := by
      ext j
      simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hrow]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine le_antisymm (hmul_le (U : Matrix (Fin m) (Fin m) ℝ) A) ?_
  have hback := hmul_le (↑U⁻¹ : Matrix (Fin m) (Fin m) ℝ) ((U : Matrix (Fin m) (Fin m) ℝ) * A)
  simpa [← Matrix.mul_assoc] using hback

/-! ### Rouché–Capelli rank criterion and RREF zero-row test -/

private theorem mem_span_range_col_iff_exists_mulVec {m n : Type*} [Fintype n]
    (N : Matrix m n ℝ) (b : m → ℝ) :
    b ∈ Submodule.span ℝ (Set.range N.col) ↔ ∃ x : n → ℝ, N *ᵥ x = b := by
  classical
  constructor
  · intro hb
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb
    rcases hb with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc]
    ext i
    simp [Matrix.mulVec, dotProduct, Finsupp.sum_fintype, Finset.sum_apply, smul_eq_mul,
      mul_comm]
  · rintro ⟨x, rfl⟩
    have hmul : N *ᵥ x = ∑ j : n, x j • N.col j := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (x j) (Submodule.subset_span ⟨j, rfl⟩)

/-- **Rouché–Capelli criterion for matrix equations**: `N · X = B` has a solution if and only if
`rank(N) = rank([N | B])` (`main.tex:434-437`). -/
theorem exists_mul_eq_iff_rank_fromCols_eq {m n p : Type*} [Finite m] [Fintype n] [Fintype p]
    (N : Matrix m n ℝ) (B : Matrix m p ℝ) :
    (∃ X : Matrix n p ℝ, N * X = B) ↔ N.rank = (Matrix.fromCols N B).rank := by
  let _ : Fintype m := Fintype.ofFinite m
  let S₁ : Submodule ℝ (m → ℝ) := Submodule.span ℝ (Set.range N.col)
  let S₂ : Submodule ℝ (m → ℝ) := Submodule.span ℝ (Set.range (Matrix.fromCols N B).col)
  have hle : S₁ ≤ S₂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨Sum.inl j, ?_⟩
    ext i
    rfl
  have hrank_iff : N.rank = (Matrix.fromCols N B).rank ↔ S₂ ≤ S₁ := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    change Module.finrank ℝ S₁ = Module.finrank ℝ S₂ ↔ S₂ ≤ S₁
    constructor
    · intro hfin
      have heq : S₁ = S₂ := Submodule.eq_of_le_of_finrank_eq hle hfin
      exact heq.symm.le
    · intro hge
      rw [le_antisymm hle hge]
  have hS₂_iff : S₂ ≤ S₁ ↔ ∀ k : p, B.col k ∈ S₁ := by
    constructor
    · intro h k
      apply h
      refine Submodule.subset_span ⟨Sum.inr k, ?_⟩
      ext i
      rfl
    · intro h
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j | k, rfl⟩
      · exact Submodule.subset_span ⟨j, rfl⟩
      · exact h k
  rw [hrank_iff, hS₂_iff]
  constructor
  · rintro ⟨X, hX⟩ k
    rw [mem_span_range_col_iff_exists_mulVec]
    refine ⟨X.col k, ?_⟩
    rw [← hX]
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · intro hcol
    have hex : ∀ k : p, ∃ x : n → ℝ, N *ᵥ x = B.col k := fun k ↦
      (mem_span_range_col_iff_exists_mulVec N (B.col k)).mp (hcol k)
    choose x hx using hex
    refine ⟨Matrix.of fun j k ↦ x k j, ?_⟩
    ext i k
    have hk := congrFun (hx k) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hk

/-- **Rouché–Capelli criterion for linear systems**: `N · χ = b` has a solution if and only if
`rank(N) = rank([N | b])` (`main.tex:435`). -/
theorem exists_mulVec_eq_iff_rank_fromCols_eq {m n : Type*} [Finite m] [Fintype n]
    (N : Matrix m n ℝ) (b : m → ℝ) :
    (∃ χ : n → ℝ, N *ᵥ χ = b) ↔
      N.rank = (Matrix.fromCols N (Matrix.of fun i (_ : Unit) ↦ b i)).rank := by
  rw [← exists_mul_eq_iff_rank_fromCols_eq]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨Matrix.of fun j (_ : Unit) ↦ χ j, ?_⟩
    ext i _
    have hi := congrFun hχ i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  · rintro ⟨X, hX⟩
    refine ⟨X.col (), ?_⟩
    ext i
    have hi := congrFun (congrFun hX i) ()
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi

/-- Horizontal block concatenation `[N | B]` with `Fin`-indexed columns `Fin (n + k)`. -/
def fromColsFin {m n k : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin (n + k)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv (Matrix.fromCols N B)

theorem rank_fromColsFin {m n k : ℕ} (N : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) :
    (fromColsFin N B).rank = (Matrix.fromCols N B).rank :=
  Matrix.rank_reindex (Equiv.refl (Fin m)) finSumFinEquiv (Matrix.fromCols N B)

/-- Left `m × n` block extracted from a `Fin m × Fin (n + k)` matrix. -/
def leftBlockFin {m n k : ℕ} (R : Matrix (Fin m) (Fin (n + k)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ R i (Fin.castAdd k j)

/-- If a `Fin m × Fin (n + k)` matrix is in reduced row echelon form, its left `m × n` block is
also in reduced row echelon form (`main.tex:432`). -/
theorem isReducedRowEchelon_leftBlockFin {m n k : ℕ}
    {R : Matrix (Fin m) (Fin (n + k)) ℝ} (hR : R.IsReducedRowEchelon) :
    (leftBlockFin R).IsReducedRowEchelon := by
  have hlead : ∀ {i : Fin m} {c : Fin n},
      (leftBlockFin R).IsLeadingEntry i c → R.IsLeadingEntry i (Fin.castAdd k c) := by
    intro i c ⟨hzero, hne⟩
    refine ⟨fun j hj ↦ ?_, hne⟩
    have hj_lt : j.1 < n := lt_trans hj c.2
    have h := hzero ⟨j.1, hj_lt⟩ hj
    simpa [leftBlockFin] using h
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hlt c hzero
    have hzero' : ∀ j : Fin (n + k), j < Fin.castAdd k c → R i₁ j = 0 := by
      intro j hj
      have hj_lt : j.1 < n := lt_trans hj c.2
      exact hzero ⟨j.1, hj_lt⟩ hj
    exact hR.isRowEchelon hlt hzero'
  · intro i c hc
    exact hR.eq_one (hlead hc)
  · intro i₁ i₂ c hlt hc
    exact hR.eq_zero hlt (hlead hc)

/-- The left `m × n` block of `RREF([N | B])` equals `RREF(N)` (`main.tex:432`). -/
theorem leftBlockFin_rref_fromColsFin {m n k : ℕ} (N : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) :
    leftBlockFin (rref (fromColsFin N B)) = rref N := by
  have hR₀ : (leftBlockFin (rref (fromColsFin N B))).IsReducedRowEchelon :=
    isReducedRowEchelon_leftBlockFin (isReducedRowEchelon_rref _)
  apply eq_of_isReducedRowEchelon_of_rowSpan_eq hR₀ (isReducedRowEchelon_rref N)
  rw [rowSpan_rref]
  let proj : (Fin (n + k) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v j ↦ v (Fin.castAdd k j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hleft : Set.range (leftBlockFin (rref (fromColsFin N B))).row =
      proj '' Set.range (rref (fromColsFin N B)).row := by
    ext v
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(rref (fromColsFin N B)).row i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hN : Set.range N.row = proj '' Set.range (fromColsFin N B).row := by
    ext v
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨(fromColsFin N B).row i, ⟨i, rfl⟩, ?_⟩
      ext j
      simp [proj, fromColsFin]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      ext j
      simp [proj, fromColsFin]
  rw [hleft, hN, ← Submodule.map_span, ← Submodule.map_span, rowSpan_rref]

/-- The rank of `N` equals the number of nonzero rows of `rref N` (`main.tex:169`). -/
theorem rank_eq_card_nonzero_rows_rref {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) :
    N.rank = Nat.card {i : Fin m // rref N i ≠ 0} := by
  classical
  rw [← rank_rref N]
  have hpiv : (rref N).IsPivotedBy (pivotMap (rref N)) :=
    isPivotedBy_pivotMap (isReducedRowEchelon_rref N).isRowEchelon
  rw [hpiv.rank_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext i
  simp [hpiv.eq_top_iff]

/-- **RREF zero-row test** (`main.tex:437`): `rank(N) = rank([N | B])` if and only if every zero
row of `RREF(N)` is also a zero row of `RREF([N | B])`. -/
theorem rank_eq_rank_fromColsFin_iff_rref_zero_rows {m n k : ℕ}
    (N : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    N.rank = (fromColsFin N B).rank ↔
      ∀ i : Fin m, rref N i = 0 → rref (fromColsFin N B) i = 0 := by
  classical
  rw [rank_eq_card_nonzero_rows_rref N,
    rank_eq_card_nonzero_rows_rref (fromColsFin N B),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hsub : (Finset.univ.filter fun i : Fin m ↦ rref N i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin m ↦ rref (fromColsFin N B) i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hzero
    apply hi
    rw [← leftBlockFin_rref_fromColsFin N B]
    ext j
    have hj := congrFun hzero (Fin.castAdd k j)
    simpa [leftBlockFin] using hj
  constructor
  · intro hcard i hNi
    have heq : (Finset.univ.filter fun i : Fin m ↦ rref N i ≠ 0) =
        (Finset.univ.filter fun i : Fin m ↦ rref (fromColsFin N B) i ≠ 0) :=
      Finset.eq_of_subset_of_card_le hsub hcard.ge
    by_contra hBi
    have hmem : i ∈ (Finset.univ.filter fun i : Fin m ↦ rref N i ≠ 0) := by
      rw [heq]
      simp [hBi]
    simp [hNi] at hmem
  · intro hzero
    have heq : (Finset.univ.filter fun i : Fin m ↦ rref N i ≠ 0) =
        (Finset.univ.filter fun i : Fin m ↦ rref (fromColsFin N B) i ≠ 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hNi hBi
        apply hNi
        rw [← leftBlockFin_rref_fromColsFin N B]
        ext j
        simpa [leftBlockFin] using congrFun hBi (Fin.castAdd k j)
      · intro hBi hNi
        exact hBi (hzero i hNi)
    rw [heq]

/-! ### Theorem 4.3: Rank criterion for linearity of a finite WAVS over `V ⊆ ℝ^n` -/

namespace VectorSpaceAutomaton

variable {X : Type*} {n : ℕ}

/-- The state matrix `N` of a weighted automaton over `ℝ^n`, whose rows are the state vectors
`α ∈ S` (`main.tex:378-384`). -/
def stateMatrix (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) : Matrix 𝒜.states (Fin n) ℝ :=
  Matrix.of fun α j ↦ α.1 j

/-- The destination matrix `N_x` corresponding to input letter `x ∈ X`, whose rows are `δ_x(α)`
(`main.tex:378-384`). -/
def destMatrix (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (x : X) : Matrix 𝒜.states (Fin n) ℝ :=
  Matrix.of fun α j ↦ (𝒜.step α x).1 j

/-- The terminal vector `ϑ`, whose entries are `Θ(α)` for `α ∈ S` (`main.tex:378-384`). -/
def terminalVector (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) : 𝒜.states → ℝ :=
  fun α ↦ 𝒜.output α

/-- The right-hand block `[N_{x₁} | ⋯ | N_{xₛ} | ϑ]` combined across all letters `x ∈ X` and the
terminal vector `ϑ`. -/
def targetMatrix (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) :
    Matrix 𝒜.states ((X × Fin n) ⊕ Unit) ℝ :=
  Matrix.fromCols (Matrix.of fun α p ↦ (𝒜.step α p.1).1 p.2)
    (Matrix.of fun α (_ : Unit) ↦ 𝒜.terminalVector α)

/-- The augmented matrix `N* = [N | N_{x₁} | ⋯ | N_{xₛ} | ϑ]` (`main.tex:391`). -/
def augmentedMatrix (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) :
    Matrix 𝒜.states (Fin n ⊕ ((X × Fin n) ⊕ Unit)) ℝ :=
  Matrix.fromCols 𝒜.stateMatrix 𝒜.targetMatrix

/-- Intermediate matrix-equation characterization (`eq:matr.eq`, `main.tex:396-426`): a weighted
automaton `𝒜` over `ℝ^n` is linear if and only if every matrix equation `N · X_x = N_x` and the
vector equation `N · χ = ϑ` are solvable. -/
theorem isLinear_iff_exists_matrix_eq (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) :
    𝒜.IsLinear ↔
      (∀ x : X, ∃ M : Matrix (Fin n) (Fin n) ℝ, 𝒜.stateMatrix * M = 𝒜.destMatrix x) ∧
      (∃ χ : Fin n → ℝ, 𝒜.stateMatrix *ᵥ χ = 𝒜.terminalVector) := by
  rw [isLinear_iff_exists_matrix_vec]
  constructor
  · rintro ⟨hM, τ, hτ⟩
    refine ⟨fun x ↦ ?_, τ, ?_⟩
    · obtain ⟨M, hMx⟩ := hM x
      refine ⟨M, ?_⟩
      ext α j
      have hj := congrFun (hMx α) j
      simpa [stateMatrix, destMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hj
    · ext α
      simpa [stateMatrix, terminalVector, Matrix.mulVec, dotProduct] using hτ α
  · rintro ⟨hM, χ, hχ⟩
    refine ⟨fun x ↦ ?_, χ, ?_⟩
    · obtain ⟨M, hMx⟩ := hM x
      refine ⟨M, fun α ↦ ?_⟩
      ext j
      have hj := congrFun (congrFun hMx α) j
      simpa [stateMatrix, destMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hj
    · intro α
      have hα := congrFun hχ α
      simpa [stateMatrix, terminalVector, Matrix.mulVec, dotProduct] using hα

/-- **Theorem 4.3** (`\label{th:lin}`, `main.tex:388-393`): A finite weighted automaton `𝒜` over
`ℝ^n` (with finite alphabet `X`) is linear if and only if its state matrix `N` has the same rank
as the augmented matrix `N* = [N | N_{x₁} | ⋯ | N_{xₛ} | ϑ]`. -/
theorem isLinear_iff_rank_augmentedMatrix_eq [Fintype X]
    (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) [Finite 𝒜.states] :
    𝒜.IsLinear ↔ 𝒜.stateMatrix.rank = 𝒜.augmentedMatrix.rank := by
  rw [isLinear_iff_exists_matrix_eq, augmentedMatrix, ← exists_mul_eq_iff_rank_fromCols_eq]
  constructor
  · rintro ⟨hM, χ, hχ⟩
    choose M hMx using hM
    refine ⟨Matrix.fromCols (Matrix.of fun j p ↦ M p.1 j p.2)
      (Matrix.of fun j (_ : Unit) ↦ χ j), ?_⟩
    ext α col
    rcases col with ⟨x, j⟩ | ⟨⟩
    · have hxj := congrFun (congrFun (hMx x) α) j
      simpa [targetMatrix, Matrix.fromCols, Matrix.mul_apply, destMatrix] using hxj
    · have hα := congrFun hχ α
      simpa [targetMatrix, Matrix.fromCols, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hα
  · rintro ⟨Y, hY⟩
    refine ⟨fun x ↦ ⟨Matrix.of fun j k ↦ Y j (Sum.inl (x, k)), ?_⟩,
      fun j ↦ Y j (Sum.inr ()), ?_⟩
    · ext α k
      have h := congrFun (congrFun hY α) (Sum.inl (x, k))
      simpa [targetMatrix, Matrix.fromCols, Matrix.mul_apply, destMatrix] using h
    · ext α
      have h := congrFun (congrFun hY α) (Sum.inr ())
      simpa [targetMatrix, Matrix.fromCols, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- State matrix of a weighted automaton over any subspace `V ≤ ℝ^n` (`main.tex:389`). -/
def submoduleStateMatrix {V : Submodule ℝ (Fin n → ℝ)} (𝒜 : VectorSpaceAutomaton X V) :
    Matrix 𝒜.states (Fin n) ℝ :=
  Matrix.of fun α j ↦ (α.1 : Fin n → ℝ) j

/-- Augmented matrix of a weighted automaton over any subspace `V ≤ ℝ^n` (`main.tex:389-391`). -/
def submoduleAugmentedMatrix {V : Submodule ℝ (Fin n → ℝ)} (𝒜 : VectorSpaceAutomaton X V) :
    Matrix 𝒜.states (Fin n ⊕ ((X × Fin n) ⊕ Unit)) ℝ :=
  Matrix.fromCols (submoduleStateMatrix 𝒜)
    (Matrix.fromCols (Matrix.of fun α p ↦ ((𝒜.step α p.1).1 : Fin n → ℝ) p.2)
      (Matrix.of fun α (_ : Unit) ↦ 𝒜.output α))

/-- **Theorem 4.3 for any subspace `V ⊆ ℝ^n`** (`\label{th:lin}`, `main.tex:388-393`): A finite
weighted automaton `𝒜` over a subspace `V ≤ ℝ^n` is linear if and only if its state matrix has the
same rank as its augmented matrix. -/
theorem isLinear_submodule_iff_rank_augmentedMatrix_eq [Fintype X]
    {V : Submodule ℝ (Fin n → ℝ)} (𝒜 : VectorSpaceAutomaton X V) [Finite 𝒜.states] :
    𝒜.IsLinear ↔ (submoduleStateMatrix 𝒜).rank = (submoduleAugmentedMatrix 𝒜).rank := by
  let ℬ := 𝒜.mapLinearInj V.subtype Subtype.val_injective
  let eSet : 𝒜.states ≃ ℬ.states := 𝒜.mapLinearInjStateEquiv V.subtype Subtype.val_injective
  have _ : Finite ℬ.states := Finite.of_equiv 𝒜.states eSet
  rw [← 𝒜.mapLinearInj_isLinear_iff V.subtype Subtype.val_injective,
    isLinear_iff_rank_augmentedMatrix_eq]
  have hN : submoduleStateMatrix 𝒜 = ℬ.stateMatrix.submatrix eSet (Equiv.refl _) := by
    ext α j
    simp only [submoduleStateMatrix, stateMatrix, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.refl_apply, eSet, ℬ]
    exact (congrFun (𝒜.mapLinearInjStateEquiv_coe V.subtype Subtype.val_injective α) j).symm
  have hNstar : submoduleAugmentedMatrix 𝒜 = ℬ.augmentedMatrix.submatrix eSet (Equiv.refl _) := by
    ext α col
    rcases col with j | (⟨x, j⟩ | ⟨⟩)
    · simp only [submoduleAugmentedMatrix, submoduleStateMatrix, augmentedMatrix, stateMatrix,
        Matrix.submatrix_apply, Matrix.fromCols_apply_inl, Matrix.of_apply, Equiv.refl_apply,
        eSet, ℬ]
      exact (congrFun (𝒜.mapLinearInjStateEquiv_coe V.subtype Subtype.val_injective α) j).symm
    · simp [submoduleAugmentedMatrix, augmentedMatrix, targetMatrix, eSet, ℬ,
        𝒜.mapLinearInj_step V.subtype Subtype.val_injective α x]
    · simp [submoduleAugmentedMatrix, augmentedMatrix, targetMatrix, terminalVector, eSet, ℬ,
        𝒜.mapLinearInj_output V.subtype Subtype.val_injective α]
  rw [hN, hNstar, Matrix.rank_submatrix _ eSet (Equiv.refl _),
    Matrix.rank_submatrix _ eSet (Equiv.refl _)]

/-- Full-row-rank corollary (`main.tex:439-445`): if `N` has full row rank (`rank(N) = |S|`),
then the finite weighted automaton `𝒜` is automatically linear. -/
theorem isLinear_of_rank_stateMatrix_eq_card [Finite X]
    (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) [Fintype 𝒜.states]
    (hfull : 𝒜.stateMatrix.rank = Fintype.card 𝒜.states) :
    𝒜.IsLinear := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [isLinear_iff_rank_augmentedMatrix_eq]
  have hle1 : 𝒜.stateMatrix.rank ≤ 𝒜.augmentedMatrix.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨Sum.inl j, ?_⟩
    ext α
    rfl
  have hle2 : 𝒜.augmentedMatrix.rank ≤ Fintype.card 𝒜.states :=
    Matrix.rank_le_card_height 𝒜.augmentedMatrix
  omega

/-- Explicit `Fin`-indexed state matrix `N ∈ ℝ^{m × n}` relative to an enumeration `eS : Fin m ≃ S`
(`main.tex:378-384`). -/
def finStateMatrix {m : ℕ} (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (eS : Fin m ≃ 𝒜.states) :
    Matrix (Fin m) (Fin n) ℝ :=
  𝒜.stateMatrix.submatrix eS id

/-- Entry formula for `finStateMatrix`. -/
theorem finStateMatrix_apply {m : ℕ} (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ))
    (eS : Fin m ≃ 𝒜.states) (i : Fin m) (j : Fin n) :
    𝒜.finStateMatrix eS i j = (eS i).1 j := by
  rfl

/-- `finStateMatrix` has the same rank as `stateMatrix`. -/
theorem rank_finStateMatrix {m : ℕ} (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ))
    (eS : Fin m ≃ 𝒜.states) :
    (𝒜.finStateMatrix eS).rank = 𝒜.stateMatrix.rank := by
  change (𝒜.stateMatrix.submatrix eS (Equiv.refl (Fin n))).rank = 𝒜.stateMatrix.rank
  exact Matrix.rank_submatrix _ eS (Equiv.refl (Fin n))

/-- Explicit `Fin`-indexed destination matrix `N_x ∈ ℝ^{m × n}` (`main.tex:381`). -/
def finDestMatrix {m : ℕ} (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (eS : Fin m ≃ 𝒜.states)
    (x : X) : Matrix (Fin m) (Fin n) ℝ :=
  (𝒜.destMatrix x).submatrix eS id

/-- Explicit `Fin`-indexed terminal vector `ϑ ∈ ℝ^m` (`main.tex:382`). -/
def finTerminalVector {m : ℕ} (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (eS : Fin m ≃ 𝒜.states) :
    Fin m → ℝ :=
  fun i ↦ 𝒜.output (eS i)

/-- Column-index equivalence ordering the augmented matrix columns as
`[N | N_{x₁} | ⋯ | N_{xₛ} | ϑ]` (`main.tex:391`). -/
def augColEquiv {s : ℕ} (eX : Fin s ≃ X) :
    Fin (n + (s * n + 1)) ≃ (Fin n ⊕ ((X × Fin n) ⊕ Unit)) :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin n))
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (finProdFinEquiv.symm.trans (Equiv.prodCongr eX (Equiv.refl (Fin n))))
          (Equiv.equivPUnit (Fin 1)))))

/-- Explicit `Fin`-indexed augmented matrix `N* ∈ ℝ^{m × (n + (s * n + 1))}` matching the block
layout `[N | N_{x₁} | ⋯ | N_{xₛ} | ϑ]` (`main.tex:391`). -/
def finAugmentedMatrix {m s : ℕ} (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ))
    (eS : Fin m ≃ 𝒜.states) (eX : Fin s ≃ X) :
    Matrix (Fin m) (Fin (n + (s * n + 1))) ℝ :=
  𝒜.augmentedMatrix.submatrix eS (augColEquiv eX)

/-- **Theorem 4.3 (explicit `Fin`-indexed form)** (`\label{th:lin}`, `main.tex:388-393`):
`𝒜` is linear if and only if `rank(finStateMatrix) = rank(finAugmentedMatrix)`. -/
theorem isLinear_iff_rank_finAugmentedMatrix_eq {m s : ℕ}
    (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (eS : Fin m ≃ 𝒜.states) (eX : Fin s ≃ X) :
    𝒜.IsLinear ↔ (𝒜.finStateMatrix eS).rank = (𝒜.finAugmentedMatrix eS eX).rank := by
  let _ : Fintype X := Fintype.ofEquiv (Fin s) eX
  have _ : Finite 𝒜.states := Finite.of_equiv (Fin m) eS
  rw [isLinear_iff_rank_augmentedMatrix_eq]
  have h1 : (𝒜.finStateMatrix eS).rank = 𝒜.stateMatrix.rank := by
    change (𝒜.stateMatrix.submatrix eS (Equiv.refl (Fin n))).rank = 𝒜.stateMatrix.rank
    exact Matrix.rank_submatrix _ eS (Equiv.refl (Fin n))
  have h2 : (𝒜.finAugmentedMatrix eS eX).rank = 𝒜.augmentedMatrix.rank :=
    Matrix.rank_submatrix _ eS (augColEquiv eX)
  rw [h1, h2]

/-- **RREF criterion for linearity** (`main.tex:428-437`): `𝒜` is linear if and only if every zero
row of `RREF(N)` is also a zero row of `RREF(N*)`. -/
theorem isLinear_iff_rref_zero_rows {m s : ℕ}
    (𝒜 : VectorSpaceAutomaton X (Fin n → ℝ)) (eS : Fin m ≃ 𝒜.states) (eX : Fin s ≃ X) :
    𝒜.IsLinear ↔
      ∀ i : Fin m, rref (𝒜.finStateMatrix eS) i = 0 →
        rref (𝒜.finAugmentedMatrix eS eX) i = 0 := by
  let B : Matrix (Fin m) (Fin (s * n + 1)) ℝ :=
    𝒜.targetMatrix.submatrix eS
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (finProdFinEquiv.symm.trans (Equiv.prodCongr eX (Equiv.refl (Fin n))))
          (Equiv.equivPUnit (Fin 1))))
  have haug : 𝒜.finAugmentedMatrix eS eX = fromColsFin (𝒜.finStateMatrix eS) B := by
    ext i j
    refine finSumFinEquiv.surjective j |>.elim ?_
    rintro (j₁ | j₂) rfl
    · simp [finAugmentedMatrix, fromColsFin, finStateMatrix, augColEquiv, augmentedMatrix]
    · simp [finAugmentedMatrix, fromColsFin, B, augColEquiv, augmentedMatrix]
  rw [isLinear_iff_rank_finAugmentedMatrix_eq 𝒜 eS eX, haug,
    rank_eq_rank_fromColsFin_iff_rref_zero_rows]

end VectorSpaceAutomaton

/-! ### Example 4.4 (`\label{ex:non.lin}`, `main.tex:450-517`): A 3-state nonlinear WAVS -/

/-- The two-letter alphabet `X = {x, y}` of Example 4.4 (`main.tex:451`). -/
inductive ExampleAlphabet : Type
  | x
  | y
  deriving DecidableEq, Repr

instance : Fintype ExampleAlphabet where
  elems := {.x, .y}
  complete a := by cases a <;> simp

/-- Enumeration `Fin 2 ≃ ExampleAlphabet` sending `0 ↦ x`, `1 ↦ y`. -/
def exampleAlphabetEquiv : Fin 2 ≃ ExampleAlphabet where
  toFun
    | ⟨0, _⟩ => .x
    | ⟨1, _⟩ => .y
  invFun
    | .x => 0
    | .y => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by cases a <;> rfl

/-- Vector state `α₁ = [1, 0] ∈ ℝ^2` of Example 4.4 (`main.tex:453`). -/
def exampleAlpha1 : Fin 2 → ℝ := ![1, 0]

/-- Vector state `α₂ = [0, 1] ∈ ℝ^2` of Example 4.4 (`main.tex:454`). -/
def exampleAlpha2 : Fin 2 → ℝ := ![0, 1]

/-- Vector state `α₃ = [1, 1] ∈ ℝ^2` of Example 4.4 (`main.tex:455`). -/
def exampleAlpha3 : Fin 2 → ℝ := ![1, 1]

/-- State vector enumeration `i ↦ α_{i+1}` for Example 4.4. -/
def exampleStateVec : Fin 3 → (Fin 2 → ℝ)
  | ⟨0, _⟩ => exampleAlpha1
  | ⟨1, _⟩ => exampleAlpha2
  | ⟨2, _⟩ => exampleAlpha3

private theorem exampleStateVec_injective : Function.Injective exampleStateVec := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso; have h := congrFun hij 0; norm_num [exampleStateVec, exampleAlpha1, exampleAlpha2] at h
  · exfalso; have h := congrFun hij 1; norm_num [exampleStateVec, exampleAlpha1, exampleAlpha3] at h
  · exfalso; have h := congrFun hij 0; norm_num [exampleStateVec, exampleAlpha2, exampleAlpha1] at h
  · rfl
  · exfalso; have h := congrFun hij 0; norm_num [exampleStateVec, exampleAlpha2, exampleAlpha3] at h
  · exfalso; have h := congrFun hij 1; norm_num [exampleStateVec, exampleAlpha3, exampleAlpha1] at h
  · exfalso; have h := congrFun hij 0; norm_num [exampleStateVec, exampleAlpha3, exampleAlpha2] at h
  · rfl

private def exampleIndexStep : Fin 3 → ExampleAlphabet → Fin 3
  | ⟨0, _⟩, .x => 1
  | ⟨1, _⟩, .x => 1
  | ⟨2, _⟩, .x => 2
  | ⟨0, _⟩, .y => 2
  | ⟨1, _⟩, .y => 1
  | ⟨2, _⟩, .y => 1

private def exampleIndexOutput : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- The three-state weighted automaton `𝒜` over `ℝ^2` from **Example 4.4** (`\label{ex:non.lin}`,
`fig:tr.gr`, `main.tex:450-485`). -/
noncomputable def exampleAutomaton : VectorSpaceAutomaton ExampleAlphabet (Fin 2 → ℝ) where
  states := Set.range exampleStateVec
  toDFAO :=
    TauCeti.DFAO.reindex (Equiv.ofInjective exampleStateVec exampleStateVec_injective)
      { start := (0 : Fin 3)
        step := exampleIndexStep
        output := exampleIndexOutput }

theorem exampleAutomaton_states : exampleAutomaton.states = Set.range exampleStateVec := by
  rfl

/-- Equivalence `Fin 3 ≃ exampleAutomaton.states` matching the row ordering `(α₁, α₂, α₃)`. -/
noncomputable def exampleStateEquiv : Fin 3 ≃ exampleAutomaton.states :=
  Equiv.ofInjective exampleStateVec exampleStateVec_injective

private theorem exampleStateEquiv_coe (i : Fin 3) :
    (exampleStateEquiv i : Fin 2 → ℝ) = exampleStateVec i := by
  rfl

private theorem exampleAutomaton_step_equiv (i : Fin 3) (a : ExampleAlphabet) :
    (exampleAutomaton.step (exampleStateEquiv i) a).1 =
      exampleStateVec (exampleIndexStep i a) := by
  rw [VectorSpaceAutomaton.step_eq]
  change ((TauCeti.DFAO.reindex (Equiv.ofInjective exampleStateVec exampleStateVec_injective)
    _).step (Equiv.ofInjective exampleStateVec exampleStateVec_injective i) a).1 = _
  rw [TauCeti.DFAO.reindex_apply_step, Equiv.symm_apply_apply]
  rfl

private theorem exampleAutomaton_output_equiv (i : Fin 3) :
    exampleAutomaton.output (exampleStateEquiv i) = exampleIndexOutput i := by
  rw [VectorSpaceAutomaton.output_eq]
  change (TauCeti.DFAO.reindex (Equiv.ofInjective exampleStateVec exampleStateVec_injective)
    _).output (Equiv.ofInjective exampleStateVec exampleStateVec_injective i) = _
  rw [TauCeti.DFAO.reindex_apply_output, Equiv.symm_apply_apply]

/-- The expected augmented matrix `N* = [N | N_x | N_y | ϑ]` from Example 4.4
(`main.tex:489-494`). -/
def exampleExpectedAug : Matrix (Fin 3) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1 | 0, 6 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 0 | 1, 5 => 1 | 1, 6 => 0
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 0 | 2, 5 => 1 | 2, 6 => 1
    | _, _ => 0

/-- The expected reduced row echelon form `RREF(N*)` from Example 4.4 (`main.tex:495-500`). -/
def exampleExpectedRREF : Matrix (Fin 3) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1 | 0, 6 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 0 | 1, 5 => 1 | 1, 6 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => -1 | 2, 4 => -1 | 2, 5 => -1 | 2, 6 => 1
    | _, _ => 0

/-- The augmented matrix of `exampleAutomaton` agrees entry-by-entry with the displayed `3 × 7`
matrix `N*` in Example 4.4 (`main.tex:489-494`). -/
theorem exampleAutomaton_augmentedMatrix_eq :
    exampleAutomaton.finAugmentedMatrix exampleStateEquiv exampleAlphabetEquiv =
      exampleExpectedAug := by
  ext i j
  have hrow0 : ∀ k : Fin 2, exampleStateVec 0 k = if k.1 = 0 then 1 else 0 := fun k ↦ by
    fin_cases k <;> rfl
  have hrow1 : ∀ k : Fin 2, exampleStateVec 1 k = if k.1 = 0 then 0 else 1 := fun k ↦ by
    fin_cases k <;> rfl
  have hrow2 : ∀ k : Fin 2, exampleStateVec 2 k = 1 := fun k ↦ by
    fin_cases k <;> rfl
  have hN : ∀ (i : Fin 3) (k : Fin 2),
      exampleAutomaton.finAugmentedMatrix exampleStateEquiv exampleAlphabetEquiv i
        ⟨k.1, by omega⟩ = exampleStateVec i k := by
    intro i k
    have hcol : VectorSpaceAutomaton.augColEquiv exampleAlphabetEquiv ⟨k.1, by omega⟩ =
        Sum.inl k := by
      fin_cases k <;> rfl
    simp only [VectorSpaceAutomaton.finAugmentedMatrix, Matrix.submatrix_apply, hcol,
      VectorSpaceAutomaton.augmentedMatrix, Matrix.fromCols_apply_inl,
      VectorSpaceAutomaton.stateMatrix, Matrix.of_apply, exampleStateEquiv_coe]
  have hNx : ∀ (i : Fin 3) (k : Fin 2),
      exampleAutomaton.finAugmentedMatrix exampleStateEquiv exampleAlphabetEquiv i
        ⟨2 + k.1, by omega⟩ = exampleStateVec (exampleIndexStep i .x) k := by
    intro i k
    have hcol : VectorSpaceAutomaton.augColEquiv exampleAlphabetEquiv ⟨2 + k.1, by omega⟩ =
        Sum.inr (Sum.inl (.x, k)) := by
      fin_cases k <;> rfl
    simp only [VectorSpaceAutomaton.finAugmentedMatrix, Matrix.submatrix_apply, hcol,
      VectorSpaceAutomaton.augmentedMatrix, Matrix.fromCols_apply_inr,
      VectorSpaceAutomaton.targetMatrix, Matrix.fromCols_apply_inl, Matrix.of_apply,
      exampleAutomaton_step_equiv]
  have hNy : ∀ (i : Fin 3) (k : Fin 2),
      exampleAutomaton.finAugmentedMatrix exampleStateEquiv exampleAlphabetEquiv i
        ⟨4 + k.1, by omega⟩ = exampleStateVec (exampleIndexStep i .y) k := by
    intro i k
    have hcol : VectorSpaceAutomaton.augColEquiv exampleAlphabetEquiv ⟨4 + k.1, by omega⟩ =
        Sum.inr (Sum.inl (.y, k)) := by
      fin_cases k <;> rfl
    simp only [VectorSpaceAutomaton.finAugmentedMatrix, Matrix.submatrix_apply, hcol,
      VectorSpaceAutomaton.augmentedMatrix, Matrix.fromCols_apply_inr,
      VectorSpaceAutomaton.targetMatrix, Matrix.fromCols_apply_inl, Matrix.of_apply,
      exampleAutomaton_step_equiv]
  have hTh : ∀ (i : Fin 3),
      exampleAutomaton.finAugmentedMatrix exampleStateEquiv exampleAlphabetEquiv i
        ⟨6, by decide⟩ = exampleIndexOutput i := by
    intro i
    have hcol : VectorSpaceAutomaton.augColEquiv (n := 2) exampleAlphabetEquiv ⟨6, by decide⟩ =
        Sum.inr (Sum.inr ()) := rfl
    simp only [VectorSpaceAutomaton.finAugmentedMatrix, Matrix.submatrix_apply, hcol,
      VectorSpaceAutomaton.augmentedMatrix, Matrix.fromCols_apply_inr,
      VectorSpaceAutomaton.targetMatrix, Matrix.of_apply,
      VectorSpaceAutomaton.terminalVector, exampleAutomaton_output_equiv]
  fin_cases j
  · fin_cases i
    · simpa [exampleExpectedAug, hrow0] using hN 0 0
    · simpa [exampleExpectedAug, hrow1] using hN 1 0
    · simpa [exampleExpectedAug, hrow2] using hN 2 0
  · fin_cases i
    · simpa [exampleExpectedAug, hrow0] using hN 0 1
    · simpa [exampleExpectedAug, hrow1] using hN 1 1
    · simpa [exampleExpectedAug, hrow2] using hN 2 1
  · fin_cases i
    · simpa [exampleExpectedAug, exampleIndexStep, hrow1] using hNx 0 0
    · simpa [exampleExpectedAug, exampleIndexStep, hrow1] using hNx 1 0
    · simpa [exampleExpectedAug, exampleIndexStep, hrow2] using hNx 2 0
  · fin_cases i
    · simpa [exampleExpectedAug, exampleIndexStep, hrow1] using hNx 0 1
    · simpa [exampleExpectedAug, exampleIndexStep, hrow1] using hNx 1 1
    · simpa [exampleExpectedAug, exampleIndexStep, hrow2] using hNx 2 1
  · fin_cases i
    · simpa [exampleExpectedAug, exampleIndexStep, hrow2] using hNy 0 0
    · simpa [exampleExpectedAug, exampleIndexStep, hrow1] using hNy 1 0
    · simpa [exampleExpectedAug, exampleIndexStep, hrow1] using hNy 2 0
  · fin_cases i
    · simpa [exampleExpectedAug, exampleIndexStep, hrow2] using hNy 0 1
    · simpa [exampleExpectedAug, exampleIndexStep, hrow1] using hNy 1 1
    · simpa [exampleExpectedAug, exampleIndexStep, hrow1] using hNy 2 1
  · fin_cases i
    · simpa [exampleExpectedAug, exampleIndexOutput] using hTh 0
    · simpa [exampleExpectedAug, exampleIndexOutput] using hTh 1
    · simpa [exampleExpectedAug, exampleIndexOutput] using hTh 2

private theorem isReducedRowEchelon_exampleExpectedRREF :
    exampleExpectedRREF.IsReducedRowEchelon := by
  let piv : Fin 3 → WithTop (Fin 7) := fun i ↦ WithTop.some ⟨i.1, by omega⟩
  have hlead_piv : ∀ i : Fin 3, exampleExpectedRREF.IsLeadingEntry i ⟨i.1, by omega⟩ := by
    intro i
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [exampleExpectedRREF] at hj ⊢
    · fin_cases i <;> norm_num [exampleExpectedRREF]
  have hpiv : exampleExpectedRREF.IsPivotedBy piv := by
    rw [Matrix.isPivotedBy_iff']
    refine ⟨?_, ?_, fun i ↦ Or.inr ⟨⟨i.1, by omega⟩, rfl, hlead_piv i⟩⟩
    · intro i₁ i₂ hle
      exact WithTop.coe_le_coe.mpr (Fin.mk_le_mk.mpr hle)
    · intro i₁ _ i₂ _ hlt
      exact WithTop.coe_lt_coe.mpr (Fin.mk_lt_mk.mpr hlt)
  refine ⟨hpiv.isRowEchelon, ?_, ?_⟩
  · intro i c hc
    obtain rfl := (hlead_piv i).unique hc
    fin_cases i <;> norm_num [exampleExpectedRREF]
  · intro i₁ i₂ c hlt hc
    obtain rfl := (hlead_piv i₂).unique hc
    fin_cases i₁ <;> fin_cases i₂ <;> simp [exampleExpectedRREF] at hlt ⊢

/-- **Example 4.4** (`main.tex:495-500`): `RREF(N*)` equals the displayed reduced row echelon
matrix. -/
theorem exampleAutomaton_rref_augmentedMatrix :
    rref (exampleAutomaton.finAugmentedMatrix exampleStateEquiv exampleAlphabetEquiv) =
      exampleExpectedRREF := by
  rw [exampleAutomaton_augmentedMatrix_eq]
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 1
    | _, _ => 0
  let Einv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1
    | _, _ => 0
  have hmul1 : E * Einv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_three]
  have hmul2 : Einv * E = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_three]
  have hunit : IsUnit E := ⟨⟨E, Einv, hmul1, hmul2⟩, rfl⟩
  have hSE : E * exampleExpectedAug = exampleExpectedRREF := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, exampleExpectedAug, exampleExpectedRREF, Matrix.mul_apply, Fin.sum_univ_three]
  calc
    rref exampleExpectedAug
        = rref (E * exampleExpectedAug) := (rref_mul_left_of_isUnit hunit exampleExpectedAug).symm
    _ = rref exampleExpectedRREF := by rw [hSE]
    _ = exampleExpectedRREF :=
          rref_eq_self_of_isReducedRowEchelon isReducedRowEchelon_exampleExpectedRREF

/-- **Example 4.4** (`main.tex:502`): `rank(N) = 2`. -/
theorem exampleAutomaton_rank_stateMatrix :
    (exampleAutomaton.finStateMatrix exampleStateEquiv).rank = 2 := by
  have hN_eq : exampleAutomaton.finStateMatrix exampleStateEquiv =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1 | 0, 1 => 0
        | 1, 0 => 0 | 1, 1 => 1
        | 2, 0 => 1 | 2, 1 => 1
        | _, _ => 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [VectorSpaceAutomaton.finStateMatrix, VectorSpaceAutomaton.stateMatrix,
        exampleStateEquiv_coe, exampleStateVec, exampleAlpha1, exampleAlpha2, exampleAlpha3]
  have hle : (exampleAutomaton.finStateMatrix exampleStateEquiv).rank ≤ 2 :=
    Matrix.rank_le_width _
  have hge : 2 ≤ (exampleAutomaton.finStateMatrix exampleStateEquiv).rank := by
    rw [Matrix.rank_eq_finrank_span_row, hN_eq]
    have htop : Submodule.span ℝ (Set.range (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
        match i.1, j.1 with
        | 0, 0 => (1 : ℝ) | 0, 1 => 0
        | 1, 0 => 0 | 1, 1 => 1
        | 2, 0 => 1 | 2, 1 => 1
        | _, _ => 0).row) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro v
      have hv : v = v 0 • (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
          match i.1, j.1 with
          | 0, 0 => (1 : ℝ) | 0, 1 => 0
          | 1, 0 => 0 | 1, 1 => 1
          | 2, 0 => 1 | 2, 1 => 1
          | _, _ => 0).row 0 + v 1 • (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
          match i.1, j.1 with
          | 0, 0 => (1 : ℝ) | 0, 1 => 0
          | 1, 0 => 0 | 1, 1 => 1
          | 2, 0 => 1 | 2, 1 => 1
          | _, _ => 0).row 1 := by
        ext j
        fin_cases j <;> simp
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [htop, finrank_top, Module.finrank_fin_fun]
  omega

/-- **Example 4.4** (`main.tex:502`): `rank(N*) = 3`. -/
theorem exampleAutomaton_rank_augmentedMatrix :
    (exampleAutomaton.finAugmentedMatrix exampleStateEquiv exampleAlphabetEquiv).rank = 3 := by
  classical
  rw [rank_eq_card_nonzero_rows_rref, exampleAutomaton_rref_augmentedMatrix,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hne : ∀ i : Fin 3, exampleExpectedRREF i ≠ 0 := by
    intro i h0
    fin_cases i
    · have h := congrFun h0 0; norm_num [exampleExpectedRREF] at h
    · have h := congrFun h0 1; norm_num [exampleExpectedRREF] at h
    · have h := congrFun h0 2; norm_num [exampleExpectedRREF] at h
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ exampleExpectedRREF i ≠ 0) = Finset.univ := by
    ext i
    simp [hne i]
  rw [hfilt]
  simp

/-- **Example 4.4** (`\label{ex:non.lin}`, `main.tex:502`): the three-state automaton `𝒜` is
nonlinear because `rank(N) = 2 ≠ 3 = rank(N*)`. -/
theorem exampleAutomaton_not_isLinear : ¬ exampleAutomaton.IsLinear := by
  rw [VectorSpaceAutomaton.isLinear_iff_rank_finAugmentedMatrix_eq exampleAutomaton
    exampleStateEquiv exampleAlphabetEquiv,
    exampleAutomaton_rank_stateMatrix, exampleAutomaton_rank_augmentedMatrix]
  decide

/-- **Example 4.4** (`main.tex:504-516`): none of the three equations `N · X₁ = N_x`,
`N · X₂ = N_y`, and `N · χ = ϑ` has a solution. -/
theorem exampleAutomaton_equations_unsolvable :
    (¬ ∃ X₁ : Matrix (Fin 2) (Fin 2) ℝ,
      exampleAutomaton.finStateMatrix exampleStateEquiv * X₁ =
        exampleAutomaton.finDestMatrix exampleStateEquiv .x) ∧
    (¬ ∃ X₂ : Matrix (Fin 2) (Fin 2) ℝ,
      exampleAutomaton.finStateMatrix exampleStateEquiv * X₂ =
        exampleAutomaton.finDestMatrix exampleStateEquiv .y) ∧
    (¬ ∃ χ : Fin 2 → ℝ,
      exampleAutomaton.finStateMatrix exampleStateEquiv *ᵥ χ =
        exampleAutomaton.finTerminalVector exampleStateEquiv) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨X₁, hX₁⟩
    have h0 := congrFun (congrFun hX₁ 0) 0
    have h1 := congrFun (congrFun hX₁ 1) 0
    have h2 := congrFun (congrFun hX₁ 2) 0
    simp only [VectorSpaceAutomaton.finStateMatrix, VectorSpaceAutomaton.finDestMatrix,
      VectorSpaceAutomaton.stateMatrix, VectorSpaceAutomaton.destMatrix, Matrix.mul_apply,
      Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.sum_univ_two,
      exampleStateEquiv_coe, exampleAutomaton_step_equiv, exampleIndexStep,
      exampleStateVec, exampleAlpha1, exampleAlpha2, exampleAlpha3,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    linarith
  · rintro ⟨X₂, hX₂⟩
    have h0 := congrFun (congrFun hX₂ 0) 0
    have h1 := congrFun (congrFun hX₂ 1) 0
    have h2 := congrFun (congrFun hX₂ 2) 0
    simp only [VectorSpaceAutomaton.finStateMatrix, VectorSpaceAutomaton.finDestMatrix,
      VectorSpaceAutomaton.stateMatrix, VectorSpaceAutomaton.destMatrix, Matrix.mul_apply,
      Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.sum_univ_two,
      exampleStateEquiv_coe, exampleAutomaton_step_equiv, exampleIndexStep,
      exampleStateVec, exampleAlpha1, exampleAlpha2, exampleAlpha3,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    linarith
  · rintro ⟨χ, hχ⟩
    have h0 := congrFun hχ 0
    have h1 := congrFun hχ 1
    have h2 := congrFun hχ 2
    simp only [VectorSpaceAutomaton.finStateMatrix, VectorSpaceAutomaton.finTerminalVector,
      VectorSpaceAutomaton.stateMatrix, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Matrix.of_apply, id_eq, Fin.sum_univ_two,
      exampleStateEquiv_coe, exampleAutomaton_output_equiv, exampleIndexOutput,
      exampleStateVec, exampleAlpha1, exampleAlpha2, exampleAlpha3,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    linarith

end Papers.arxiv_2309_02751
