module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.SubgraphMinimalityCheckers

/-!
# Complete `1s`–`6s` Landscape Classification of Small Graphs

Formalizes the complete decidable classification of all `30` graphs `5.1..5.30` (`2..5` vertices)
and all `113` entries `6.1..6.112`, `6.87B` (`6` vertices) in Appendix A & B (`ck.tex:1684-2330`)
for integer soft eigenvalues `λ ∈ {1, 2, 3, 4, 5, 6}` under standard Lean axioms.

## Main declarations

- `extraAppB5Rows`, `extraAppB6Rows`, `extraAppB5Rows_valid`, `extraAppB6Rows_valid`: verified
  integer soft eigenvector witnesses for the `14` omitted Appendix B `(graph, λ)` pairs (`5.4@4`,
  `6.102@1`, `6.112@1`, `6.87B@2`, `6.45@3`, `6.50@3`, `6.65@3`, `6.87B@3`, `6.2@4`, `6.4@4`,
  `6.7@4`, `6.8@4`, `6.54@4`, `6.21@6`) plus `6.69@4` and `6.8/6.9/6.13@6`.
- `isSoft5Bool`, `isSoft6Bool`: complete decidable membership predicates on `(Fin 30 × ℤ)` and
  `(Fin 113 × ℤ)`.
- `isLambdaSoftGraph_crsGraph5_iff`, `isLambdaSoftGraph_crsGraph6_iff`: complete `iff`
  characterizations of `IsLambdaSoftGraph (crsGraph5 k) λ` and `IsLambdaSoftGraph (crsGraph6 i) λ`
  for all `λ ∈ {1, 2, 3, 4, 5, 6}`.
- `crsGraph5_soft_card`, `crsGraph6_soft_card`, `crsGraph6_distinct_soft_card`: exact `1s..6s`
  counts `(9, 8, 10, 7, 5, 0)` on `5.x` and `(25, 31, 36, 35, 26, 14)` (`(25, 30, 35, 35, 26, 14)`
  modulo `6.86 = 6.87` and `6.87B ≃g 6.91`) on `6.x`.
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

section OmittedAppendixBRows

/-- Missing `(k, λ)` soft eigenvector row for `5.x` (`5.4 = K₄` at `λ = 4`, omitted from
`Table tab6b` in `ck.tex:2150-2166`). -/
@[expose] def extraAppB5Rows : List (Fin 30 × ℤ × List ℤ) :=
  [(3, 4, [-1, 1, 0, 0])]

/-- Missing `(idx, λ)` soft eigenvector rows for `6.x` completing `appB6Rows` to all `167` true
`(idx, λ)` soft pairs (`13` omitted from `tab3a..tab8a` plus `6.69@4` and `6.8/6.9/6.13@6`). -/
@[expose] def extraAppB6Rows : List (Fin 113 × ℤ × List ℤ) :=
  [(101, 1, [-1, 0, 0, -1, 1, 1]), (111, 1, [1, 0, -1, -1, 0, 1]),
   (112, 2, [0, -1, 1, 0, 0, 0]),
   (44, 3, [-2, 2, 1, -2, 1, 0]), (49, 3, [1, 1, -2, -1, 1, 0]),
   (64, 3, [-1, 0, 0, 1, 0, 0]), (112, 3, [-1, 0, 0, 1, 0, 0]),
   (1, 4, [-1, 0, 0, 1, 0, 0]), (3, 4, [-1, 0, 0, 1, 0, 0]),
   (6, 4, [-1, 0, -1, 1, 0, 1]), (7, 4, [-1, 0, 0, 1, 0, 0]),
   (53, 4, [-1, 0, 0, 1, 0, 0]), (68, 4, [0, -1, 1, -1, 1, 0]),
   (7, 6, [1, 0, -2, 1, 0, 0]), (8, 6, [-1, 1, 0, -1, 1, 0]),
   (12, 6, [0, -1, 0, 0, 1, 0]), (20, 6, [0, -1, 0, 0, 1, 0])]

/-- Decidable check for an omitted `5.x` integer soft eigenvector row. -/
@[expose] def checkExtra5Row (r : Fin 30 × ℤ × List ℤ) : Bool :=
  let n := crs5Nodes r.1
  checkIntLapEig n (crs5Edges r.1) r.2.1 r.2.2 && (r.2.2.length == n && r.2.2.any (· == 0))

/-- Decidable check for an omitted `6.x` integer soft eigenvector row. -/
@[expose] def checkExtra6Row (r : Fin 113 × ℤ × List ℤ) : Bool :=
  checkIntLapEig 6 (crs6Edges r.1) r.2.1 r.2.2 && (r.2.2.length == 6 && r.2.2.any (· == 0))

private lemma extraAppB5Rows_check : extraAppB5Rows.all checkExtra5Row = true := by decide
private lemma extraAppB6Rows_check : extraAppB6Rows.all checkExtra6Row = true := by decide

/-- Every entry of `extraAppB5Rows` certifies an integer Laplacian eigenvector and
`IsLambdaSoftGraph (crsGraph5 r.1) r.2.1`. -/
theorem extraAppB5Rows_valid (r : Fin 30 × ℤ × List ℤ) (hr : r ∈ extraAppB5Rows) :
    IsLapEigenvector (crsGraph5 r.1) (r.2.1 : ℝ) (intVecReal (crs5Nodes r.1) r.2.2) ∧
    IsLambdaSoftGraph (crsGraph5 r.1) (r.2.1 : ℝ) := by
  have h := List.all_eq_true.mp extraAppB5Rows_check r hr
  simp only [checkExtra5Row, Bool.and_eq_true] at h
  exact ⟨isLapEigenvector_of_checkInt h.1, isLambdaSoftGraph_of_checkInt h.1 (by simp [h.2])⟩

/-- Every entry of `extraAppB6Rows` certifies an integer Laplacian eigenvector and
`IsLambdaSoftGraph (crsGraph6 r.1) r.2.1`. -/
theorem extraAppB6Rows_valid (r : Fin 113 × ℤ × List ℤ) (hr : r ∈ extraAppB6Rows) :
    IsLapEigenvector (crsGraph6 r.1) (r.2.1 : ℝ) (intVecReal 6 r.2.2) ∧
    IsLambdaSoftGraph (crsGraph6 r.1) (r.2.1 : ℝ) := by
  have h := List.all_eq_true.mp extraAppB6Rows_check r hr
  simp only [checkExtra6Row, Bool.and_eq_true] at h
  exact ⟨isLapEigenvector_of_checkInt h.1, isLambdaSoftGraph_of_checkInt h.1 (by simp [h.2])⟩

private lemma isLambdaSoftGraph_crsGraph5_extra (k : Fin 30) (lam : ℤ)
    (h : extraAppB5Rows.any (fun r ↦ r.1 == k && r.2.1 == lam) = true) :
    IsLambdaSoftGraph (crsGraph5 k) (lam : ℝ) := by
  obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp h
  rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hm : r.1 = k ∧ r.2.1 = lam) with
    ⟨rfl, rfl⟩
  exact (extraAppB5Rows_valid r hr).2

private lemma isLambdaSoftGraph_crsGraph6_extra (idx : Fin 113) (lam : ℤ)
    (h : extraAppB6Rows.any (fun r ↦ r.1 == idx && r.2.1 == lam) = true) :
    IsLambdaSoftGraph (crsGraph6 idx) (lam : ℝ) := by
  obtain ⟨r, hr, hm⟩ := List.any_eq_true.mp h
  rcases (by simpa [Bool.and_eq_true, beq_iff_eq] using hm : r.1 = idx ∧ r.2.1 = lam) with
    ⟨rfl, rfl⟩
  exact (extraAppB6Rows_valid r hr).2

end OmittedAppendixBRows

section CompleteCatalogIff

/-- Complete decidable membership predicate for `λ`-softness (`λ ∈ {1..6}`) on `crsGraph5 k`. -/
@[expose] def isSoft5Bool (k : Fin 30) (lam : ℤ) : Bool :=
  appB5Rows.any (fun r ↦ r.1 == k && r.2.1 == lam) ||
    extraAppB5Rows.any (fun r ↦ r.1 == k && r.2.1 == lam)

/-- Complete decidable membership predicate for `λ`-softness (`λ ∈ {1..6}`) on `crsGraph6 idx`. -/
@[expose] def isSoft6Bool (idx : Fin 113) (lam : ℤ) : Bool :=
  appB6Rows.any (fun r ↦ r.1 == idx && r.2.1 == lam) ||
    extraAppB6Rows.any (fun r ↦ r.1 == idx && r.2.1 == lam)

theorem isSoft5Bool_def (k : Fin 30) (lam : ℤ) :
    isSoft5Bool k lam = (appB5Rows.any (fun r ↦ r.1 == k && r.2.1 == lam) ||
      extraAppB5Rows.any (fun r ↦ r.1 == k && r.2.1 == lam)) := by
  unfold isSoft5Bool; rfl

theorem isSoft6Bool_def (idx : Fin 113) (lam : ℤ) :
    isSoft6Bool idx lam = (appB6Rows.any (fun r ↦ r.1 == idx && r.2.1 == lam) ||
      extraAppB6Rows.any (fun r ↦ r.1 == idx && r.2.1 == lam)) := by
  unfold isSoft6Bool; rfl

private lemma isLambdaSoftGraph_crsGraph5_of_isSoft5Bool {k : Fin 30} {lam : ℤ}
    (h : isSoft5Bool k lam = true) : IsLambdaSoftGraph (crsGraph5 k) (lam : ℝ) := by
  rw [isSoft5Bool_def, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact isLambdaSoftGraph_crsGraph5_of_exists k lam h1
  · exact isLambdaSoftGraph_crsGraph5_extra k lam h2

private lemma isLambdaSoftGraph_crsGraph6_of_isSoft6Bool {idx : Fin 113} {lam : ℤ}
    (h : isSoft6Bool idx lam = true) : IsLambdaSoftGraph (crsGraph6 idx) (lam : ℝ) := by
  rw [isSoft6Bool_def, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact isLambdaSoftGraph_crsGraph6_of_exists idx lam h1
  · exact isLambdaSoftGraph_crsGraph6_extra idx lam h2

private lemma all_range_split (p : ℕ → Bool) (a b c : ℕ)
    (h1 : (List.range b).all (fun j ↦ p (a + j)) = true)
    (h2 : (List.range c).all (fun j ↦ p (a + b + j)) = true) :
    (List.range (b + c)).all (fun j ↦ p (a + j)) = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro j hj
  rw [List.mem_range] at hj
  by_cases hjb : j < b
  · exact h1 j (List.mem_range.mpr hjb)
  · have := h2 (j - b) (List.mem_range.mpr (by omega))
    simpa [show a + b + (j - b) = a + j by omega] using this

private lemma fin_all_of_range {n : ℕ} (p : Fin n → Bool)
    (h : (List.range n).all (fun j ↦ if hj : j < n then p ⟨j, hj⟩ else true) = true) :
    ∀ k : Fin n, p k = true := fun k ↦ by
  have hk := List.all_eq_true.mp h k.1 (List.mem_range.mpr k.2)
  simpa [k.2] using hk

private abbrev check5Slot (lam : ℤ) (j : ℕ) : Bool :=
  if hj : j < 30 then isSoft5Bool ⟨j, hj⟩ lam || checkNonSoftInt (crs5Nodes ⟨j, hj⟩)
    (crs5Edges ⟨j, hj⟩) lam else true

private abbrev check6Slot (lam : ℤ) (j : ℕ) : Bool :=
  if hj : j < 113 then isSoft6Bool ⟨j, hj⟩ lam || checkNonSoftInt 6 (crs6Edges ⟨j, hj⟩) lam
  else true

private lemma all5Check_split (lam : ℤ)
    (h0 : (List.range 15).all (fun j ↦ check5Slot lam (0 + j)) = true)
    (h1 : (List.range 15).all (fun j ↦ check5Slot lam (15 + j)) = true) :
    ∀ k : Fin 30, check5Slot lam k.1 = true :=
  fun k ↦ by
    simpa using List.all_eq_true.mp (all_range_split (check5Slot lam) 0 15 15 h0 h1) k.1
      (List.mem_range.mpr k.2)

private lemma all6Check_split (lam : ℤ)
    (h0 : (List.range 10).all (fun j ↦ check6Slot lam (0 + j)) = true)
    (h1 : (List.range 10).all (fun j ↦ check6Slot lam (10 + j)) = true)
    (h2 : (List.range 10).all (fun j ↦ check6Slot lam (20 + j)) = true)
    (h3 : (List.range 10).all (fun j ↦ check6Slot lam (30 + j)) = true)
    (h4 : (List.range 10).all (fun j ↦ check6Slot lam (40 + j)) = true)
    (h5 : (List.range 10).all (fun j ↦ check6Slot lam (50 + j)) = true)
    (h6 : (List.range 10).all (fun j ↦ check6Slot lam (60 + j)) = true)
    (h7 : (List.range 10).all (fun j ↦ check6Slot lam (70 + j)) = true)
    (h8 : (List.range 10).all (fun j ↦ check6Slot lam (80 + j)) = true)
    (h9 : (List.range 10).all (fun j ↦ check6Slot lam (90 + j)) = true)
    (h10 : (List.range 13).all (fun j ↦ check6Slot lam (100 + j)) = true) :
    ∀ idx : Fin 113, check6Slot lam idx.1 = true := by
  have s01 := all_range_split (check6Slot lam) 0 10 10 h0 h1
  have s23 := all_range_split (check6Slot lam) 20 10 10 h2 h3
  have s45 := all_range_split (check6Slot lam) 40 10 10 h4 h5
  have s67 := all_range_split (check6Slot lam) 60 10 10 h6 h7
  have s89 := all_range_split (check6Slot lam) 80 10 10 h8 h9
  have s03 := all_range_split (check6Slot lam) 0 20 20 s01 s23
  have s47 := all_range_split (check6Slot lam) 40 20 20 s45 s67
  have s07 := all_range_split (check6Slot lam) 0 40 40 s03 s47
  have s810 := all_range_split (check6Slot lam) 80 20 13 s89 h10
  have sall := all_range_split (check6Slot lam) 0 80 33 s07 s810
  exact fun idx ↦ by simpa using List.all_eq_true.mp sall idx.1 (List.mem_range.mpr idx.2)

private lemma all5Check_1 : ∀ k : Fin 30, check5Slot 1 k.1 = true :=
  all5Check_split 1 (by decide) (by decide)
private lemma all5Check_2 : ∀ k : Fin 30, check5Slot 2 k.1 = true :=
  all5Check_split 2 (by decide) (by decide)
private lemma all5Check_3 : ∀ k : Fin 30, check5Slot 3 k.1 = true :=
  all5Check_split 3 (by decide) (by decide)
private lemma all5Check_4 : ∀ k : Fin 30, check5Slot 4 k.1 = true :=
  all5Check_split 4 (by decide) (by decide)
private lemma all5Check_5 : ∀ k : Fin 30, check5Slot 5 k.1 = true :=
  all5Check_split 5 (by decide) (by decide)
private lemma all5Check_6 : ∀ k : Fin 30, check5Slot 6 k.1 = true :=
  all5Check_split 6 (by decide) (by decide)

private lemma all6Check_1 : ∀ idx : Fin 113, check6Slot 1 idx.1 = true :=
  all6Check_split 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all6Check_2 : ∀ idx : Fin 113, check6Slot 2 idx.1 = true :=
  all6Check_split 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all6Check_3 : ∀ idx : Fin 113, check6Slot 3 idx.1 = true :=
  all6Check_split 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all6Check_4 : ∀ idx : Fin 113, check6Slot 4 idx.1 = true :=
  all6Check_split 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all6Check_5 : ∀ idx : Fin 113, check6Slot 5 idx.1 = true :=
  all6Check_split 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all6Check_6 : ∀ idx : Fin 113, check6Slot 6 idx.1 = true :=
  all6Check_split 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma not_isLambdaSoftGraph_crsGraph5_of_false {k : Fin 30} {lam : Fin 6}
    (h : isSoft5Bool k ((lam.1 + 1 : ℕ) : ℤ) = false) :
    ¬ IsLambdaSoftGraph (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ) := by
  have hall : check5Slot ((lam.1 + 1 : ℕ) : ℤ) k.1 = true := by
    fin_cases lam
    · exact all5Check_1 k
    · exact all5Check_2 k
    · exact all5Check_3 k
    · exact all5Check_4 k
    · exact all5Check_5 k
    · exact all5Check_6 k
  dsimp only [check5Slot] at hall
  simp only [k.2, ↓reduceDIte, Bool.or_eq_true] at hall
  rcases hall with htrue | hnon
  · rw [h] at htrue; cases htrue
  · exact_mod_cast not_isLambdaSoftGraph_of_checkNonSoftInt hnon

private lemma not_isLambdaSoftGraph_crsGraph6_of_false {idx : Fin 113} {lam : Fin 6}
    (h : isSoft6Bool idx ((lam.1 + 1 : ℕ) : ℤ) = false) :
    ¬ IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ) := by
  have hall : check6Slot ((lam.1 + 1 : ℕ) : ℤ) idx.1 = true := by
    fin_cases lam
    · exact all6Check_1 idx
    · exact all6Check_2 idx
    · exact all6Check_3 idx
    · exact all6Check_4 idx
    · exact all6Check_5 idx
    · exact all6Check_6 idx
  dsimp only [check6Slot] at hall
  simp only [idx.2, ↓reduceDIte, Bool.or_eq_true] at hall
  rcases hall with htrue | hnon
  · rw [h] at htrue; cases htrue
  · exact_mod_cast not_isLambdaSoftGraph_of_checkNonSoftInt hnon

/-- Complete decidable classification of `IsLambdaSoftGraph (crsGraph5 k) λ` across all `30`
Appendix A graphs `5.1..5.30` and all `λ ∈ {1, 2, 3, 4, 5, 6}`. -/
theorem isLambdaSoftGraph_crsGraph5_iff (k : Fin 30) (lam : Fin 6) :
    IsLambdaSoftGraph (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ) ↔
      isSoft5Bool k ((lam.1 + 1 : ℕ) : ℤ) = true := by
  constructor
  · intro hsoft
    cases hb : isSoft5Bool k ((lam.1 + 1 : ℕ) : ℤ)
    · exact absurd hsoft (not_isLambdaSoftGraph_crsGraph5_of_false hb)
    · rfl
  · intro htrue
    exact_mod_cast isLambdaSoftGraph_crsGraph5_of_isSoft5Bool htrue

/-- Complete decidable classification of `IsLambdaSoftGraph (crsGraph6 idx) λ` across all `113`
Appendix A 6-node entries (`6.1..6.112`, `6.87B`) and all `λ ∈ {1, 2, 3, 4, 5, 6}`. -/
theorem isLambdaSoftGraph_crsGraph6_iff (idx : Fin 113) (lam : Fin 6) :
    IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ) ↔
      isSoft6Bool idx ((lam.1 + 1 : ℕ) : ℤ) = true := by
  constructor
  · intro hsoft
    cases hb : isSoft6Bool idx ((lam.1 + 1 : ℕ) : ℤ)
    · exact absurd hsoft (not_isLambdaSoftGraph_crsGraph6_of_false hb)
    · rfl
  · intro htrue
    exact_mod_cast isLambdaSoftGraph_crsGraph6_of_isSoft6Bool htrue

private lemma sum_fin_eq_list_sum {n : ℕ} (f : ℕ → ℕ) :
    (∑ i : Fin n, f i.1) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
    simp [Fin.val_castSucc, ih]

private lemma sum_range_split (f : ℕ → ℕ) (a b c : ℕ) :
    ((List.range (b + c)).map (fun j ↦ f (a + j))).sum =
      ((List.range b).map (fun j ↦ f (a + j))).sum +
      ((List.range c).map (fun j ↦ f (a + b + j))).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro j _; dsimp; rw [Nat.add_assoc]

private lemma card_finset_filter_eq_sum {n : ℕ} (b : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ b i = true).card =
      ((List.range n).map fun j ↦
        if hj : j < n then (if b ⟨j, hj⟩ then 1 else 0) else 0).sum := by
  rw [Finset.card_filter, ← sum_fin_eq_list_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

private lemma count5_sum (lam : ℤ) (c0 c1 : ℕ)
    (h0 : ((List.range 15).map fun j ↦
      if hj : 0 + j < 30 then (if isSoft5Bool ⟨0 + j, hj⟩ lam then 1 else 0) else 0).sum = c0)
    (h1 : ((List.range 15).map fun j ↦
      if hj : 15 + j < 30 then (if isSoft5Bool ⟨15 + j, hj⟩ lam then 1 else 0) else 0).sum = c1) :
    ((List.range 30).map fun j ↦
      if hj : j < 30 then (if isSoft5Bool ⟨j, hj⟩ lam then 1 else 0) else 0).sum = c0 + c1 := by
  let f : ℕ → ℕ := fun j ↦
    if hj : j < 30 then (if isSoft5Bool ⟨j, hj⟩ lam then 1 else 0) else 0
  calc ((List.range 30).map f).sum
      = ((List.range (15 + 15)).map (fun j ↦ f (0 + j))).sum := by simp
    _ = ((List.range 15).map (fun j ↦ f (0 + j))).sum +
          ((List.range 15).map (fun j ↦ f (0 + 15 + j))).sum := sum_range_split f 0 15 15
    _ = c0 + c1 := by simpa [f] using congrArg₂ (· + ·) h0 h1

private lemma count6_sum (f : ℕ → ℕ)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : ℕ)
    (h0 : ((List.range 10).map fun j ↦ f (0 + j)).sum = c0)
    (h1 : ((List.range 10).map fun j ↦ f (10 + j)).sum = c1)
    (h2 : ((List.range 10).map fun j ↦ f (20 + j)).sum = c2)
    (h3 : ((List.range 10).map fun j ↦ f (30 + j)).sum = c3)
    (h4 : ((List.range 10).map fun j ↦ f (40 + j)).sum = c4)
    (h5 : ((List.range 10).map fun j ↦ f (50 + j)).sum = c5)
    (h6 : ((List.range 10).map fun j ↦ f (60 + j)).sum = c6)
    (h7 : ((List.range 10).map fun j ↦ f (70 + j)).sum = c7)
    (h8 : ((List.range 10).map fun j ↦ f (80 + j)).sum = c8)
    (h9 : ((List.range 10).map fun j ↦ f (90 + j)).sum = c9)
    (h10 : ((List.range 10).map fun j ↦ f (100 + j)).sum = c10)
    (h11 : ((List.range 3).map fun j ↦ f (110 + j)).sum = c11) :
    ((List.range 113).map f).sum =
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 := by
  have s01 : ((List.range 20).map fun j ↦ f (0 + j)).sum = c0 + c1 := by
    rw [show (20 : ℕ) = 10 + 10 by rfl, sum_range_split, h0, h1]
  have s23 : ((List.range 20).map fun j ↦ f (20 + j)).sum = c2 + c3 := by
    rw [show (20 : ℕ) = 10 + 10 by rfl, sum_range_split, h2, h3]
  have s45 : ((List.range 20).map fun j ↦ f (40 + j)).sum = c4 + c5 := by
    rw [show (20 : ℕ) = 10 + 10 by rfl, sum_range_split, h4, h5]
  have s67 : ((List.range 20).map fun j ↦ f (60 + j)).sum = c6 + c7 := by
    rw [show (20 : ℕ) = 10 + 10 by rfl, sum_range_split, h6, h7]
  have s89 : ((List.range 20).map fun j ↦ f (80 + j)).sum = c8 + c9 := by
    rw [show (20 : ℕ) = 10 + 10 by rfl, sum_range_split, h8, h9]
  have s1011 : ((List.range 13).map fun j ↦ f (100 + j)).sum = c10 + c11 := by
    rw [show (13 : ℕ) = 10 + 3 by rfl, sum_range_split, h10, h11]
  have s03 : ((List.range 40).map fun j ↦ f (0 + j)).sum = c0 + c1 + c2 + c3 := by
    rw [show (40 : ℕ) = 20 + 20 by rfl, sum_range_split, s01, s23]; omega
  have s47 : ((List.range 40).map fun j ↦ f (40 + j)).sum = c4 + c5 + c6 + c7 := by
    rw [show (40 : ℕ) = 20 + 20 by rfl, sum_range_split, s45, s67]; omega
  have s07 : ((List.range 80).map fun j ↦ f (0 + j)).sum =
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
    rw [show (80 : ℕ) = 40 + 40 by rfl, sum_range_split, s03, s47]; omega
  have s811 : ((List.range 33).map fun j ↦ f (80 + j)).sum = c8 + c9 + c10 + c11 := by
    rw [show (33 : ℕ) = 20 + 13 by rfl, sum_range_split, s89, s1011]; omega
  have sall : ((List.range 113).map fun j ↦ f (0 + j)).sum =
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 := by
    rw [show (113 : ℕ) = 80 + 33 by rfl, sum_range_split, s07, s811]; omega
  simpa using sall

/-- Exact `1s..6s` graph counts `(9, 8, 10, 7, 5, 0)` across `crsGraph5` (`5.1..5.30`). -/
theorem crsGraph5_soft_card (lam : Fin 6) :
    let _ := Classical.decPred fun k : Fin 30 ↦
      IsLambdaSoftGraph (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)
    (Finset.univ.filter fun k : Fin 30 ↦
      IsLambdaSoftGraph (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)).card =
      (![9, 8, 10, 7, 5, 0] : Fin 6 → ℕ) lam := by
  intro _
  have hfilter : (Finset.univ.filter fun k : Fin 30 ↦
      IsLambdaSoftGraph (crsGraph5 k) ((lam.1 + 1 : ℕ) : ℝ)) =
      Finset.univ.filter fun k : Fin 30 ↦ isSoft5Bool k ((lam.1 + 1 : ℕ) : ℤ) = true := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isLambdaSoftGraph_crsGraph5_iff k lam
  rw [hfilter, card_finset_filter_eq_sum]
  fin_cases lam <;> dsimp
  · exact count5_sum 1 4 5 (by decide) (by decide)
  · exact count5_sum 2 4 4 (by decide) (by decide)
  · exact count5_sum 3 4 6 (by decide) (by decide)
  · exact count5_sum 4 4 3 (by decide) (by decide)
  · exact count5_sum 5 5 0 (by decide) (by decide)
  · exact count5_sum 6 0 0 (by decide) (by decide)

private lemma soft6_count_all (lam : Fin 6) :
    ((List.range 113).map fun j ↦
      if hj : j < 113 then (if isSoft6Bool ⟨j, hj⟩ ((lam.1 + 1 : ℕ) : ℤ) then 1 else 0)
      else 0).sum = (![25, 31, 36, 35, 26, 14] : Fin 6 → ℕ) lam := by
  fin_cases lam <;> dsimp
  · refine count6_sum _ 1 1 0 3 0 3 1 3 0 5 6 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 1 3 2 4 1 2 4 4 4 2 3 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 3 4 2 4 2 3 5 2 3 6 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 5 4 3 4 3 3 5 5 2 1 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 4 6 4 6 2 3 1 0 0 0 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 9 3 1 1 0 0 0 0 0 0 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact `1s..6s` entry counts `(25, 31, 36, 35, 26, 14)` across `crsGraph6` (`Fin 113`). -/
theorem crsGraph6_soft_card (lam : Fin 6) :
    let _ := Classical.decPred fun idx : Fin 113 ↦
      IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)
    (Finset.univ.filter fun idx : Fin 113 ↦
      IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)).card =
      (![25, 31, 36, 35, 26, 14] : Fin 6 → ℕ) lam := by
  intro _
  have hfilter : (Finset.univ.filter fun idx : Fin 113 ↦
      IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)) =
      Finset.univ.filter fun idx : Fin 113 ↦ isSoft6Bool idx ((lam.1 + 1 : ℕ) : ℤ) = true := by
    ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isLambdaSoftGraph_crsGraph6_iff idx lam
  rw [hfilter, card_finset_filter_eq_sum]
  exact soft6_count_all lam

/-- Exact `1s..6s` distinct-isomorphism counts `(25, 30, 35, 35, 26, 14)` across `6.1..6.112`
excluding duplicates `6.87 = 6.86` (`idx = 86`) and `6.87B ≃g 6.91` (`idx = 112`). -/
theorem crsGraph6_distinct_soft_card (lam : Fin 6) :
    let _ := Classical.decPred fun idx : Fin 113 ↦
      idx.1 ≠ 86 ∧ idx.1 ≠ 112 ∧ IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)
    (Finset.univ.filter fun idx : Fin 113 ↦
      idx.1 ≠ 86 ∧ idx.1 ≠ 112 ∧ IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)).card =
      (![25, 30, 35, 35, 26, 14] : Fin 6 → ℕ) lam := by
  intro _
  have hfilter : (Finset.univ.filter fun idx : Fin 113 ↦
      idx.1 ≠ 86 ∧ idx.1 ≠ 112 ∧ IsLambdaSoftGraph (crsGraph6 idx) ((lam.1 + 1 : ℕ) : ℝ)) =
      Finset.univ.filter fun idx : Fin 113 ↦
        (idx.1 != 86 && idx.1 != 112 && isSoft6Bool idx ((lam.1 + 1 : ℕ) : ℤ)) = true := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne]
    rw [and_assoc, isLambdaSoftGraph_crsGraph6_iff idx lam]
  rw [hfilter, card_finset_filter_eq_sum]
  fin_cases lam <;> dsimp
  · refine count6_sum _ 1 1 0 3 0 3 1 3 0 5 6 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 1 3 2 4 1 2 4 4 4 2 3 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 3 4 2 4 2 3 5 2 3 6 1 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 5 4 3 4 3 3 5 5 2 1 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 4 6 4 6 2 3 1 0 0 0 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine count6_sum _ 9 3 1 1 0 0 0 0 0 0 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end CompleteCatalogIff

end Papers.arxiv_2301_08369
