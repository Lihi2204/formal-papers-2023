module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Dukes, Kate Nimegeers,
   "The linear system for Sudoku and a fractional completion threshold",
   arXiv:2310.15279 (arXiv:2310.15279v3), https://arxiv.org/abs/2310.15279,
   DOI: https://doi.org/10.5802/alco.375. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15279.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Decomposition Model, Degree Bounds, and the Sudoku Linear System

Equivalences between partial Sudoku completions, tile edge-decompositions of $G_S$, and
$K_4$-decompositions of $G^*_S$, residual degree lower bounds, availability-versus-density
bridges, and the incidence and normal linear
systems for fractional Sudoku completions
(`arXiv:2310.15279v3`), proved under standard Lean axioms.

## Source correspondence

- `\label{sec:intro}` (`linear-sudoku-arxiv3.tex`,
  lines 280--288): `IsSudokuCompletion.isFractionalSudokuCompletion`,
  `HasSudokuCompletion.hasFractionalSudokuCompletion`,
  `exists_isSudokuCompletion_of_zero_one_fractional`.
- `\label{prop:sud-decomp}` (`linear-sudoku-arxiv3.tex`, lines 415--426):
  `hasSudokuCompletion_iff_hasTileDecomposition`,
  `hasTileDecomposition_iff_hasK4MultigraphDecomp`,
  `hasSudokuCompletion_iff_hasK4MultigraphDecomp`.
- `\label{lem:eps-GS}` and availability bounds (`linear-sudoku-arxiv3.tex`, lines 432--459):
  `card_rowNeighbors_col_ge` through `card_symCellsInColBundle_le_of_hasAvailability`.
- `\label{eq:Wsys}`, `\label{eq:WSsys}` (`linear-sudoku-arxiv3.tex`, lines 471--477, 532--540):
  `hasFractionalSudokuCompletion_iff_exists_residualIncidence_sol`,
  `hasFractionalSudokuCompletion_of_residualNormal_sol`,
  `hasFractionalSudokuCompletion_none_iff_exists_tileIncidence_sol`,
  `hasFractionalSudokuCompletion_none_of_normal_sol`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

private lemma eq_zero_of_sum_eq_one_of_eq_one {α : Type*} {s : Finset α} {g : α → ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ g a) (hsum : ∑ a ∈ s, g a = 1) {a₀ a₁ : α}
    (ha₀ : a₀ ∈ s) (hg₀ : g a₀ = 1) (ha₁ : a₁ ∈ s) (hne : a₁ ≠ a₀) : g a₁ = 0 := by
  classical
  have hsub : ({a₀, a₁} : Finset α) ⊆ s := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha₀
    · exact Finset.mem_singleton.mp hx' ▸ ha₁
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ h0 x hx
  rw [Finset.sum_pair hne.symm, hg₀, hsum] at hle; linarith [h0 a₁ ha₁]

private lemma exists_eq_one_of_zero_one_sum_eq_one {α : Type*} {s : Finset α} {g : α → ℝ}
    (h01 : ∀ a ∈ s, g a = 0 ∨ g a = 1) (hsum : ∑ a ∈ s, g a = 1) : ∃ a ∈ s, g a = 1 := by
  by_contra! hno
  have := Finset.sum_eq_zero fun a ha ↦ (h01 a ha).resolve_right (hno a ha); linarith

private lemma card_filter_ge_of_compl_le {α : Type*} {U : Finset α} {P : α → Prop}
    [DecidablePred P] {b : ℝ} (hle : ((U.filter (fun x ↦ ¬ P x)).card : ℝ) ≤ b) :
    (U.card : ℝ) - b ≤ ((U.filter P).card : ℝ) := by
  have hcast : ((U.filter P).card : ℝ) + ((U.filter (fun x ↦ ¬ P x)).card : ℝ) = U.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) P
  linarith

private lemma card_biUnion_toFinset_le {α β : Type*} [DecidableEq β] (F : Finset α)
    (g : α → Option β) : (F.biUnion (fun x ↦ (g x).toFinset)).card ≤ F.card :=
  Finset.card_biUnion_le.trans
    ((Finset.sum_le_card_nsmul F _ 1 fun x _ ↦ by cases g x <;> simp).trans (by simp))

section SudokuGrid

variable {h w : ℕ} {S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))}

private lemma adj_of_toSym2 (e : SudokuEdge h w) {u v : SudokuVertex h w}
    (h : e.toSym2 = s(u, v)) : (sudokuResidualGraph S).Adj u v ↔ isResidualEdge S e := by
  rw [sudokuResidualGraph_adj_iff, ← h]; simp

private lemma mem_availTiles_iff_edges {i j k : Fin (h * w)} :
    (i, j, k) ∈ availTiles S ↔ S i j = none ∧ (∀ j', S i j' ≠ some k) ∧
      (∀ i', S i' j ≠ some k) ∧ ∀ p ∈ boxCells (sudokuBox i j), S p.1 p.2 ≠ some k := by
  simp only [mem_availTiles_iff, tileEdges_def, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, mem_residualEdgeFinset_iff, isResidualEdge_rc,
    isResidualEdge_rs, isResidualEdge_cs, isResidualEdge_bs]

/-! ### Exact completions versus `{0, 1}`-valued fractional completions -/

private lemma isSudoku_box_bijective {L : Fin (h * w) → Fin (h * w) → Fin (h * w)}
    (hL : IsSudoku L) (ℓ : Fin (h * w)) :
    Function.Bijective (fun p : {p // p ∈ boxCells ℓ} ↦ L p.1.1 p.1.2) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨fun s ↦ let ⟨p, hp, hps⟩ := (isSudoku_iff.mp hL).2 ℓ s; ⟨⟨p, hp⟩, hps⟩,
    (Fintype.card_coe (boxCells ℓ)).trans ((card_boxCells ℓ).trans (Fintype.card_fin _).symm)⟩

private lemma isSudoku_box_inj {L : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hL : IsSudoku L)
    {i₁ j₁ i₂ j₂ : Fin (h * w)} (hb : sudokuBox i₁ j₁ = sudokuBox i₂ j₂)
    (he : L i₁ j₁ = L i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  Prod.mk.inj (Subtype.ext_iff.mp ((isSudoku_box_bijective hL (sudokuBox i₂ j₂)).1
    (a₁ := ⟨(i₁, j₁), mem_boxCells_iff.mpr hb⟩) (a₂ := ⟨(i₂, j₂), mem_boxCells_iff.mpr rfl⟩) he))

/-- Every exact Sudoku completion induces a `{0, 1}`-valued fractional Sudoku completion. -/
theorem IsSudokuCompletion.isFractionalSudokuCompletion
    {L : Fin (h * w) → Fin (h * w) → Fin (h * w)} (hL : IsSudokuCompletion S L) :
    IsFractionalSudokuCompletion S (fun i j k ↦ if L i j = k then (1 : ℝ) else 0) := by
  rcases isSudokuCompletion_iff.mp hL with ⟨hSud, hExt⟩
  have hLat := isLatinSquare_iff.mp (isSudoku_iff.mp hSud).1
  rw [isFractionalSudokuCompletion_iff]
  refine ⟨fun i j k ↦ by split_ifs <;> constructor <;> norm_num,
    fun i j k hs ↦ by simp [partialExtends_iff.mp hExt i j k hs], ?_, ?_, by simp, ?_⟩
  · intro j k; obtain ⟨i₀, rfl⟩ := (hLat.2 j).2 k; simp_rw [(hLat.2 j).1.eq_iff]; simp
  · intro i k; obtain ⟨j₀, rfl⟩ := (hLat.1 i).2 k; simp_rw [(hLat.1 i).1.eq_iff]; simp
  · intro ℓ k; obtain ⟨p₀, rfl⟩ := (isSudoku_box_bijective hSud ℓ).2 k
    rw [← Finset.sum_coe_sort (boxCells ℓ)]; simp_rw [(isSudoku_box_bijective hSud ℓ).1.eq_iff]
    simp

/-- Existence of an exact Sudoku completion implies existence of a fractional completion. -/
theorem HasSudokuCompletion.hasFractionalSudokuCompletion (hS : HasSudokuCompletion S) :
    HasFractionalSudokuCompletion S := by
  rcases hasSudokuCompletion_iff.mp hS with ⟨_, hL⟩
  exact hasFractionalSudokuCompletion_iff.mpr ⟨_, hL.isFractionalSudokuCompletion⟩

/-- Every `{0, 1}`-valued fractional Sudoku completion is the indicator of an exact completion. -/
theorem exists_isSudokuCompletion_of_zero_one_fractional
    {f : Fin (h * w) → Fin (h * w) → Fin (h * w) → ℝ}
    (hf : IsFractionalSudokuCompletion S f) (h01 : ∀ i j k, f i j k = 0 ∨ f i j k = 1) :
    ∃ L, IsSudokuCompletion S L ∧ ∀ i j k, f i j k = if L i j = k then 1 else 0 := by
  classical
  rcases isFractionalSudokuCompletion_iff.mp hf with ⟨hbnd, hpre, hcol, hrow, hcell, hbox⟩
  have hex : ∀ i j, ∃ k, f i j k = 1 := fun i j ↦
    let ⟨k, _, hk⟩ := exists_eq_one_of_zero_one_sum_eq_one (fun k _ ↦ h01 i j k) (hcell i j)
    ⟨k, hk⟩
  let L : Fin (h * w) → Fin (h * w) → Fin (h * w) := fun i j ↦ (hex i j).choose
  have hL1 : ∀ i j, f i j (L i j) = 1 := fun i j ↦ (hex i j).choose_spec
  have hf_eq : ∀ i j k, f i j k = if L i j = k then 1 else 0 := fun i j k ↦ by
    split_ifs with hk
    · exact hk ▸ hL1 i j
    · exact eq_zero_of_sum_eq_one_of_eq_one (fun k' _ ↦ (hbnd i j k').1) (hcell i j)
        (Finset.mem_univ _) (hL1 i j) (Finset.mem_univ _) (Ne.symm hk)
  have hfrom : ∀ {i j k}, f i j k = 1 → L i j = k := fun h1 ↦ by
    rw [hf_eq] at h1; split_ifs at h1 with heq <;> [exact heq; norm_num at h1]
  refine ⟨L, isSudokuCompletion_iff.mpr ⟨isSudoku_iff.mpr ⟨?_, fun ℓ k ↦ ?_⟩,
    partialExtends_iff.mpr fun i j k hs ↦ hfrom (hpre i j k hs)⟩, hf_eq⟩
  · rw [LatinSquare.isLatinSquare_iff_surjective]; refine ⟨fun i k ↦ ?_, fun j k ↦ ?_⟩
    · obtain ⟨j, _, hj⟩ := exists_eq_one_of_zero_one_sum_eq_one (fun j _ ↦ h01 i j k) (hrow i k)
      exact ⟨j, hfrom hj⟩
    · obtain ⟨i, _, hi⟩ := exists_eq_one_of_zero_one_sum_eq_one (fun i _ ↦ h01 i j k) (hcol j k)
      exact ⟨i, hfrom hi⟩
  · obtain ⟨p, hp, hpk⟩ := exists_eq_one_of_zero_one_sum_eq_one
      (fun p _ ↦ h01 p.1 p.2 k) (hbox ℓ k); exact ⟨p, hp, hfrom hpk⟩

/-! ### Equivalence of completions, tile decompositions, and $K_4$-decompositions -/

/-- A partial Sudoku has a completion if and only if $G_S$ has a tile edge-decomposition. -/
theorem hasSudokuCompletion_iff_hasTileDecomposition (hS : IsPartialSudoku S) :
    HasSudokuCompletion S ↔ HasTileDecomposition S := by
  classical
  rw [hasSudokuCompletion_iff, hasTileDecomposition_iff]; constructor
  · rintro ⟨L, hComp⟩
    rcases isSudokuCompletion_iff.mp hComp with ⟨hSud, hExt⟩
    rcases isSudoku_iff.mp hSud with ⟨hLS, hSudBox⟩
    have hLat := isLatinSquare_iff.mp hLS; have hExt' := partialExtends_iff.mp hExt
    have hnone : ∀ {i j}, S i j ≠ some (L i j) → S i j = none := fun hne ↦
      Option.eq_none_iff_forall_ne_some.mpr fun s hs ↦ hne ((hExt' _ _ s hs) ▸ hs)
    let 𝓣 := Finset.univ.filter
      (fun t : SudokuTile h w ↦ S t.1 t.2.1 = none ∧ L t.1 t.2.1 = t.2.2)
    refine ⟨𝓣, isTileDecomposition_iff.mpr ⟨fun ⟨i, j, k⟩ ht ↦ ?_, fun e he ↦ ?_⟩⟩
    · simp only [𝓣, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine mem_availTiles_iff_edges.mpr ⟨ht.1, fun j' hj' ↦ ?_, fun i' hi' ↦ ?_,
        fun ⟨i', j'⟩ hp hpS ↦ ?_⟩
      · cases (hLat.1 i).1 ((hExt' i j' k hj').trans ht.2.symm); simp [ht.1] at hj'
      · cases (hLat.2 j).1 ((hExt' i' j k hi').trans ht.2.symm); simp [ht.1] at hi'
      · obtain ⟨rfl, rfl⟩ := isSudoku_box_inj hSud (mem_boxCells_iff.mp hp)
          ((hExt' i' j' k hpS).trans ht.2.symm); simp [ht.1] at hpS
    · rw [mem_residualEdgeFinset_iff] at he; cases e with
      | rc i j =>
        refine ⟨(i, j, L i j), ⟨by simp [𝓣, isResidualEdge_rc _ _ |>.mp he], by simp⟩,
          fun ⟨i', j', k'⟩ ⟨ht, he'⟩ ↦ ?_⟩
        obtain ⟨_, _⟩ : i' = i ∧ j' = j := by simpa [eq_comm] using he'
        subst i' j'; simp only [𝓣, Finset.mem_filter, Finset.mem_univ, true_and] at ht; rw [ht.2]
      | rs i k =>
        obtain ⟨j, hj⟩ := (hLat.1 i).2 k
        have hn : S i j = none := hnone (by rw [hj]; exact isResidualEdge_rs i k |>.mp he j)
        refine ⟨(i, j, k), ⟨by simp [𝓣, hn, hj], by simp⟩, fun ⟨i', j', k'⟩ ⟨ht, he'⟩ ↦ ?_⟩
        obtain ⟨_, _⟩ : i' = i ∧ k' = k := by simpa [eq_comm] using he'
        subst i' k'; simp only [𝓣, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        cases (hLat.1 i).1 (ht.2.trans hj.symm); rfl
      | cs j k =>
        obtain ⟨i, hi⟩ := (hLat.2 j).2 k; dsimp only at hi
        have hn : S i j = none := hnone (by rw [hi]; exact isResidualEdge_cs j k |>.mp he i)
        refine ⟨(i, j, k), ⟨by simp [𝓣, hn, hi], by simp⟩, fun ⟨i', j', k'⟩ ⟨ht, he'⟩ ↦ ?_⟩
        obtain ⟨_, _⟩ : j' = j ∧ k' = k := by simpa [eq_comm] using he'
        subst j' k'; simp only [𝓣, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        cases (hLat.2 j).1 (ht.2.trans hi.symm); rfl
      | bs ℓ k =>
        obtain ⟨⟨i, j⟩, hij_box, hij_eq⟩ := hSudBox ℓ k; dsimp only at hij_eq
        have hbox_ij : sudokuBox i j = ℓ := mem_boxCells_iff.mp hij_box
        have hn : S i j = none := hnone
          (by rw [hij_eq]; exact isResidualEdge_bs ℓ k |>.mp he (i, j) hij_box)
        refine ⟨(i, j, k), ⟨by simp [𝓣, hn, hij_eq], by simp [hbox_ij]⟩,
          fun ⟨i', j', k'⟩ ⟨ht, he'⟩ ↦ ?_⟩
        obtain ⟨hbox', _⟩ : sudokuBox i' j' = ℓ ∧ k' = k := by simpa [eq_comm] using he'
        subst k'; simp only [𝓣, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨_, _⟩ := isSudoku_box_inj hSud (hbox'.trans hbox_ij.symm) (ht.2.trans hij_eq.symm)
        subst i' j'; rfl
  · rintro ⟨𝓣, h𝓣⟩
    rcases isTileDecomposition_iff.mp h𝓣 with ⟨hsub, hcov⟩
    have hPL := isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1
    have hrc_ex : ∀ i j, S i j = none → ∃ t, t ∈ 𝓣 ∧ .rc i j ∈ tileEdges t := fun i j hn ↦
      let ⟨t, ht, _⟩ := hcov (.rc i j) (by simpa using hn); ⟨t, ht⟩
    let L : Fin (h * w) → Fin (h * w) → Fin (h * w) := fun i j ↦
      match hSij : S i j with | some k => k | none => (hrc_ex i j hSij).choose.2.2
    have hL_iff : ∀ i j k, L i j = k ↔ S i j = some k ∨ (i, j, k) ∈ 𝓣 := fun i j k ↦ by
      dsimp only [L]; split
      · rename_i s hs
        have hnot : (i, j, k) ∉ 𝓣 := fun ht ↦ by
          have := (mem_availTiles_iff_edges.mp (hsub ht)).1; simp [hs] at this
        simp [hs, hnot, eq_comm]
      · rename_i hn; have hspec := (hrc_ex i j hn).choose_spec
        rcases hchoose : (hrc_ex i j hn).choose with ⟨i', j', k₀⟩; rw [hchoose] at hspec
        obtain ⟨_, _⟩ : i' = i ∧ j' = j := by simpa [eq_comm] using hspec.2
        subst i' j'; simp only [hn, reduceCtorEq, false_or]
        exact ⟨fun hk ↦ hk ▸ hspec.1, fun ht ↦ (congrArg (fun t ↦ t.2.2)
          ((hcov (.rc i j) (by simpa using hn)).unique ⟨ht, by simp⟩ hspec)).symm⟩
    refine ⟨L, isSudokuCompletion_iff.mpr ⟨isSudoku_iff.mpr ⟨isLatinSquare_iff.mpr ⟨?_, ?_⟩, ?_⟩,
      partialExtends_iff.mpr fun i j k hk ↦ (hL_iff i j k).mpr (Or.inl hk)⟩⟩
    · refine fun i ↦ Finite.injective_iff_bijective.mp fun j₁ j₂ heq ↦ ?_
      rcases (hL_iff i j₁ (L i j₁)).mp rfl with hs₁ | ht₁ <;>
        rcases (hL_iff i j₂ (L i j₁)).mp heq.symm with hs₂ | ht₂
      · exact hPL.1 i j₁ j₂ _ hs₁ hs₂
      · exact absurd hs₁ ((mem_availTiles_iff_edges.mp (hsub ht₂)).2.1 j₁)
      · exact absurd hs₂ ((mem_availTiles_iff_edges.mp (hsub ht₁)).2.1 j₂)
      · exact congrArg (fun t ↦ t.2.1) ((hcov (.rs i (L i j₁))
          (mem_availTiles_iff.mp (hsub ht₁) (by simp))).unique ⟨ht₁, by simp⟩ ⟨ht₂, by simp⟩)
    · refine fun j ↦ Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ ?_
      rcases (hL_iff i₁ j (L i₁ j)).mp rfl with hs₁ | ht₁ <;>
        rcases (hL_iff i₂ j (L i₁ j)).mp heq.symm with hs₂ | ht₂
      · exact hPL.2 j i₁ i₂ _ hs₁ hs₂
      · exact absurd hs₁ ((mem_availTiles_iff_edges.mp (hsub ht₂)).2.2.1 i₁)
      · exact absurd hs₂ ((mem_availTiles_iff_edges.mp (hsub ht₁)).2.2.1 i₂)
      · exact congrArg Prod.fst ((hcov (.cs j (L i₁ j))
          (mem_availTiles_iff.mp (hsub ht₁) (by simp))).unique ⟨ht₁, by simp⟩ ⟨ht₂, by simp⟩)
    · intro ℓ k; by_cases hex : ∃ p ∈ boxCells ℓ, S p.1 p.2 = some k
      · obtain ⟨p, hp, hpk⟩ := hex; exact ⟨p, hp, (hL_iff p.1 p.2 k).mpr (Or.inl hpk)⟩
      · push Not at hex
        obtain ⟨⟨i, j, k'⟩, ⟨ht, he⟩, _⟩ := hcov (.bs ℓ k) (by simpa [isResidualEdge_bs] using hex)
        obtain ⟨hbox, rfl⟩ : sudokuBox i j = ℓ ∧ k' = k := by simpa [eq_comm] using he
        exact ⟨(i, j), mem_boxCells_iff.mpr hbox, (hL_iff i j k').mpr (Or.inr ht)⟩

private def tileVertices (t : SudokuTile h w) : Finset (SudokuVertex h w) :=
  {.row t.1, .col t.2.1, .box (sudokuBox t.1 t.2.1), .sym t.2.2}
private lemma mem_tileVertices_iff {t : SudokuTile h w} {v : SudokuVertex h w} :
    v ∈ tileVertices t ↔
      v = .row t.1 ∨ v = .col t.2.1 ∨ v = .box (sudokuBox t.1 t.2.1) ∨ v = .sym t.2.2 := by
  simp [tileVertices]
private def vertexPart : SudokuVertex h w → Fin 4
  | .row _ => 0 | .col _ => 1 | .box _ => 2 | .sym _ => 3
private lemma eq_of_mem_tileVertices_same_part {u v : SudokuVertex h w} {t : SudokuTile h w}
    (hu : u ∈ tileVertices t) (hv : v ∈ tileVertices t) (hp : vertexPart u = vertexPart v) :
    u = v := by
  rcases mem_tileVertices_iff.mp hu with rfl | rfl | rfl | rfl <;>
    rcases mem_tileVertices_iff.mp hv with rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; simp [vertexPart] at hp)
private lemma tileVertices_injective : Function.Injective (@tileVertices h w) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ heq
  have hr : .row i₁ ∈ tileVertices (i₂, j₂, k₂) := heq ▸ by simp [mem_tileVertices_iff]
  have hc : .col j₁ ∈ tileVertices (i₂, j₂, k₂) := heq ▸ by simp [mem_tileVertices_iff]
  have hs : .sym k₁ ∈ tileVertices (i₂, j₂, k₂) := heq ▸ by simp [mem_tileVertices_iff]
  simp only [mem_tileVertices_iff, reduceCtorEq, false_or, or_false, SudokuVertex.row.injEq,
    SudokuVertex.col.injEq, SudokuVertex.sym.injEq] at hr hc hs
  subst hr hc hs; rfl
private def edgeEndpoints : SudokuEdge h w → SudokuVertex h w × SudokuVertex h w
  | .rc i j => (.row i, .col j) | .rs i k => (.row i, .sym k)
  | .cs j k => (.col j, .sym k) | .bs ℓ k => (.box ℓ, .sym k)

private lemma card_filter_unique_edge {𝓣 : Finset (SudokuTile h w)}
    (h𝓣 : IsTileDecomposition S 𝓣) (e : SudokuEdge h w) :
    (𝓣.filter (fun t ↦ e ∈ tileEdges t)).card = if isResidualEdge S e then 1 else 0 := by
  rcases isTileDecomposition_iff.mp h𝓣 with ⟨hsub, hcov⟩; split_ifs with he
  · obtain ⟨t₀, ⟨ht₀, he₀⟩, huniq⟩ := hcov e (mem_residualEdgeFinset_iff.mpr he)
    rw [show 𝓣.filter (fun t ↦ e ∈ tileEdges t) = {t₀} by
      ext t; exact ⟨fun ht ↦ Finset.mem_singleton.mpr (huniq t (Finset.mem_filter.mp ht)),
        fun ht ↦ Finset.mem_singleton.mp ht ▸ Finset.mem_filter.mpr ⟨ht₀, he₀⟩⟩,
      Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun t ht het ↦ he (mem_residualEdgeFinset_iff.mp (mem_availTiles_iff.mp (hsub ht) het))

private lemma card_filter_tile_cell {𝓣 : Finset (SudokuTile h w)}
    (h𝓣 : IsTileDecomposition S 𝓣) (P : Fin (h * w) × Fin (h * w) → Prop) [DecidablePred P] :
    (𝓣.filter (fun t ↦ P (t.1, t.2.1))).card =
      (Finset.univ.filter (fun p : Fin (h * w) × Fin (h * w) ↦ P p ∧ S p.1 p.2 = none)).card := by
  rcases isTileDecomposition_iff.mp h𝓣 with ⟨hsub, hcov⟩
  refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1))
    (fun t ht ↦ let ⟨ht𝓣, hP⟩ := Finset.mem_filter.mp ht
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, (mem_availTiles_iff_edges.mp (hsub ht𝓣)).1⟩)
    (fun t₁ ht₁ t₂ ht₂ hp ↦ by
      have ht₁' := (Finset.mem_filter.mp ht₁).1; rcases Prod.mk.inj hp with ⟨hi, hj⟩
      exact (hcov (.rc t₁.1 t₁.2.1)
        (by simpa using (mem_availTiles_iff_edges.mp (hsub ht₁')).1)).unique
        ⟨ht₁', by simp⟩ ⟨(Finset.mem_filter.mp ht₂).1, by simp [hi, hj]⟩)
    (fun ⟨i, j⟩ hp ↦ by
      rcases (Finset.mem_filter.mp hp).2 with ⟨hP, hnone⟩
      obtain ⟨⟨i', j', k⟩, ⟨ht, he⟩, _⟩ := hcov (.rc i j) (by simpa using hnone)
      obtain ⟨_, _⟩ : i' = i ∧ j' = j := by simpa [eq_comm] using he
      subst i' j'; exact ⟨(i, j, k), Finset.mem_filter.mpr ⟨ht, hP⟩, rfl⟩)

/-- The residual graph $G_S$ has a tile edge-decomposition if and only if $G^*_S$ has a
$K_4$-decomposition. -/
theorem hasTileDecomposition_iff_hasK4MultigraphDecomp :
    HasTileDecomposition S ↔ HasK4MultigraphDecomp S := by
  classical
  rw [hasTileDecomposition_iff, hasK4MultigraphDecomp_iff]; constructor
  · rintro ⟨𝓣, h𝓣⟩
    let 𝓚 := 𝓣.map ⟨tileVertices, tileVertices_injective⟩
    have hedge : ∀ e : SudokuEdge h w,
        (𝓣.filter (fun t ↦ (edgeEndpoints e).1 ∈ tileVertices t ∧
          (edgeEndpoints e).2 ∈ tileVertices t)).card = if isResidualEdge S e then 1 else 0 :=
      fun e ↦ by rw [Finset.filter_congr (q := fun t ↦ e ∈ tileEdges t) fun t _ ↦ by
        cases e <;> simp [edgeEndpoints, mem_tileVertices_iff, eq_comm],
        card_filter_unique_edge h𝓣 e]
    have hdiag : ∀ {u v : SudokuVertex h w}, u ≠ v → vertexPart u = vertexPart v →
        (𝓣.filter (fun t ↦ u ∈ tileVertices t ∧ v ∈ tileVertices t)).card = 0 := fun huv hp ↦
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦
        huv (eq_of_mem_tileVertices_same_part h1 h2 hp))
    have hord : ∀ u v : SudokuVertex h w, u ≠ v → vertexPart u ≤ vertexPart v →
        (𝓣.filter (fun t ↦ u ∈ tileVertices t ∧ v ∈ tileVertices t)).card =
          sudokuStarMult S s(u, v) := by
      intro u v huv hle; rcases u with i | j | ℓ | k <;> rcases v with i' | j' | ℓ' | k' <;>
        try (exfalso; simp [vertexPart] at hle; done)
      all_goals try (simp only [sudokuStarMult_row_row, sudokuStarMult_col_col,
        sudokuStarMult_box_box, sudokuStarMult_sym_sym]; exact hdiag huv rfl)
      · rw [sudokuStarMult_row_col]; exact hedge (.rc i j')
      · rw [Finset.filter_congr (q := fun t : SudokuTile h w ↦
            sudokuBox t.1 t.2.1 = ℓ' ∧ t.1 = i)
          (fun _ _ ↦ by simp [mem_tileVertices_iff, eq_comm, and_comm]),
          card_filter_tile_cell h𝓣 (fun p ↦ sudokuBox p.1 p.2 = ℓ' ∧ p.1 = i),
          sudokuStarMult_row_box, boxCells_def, Finset.filter_filter]; simp only [and_assoc]
      · rw [sudokuStarMult_row_sym]; exact hedge (.rs i k')
      · rw [Finset.filter_congr (q := fun t : SudokuTile h w ↦
            sudokuBox t.1 t.2.1 = ℓ' ∧ t.2.1 = j)
          (fun _ _ ↦ by simp [mem_tileVertices_iff, eq_comm, and_comm]),
          card_filter_tile_cell h𝓣 (fun p ↦ sudokuBox p.1 p.2 = ℓ' ∧ p.2 = j),
          sudokuStarMult_col_box, boxCells_def, Finset.filter_filter]; simp only [and_assoc]
      · rw [sudokuStarMult_col_sym]; exact hedge (.cs j k')
      · rw [sudokuStarMult_box_sym]; exact hedge (.bs ℓ k')
    refine ⟨𝓚, isK4MultigraphDecomp_iff.mpr ⟨fun Q hQ ↦ ?_, fun u v huv ↦ ?_⟩⟩
    · rcases Finset.mem_map.mp hQ with ⟨t, _, rfl⟩; simp [tileVertices]
    · dsimp only [𝓚]; rw [Finset.filter_map, Finset.card_map]; dsimp only [Function.comp_def]
      rcases le_total (vertexPart u) (vertexPart v) with hle | hle
      · exact hord u v huv hle
      · rw [Finset.filter_congr fun _ _ ↦ and_comm, Sym2.eq_swap]; exact hord v u huv.symm hle
  · rintro ⟨𝓚, h𝓚⟩
    rcases isK4MultigraphDecomp_iff.mp h𝓚 with ⟨hcard4, hmult⟩
    have hmpos : ∀ {Q}, Q ∈ 𝓚 → ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → 0 < sudokuStarMult S s(u, v) :=
      fun hQ u hu v hv huv ↦ hmult u v huv ▸ Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
        ⟨hQ, hu, hv⟩⟩
    have hpos_ite : ∀ {P : Prop} [Decidable P], (0 < if P then 1 else 0) → P :=
      fun {P} _ h ↦ by split_ifs at h with hp <;> [exact hp; omega]
    have hQ_tile : ∀ Q ∈ 𝓚, ∃ t ∈ availTiles S, Q = tileVertices t := fun Q hQ ↦ by
      have hinj : Set.InjOn (@vertexPart h w) Q := fun u hu v hv hp ↦ by
        by_contra huv; have hpos := hmpos hQ u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv
        rcases u <;> rcases v <;> simp [vertexPart] at hp hpos
      have himg : Q.image vertexPart = Finset.univ := Finset.eq_univ_of_card _
        (by rw [Finset.card_image_of_injOn hinj, hcard4 Q hQ, Fintype.card_fin])
      have hmem : ∀ c : Fin 4, ∃ u ∈ Q, vertexPart u = c := fun c ↦
        Finset.mem_image.mp (himg ▸ Finset.mem_univ c)
      obtain ⟨i, hu₀⟩ : ∃ i, .row i ∈ Q := by
        obtain ⟨u, hu, hp⟩ := hmem 0; cases u <;> simp [vertexPart] at hp; exact ⟨_, hu⟩
      obtain ⟨j, hu₁⟩ : ∃ j, .col j ∈ Q := by
        obtain ⟨u, hu, hp⟩ := hmem 1; cases u <;> simp [vertexPart] at hp; exact ⟨_, hu⟩
      obtain ⟨ℓ, hu₂⟩ : ∃ ℓ, .box ℓ ∈ Q := by
        obtain ⟨u, hu, hp⟩ := hmem 2; cases u <;> simp [vertexPart] at hp; exact ⟨_, hu⟩
      obtain ⟨k, hu₃⟩ : ∃ k, .sym k ∈ Q := by
        obtain ⟨u, hu, hp⟩ := hmem 3; cases u <;> simp [vertexPart] at hp; exact ⟨_, hu⟩
      obtain ⟨p₁, hp₁'⟩ := Finset.card_pos.mp (sudokuStarMult_row_box S i ℓ ▸
        hmpos hQ _ hu₀ _ hu₂ (by rintro ⟨⟩))
      obtain ⟨p₂, hp₂'⟩ := Finset.card_pos.mp (sudokuStarMult_col_box S j ℓ ▸
        hmpos hQ _ hu₁ _ hu₂ (by rintro ⟨⟩))
      simp only [Finset.mem_filter, mem_boxCells_iff] at hp₁' hp₂'
      have hbox_eq : sudokuBox i j = ℓ := sudokuBox_eq_iff.mpr
        ⟨hp₁'.2.1 ▸ (sudokuBox_eq_iff.mp hp₁'.1).1, hp₂'.2.1 ▸ (sudokuBox_eq_iff.mp hp₂'.1).2⟩
      subst hbox_eq
      exact ⟨(i, j, k), mem_availTiles_iff_edges.mpr
        ⟨hpos_ite (sudokuStarMult_row_col S i j ▸ hmpos hQ _ hu₀ _ hu₁ (by rintro ⟨⟩)),
         hpos_ite (sudokuStarMult_row_sym S i k ▸ hmpos hQ _ hu₀ _ hu₃ (by rintro ⟨⟩)),
         hpos_ite (sudokuStarMult_col_sym S j k ▸ hmpos hQ _ hu₁ _ hu₃ (by rintro ⟨⟩)),
         hpos_ite (sudokuStarMult_box_sym S _ k ▸ hmpos hQ _ hu₂ _ hu₃ (by rintro ⟨⟩))⟩,
        (Finset.eq_of_subset_of_card_le (fun v hv ↦ by
          rcases mem_tileVertices_iff.mp hv with rfl | rfl | rfl | rfl <;> assumption)
          (by rw [hcard4 Q hQ]; simp [tileVertices])).symm⟩
    let 𝓣 := Finset.univ.filter (fun t : SudokuTile h w ↦ tileVertices t ∈ 𝓚)
    have h𝓚_map : 𝓚 = 𝓣.map ⟨tileVertices, tileVertices_injective⟩ := by
      ext Q; simp only [Finset.mem_map, 𝓣, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hQ ↦ let ⟨t, _, htQ⟩ := hQ_tile Q hQ; ⟨t, htQ ▸ hQ, htQ.symm⟩,
        fun ⟨t, ht, hQt⟩ ↦ hQt ▸ ht⟩
    refine ⟨𝓣, isTileDecomposition_iff.mpr ⟨fun t ht ↦ ?_, fun e he ↦ ?_⟩⟩
    · obtain ⟨t', ht', heq⟩ := hQ_tile (tileVertices t) (Finset.mem_filter.mp ht).2
      exact tileVertices_injective heq ▸ ht'
    · rw [mem_residualEdgeFinset_iff] at he
      have hm := hmult (edgeEndpoints e).1 (edgeEndpoints e).2 (by cases e <;> rintro ⟨⟩)
      have hmr : sudokuStarMult S s((edgeEndpoints e).1, (edgeEndpoints e).2) = 1 := by
        cases e <;> [rw [isResidualEdge_rc] at he; rw [isResidualEdge_rs] at he;
          rw [isResidualEdge_cs] at he; rw [isResidualEdge_bs] at he] <;>
          simp only [edgeEndpoints, sudokuStarMult_row_col, sudokuStarMult_row_sym,
            sudokuStarMult_col_sym, sudokuStarMult_box_sym, ite_eq_left_iff.mpr (absurd he)]
      rw [hmr, h𝓚_map, Finset.filter_map, Finset.card_map] at hm
      obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp
        ((congrArg Finset.card (Finset.filter_congr (p := fun t ↦ e ∈ tileEdges t) fun t _ ↦ by
          cases e <;> simp [edgeEndpoints, mem_tileVertices_iff, eq_comm])).trans hm)
      exact ⟨t₀, Finset.mem_filter.mp (ht₀ ▸ Finset.mem_singleton_self t₀),
        fun t ht ↦ Finset.mem_singleton.mp (ht₀ ▸ Finset.mem_filter.mpr ht)⟩

/-- A partial Sudoku has a completion if and only if $G^*_S$ has a $K_4$-decomposition. -/
theorem hasSudokuCompletion_iff_hasK4MultigraphDecomp (hS : IsPartialSudoku S) :
    HasSudokuCompletion S ↔ HasK4MultigraphDecomp S := by
  exact (hasSudokuCompletion_iff_hasTileDecomposition hS).trans
    hasTileDecomposition_iff_hasK4MultigraphDecomp

/-! ### Residual degree bounds under $\epsilon$-density -/

private def allSymCells (S : Fin (h * w) → Fin (h * w) → Option (Fin (h * w))) (k : Fin (h * w)) :
    Finset (Fin (h * w) × Fin (h * w)) :=
  Finset.univ.filter (fun p ↦ S p.1 p.2 = some k)

private lemma card_allSymCells_le {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (k : Fin (h * w)) :
    ((allSymCells S k).card : ℝ) ≤ ε * (h * w : ℕ) := by
  classical
  have hall_eq : allSymCells S k = (Finset.univ : Finset (Fin w)).biUnion
      (fun p ↦ symCellsInRowBundle S p k) := by
    ext ij; simp [allSymCells, mem_symCellsInRowBundle_iff]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin w)))
      (fun p ↦ symCellsInRowBundle S p k) := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
    fun _ h₁ h₂ ↦ hne ((mem_symCellsInRowBundle_iff.mp h₁).1.symm.trans
      (mem_symCellsInRowBundle_iff.mp h₂).1)
  rw [hall_eq, Finset.card_biUnion hdisj, Nat.cast_sum]
  calc ∑ p : Fin w, ((symCellsInRowBundle S p k).card : ℝ)
    _ ≤ ∑ _p : Fin w, ε * (h : ℕ) :=
        Finset.sum_le_sum fun p _ ↦ (isEpsDenseSudoku_iff.mp hdense).2.2.2.1 p k
    _ = ε * (h * w : ℕ) := by simp; ring

private lemma card_univ_filter_ge {ε : ℝ} {α : Type*} {F : Finset α}
    (g : α → Option (Fin (h * w))) (P : Fin (h * w) → Prop) [DecidablePred P]
    (hcov : ∀ k, ¬ P k → ∃ x ∈ F, g x = some k) (hF : (F.card : ℝ) ≤ ε * (h * w : ℕ)) :
    (1 - ε) * (h * w : ℕ) ≤ (((Finset.univ : Finset (Fin (h * w))).filter P).card : ℝ) := by
  classical
  have hsub : (Finset.univ : Finset (Fin (h * w))).filter (fun k ↦ ¬ P k) ⊆
      F.biUnion (fun x ↦ (g x).toFinset) := fun k hk ↦
    let ⟨x, hx, hgx⟩ := hcov k (Finset.mem_filter.mp hk).2
    Finset.mem_biUnion.mpr ⟨x, hx, by simp [hgx]⟩
  have hge := card_filter_ge_of_compl_le ((Nat.cast_le.mpr
    ((Finset.card_le_card hsub).trans (card_biUnion_toFinset_le F g))).trans hF)
  simp only [Finset.card_univ, Fintype.card_fin] at hge; linarith

private lemma card_bundle_filter_ge {ε : ℝ} {s : ℕ} {U : Finset (Fin (h * w))} (hU : U.card = s)
    {F : Finset (Fin (h * w) × Fin (h * w))} (π : Fin (h * w) × Fin (h * w) → Fin (h * w))
    (P : Fin (h * w) → Prop) [DecidablePred P]
    (hcov : ∀ x ∈ U, ¬ P x → x ∈ F.image π) (hF : (F.card : ℝ) ≤ ε * (s : ℕ)) :
    (1 - ε) * (s : ℕ) ≤ ((U.filter P).card : ℝ) := by
  classical
  have hge := card_filter_ge_of_compl_le ((Nat.cast_le.mpr
    ((Finset.card_le_card fun x hx ↦ hcov x (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hx).2).trans Finset.card_image_le)).trans hF)
  rw [hU] at hge; linarith

/-- Every column vertex `c_j` has at least `(1 - ε) * (h * w)` row neighbors in $G_S$. -/
theorem card_rowNeighbors_col_ge {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (j : Fin (h * w)) :
    (1 - ε) * (h * w : ℕ) ≤ (((Finset.univ : Finset (Fin (h * w))).filter
      (fun i ↦ (sudokuResidualGraph S).Adj (.col j) (.row i))).card : ℝ) := by
  refine card_univ_filter_ge some _ (fun i hi ↦ ⟨i, ?_, rfl⟩)
    ((isEpsDenseSudoku_iff.mp hdense).2.1 j)
  rw [adj_of_toSym2 (.rc i j) Sym2.eq_swap, isResidualEdge_rc] at hi
  exact mem_filledRowsInCol_iff.mpr hi

/-- Every symbol vertex `s_k` has at least `(1 - ε) * h` neighbors in row bundle `p` in $G_S$. -/
theorem card_rowBundleNeighbors_sym_ge {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (p : Fin w)
    (k : Fin (h * w)) : (1 - ε) * (h : ℕ) ≤ (((rowsInBundle h p).filter
      (fun i ↦ (sudokuResidualGraph S).Adj (.sym k) (.row i))).card : ℝ) := by
  refine card_bundle_filter_ge (card_rowsInBundle h p) Prod.fst _ (fun i hi hnot ↦ ?_)
    ((isEpsDenseSudoku_iff.mp hdense).2.2.2.1 p k)
  rw [adj_of_toSym2 (.rs i k) Sym2.eq_swap, isResidualEdge_rs, not_forall] at hnot
  obtain ⟨j, hj⟩ := hnot; exact Finset.mem_image.mpr
    ⟨(i, j), mem_symCellsInRowBundle_iff.mpr ⟨mem_rowsInBundle_iff.mp hi, not_not.mp hj⟩, rfl⟩

/-- Every row vertex `r_i` has at least `(1 - ε) * (h * w)` column neighbors in $G_S$. -/
theorem card_colNeighbors_row_ge {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (i : Fin (h * w)) :
    (1 - ε) * (h * w : ℕ) ≤ (((Finset.univ : Finset (Fin (h * w))).filter
      (fun j ↦ (sudokuResidualGraph S).Adj (.row i) (.col j))).card : ℝ) := by
  refine card_univ_filter_ge some _ (fun j hj ↦ ⟨j, ?_, rfl⟩)
    ((isEpsDenseSudoku_iff.mp hdense).1 i)
  rw [adj_of_toSym2 (.rc i j) rfl, isResidualEdge_rc] at hj
  exact mem_filledColsInRow_iff.mpr hj

/-- Every symbol vertex `s_k` has at least `(1 - ε) * w` neighbors in column bundle `q` in
$G_S$. -/
theorem card_colBundleNeighbors_sym_ge {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (q : Fin h)
    (k : Fin (h * w)) : (1 - ε) * (w : ℕ) ≤ (((colsInBundle w q).filter
      (fun j ↦ (sudokuResidualGraph S).Adj (.sym k) (.col j))).card : ℝ) := by
  refine card_bundle_filter_ge (card_colsInBundle w q) Prod.snd _ (fun j hj hnot ↦ ?_)
    ((isEpsDenseSudoku_iff.mp hdense).2.2.2.2 q k)
  rw [adj_of_toSym2 (.cs j k) Sym2.eq_swap, isResidualEdge_cs, not_forall] at hnot
  obtain ⟨i, hi⟩ := hnot; exact Finset.mem_image.mpr
    ⟨(i, j), mem_symCellsInColBundle_iff.mpr ⟨mem_colsInBundle_iff.mp hj, not_not.mp hi⟩, rfl⟩

/-- Every row vertex `r_i` has at least `(1 - ε) * (h * w)` symbol neighbors in $G_S$. -/
theorem card_symNeighbors_row_ge {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (i : Fin (h * w)) :
    (1 - ε) * (h * w : ℕ) ≤ (((Finset.univ : Finset (Fin (h * w))).filter
      (fun k ↦ (sudokuResidualGraph S).Adj (.row i) (.sym k))).card : ℝ) := by
  refine card_univ_filter_ge (S i) _ (fun k hk ↦ ?_) ((isEpsDenseSudoku_iff.mp hdense).1 i)
  rw [adj_of_toSym2 (.rs i k) rfl, isResidualEdge_rs, not_forall] at hk; obtain ⟨j, hj⟩ := hk
  exact ⟨j, mem_filledColsInRow_iff.mpr (by simp [not_not.mp hj]), not_not.mp hj⟩

/-- Every column vertex `c_j` has at least `(1 - ε) * (h * w)` symbol neighbors in $G_S$. -/
theorem card_symNeighbors_col_ge {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (j : Fin (h * w)) :
    (1 - ε) * (h * w : ℕ) ≤ (((Finset.univ : Finset (Fin (h * w))).filter
      (fun k ↦ (sudokuResidualGraph S).Adj (.col j) (.sym k))).card : ℝ) := by
  refine card_univ_filter_ge (S · j) _ (fun k hk ↦ ?_) ((isEpsDenseSudoku_iff.mp hdense).2.1 j)
  rw [adj_of_toSym2 (.cs j k) rfl, isResidualEdge_cs, not_forall] at hk; obtain ⟨i, hi⟩ := hk
  exact ⟨i, mem_filledRowsInCol_iff.mpr (by simp [not_not.mp hi]), not_not.mp hi⟩

/-- Every box vertex `b_ℓ` has at least `(1 - ε) * (h * w)` symbol neighbors in $G_S$. -/
theorem card_symNeighbors_box_ge {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (ℓ : Fin (h * w)) :
    (1 - ε) * (h * w : ℕ) ≤ (((Finset.univ : Finset (Fin (h * w))).filter
      (fun k ↦ (sudokuResidualGraph S).Adj (.box ℓ) (.sym k))).card : ℝ) := by
  refine card_univ_filter_ge (fun p ↦ S p.1 p.2) _ (fun k hk ↦ ?_)
    ((isEpsDenseSudoku_iff.mp hdense).2.2.1 ℓ)
  rw [adj_of_toSym2 (.bs ℓ k) rfl, isResidualEdge_bs, not_forall] at hk
  obtain ⟨p, hp⟩ := hk; rw [not_imp, not_not] at hp
  exact ⟨p, mem_filledCellsInBox_iff.mpr ⟨mem_boxCells_iff.mp hp.1, by simp [hp.2]⟩, hp.2⟩

/-- Every symbol vertex `s_k` has at least `(1 - ε) * (h * w)` box neighbors in $G_S$. -/
theorem card_boxNeighbors_sym_ge {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) (k : Fin (h * w)) :
    (1 - ε) * (h * w : ℕ) ≤ (((Finset.univ : Finset (Fin (h * w))).filter
      (fun ℓ ↦ (sudokuResidualGraph S).Adj (.sym k) (.box ℓ))).card : ℝ) := by
  refine card_univ_filter_ge (fun p ↦ some (sudokuBox p.1 p.2)) _ (fun ℓ hℓ ↦ ?_)
    (card_allSymCells_le hdense k)
  rw [adj_of_toSym2 (.bs ℓ k) Sym2.eq_swap, isResidualEdge_bs, not_forall] at hℓ
  obtain ⟨p, hp⟩ := hℓ; rw [not_imp, not_not] at hp
  exact ⟨p, by simp [allSymCells, hp.2], congrArg some (mem_boxCells_iff.mp hp.1)⟩

/-! ### Availability property versus $\epsilon$-density -/

private lemma avail_ge_of_three_bad {ε : ℝ} {e : SudokuEdge h w} {α : Type*}
    (U B₁ B₂ B₃ : Finset α) (emb : α → SudokuTile h w) (hU : U.card = h * w)
    (hinj : Function.Injective emb)
    (hcov : ∀ a ∈ U, ¬ (emb a ∈ availTiles S ∧ e ∈ tileEdges (emb a)) → a ∈ B₁ ∨ a ∈ B₂ ∨ a ∈ B₃)
    (hb₁ : (B₁.card : ℝ) ≤ ε * (h * w : ℕ)) (hb₂ : (B₂.card : ℝ) ≤ ε * (h * w : ℕ))
    (hb₃ : (B₃.card : ℝ) ≤ ε * (h * w : ℕ)) :
    (1 - 3 * ε) * (h * w : ℕ) ≤ (((availTiles S).filter (fun t ↦ e ∈ tileEdges t)).card : ℝ) := by
  classical
  let G := U.filter (fun a ↦ emb a ∈ availTiles S ∧ e ∈ tileEdges (emb a))
  have hsub : U ⊆ G ∪ B₁ ∪ B₂ ∪ B₃ := fun a ha ↦ by
    by_cases hg : emb a ∈ availTiles S ∧ e ∈ tileEdges (emb a)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hg⟩)))
    · rcases hcov a ha hg with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · exact Finset.mem_union_right _ h3
  have hnat : h * w ≤ G.card + B₁.card + B₂.card + B₃.card := hU.symm.trans_le
    ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)))
  have hG : (G.card : ℝ) ≤ (((availTiles S).filter (fun t ↦ e ∈ tileEdges t)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card_of_injOn emb
      (fun a ha ↦ Finset.mem_filter.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2)
      (fun _ _ _ _ h ↦ hinj h))
  have hr : ((h * w : ℕ) : ℝ) ≤ G.card + B₁.card + B₂.card + B₃.card := by exact_mod_cast hnat
  linarith

private lemma card_mul_le_eps {ε : ℝ} {c m s₁ s₂ : ℕ} (hcm : c ≤ m * s₂) (hs : s₁ * s₂ = h * w)
    (hm : (m : ℝ) ≤ ε * (s₁ : ℕ)) : (c : ℝ) ≤ ε * (h * w : ℕ) := by
  calc (c : ℝ) ≤ (m : ℝ) * (s₂ : ℕ) := by exact_mod_cast hcm
    _ ≤ (ε * (s₁ : ℕ)) * (s₂ : ℕ) := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg s₂)
    _ = ε * ((s₁ * s₂ : ℕ) : ℝ) := by push_cast; ring
    _ = ε * (h * w : ℕ) := by rw [hs]

/-- Every $\epsilon$-dense partial Sudoku satisfies the `(1 - 3 * ε)`-availability property. -/
theorem IsEpsDenseSudoku.hasAvailability {ε : ℝ} (hdense : IsEpsDenseSudoku ε S) :
    HasAvailability (1 - 3 * ε) S := by
  classical
  rcases isEpsDenseSudoku_iff.mp hdense with ⟨hrow, hcol, hbox, hrb, hcb⟩
  rw [hasAvailability_iff]; intro e he; rw [mem_residualEdgeFinset_iff] at he; cases e with
  | rc i j =>
    refine avail_ge_of_three_bad Finset.univ
      ((filledColsInRow S i).biUnion (fun j' ↦ (S i j').toFinset))
      ((filledRowsInCol S j).biUnion (fun i' ↦ (S i' j).toFinset))
      ((filledCellsInBox S (sudokuBox i j)).biUnion (fun p ↦ (S p.1 p.2).toFinset))
      (fun k ↦ (i, j, k)) (by simp) (fun _ _ heq ↦ (Prod.mk.inj (Prod.mk.inj heq).2).2)
      (fun k _ hnot ↦ ?_) ((Nat.cast_le.mpr (card_biUnion_toFinset_le _ _)).trans (hrow i))
      ((Nat.cast_le.mpr (card_biUnion_toFinset_le _ _)).trans (hcol j))
      ((Nat.cast_le.mpr (card_biUnion_toFinset_le _ _)).trans (hbox (sudokuBox i j)))
    by_contra! h; exact hnot ⟨mem_availTiles_iff_edges.mpr ⟨he,
      fun j' hj' ↦ h.1 (Finset.mem_biUnion.mpr
        ⟨j', mem_filledColsInRow_iff.mpr (by simp [hj']), by simp [hj']⟩),
      fun i' hi' ↦ h.2.1 (Finset.mem_biUnion.mpr
        ⟨i', mem_filledRowsInCol_iff.mpr (by simp [hi']), by simp [hi']⟩),
      fun p hp hpS ↦ h.2.2 (Finset.mem_biUnion.mpr
        ⟨p, mem_filledCellsInBox_iff.mpr ⟨mem_boxCells_iff.mp hp, by simp [hpS]⟩,
          by simp [hpS]⟩)⟩, by simp⟩
  | rs i k =>
    refine avail_ge_of_three_bad Finset.univ (filledColsInRow S i)
      ((allSymCells S k).image Prod.snd)
      (((symCellsInRowBundle S (rowBundle i) k).image (fun p ↦ colBundle p.2)).biUnion
        (colsInBundle w))
      (fun j ↦ (i, j, k)) (by simp) (fun _ _ heq ↦ (Prod.mk.inj (Prod.mk.inj heq).2).1)
      (fun j _ hnot ↦ ?_) (hrow i)
      ((Nat.cast_le.mpr Finset.card_image_le).trans (card_allSymCells_le hdense k))
      (card_mul_le_eps (Finset.card_biUnion_le.trans (by
        simp only [card_colsInBundle, Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right w Finset.card_image_le)) rfl (hrb _ k))
    by_contra! h; exact hnot ⟨mem_availTiles_iff_edges.mpr
      ⟨by simpa [mem_filledColsInRow_iff] using h.1, he,
       fun i' hi' ↦ h.2.1 (Finset.mem_image.mpr ⟨(i', j), by simp [allSymCells, hi'], rfl⟩),
       fun p hp hpS ↦ by
         rcases sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hp) with ⟨hr, hc⟩
         rw [boxRowBundle_sudokuBox] at hr; rw [boxColBundle_sudokuBox] at hc
         exact h.2.2 (Finset.mem_biUnion.mpr ⟨colBundle j, Finset.mem_image.mpr
           ⟨p, mem_symCellsInRowBundle_iff.mpr ⟨hr, hpS⟩, hc⟩, mem_colsInBundle_iff.mpr rfl⟩)⟩,
      by simp⟩
  | cs j k =>
    refine avail_ge_of_three_bad Finset.univ (filledRowsInCol S j)
      ((allSymCells S k).image Prod.fst)
      (((symCellsInColBundle S (colBundle j) k).image (fun p ↦ rowBundle p.1)).biUnion
        (rowsInBundle h))
      (fun i ↦ (i, j, k)) (by simp) (fun _ _ heq ↦ (Prod.mk.inj heq).1)
      (fun i _ hnot ↦ ?_) (hcol j)
      ((Nat.cast_le.mpr Finset.card_image_le).trans (card_allSymCells_le hdense k))
      (card_mul_le_eps (Finset.card_biUnion_le.trans (by
        simp only [card_rowsInBundle, Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right h Finset.card_image_le)) (Nat.mul_comm w h) (hcb _ k))
    by_contra! h; exact hnot ⟨mem_availTiles_iff_edges.mpr
      ⟨by simpa [mem_filledRowsInCol_iff] using h.1,
       fun j' hj' ↦ h.2.1 (Finset.mem_image.mpr ⟨(i, j'), by simp [allSymCells, hj'], rfl⟩), he,
       fun p hp hpS ↦ by
         rcases sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hp) with ⟨hr, hc⟩
         rw [boxRowBundle_sudokuBox] at hr; rw [boxColBundle_sudokuBox] at hc
         exact h.2.2 (Finset.mem_biUnion.mpr ⟨rowBundle i, Finset.mem_image.mpr
           ⟨p, mem_symCellsInColBundle_iff.mpr ⟨hc, hpS⟩, hr⟩, mem_rowsInBundle_iff.mpr rfl⟩)⟩,
      by simp⟩
  | bs ℓ k =>
    refine avail_ge_of_three_bad (boxCells ℓ) (filledCellsInBox S ℓ)
      ((symCellsInRowBundle S (boxRowBundle ℓ) k).image Prod.fst ×ˢ
        colsInBundle w (boxColBundle ℓ))
      (rowsInBundle h (boxRowBundle ℓ) ×ˢ
        (symCellsInColBundle S (boxColBundle ℓ) k).image Prod.snd)
      (fun p ↦ (p.1, p.2, k)) (card_boxCells ℓ)
      (fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
      (fun ⟨i, j⟩ hp hnot ↦ ?_) (hbox ℓ)
      (card_mul_le_eps (by rw [Finset.card_product, card_colsInBundle]; exact
        Nat.mul_le_mul_right w Finset.card_image_le) rfl (hrb _ k))
      (card_mul_le_eps (by rw [Finset.card_product, card_rowsInBundle, Nat.mul_comm]; exact
        Nat.mul_le_mul_right h Finset.card_image_le) (Nat.mul_comm w h) (hcb _ k))
    have hb : sudokuBox i j = ℓ := mem_boxCells_iff.mp hp
    rcases sudokuBox_eq_iff.mp hb with ⟨hr, hc⟩
    by_contra! h; exact hnot ⟨mem_availTiles_iff_edges.mpr
      ⟨by simpa [mem_filledCellsInBox_iff, hb] using h.1,
       fun j' hj' ↦ h.2.1 (Finset.mem_product.mpr ⟨Finset.mem_image.mpr
         ⟨(i, j'), mem_symCellsInRowBundle_iff.mpr ⟨hr, hj'⟩, rfl⟩, mem_colsInBundle_iff.mpr hc⟩),
       fun i' hi' ↦ h.2.2 (Finset.mem_product.mpr ⟨mem_rowsInBundle_iff.mpr hr,
         Finset.mem_image.mpr ⟨(i', j), mem_symCellsInColBundle_iff.mpr ⟨hc, hi'⟩, rfl⟩⟩),
       hb ▸ he⟩, by simp [hb]⟩

private lemma card_le_of_avail_disjoint {δ : ℝ} (havail : HasAvailability (1 - δ) S)
    {e : SudokuEdge h w} (he : e ∈ residualEdgeFinset S) {α β : Type*}
    (U : Finset β) (hU : U.card = h * w) (F : Finset α) (φ : SudokuTile h w → β) (ψ : α → β)
    (hφU : ∀ t ∈ (availTiles S).filter (fun t ↦ e ∈ tileEdges t), φ t ∈ U)
    (hψU : ∀ x ∈ F, ψ x ∈ U)
    (hφ : Set.InjOn φ ((availTiles S).filter (fun t ↦ e ∈ tileEdges t))) (hψ : Set.InjOn ψ F)
    (havoid : ∀ t ∈ (availTiles S).filter (fun t ↦ e ∈ tileEdges t), ∀ x ∈ F, φ t ≠ ψ x) :
    (F.card : ℝ) ≤ δ * (h * w : ℕ) := by
  classical
  let Ae := (availTiles S).filter (fun t ↦ e ∈ tileEdges t)
  have hdisj : Disjoint (Ae.image φ) (F.image ψ) := Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x, hx, hψx⟩ := Finset.mem_image.mp hy₂; exact havoid t ht x hx hψx.symm
  have hsub : Ae.image φ ∪ F.image ψ ⊆ U := Finset.union_subset
    (Finset.image_subset_iff.mpr hφU) (Finset.image_subset_iff.mpr hψU)
  have hle : Ae.card + F.card ≤ h * w := by
    rw [← Finset.card_image_of_injOn hφ, ← Finset.card_image_of_injOn hψ,
      ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans_eq hU
  have hr : (Ae.card : ℝ) + F.card ≤ (h * w : ℕ) := by exact_mod_cast hle
  linarith [hasAvailability_iff.mp havail e he]

private lemma card_le_of_rc_avail {δ : ℝ} (havail : HasAvailability (1 - δ) S) {i j : Fin (h * w)}
    (hij : S i j = none) {α : Type*} (F : Finset α) (g : α → Option (Fin (h * w)))
    (hsome : ∀ x ∈ F, g x ≠ none) (hinj : ∀ x₁ ∈ F, ∀ x₂ ∈ F, ∀ k, g x₁ = some k → g x₂ = some k →
      x₁ = x₂) (hblk : ∀ k, (i, j, k) ∈ availTiles S → ∀ x ∈ F, g x ≠ some k) :
    (F.card : ℝ) ≤ δ * (h * w : ℕ) := by
  have hget : ∀ x ∈ F, g x = some ((g x).getD i) := fun x hx ↦ by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (hsome x hx); simp [hk]
  refine card_le_of_avail_disjoint havail (e := .rc i j) (by simpa using hij) Finset.univ
    (by simp) F (fun t ↦ t.2.2) (fun x ↦ (g x).getD i) (by simp) (by simp) ?_
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) fun ⟨i', j', k⟩ ht x hx hk ↦ ?_
  · rintro ⟨i₁, j₁, k₁⟩ ht₁ ⟨i₂, j₂, k₂⟩ ht₂ hk
    obtain ⟨_, _⟩ : i₁ = i ∧ j₁ = j :=
      by simpa [eq_comm] using (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    obtain ⟨_, _⟩ : i₂ = i ∧ j₂ = j :=
      by simpa [eq_comm] using (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    dsimp only at hk; subst i₁ j₁ i₂ j₂ k₁; rfl
  · dsimp only at heq; exact hinj x₁ hx₁ x₂ hx₂ _ (hget x₁ hx₁) (heq ▸ hget x₂ hx₂)
  · obtain ⟨_, _⟩ : i' = i ∧ j' = j := by simpa [eq_comm] using (Finset.mem_filter.mp ht).2
    dsimp only at hk; subst i' j'
    exact hblk k (Finset.mem_filter.mp ht).1 x hx (hk ▸ hget x hx)

/-- Under `(1 - δ)`-availability, any non-full row of a partial Sudoku has at most `δ * (h * w)`
filled cells. -/
theorem card_filledColsInRow_le_of_hasAvailability {δ : ℝ} (hS : IsPartialSudoku S)
    (havail : HasAvailability (1 - δ) S) {i : Fin (h * w)}
    (hnotfull : (filledColsInRow S i).card < h * w) :
    ((filledColsInRow S i).card : ℝ) ≤ δ * (h * w : ℕ) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := filledColsInRow S i) (t := Finset.univ) (by simpa using hnotfull)
  exact card_le_of_rc_avail havail (j := j) (by simpa [mem_filledColsInRow_iff] using hj)
    (filledColsInRow S i) (S i) (fun _ ↦ mem_filledColsInRow_iff.mp)
    (fun x₁ _ x₂ _ k ↦ (isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1).1 i x₁ x₂ k)
    fun _ hav x _ ↦ (mem_availTiles_iff_edges.mp hav).2.1 x

/-- Under `(1 - δ)`-availability, any non-full column of a partial Sudoku has at most
`δ * (h * w)` filled cells. -/
theorem card_filledRowsInCol_le_of_hasAvailability {δ : ℝ} (hS : IsPartialSudoku S)
    (havail : HasAvailability (1 - δ) S) {j : Fin (h * w)}
    (hnotfull : (filledRowsInCol S j).card < h * w) :
    ((filledRowsInCol S j).card : ℝ) ≤ δ * (h * w : ℕ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := filledRowsInCol S j) (t := Finset.univ) (by simpa using hnotfull)
  exact card_le_of_rc_avail havail (i := i) (by simpa [mem_filledRowsInCol_iff] using hi)
    (filledRowsInCol S j) (S · j) (fun _ ↦ mem_filledRowsInCol_iff.mp)
    (fun x₁ _ x₂ _ k ↦ (isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1).2 j x₁ x₂ k)
    fun _ hav x _ ↦ (mem_availTiles_iff_edges.mp hav).2.2.1 x

/-- Under `(1 - δ)`-availability, any symbol occurring fewer than `h * w` times in a partial
Sudoku occurs at most `δ * (h * w)` times. -/
theorem card_symFilledCount_le_of_hasAvailability {δ : ℝ} (hS : IsPartialSudoku S)
    (havail : HasAvailability (1 - δ) S) {k : Fin (h * w)}
    (hnotfull : symFilledCount S k < h * w) :
    (symFilledCount S k : ℝ) ≤ δ * (h * w : ℕ) := by
  classical
  have hPL := isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1
  have hsym_card : (allSymCells S k).card = symFilledCount S k := (symFilledCount_def S k).symm
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (allSymCells S k).image Prod.fst) (t := Finset.univ)
    (by simpa [hsym_card] using Finset.card_image_le.trans_lt (hsym_card ▸ hnotfull))
  have hrs : ∀ j, S i j ≠ some k := fun j hj ↦
    hi (Finset.mem_image.mpr ⟨(i, j), by simp [allSymCells, hj], rfl⟩)
  rw [← hsym_card]
  refine card_le_of_avail_disjoint havail (e := .rs i k)
    (by simpa [isResidualEdge_rs] using hrs) Finset.univ
    (by simp) (allSymCells S k) (fun t ↦ t.2.1) Prod.snd (by simp) (by simp) ?_
    (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hj ↦ by
      dsimp only at hj; subst j₂; exact Prod.ext (hPL.2 j₁ i₁ i₂ k
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2) rfl)
    fun ⟨i', j, k'⟩ ht p hp hj ↦ ?_
  · rintro ⟨i₁, j₁, k₁⟩ ht₁ ⟨i₂, j₂, k₂⟩ ht₂ hj
    obtain ⟨_, _⟩ : i₁ = i ∧ k₁ = k :=
      by simpa [eq_comm] using (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    obtain ⟨_, _⟩ : i₂ = i ∧ k₂ = k :=
      by simpa [eq_comm] using (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    dsimp only at hj; subst i₁ k₁ i₂ k₂ j₁; rfl
  · obtain ⟨_, _⟩ : i' = i ∧ k' = k := by simpa [eq_comm] using (Finset.mem_filter.mp ht).2
    dsimp only at hj; subst i' k' j
    exact (mem_availTiles_iff_edges.mp (Finset.mem_filter.mp ht).1).2.2.1 p.1
      (Finset.mem_filter.mp hp).2

/-- Under `(1 - δ)`-availability, any non-full box of a partial Sudoku has at most `δ * (h * w)`
filled cells. -/
theorem card_filledCellsInBox_le_of_hasAvailability {δ : ℝ} (hS : IsPartialSudoku S)
    (havail : HasAvailability (1 - δ) S) {ℓ : Fin (h * w)}
    (hnotfull : (filledCellsInBox S ℓ).card < h * w) :
    ((filledCellsInBox S ℓ).card : ℝ) ≤ δ * (h * w : ℕ) := by
  obtain ⟨⟨i, j⟩, hij_box, hij_nf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := filledCellsInBox S ℓ) (t := boxCells ℓ) (by simpa [card_boxCells] using hnotfull)
  have hbox_eq : sudokuBox i j = ℓ := mem_boxCells_iff.mp hij_box
  exact card_le_of_rc_avail havail (i := i) (j := j)
    (by simpa [mem_filledCellsInBox_iff, hbox_eq] using hij_nf) (filledCellsInBox S ℓ)
    (fun p ↦ S p.1 p.2) (fun _ hp ↦ (mem_filledCellsInBox_iff.mp hp).2)
    (fun ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ k h₁ h₂ ↦ by
      obtain ⟨rfl, rfl⟩ := (isPartialSudoku_iff.mp hS).2 i₁ j₁ i₂ j₂ k
        ((mem_filledCellsInBox_iff.mp hp₁).1.trans (mem_filledCellsInBox_iff.mp hp₂).1.symm) h₁ h₂
      rfl)
    fun _ hav p hp ↦ (hbox_eq ▸ (mem_availTiles_iff_edges.mp hav).2.2.2) p
      (mem_boxCells_iff.mpr (mem_filledCellsInBox_iff.mp hp).1)

private lemma exists_box_of_bundles {p : Fin w} {q : Fin h} (hh : 0 < h) (hw : 0 < w) :
    ∃ ℓ : Fin (h * w), boxRowBundle ℓ = p ∧ boxColBundle ℓ = q :=
  ⟨sudokuBox (rowsInBundleEquiv h p ⟨0, hh⟩).1 (colsInBundleEquiv w q ⟨0, hw⟩).1,
   (boxRowBundle_sudokuBox _ _).trans (mem_rowsInBundle_iff.mp (rowsInBundleEquiv h p _).2),
   (boxColBundle_sudokuBox _ _).trans (mem_colsInBundle_iff.mp (colsInBundleEquiv w q _).2)⟩

private lemma mul_card_le_of_bs_avail {m : ℕ} {δ : ℝ} (havail : HasAvailability (1 - δ) S)
    {ℓ k : Fin (h * w)} (hbs : ∀ ij ∈ boxCells ℓ, S ij.1 ij.2 ≠ some k)
    {M : Finset (Fin (h * w) × Fin (h * w))} (hM_sub : M ⊆ boxCells ℓ)
    (havoid : ∀ t ∈ availTiles S, .bs ℓ k ∈ tileEdges t → (t.1, t.2.1) ∉ M)
    (hM_card : M.card = m) : (m : ℝ) ≤ δ * (h * w : ℕ) := by
  rw [← hM_card]
  refine card_le_of_avail_disjoint havail (e := .bs ℓ k)
    (by simpa [isResidualEdge_bs] using hbs) (boxCells ℓ)
    (card_boxCells ℓ) M (fun t ↦ (t.1, t.2.1)) id
    (fun ⟨i, j, _⟩ ht ↦ mem_boxCells_iff.mpr
      (by simpa [eq_comm] using (Finset.mem_filter.mp ht).2 : sudokuBox i j = ℓ ∧ _).1)
    (fun _ hx ↦ hM_sub hx) ?_ (Set.injOn_id _) fun t ht x hx htx ↦
      havoid t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2 (htx ▸ hx)
  rintro ⟨_, _, k₁⟩ ht₁ ⟨_, _, k₂⟩ ht₂ hp'
  obtain ⟨_, _⟩ : _ ∧ k₁ = k :=
    by simpa [eq_comm] using (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
  obtain ⟨_, _⟩ : _ ∧ k₂ = k :=
    by simpa [eq_comm] using (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
  rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩; subst k₁ k₂; rfl

/-- Under `(1 - δ)`-availability, any symbol occurring fewer than `h` times in a row bundle `p` of
a partial Sudoku occurs at most `δ * h` times in that row bundle. -/
theorem card_symCellsInRowBundle_le_of_hasAvailability {δ : ℝ} (hS : IsPartialSudoku S)
    (havail : HasAvailability (1 - δ) S) {p : Fin w} {k : Fin (h * w)}
    (hnotfull : (symCellsInRowBundle S p k).card < h) :
    ((symCellsInRowBundle S p k).card : ℝ) ≤ δ * (h : ℕ) := by
  classical
  have hPL := isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1
  have hw_pos : 0 < w := Nat.zero_le p.1 |>.trans_lt p.2
  obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (symCellsInRowBundle S p k).image (fun ij ↦ colBundle ij.2)) (t := Finset.univ)
    (by simpa using Finset.card_image_le.trans_lt hnotfull)
  obtain ⟨ℓ, hℓ_r, hℓ_c⟩ := exists_box_of_bundles (p := p) (q := q)
    (Nat.zero_le _ |>.trans_lt hnotfull) hw_pos
  have hinj : Set.InjOn (fun ij : Fin (h * w) × Fin (h * w) ↦ ij.1)
      (symCellsInRowBundle S p k) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hi; dsimp only at hi; subst i₂
    exact Prod.ext rfl (hPL.1 i₁ j₁ j₂ k
      (mem_symCellsInRowBundle_iff.mp (Finset.mem_coe.mp h₁)).2
      (mem_symCellsInRowBundle_iff.mp (Finset.mem_coe.mp h₂)).2)
  have hm := mul_card_le_of_bs_avail havail (ℓ := ℓ) (k := k)
    (fun ij hij hs ↦ let ⟨hr, hc⟩ := sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hij)
      hq (Finset.mem_image.mpr ⟨ij, mem_symCellsInRowBundle_iff.mpr ⟨hr.trans hℓ_r, hs⟩,
        hc.trans hℓ_c⟩))
    (M := (symCellsInRowBundle S p k).image Prod.fst ×ˢ colsInBundle w q)
    (fun ⟨i, j⟩ hx ↦ by
      obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hx).1
      exact mem_boxCells_iff.mpr (sudokuBox_eq_iff.mpr
        ⟨(mem_symCellsInRowBundle_iff.mp hij).1.trans hℓ_r.symm,
         (mem_colsInBundle_iff.mp (Finset.mem_product.mp hx).2).trans hℓ_c.symm⟩))
    (fun ⟨i, j, k'⟩ hav he hx ↦ by
      obtain ⟨_, _⟩ : _ ∧ k' = k := by simpa [eq_comm] using he
      subst k'; obtain ⟨ij, hij, hi_eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hx).1
      dsimp only at hi_eq; subst i
      exact (mem_availTiles_iff_edges.mp hav).2.1 ij.2 (mem_symCellsInRowBundle_iff.mp hij).2)
    (by rw [Finset.card_product, Finset.card_image_of_injOn hinj, card_colsInBundle])
  exact le_of_mul_le_mul_right (by push_cast at hm ⊢; linarith) (Nat.cast_pos.mpr hw_pos)

/-- Under `(1 - δ)`-availability, any symbol occurring fewer than `w` times in a column bundle `q`
of a partial Sudoku occurs at most `δ * w` times in that column bundle. -/
theorem card_symCellsInColBundle_le_of_hasAvailability {δ : ℝ} (hS : IsPartialSudoku S)
    (havail : HasAvailability (1 - δ) S) {q : Fin h} {k : Fin (h * w)}
    (hnotfull : (symCellsInColBundle S q k).card < w) :
    ((symCellsInColBundle S q k).card : ℝ) ≤ δ * (w : ℕ) := by
  classical
  have hPL := isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1
  have hh_pos : 0 < h := Nat.zero_le q.1 |>.trans_lt q.2
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (symCellsInColBundle S q k).image (fun ij ↦ rowBundle ij.1)) (t := Finset.univ)
    (by simpa using Finset.card_image_le.trans_lt hnotfull)
  obtain ⟨ℓ, hℓ_r, hℓ_c⟩ := exists_box_of_bundles (p := p) (q := q) hh_pos
    (Nat.zero_le _ |>.trans_lt hnotfull)
  have hinj : Set.InjOn (fun ij : Fin (h * w) × Fin (h * w) ↦ ij.2)
      (symCellsInColBundle S q k) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hj; dsimp only at hj; subst j₂
    exact Prod.ext (hPL.2 j₁ i₁ i₂ k
      (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp h₁)).2
      (mem_symCellsInColBundle_iff.mp (Finset.mem_coe.mp h₂)).2) rfl
  have hm := mul_card_le_of_bs_avail havail (ℓ := ℓ) (k := k)
    (fun ij hij hs ↦ let ⟨hr, hc⟩ := sudokuBox_eq_iff.mp (mem_boxCells_iff.mp hij)
      hp (Finset.mem_image.mpr ⟨ij, mem_symCellsInColBundle_iff.mpr ⟨hc.trans hℓ_c, hs⟩,
        hr.trans hℓ_r⟩))
    (M := rowsInBundle h p ×ˢ (symCellsInColBundle S q k).image Prod.snd)
    (fun ⟨i, j⟩ hx ↦ by
      obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hx).2
      exact mem_boxCells_iff.mpr (sudokuBox_eq_iff.mpr
        ⟨(mem_rowsInBundle_iff.mp (Finset.mem_product.mp hx).1).trans hℓ_r.symm,
         (mem_symCellsInColBundle_iff.mp hij).1.trans hℓ_c.symm⟩))
    (fun ⟨i, j, k'⟩ hav he hx ↦ by
      obtain ⟨_, _⟩ : _ ∧ k' = k := by simpa [eq_comm] using he
      subst k'; obtain ⟨ij, hij, hj_eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hx).2
      dsimp only at hj_eq; subst j
      exact (mem_availTiles_iff_edges.mp hav).2.2.1 ij.1 (mem_symCellsInColBundle_iff.mp hij).2)
    (by rw [Finset.card_product, card_rowsInBundle, Finset.card_image_of_injOn hinj])
  exact le_of_mul_le_mul_left (by push_cast at hm ⊢; linarith) (Nat.cast_pos.mpr hh_pos)

/-! ### Incidence and normal linear systems for fractional Sudoku completions -/

private lemma sum_tileEdges_eq (g : SudokuTile h w → ℝ) :
    (∀ i j, ∑ t : SudokuTile h w, (if .rc i j ∈ tileEdges t then g t else 0) = ∑ k, g (i, j, k)) ∧
    (∀ i k, ∑ t : SudokuTile h w, (if .rs i k ∈ tileEdges t then g t else 0) = ∑ j, g (i, j, k)) ∧
    (∀ j k, ∑ t : SudokuTile h w, (if .cs j k ∈ tileEdges t then g t else 0) = ∑ i, g (i, j, k)) ∧
    (∀ ℓ k, ∑ t : SudokuTile h w, (if .bs ℓ k ∈ tileEdges t then g t else 0) =
      ∑ p ∈ boxCells ℓ, g (p.1, p.2, k)) := by
  refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun j k ↦ ?_, fun ℓ k ↦ ?_⟩
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ i' j' k',
      (.rc i j ∈ tileEdges (i', j', k') ↔ i' = i ∧ j' = j) by simp [eq_comm], ite_and]; simp
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ i' j' k',
      (.rs i k ∈ tileEdges (i', j', k') ↔ i' = i ∧ k' = k) by simp [eq_comm], ite_and]; simp
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ i' j' k',
      (.cs j k ∈ tileEdges (i', j', k') ↔ j' = j ∧ k' = k) by simp [eq_comm], ite_and]; simp
  · calc ∑ t : SudokuTile h w, (if .bs ℓ k ∈ tileEdges t then g t else 0)
      _ = ∑ i, ∑ j, ∑ k', (if sudokuBox i j = ℓ ∧ k' = k then g (i, j, k') else 0) := by
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ i' j' k',
            (.bs ℓ k ∈ tileEdges (i', j', k') ↔ sudokuBox i' j' = ℓ ∧ k' = k) by simp [eq_comm]]
      _ = ∑ i, ∑ j, (if sudokuBox i j = ℓ then g (i, j, k) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            by_cases hb : sudokuBox i j = ℓ <;> simp [hb]
      _ = ∑ p ∈ boxCells ℓ, g (p.1, p.2, k) := by
          rw [← Fintype.sum_prod_type', boxCells_def, Finset.sum_filter]

private lemma ne_some_of_mem_tileEdges_of_residual {e : SudokuEdge h w}
    (he : e ∈ residualEdgeFinset S) {t : SudokuTile h w} (ht : e ∈ tileEdges t) :
    S t.1 t.2.1 ≠ some t.2.2 := fun hs ↦ by
  rw [mem_residualEdgeFinset_iff] at he
  rcases mem_tileEdges_iff.mp ht with rfl | rfl | rfl | rfl
  · rw [isResidualEdge_rc] at he; simp [he] at hs
  · exact (isResidualEdge_rs _ _ |>.mp he) t.2.1 hs
  · exact (isResidualEdge_cs _ _ |>.mp he) t.1 hs
  · exact (isResidualEdge_bs _ _ |>.mp he) (t.1, t.2.1) (mem_boxCells_iff.mpr rfl) hs

/-- A partial Sudoku `S` has a fractional completion if and only if the residual incidence system
`W_S *ᵥ x = 1` admits an entrywise nonnegative solution `x : availTiles S → ℝ`. -/
theorem hasFractionalSudokuCompletion_iff_exists_residualIncidence_sol (hS : IsPartialSudoku S) :
    HasFractionalSudokuCompletion S ↔
      ∃ x : availTiles S → ℝ, (∀ t, 0 ≤ x t) ∧ residualIncidenceMatrix S *ᵥ x = 1 := by
  classical
  rw [hasFractionalSudokuCompletion_iff]
  have hPL := isPartialLatinSquare_iff.mp (isPartialSudoku_iff.mp hS).1
  have hbox_inj := (isPartialSudoku_iff.mp hS).2
  constructor
  · rintro ⟨f, hf⟩
    rcases isFractionalSudokuCompletion_iff.mp hf with ⟨hbnd, hpre, hcol, hrow, hcell, hbox⟩
    have hf_zero : ∀ i j k, (i, j, k) ∉ availTiles S → S i j ≠ some k → f i j k = 0 := by
      intro i j k hnot_av hne; rw [mem_availTiles_iff_edges] at hnot_av
      rcases not_and_or.mp hnot_av with hrc | hrest
      · obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.mp hrc
        exact eq_zero_of_sum_eq_one_of_eq_one (fun k' _ ↦ (hbnd i j k').1) (hcell i j)
          (Finset.mem_univ k₀) (hpre i j k₀ hk₀) (Finset.mem_univ k) fun h ↦ hne (h ▸ hk₀)
      rcases not_and_or.mp hrest with hrs | hrest
      · push Not at hrs; obtain ⟨j₀, hj₀⟩ := hrs
        exact eq_zero_of_sum_eq_one_of_eq_one (fun j' _ ↦ (hbnd i j' k).1) (hrow i k)
          (Finset.mem_univ j₀) (hpre i j₀ k hj₀) (Finset.mem_univ j) fun h ↦ hne (h ▸ hj₀)
      rcases not_and_or.mp hrest with hcs | hbs
      · push Not at hcs; obtain ⟨i₀, hi₀⟩ := hcs
        exact eq_zero_of_sum_eq_one_of_eq_one (fun i' _ ↦ (hbnd i' j k).1) (hcol j k)
          (Finset.mem_univ i₀) (hpre i₀ j k hi₀) (Finset.mem_univ i) fun h ↦ hne (h ▸ hi₀)
      · push Not at hbs; obtain ⟨p₀, hp₀, hp₀S⟩ := hbs
        exact eq_zero_of_sum_eq_one_of_eq_one (fun p _ ↦ (hbnd p.1 p.2 k).1)
          (hbox (sudokuBox i j) k) hp₀ (hpre p₀.1 p₀.2 k hp₀S) (mem_boxCells_iff.mpr rfl)
          fun h : (i, j) = p₀ ↦ by subst h; exact hne hp₀S
    refine ⟨fun t ↦ f t.1.1 t.1.2.1 t.1.2.2, fun _ ↦ (hbnd _ _ _).1, ?_⟩; ext ⟨e, he⟩
    simp only [Matrix.mulVec, dotProduct, residualIncidenceMatrix_apply, ite_mul, one_mul,
      zero_mul, Pi.one_apply]
    rw [Finset.sum_coe_sort (availTiles S)
      (fun t ↦ if e ∈ tileEdges t then f t.1 t.2.1 t.2.2 else 0),
      Finset.sum_subset (Finset.subset_univ _) fun ⟨i, j, k⟩ _ hnot_av ↦ by
        split_ifs with het <;>
          [exact hf_zero i j k hnot_av (ne_some_of_mem_tileEdges_of_residual he het); rfl]]
    rcases sum_tileEdges_eq (fun t ↦ f t.1 t.2.1 t.2.2) with ⟨hrc, hrs, hcs, hbs⟩
    cases e <;> [rw [hrc]; rw [hrs]; rw [hcs]; rw [hbs]] <;> solve_by_elim
  · rintro ⟨x, hx_nonneg, hx_eq⟩
    let xExt : SudokuTile h w → ℝ := fun t ↦ if ht : t ∈ availTiles S then x ⟨t, ht⟩ else 0
    have hxExt_neg : ∀ {t}, t ∉ availTiles S → xExt t = 0 := fun hnot ↦
      dite_eq_right_iff.mpr fun ht ↦ (hnot ht).elim
    let f : Fin (h * w) → Fin (h * w) → Fin (h * w) → ℝ := fun i j k ↦
      if S i j = some k then 1 else xExt (i, j, k)
    have hf_nonneg : ∀ i j k, 0 ≤ f i j k := fun i j k ↦ by
      dsimp only [f, xExt]; split_ifs with _ ht <;> [norm_num; exact hx_nonneg ⟨_, ht⟩; norm_num]
    have hres_sum : ∀ e ∈ residualEdgeFinset S,
        ∑ t : SudokuTile h w, (if e ∈ tileEdges t then xExt t else 0) = 1 := fun e he ↦ by
      have hrow_e : ∑ t : availTiles S, (if e ∈ tileEdges t.1 then x t else 0) = 1 := by
        simpa [Matrix.mulVec, dotProduct, residualIncidenceMatrix_apply] using
          congrFun hx_eq ⟨e, he⟩
      rw [← Finset.sum_subset (Finset.subset_univ (availTiles S))
        fun _ _ hnot ↦ by rw [hxExt_neg hnot, ite_self], ← Finset.sum_coe_sort (availTiles S)]
      exact (Finset.sum_congr rfl fun ⟨t, ht⟩ _ ↦ by
        rw [show xExt t = x ⟨t, ht⟩ by dsimp only [xExt]; split_ifs; rfl]).trans hrow_e
    have hline : ∀ {α : Type} [DecidableEq α] (emb : α → SudokuTile h w) (U : Finset α)
        (e : SudokuEdge h w),
        (∑ a ∈ U, xExt (emb a) = ∑ t : SudokuTile h w, if e ∈ tileEdges t then xExt t else 0) →
        (∀ a ∈ U, e ∈ tileEdges (emb a)) →
        (e ∉ residualEdgeFinset S → ∃! a, a ∈ U ∧ S (emb a).1 (emb a).2.1 = some (emb a).2.2) →
        ∑ a ∈ U, f (emb a).1 (emb a).2.1 (emb a).2.2 = 1 := by
      intro α _ emb U e hsum hemb huniq; by_cases he : e ∈ residualEdgeFinset S
      · rw [Finset.sum_congr rfl fun a ha ↦ (by
          simp [f, ne_some_of_mem_tileEdges_of_residual he (hemb a ha)] :
          f (emb a).1 (emb a).2.1 (emb a).2.2 = xExt (emb a))]
        exact hsum.trans (hres_sum e he)
      · obtain ⟨a₀, ⟨ha₀U, ha₀S⟩, hun⟩ := huniq he
        have hc : ∀ a ∈ U, f (emb a).1 (emb a).2.1 (emb a).2.2 = if a = a₀ then 1 else 0 :=
          fun a ha ↦ by
            have hnot_av : emb a ∉ availTiles S := fun ht ↦
              he (mem_availTiles_iff.mp ht (hemb a ha))
            by_cases haeq : a = a₀
            · subst haeq; simp [f, ha₀S]
            · have hne : S (emb a).1 (emb a).2.1 ≠ some (emb a).2.2 :=
                fun hs ↦ haeq (hun a ⟨ha, hs⟩)
              simp [f, hne, hxExt_neg hnot_av, haeq]
        rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' U a₀, ite_eq_left_iff.mpr (absurd ha₀U)]
    rcases sum_tileEdges_eq xExt with ⟨hrc_sum, hrs_sum, hcs_sum, hbs_sum⟩
    have hcell : ∀ i j, ∑ k, f i j k = 1 := fun i j ↦
      hline (fun k ↦ (i, j, k)) Finset.univ (.rc i j) (hrc_sum i j).symm (by simp) fun he ↦ by
        obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.mp (by simpa using he)
        exact ⟨k₀, ⟨Finset.mem_univ _, hk₀⟩, fun _ ⟨_, hs⟩ ↦ Option.some.inj (hs.symm.trans hk₀)⟩
    have hrow : ∀ i k, ∑ j, f i j k = 1 := fun i k ↦
      hline (fun j ↦ (i, j, k)) Finset.univ (.rs i k) (hrs_sum i k).symm (by simp) fun he ↦ by
        rw [mem_residualEdgeFinset_iff, isResidualEdge_rs] at he; push Not at he
        obtain ⟨j₀, hj₀⟩ := he
        exact ⟨j₀, ⟨Finset.mem_univ _, hj₀⟩, fun j ⟨_, hs⟩ ↦ hPL.1 i j j₀ k hs hj₀⟩
    have hcol : ∀ j k, ∑ i, f i j k = 1 := fun j k ↦
      hline (fun i ↦ (i, j, k)) Finset.univ (.cs j k) (hcs_sum j k).symm (by simp) fun he ↦ by
        rw [mem_residualEdgeFinset_iff, isResidualEdge_cs] at he; push Not at he
        obtain ⟨i₀, hi₀⟩ := he
        exact ⟨i₀, ⟨Finset.mem_univ _, hi₀⟩, fun i ⟨_, hs⟩ ↦ hPL.2 j i i₀ k hs hi₀⟩
    have hbox : ∀ ℓ k, ∑ p ∈ boxCells ℓ, f p.1 p.2 k = 1 := fun ℓ k ↦
      hline (fun p ↦ (p.1, p.2, k)) (boxCells ℓ) (.bs ℓ k) (hbs_sum ℓ k).symm
        (fun p hp ↦ by simp [mem_boxCells_iff.mp hp]) fun he ↦ by
          rw [mem_residualEdgeFinset_iff, isResidualEdge_bs] at he; push Not at he
          obtain ⟨p₀, hp₀, hp₀S⟩ := he
          refine ⟨p₀, ⟨hp₀, hp₀S⟩, fun p ⟨hp, hs⟩ ↦ ?_⟩
          obtain ⟨h1, h2⟩ := hbox_inj p.1 p.2 p₀.1 p₀.2 k
            ((mem_boxCells_iff.mp hp).trans (mem_boxCells_iff.mp hp₀).symm) hs hp₀S
          exact Prod.ext h1 h2
    exact ⟨f, isFractionalSudokuCompletion_iff.mpr
      ⟨fun i j k ↦ ⟨hf_nonneg i j k, hcell i j ▸
        Finset.single_le_sum (fun k' _ ↦ hf_nonneg i j k') (Finset.mem_univ k)⟩,
       fun i j k hs ↦ by simp [f, hs], hcol, hrow, hcell, hbox⟩⟩

/-- Any entrywise nonnegative solution `y` to `M_S *ᵥ y = 1` of a partial Sudoku `S` produces a
fractional Sudoku completion via `x := W_Sᵀ *ᵥ y`. -/
theorem hasFractionalSudokuCompletion_of_residualNormal_sol (hS : IsPartialSudoku S)
    {y : residualEdgeFinset S → ℝ} (hy_nonneg : ∀ e, 0 ≤ y e)
    (hy_eq : residualNormalMatrix S *ᵥ y = 1) : HasFractionalSudokuCompletion S := by
  rw [hasFractionalSudokuCompletion_iff_exists_residualIncidence_sol hS]
  refine ⟨(residualIncidenceMatrix S)ᵀ *ᵥ y, fun t ↦ ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, residualIncidenceMatrix_apply]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hy_nonneg e)
  · rw [Matrix.mulVec_mulVec, ← residualNormalMatrix_def, hy_eq]

/-- The empty Sudoku of type `(h, w)` has a fractional completion if and only if `W *ᵥ x = 1`
admits an entrywise nonnegative solution. -/
theorem hasFractionalSudokuCompletion_none_iff_exists_tileIncidence_sol :
    HasFractionalSudokuCompletion (fun (_ _ : Fin (h * w)) ↦ (none : Option (Fin (h * w)))) ↔
      ∃ x : SudokuTile h w → ℝ, (∀ t, 0 ≤ x t) ∧ tileIncidenceMatrix h w *ᵥ x = 1 := by
  rw [hasFractionalSudokuCompletion_iff]; constructor
  · rintro ⟨f, hf⟩
    rcases isFractionalSudokuCompletion_iff.mp hf with ⟨hbnd, _, hcol, hrow, hcell, hbox⟩
    refine ⟨fun t ↦ f t.1 t.2.1 t.2.2, fun _ ↦ (hbnd _ _ _).1, ?_⟩
    ext e; simp only [Matrix.mulVec, dotProduct, tileIncidenceMatrix_apply, ite_mul, one_mul,
      zero_mul, Pi.one_apply]
    rcases sum_tileEdges_eq (fun t ↦ f t.1 t.2.1 t.2.2) with ⟨hrc, hrs, hcs, hbs⟩
    cases e <;> [rw [hrc]; rw [hrs]; rw [hcs]; rw [hbs]] <;> solve_by_elim
  · rintro ⟨x, hx_nonneg, hx_eq⟩
    have hrow_eq : ∀ e, ∑ t : SudokuTile h w, (if e ∈ tileEdges t then x t else 0) = 1 := fun e ↦
      by simpa [Matrix.mulVec, dotProduct, tileIncidenceMatrix_apply] using congrFun hx_eq e
    rcases sum_tileEdges_eq x with ⟨hrc, hrs, hcs, hbs⟩
    have hcell : ∀ i j, ∑ k, x (i, j, k) = 1 := fun i j ↦ (hrc i j).symm.trans (hrow_eq (.rc i j))
    exact ⟨fun i j k ↦ x (i, j, k), isFractionalSudokuCompletion_iff.mpr
      ⟨fun i j k ↦ ⟨hx_nonneg (i, j, k), hcell i j ▸
        Finset.single_le_sum (fun k' _ ↦ hx_nonneg (i, j, k')) (Finset.mem_univ k)⟩,
       by simp, fun j k ↦ (hcs j k).symm.trans (hrow_eq (.cs j k)),
       fun i k ↦ (hrs i k).symm.trans (hrow_eq (.rs i k)), hcell,
       fun ℓ k ↦ (hbs ℓ k).symm.trans (hrow_eq (.bs ℓ k))⟩⟩

/-- Any entrywise nonnegative solution `y` to `M *ᵥ y = 1` yields a fractional Sudoku of type
`(h, w)`. -/
theorem hasFractionalSudokuCompletion_none_of_normal_sol {y : SudokuEdge h w → ℝ}
    (hy_nonneg : ∀ e, 0 ≤ y e) (hy_eq : normalMatrix h w *ᵥ y = 1) :
    HasFractionalSudokuCompletion (fun (_ _ : Fin (h * w)) ↦ (none : Option (Fin (h * w)))) := by
  rw [hasFractionalSudokuCompletion_none_iff_exists_tileIncidence_sol]
  refine ⟨(tileIncidenceMatrix h w)ᵀ *ᵥ y, fun t ↦ ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tileIncidenceMatrix_apply]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hy_nonneg e)
  · rw [Matrix.mulVec_mulVec, ← normalMatrix_def, hy_eq]

end SudokuGrid

end Papers.arxiv_2310_15279
