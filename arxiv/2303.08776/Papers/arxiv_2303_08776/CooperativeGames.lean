module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bartnicki, Sebastian Czerwiński,
   Jarosław Grytczuk, Zofia Miechowicz, "Cooperative coloring of matroids", arXiv:2303.08776,
   https://arxiv.org/abs/2303.08776v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ColoringGame
public import PaperLib.Combinatorics.Matroid.Painting
public import Papers.arxiv_2303_08776.SystemListColoring

/-!
# Game-Theoretic Cooperative Coloring and Online Painting of Matroids

This module formalizes the game-theoretic cooperative coloring results at the end of Section 2 and
the online cooperative painting open problem and special cases in Section 3 of Tomasz Bartnicki,
Sebastian Czerwiński, Jarosław Grytczuk, and Zofia Miechowicz, *Cooperative coloring of matroids*
(`arXiv:2303.08776v1`), on canonical `Matroid α`, `Matroid.HasCooperativeIndicatedColoring`,
`Matroid.HasCooperativeGameColoring`, and `Matroid.HasCooperativePainting` carriers under standard
Lean axioms (with the open online painting problem represented explicitly via the hypothesis
`Matroid.CooperativePaintingConjecture`).

## Main declarations

- `Papers.arxiv_2303_08776.hasCooperativeIndicatedColoring_of_colorable`,
  `Papers.arxiv_2303_08776.hasCooperativeIndicatedColoring_of_chromaticNumber_le`,
  `Papers.arxiv_2303_08776.hasCooperativeIndicatedColoring_of_colorable_or_eq_empty`,
  `Papers.arxiv_2303_08776.exists_indicated_coloring_strategy_of_colorable`: cooperative
  indicated coloring of any system of `k` finite `k`-colorable matroids on a common ground set `E`.
- `Papers.arxiv_2303_08776.exists_exact_two_covering_of_colorable`,
  `Papers.arxiv_2303_08776.hasCooperativeGameColoring_of_colorable`,
  `Papers.arxiv_2303_08776.hasCooperativeGameColoring_of_chromaticNumber_le`,
  `Papers.arxiv_2303_08776.hasCooperativeGameColoring_of_colorable_or_eq_empty`,
  `Papers.arxiv_2303_08776.exists_game_coloring_strategy_of_colorable`: exact `2`-covering
  decomposition of `2 * k` finite `k`-colorable matroids into two `k`-matroid halves and resulting
  cooperative game coloring in the Maker--Breaker coloring game.
- `Papers.arxiv_2303_08776.hasCooperativePainting_of_conjecture`,
  `Papers.arxiv_2303_08776.exists_systemListColoring_of_hasCooperativePainting`,
  `Papers.arxiv_2303_08776.hasCooperativePainting_fin_eq_of_colorable`,
  `Papers.arxiv_2303_08776.hasCooperativePainting_fin_eq_of_colorable_or_eq_empty`,
  `Papers.arxiv_2303_08776.hasCooperativePainting_const_of_colorable`,
  `Papers.arxiv_2303_08776.hasCooperativePainting_of_eq_const`,
  `Papers.arxiv_2303_08776.isChoosable_of_forall_hasCooperativePainting_const`,
  `Papers.arxiv_2303_08776.isListColorable_of_forall_hasCooperativePainting_const`,
  `Papers.arxiv_2303_08776.listChromaticNumber_eq_chromaticNumber_of_const_painting`:
  specialization of `Matroid.CooperativePaintingConjecture`, offline list-coloring recovery,
  unconditional proof of the `t = k` `Fin k` painting case, Lasoń and Lubawski's constant-system
  cooperative painting theorem, and online derivation of Seymour's choosability theorem.
- `Papers.arxiv_2303_08776.exists_heterogeneous_cooperative_game_witness_fin_four`,
  `Papers.arxiv_2303_08776.exists_colorable_system_not_hasCooperativeGameColoring`,
  `Papers.arxiv_2303_08776.exists_colorable_succ_not_hasCooperativeIndicatedColoring`,
  `Papers.arxiv_2303_08776.exists_zero_colors_not_cooperative_games`: concrete heterogeneous
  systems on `Fin 4` and sharpness counterexamples for `2 * k`, `k`-colorability, and `0 < k`.

## Source correspondence

In `main.tex` (`arXiv:2303.08776v1`):

- Section 2, `\label{Corollary Indicated}` (`main.tex` lines 159--165):
  `hasCooperativeIndicatedColoring_of_colorable`,
  `hasCooperativeIndicatedColoring_of_chromaticNumber_le`,
  `hasCooperativeIndicatedColoring_of_colorable_or_eq_empty`,
  `exists_indicated_coloring_strategy_of_colorable`.
- Section 2, `\label{Corollary Game}` (`main.tex` lines 167--176):
  `exists_exact_two_covering_of_colorable`,
  `hasCooperativeGameColoring_of_colorable`,
  `hasCooperativeGameColoring_of_chromaticNumber_le`,
  `hasCooperativeGameColoring_of_colorable_or_eq_empty`,
  `exists_game_coloring_strategy_of_colorable`.
- Section 3, `\label{Conjecture Online}` (`main.tex` lines 178--189):
  `hasCooperativePainting_of_conjecture`,
  `exists_systemListColoring_of_hasCooperativePainting`,
  `hasCooperativePainting_fin_eq_of_colorable`,
  `hasCooperativePainting_fin_eq_of_colorable_or_eq_empty`,
  `hasCooperativePainting_const_of_colorable`,
  `hasCooperativePainting_of_eq_const`,
  `isChoosable_of_forall_hasCooperativePainting_const`,
  `isListColorable_of_forall_hasCooperativePainting_const`,
  `listChromaticNumber_eq_chromaticNumber_of_const_painting`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08776

open Set Function Matroid
open scoped BigOperators

/-! ### 1. Cooperative Indicated Coloring (`\label{Corollary Indicated}`, `main.tex` lines 159–165)
-/

section CooperativeIndicatedColoring

/-- **Cooperative Indicated Coloring Theorem for Matroid Systems**: for `0 < k`, every system of
`k` finite `k`-colorable matroids `M : Fin k → Matroid α` on a common ground set `E` admits a
cooperative indicated coloring, proved by combining `hasCooperativeColoring_of_colorable` with
Lasoń's equivalence between indicated and offline cooperative colorings. -/
theorem hasCooperativeIndicatedColoring_of_colorable {α : Type*} {k : ℕ} (hk : 0 < k)
    {E : Set α} (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hcol : ∀ i : Fin k, (M i).Colorable k) :
    Matroid.HasCooperativeIndicatedColoring M E := by
  have hE_fin : E.Finite := hE ⟨0, hk⟩ ▸ (M ⟨0, hk⟩).ground_finite
  exact (Matroid.hasCooperativeIndicatedColoring_iff_hasCooperativeColoring M hE_fin).mpr
    (hasCooperativeColoring_of_colorable hk M hE hcol)

/-- Chromatic-number form of `hasCooperativeIndicatedColoring_of_colorable`: for `0 < k`, any
system of `k` finite matroids on `E` each with chromatic number at most `k` admits a cooperative
indicated coloring. -/
theorem hasCooperativeIndicatedColoring_of_chromaticNumber_le {α : Type*} {k : ℕ} (hk : 0 < k)
    {E : Set α} (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hχ : ∀ i : Fin k, (M i).chromaticNumber ≤ (k : ℕ∞)) :
    Matroid.HasCooperativeIndicatedColoring M E :=
  hasCooperativeIndicatedColoring_of_colorable hk M hE fun i ↦
    (Matroid.chromaticNumber_le_iff_colorable (M i)).mp (hχ i)

/-- Extended cooperative indicated coloring criterion covering `k = 0` when `E = ∅`. -/
theorem hasCooperativeIndicatedColoring_of_colorable_or_eq_empty {α : Type*} {k : ℕ}
    {E : Set α} (hk : 0 < k ∨ E = ∅)
    (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hcol : ∀ i : Fin k, (M i).Colorable k) :
    Matroid.HasCooperativeIndicatedColoring M E := by
  rcases hk with hkpos | rfl
  · exact hasCooperativeIndicatedColoring_of_colorable hkpos M hE hcol
  · rw [Matroid.hasCooperativeIndicatedColoring_iff]
    exact Matroid.IndicatedColoringWins.done (empty_subset _)

/-- Explicit Ann strategy form of `hasCooperativeIndicatedColoring_of_colorable`: on a nonempty
ground type `α`, for `0 < k` and any `k` finite `k`-colorable matroids `M : Fin k → Matroid α` on
`E`, Ann has a history-based element-selection strategy `σ` that colors all of `E` within
`E.ncard` rounds against every admissible Ben color-reply strategy `τ`. -/
theorem exists_indicated_coloring_strategy_of_colorable {α : Type*} [Nonempty α]
    {k : ℕ} (hk : 0 < k) {E : Set α} (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hcol : ∀ i : Fin k, (M i).Colorable k) :
    ∃ σ : List (α × Fin k) → α, ∀ τ, Matroid.IsAdmissibleIndicatedReply M E τ →
      E ⊆ Matroid.playColoredSet (Matroid.indicatedPlay M E σ τ E.ncard) := by
  have hE_fin : E.Finite := hE ⟨0, hk⟩ ▸ (M ⟨0, hk⟩).ground_finite
  exact (Matroid.hasCooperativeIndicatedColoring_iff_exists_strategy M hE_fin).mp
    (hasCooperativeIndicatedColoring_of_colorable hk M hE hcol)

end CooperativeIndicatedColoring

/-! ### 2. Cooperative Game Coloring (`\label{Corollary Game}`, `main.tex` lines 167–176) -/

section CooperativeGameColoring

/-- **Exact Two-Covering Decomposition for `2 * k` `k`-Colorable Matroids**: splitting a system
`M : Fin (2 * k) → Matroid α` (`0 < k`) of finite `k`-colorable matroids on `E` into its first `k`
matroids and last `k` matroids and applying `hasCooperativeColoring_of_colorable` to each half
yields subsets `A : Fin (2 * k) → Set α` such that `(M i).Indep (A i)` for every `i`,
`⋃ i, A i = E`, and each element `e ∈ E` belongs to `A i` for **exact** multiplicity `2` indices
`i : Fin (2 * k)`. -/
theorem exists_exact_two_covering_of_colorable {α : Type*} {k : ℕ} (hk : 0 < k)
    {E : Set α} (M : Fin (2 * k) → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin (2 * k), (M i).E = E)
    (hcol : ∀ i : Fin (2 * k), (M i).Colorable k) :
    ∃ A : Fin (2 * k) → Set α,
      (∀ i : Fin (2 * k), (M i).Indep (A i)) ∧
      (⋃ i : Fin (2 * k), A i) = E ∧
      ∀ (e : α) [DecidablePred (fun i : Fin (2 * k) ↦ e ∈ A i)], e ∈ E →
        (Finset.univ.filter (fun i : Fin (2 * k) ↦ e ∈ A i)).card = 2 := by
  -- Step 1: Split `M` into the first `k` matroids `M₁` and the last `k` matroids `M₂`.
  let M₁ : Fin k → Matroid α := fun j ↦ M ⟨j.1, by omega⟩
  let M₂ : Fin k → Matroid α := fun j ↦ M ⟨k + j.1, by omega⟩
  have _ : ∀ j : Fin k, (M₁ j).Finite := fun j ↦ inferInstanceAs (M ⟨j.1, by omega⟩).Finite
  have _ : ∀ j : Fin k, (M₂ j).Finite := fun j ↦ inferInstanceAs (M ⟨k + j.1, by omega⟩).Finite
  have hE₁ : ∀ j : Fin k, (M₁ j).E = E := fun j ↦ hE ⟨j.1, by omega⟩
  have hE₂ : ∀ j : Fin k, (M₂ j).E = E := fun j ↦ hE ⟨k + j.1, by omega⟩
  have hcol₁ : ∀ j : Fin k, (M₁ j).Colorable k := fun j ↦ hcol ⟨j.1, by omega⟩
  have hcol₂ : ∀ j : Fin k, (M₂ j).Colorable k := fun j ↦ hcol ⟨k + j.1, by omega⟩
  -- Step 2: Obtain cooperative colorings `f₁, f₂ : E → Fin k` on `M₁` and `M₂`.
  obtain ⟨f₁, hf₁⟩ :=
    (Matroid.hasCooperativeColoring_iff M₁ E).mp
      (hasCooperativeColoring_of_colorable hk M₁ hE₁ hcol₁)
  obtain ⟨f₂, hf₂⟩ :=
    (Matroid.hasCooperativeColoring_iff M₂ E).mp
      (hasCooperativeColoring_of_colorable hk M₂ hE₂ hcol₂)
  rw [Matroid.isCooperativeColoring_iff] at hf₁ hf₂
  -- Step 3: Concatenate the color classes of `f₁` and `f₂` into `A : Fin (2 * k) → Set α`.
  let A : Fin (2 * k) → Set α := fun i ↦
    if hi : i.1 < k then
      {e : α | ∃ he : e ∈ E, f₁ ⟨e, he⟩ = ⟨i.1, hi⟩}
    else
      {e : α | ∃ he : e ∈ E, f₂ ⟨e, he⟩ = ⟨i.1 - k, by omega⟩}
  refine ⟨A, fun i ↦ ?_, ?_, fun e _ he ↦ ?_⟩
  · dsimp only [A]
    split_ifs with hi
    · have h₁ := hf₁ ⟨i.1, hi⟩
      have hMi : M₁ ⟨i.1, hi⟩ = M i := congrArg M (Fin.ext rfl)
      rwa [hMi] at h₁
    · have h₂ := hf₂ ⟨i.1 - k, by omega⟩
      have hMi : M₂ ⟨i.1 - k, by omega⟩ = M i := by
        refine congrArg M (Fin.ext ?_)
        dsimp only
        omega
      rwa [hMi] at h₂
  · ext e
    simp only [mem_iUnion]
    refine ⟨fun ⟨i, hei⟩ ↦ ?_, fun he ↦ ?_⟩
    · dsimp only [A] at hei
      split_ifs at hei with hi <;> exact hei.1
    · let j : Fin k := f₁ ⟨e, he⟩
      refine ⟨⟨j.1, by omega⟩, ?_⟩
      have hjlt : (⟨j.1, by omega⟩ : Fin (2 * k)).1 < k := j.2
      simp only [A, hjlt, ↓reduceDIte, mem_ofPred_eq]
      exact ⟨he, Fin.ext rfl⟩
  · -- Each `e ∈ E` belongs solely to `A i₁` (from `f₁`) and `A i₂` (from `f₂`), with `i₁ < k ≤ i₂`.
    let i₁ : Fin (2 * k) := ⟨(f₁ ⟨e, he⟩).1, by omega⟩
    let i₂ : Fin (2 * k) := ⟨k + (f₂ ⟨e, he⟩).1, by omega⟩
    have hi₁₂ : i₁ ≠ i₂ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp only [i₁, i₂] at hv
      have := (f₁ ⟨e, he⟩).2
      omega
    have hfilt :
        Finset.univ.filter (fun i : Fin (2 * k) ↦ e ∈ A i) = {i₁, i₂} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      dsimp only [A]
      split_ifs with hi
      · simp only [mem_ofPred_eq]
        refine ⟨fun ⟨_, hfe⟩ ↦ Or.inl ?_, fun hOr ↦ ?_⟩
        · refine Fin.ext ?_
          simpa [i₁] using (congrArg Fin.val hfe).symm
        · rcases hOr with rfl | rfl
          · exact ⟨he, Fin.ext rfl⟩
          · exfalso
            dsimp only [i₂] at hi
            omega
      · simp only [mem_ofPred_eq]
        refine ⟨fun ⟨_, hfe⟩ ↦ Or.inr ?_, fun hOr ↦ ?_⟩
        · refine Fin.ext ?_
          have hv := congrArg Fin.val hfe
          dsimp only [i₂] at hv ⊢
          omega
        · rcases hOr with rfl | rfl
          · exfalso
            exact hi (f₁ ⟨e, he⟩).2
          · refine ⟨he, Fin.ext ?_⟩
            dsimp only [i₂]
            omega
    rw [hfilt, Finset.card_pair hi₁₂]

/-- **Cooperative Game Coloring Theorem for Matroid Systems**: for `0 < k`, every system of `2 * k`
finite `k`-colorable matroids `M : Fin (2 * k) → Matroid α` on a common ground set `E` admits a
cooperative game coloring, obtained by constructing an exact `2`-covering of `E` via
`exists_exact_two_covering_of_colorable` and applying Lasoń's two-cover criterion. -/
theorem hasCooperativeGameColoring_of_colorable {α : Type*} {k : ℕ} (hk : 0 < k)
    {E : Set α} (M : Fin (2 * k) → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin (2 * k), (M i).E = E)
    (hcol : ∀ i : Fin (2 * k), (M i).Colorable k) :
    Matroid.HasCooperativeGameColoring M E := by
  classical
  have hE_fin : E.Finite := hE ⟨0, by omega⟩ ▸ (M ⟨0, by omega⟩).ground_finite
  obtain ⟨A, hA_indep, -, hA_two⟩ := exists_exact_two_covering_of_colorable hk M hE hcol
  exact Matroid.hasCooperativeGameColoring_of_two_cover M E hE_fin A hA_indep
    fun e he ↦ le_of_eq (hA_two e he).symm

/-- Chromatic-number form of `hasCooperativeGameColoring_of_colorable`: for `0 < k`, any `2 * k`
finite matroids on `E` each with chromatic number at most `k` admit a cooperative game coloring. -/
theorem hasCooperativeGameColoring_of_chromaticNumber_le {α : Type*} {k : ℕ} (hk : 0 < k)
    {E : Set α} (M : Fin (2 * k) → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin (2 * k), (M i).E = E)
    (hχ : ∀ i : Fin (2 * k), (M i).chromaticNumber ≤ (k : ℕ∞)) :
    Matroid.HasCooperativeGameColoring M E :=
  hasCooperativeGameColoring_of_colorable hk M hE fun i ↦
    (Matroid.chromaticNumber_le_iff_colorable (M i)).mp (hχ i)

/-- Extended cooperative game coloring criterion covering `k = 0` when `E = ∅`. -/
theorem hasCooperativeGameColoring_of_colorable_or_eq_empty {α : Type*} {k : ℕ}
    {E : Set α} (hk : 0 < k ∨ E = ∅)
    (M : Fin (2 * k) → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin (2 * k), (M i).E = E)
    (hcol : ∀ i : Fin (2 * k), (M i).Colorable k) :
    Matroid.HasCooperativeGameColoring M E := by
  rcases hk with hkpos | rfl
  · exact hasCooperativeGameColoring_of_colorable hkpos M hE hcol
  · rw [Matroid.hasCooperativeGameColoring_iff]
    exact Matroid.GameColoringWins.done (empty_subset _)

/-- Explicit Ann strategy form of `hasCooperativeGameColoring_of_colorable`: on a nonempty ground
type `α`, for `0 < k` and any `2 * k` finite `k`-colorable matroids `M : Fin (2 * k) → Matroid α`
on `E`, Ann has a history-based move strategy `σ` in the Maker--Breaker coloring game that colors
all of `E` within `E.ncard` turns against every admissible Ben strategy `τ`. -/
theorem exists_game_coloring_strategy_of_colorable {α : Type*} [Nonempty α]
    {k : ℕ} (hk : 0 < k) {E : Set α} (M : Fin (2 * k) → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin (2 * k), (M i).E = E)
    (hcol : ∀ i : Fin (2 * k), (M i).Colorable k) :
    ∃ σ : List (α × Fin (2 * k)) → α × Fin (2 * k),
      ∀ τ, Matroid.IsAdmissibleGameReply M E τ →
        E ⊆ Matroid.playColoredSet (Matroid.gamePlay M E σ τ E.ncard) := by
  have _ : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  have hE_fin : E.Finite := hE ⟨0, by omega⟩ ▸ (M ⟨0, by omega⟩).ground_finite
  exact (Matroid.hasCooperativeGameColoring_iff_exists_strategy M hE_fin).mp
    (hasCooperativeGameColoring_of_colorable hk M hE hcol)

end CooperativeGameColoring

/-! ### 3. Open Problem: Online Cooperative Painting (`\label{Conjecture Online}`, `main.tex`
lines 178–189) -/

section CooperativePaintingOpenProblem

/-- Conditional specialization of `Matroid.CooperativePaintingConjecture`: assuming the open
cooperative painting conjecture, for `0 < k ≤ t`, every system `M : Fin t → Matroid α` of finite
`k`-colorable matroids on a common ground set `E` admits a cooperative `k`-painting on `E`. -/
theorem hasCooperativePainting_of_conjecture {α : Type*}
    (hconj : Matroid.CooperativePaintingConjecture)
    {t k : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    {E : Set α} (M : Fin t → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin t, (M i).E = E)
    (hcol : ∀ i : Fin t, (M i).Colorable k) :
    Matroid.HasCooperativePainting M E k :=
  hconj.hasCooperativePainting hk hkt hE hcol

/-- Offline list-coloring consequence of cooperative paintability: if `N : Fin t → Matroid α`
admits an online cooperative `k`-painting on `E`, then `N` admits an offline system list coloring
`IsSystemListColoring N E L f` for every uniform size-`k` list assignment `L : E → Finset (Fin t)`.
-/
theorem exists_systemListColoring_of_hasCooperativePainting {α : Type*} {t k : ℕ}
    {E : Set α} {N : Fin t → Matroid α}
    (hpaint : Matroid.HasCooperativePainting N E k)
    (L : E → Finset (Fin t)) (hL : ∀ e : E, (L e).card = k) :
    ∃ f : E → Fin t, IsSystemListColoring N E L f := by
  obtain ⟨f, hfL, hfcoop⟩ := hpaint.exists_list_coloring L hL
  exact ⟨f, (isSystemListColoring_iff_isCooperativeColoring N E L f).mpr ⟨hfL, hfcoop⟩⟩

/-- Unconditional `t = k` case of cooperative matroid painting: for `0 < k`, every system of `k`
finite `k`-colorable matroids `M : Fin k → Matroid α` on a common ground set `E` admits an online
cooperative `k`-painting on `E` under standard Lean axioms, proved from
`hasCooperativeColoring_of_colorable`. -/
theorem hasCooperativePainting_fin_eq_of_colorable {α : Type*} {k : ℕ} (hk : 0 < k)
    {E : Set α} (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hcol : ∀ i : Fin k, (M i).Colorable k) :
    Matroid.HasCooperativePainting M E k :=
  (hasCooperativeColoring_of_colorable hk M hE hcol).hasCooperativePainting

/-- Extended unconditional `t = k` cooperative painting theorem covering `k = 0` when `E = ∅`. -/
theorem hasCooperativePainting_fin_eq_of_colorable_or_eq_empty {α : Type*} {k : ℕ}
    {E : Set α} (hk : 0 < k ∨ E = ∅)
    (M : Fin k → Matroid α) [∀ i, (M i).Finite]
    (hE : ∀ i : Fin k, (M i).E = E)
    (hcol : ∀ i : Fin k, (M i).Colorable k) :
    Matroid.HasCooperativePainting M E k :=
  (hasCooperativeColoring_of_colorable_or_eq_empty hk M hE hcol).hasCooperativePainting

/-- **Lasoń--Lubawski Constant-System Cooperative Painting Theorem**: for any finite `k`-colorable
matroid `M : Matroid α` and any `t` with `0 < k ≤ t`, the constant system `fun _ : Fin t ↦ M`
admits an online cooperative `k`-painting on `M.E`. -/
theorem hasCooperativePainting_const_of_colorable {α : Type*} (M : Matroid α) [M.Finite]
    {t k : ℕ} (hk : 0 < k) (hkt : k ≤ t) (hcol : M.Colorable k) :
    Matroid.HasCooperativePainting (fun _ : Fin t ↦ M) M.E k :=
  hcol.hasCooperativePainting_const hk hkt

/-- Constant-system cooperative painting theorem for an arbitrary family `N : Fin t → Matroid α`
satisfying `∀ i, N i = M`: if `M` is finite and `k`-colorable and `0 < k ≤ t`, then `N` admits an
online cooperative `k`-painting on `M.E`. -/
theorem hasCooperativePainting_of_eq_const {α : Type*} {t k : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    (M : Matroid α) [M.Finite] (N : Fin t → Matroid α)
    (hN : ∀ i : Fin t, N i = M) (hcol : M.Colorable k) :
    Matroid.HasCooperativePainting N M.E k := by
  have hEq : N = fun _ : Fin t ↦ M := funext hN
  rw [hEq]
  exact hasCooperativePainting_const_of_colorable M hk hkt hcol

/-- Online cooperative `k`-paintability of the constant system `fun _ : Fin t ↦ M` for all `t ≥ k`
implies offline `k`-choosability `M.IsChoosable k`. -/
theorem isChoosable_of_forall_hasCooperativePainting_const {α : Type*}
    (M : Matroid α) [M.Finite] {k : ℕ}
    (hpaint : ∀ t : ℕ, k ≤ t → Matroid.HasCooperativePainting (fun _ : Fin t ↦ M) M.E k) :
    M.IsChoosable k :=
  Matroid.isChoosable_of_forall_hasCooperativePainting_const hpaint

/-- Online cooperative `k`-paintability of `fun _ : Fin t ↦ M` for all `t ≥ k` implies offline
`L`-list colorability for every list assignment `L : α → Finset C` into a nonempty type `C` with
`k ≤ (L e).card` on `M.E`. -/
theorem isListColorable_of_forall_hasCooperativePainting_const {α C : Type*} [Nonempty C]
    (M : Matroid α) [M.Finite] {k : ℕ}
    (hpaint : ∀ t : ℕ, k ≤ t → Matroid.HasCooperativePainting (fun _ : Fin t ↦ M) M.E k)
    (L : α → Finset C) (hL : ∀ e ∈ M.E, k ≤ (L e).card) :
    M.IsListColorable L :=
  Matroid.isListColorable_of_forall_hasCooperativePainting_const hpaint hL

/-- Online derivation of Seymour's choosability equality `M.listChromaticNumber =
M.chromaticNumber` from Lasoń and Lubawski's constant-system cooperative painting theorem
`hasCooperativePainting_const_of_colorable` and
`isChoosable_of_forall_hasCooperativePainting_const`. -/
theorem listChromaticNumber_eq_chromaticNumber_of_const_painting {α : Type*}
    (M : Matroid α) [M.Finite] :
    M.listChromaticNumber = M.chromaticNumber := by
  refine le_antisymm ?_ ?_
  · rw [Matroid.chromaticNumber_def]
    refine le_iInf fun k ↦ le_iInf fun (hk_col : M.Colorable k) ↦ ?_
    rw [Matroid.listChromaticNumber_le_iff_isChoosable]
    refine isChoosable_of_forall_hasCooperativePainting_const M fun t hkt ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hE0 : M.E = ∅ := (Matroid.colorable_zero_iff M).mp hk_col
      rw [hE0]
      exact Matroid.hasCooperativePainting_empty _ 0
    · exact hasCooperativePainting_const_of_colorable M hk_pos hkt hk_col
  · rw [Matroid.listChromaticNumber_def]
    refine le_iInf fun k ↦ le_iInf fun (hk_list : M.IsChoosable k) ↦ ?_
    exact hk_list.colorable.chromaticNumber_le

end CooperativePaintingOpenProblem

/-! ### 4. Intended-Domain Witnesses and Parameter Sharpness -/

section Witnesses

/-- Direct sum on `Fin 4` of the rank-`1` uniform matroid on `{a, b}` with the free matroid on
`{a, b}ᶜ`, having ground set `Set.univ` and unique circuit `{a, b}` when `a ≠ b`. -/
private noncomputable def cyclePairMatroid (a b : Fin 4) : Matroid (Fin 4) :=
  (Matroid.unifOn ({a, b} : Set (Fin 4)) 1).disjointSum (Matroid.freeOn ({a, b} : Set (Fin 4))ᶜ)
    (by
      rw [Matroid.unifOn_ground, Matroid.freeOn_ground]
      exact disjoint_compl_right)

private lemma cyclePairMatroid_ground (a b : Fin 4) :
    (cyclePairMatroid a b).E = Set.univ := by
  change ((Matroid.unifOn ({a, b} : Set (Fin 4)) 1).disjointSum
    (Matroid.freeOn ({a, b} : Set (Fin 4))ᶜ) _).E = Set.univ
  rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.freeOn_ground,
    union_compl_self]

private lemma cyclePairMatroid_indep_iff (a b : Fin 4) {I : Set (Fin 4)} :
    (cyclePairMatroid a b).Indep I ↔ (I ∩ {a, b}).encard ≤ 1 := by
  change ((Matroid.unifOn ({a, b} : Set (Fin 4)) 1).disjointSum
    (Matroid.freeOn ({a, b} : Set (Fin 4))ᶜ) _).Indep I ↔ _
  rw [Matroid.disjointSum_indep_iff, Matroid.unifOn_ground, Matroid.freeOn_ground,
    Matroid.unifOn_indep_iff, Matroid.freeOn_indep_iff, union_compl_self]
  exact ⟨fun h ↦ h.1.2,
    fun h ↦ ⟨⟨inter_subset_right, h⟩, inter_subset_right, subset_univ I⟩⟩

private lemma cyclePairMatroid_chromaticNumber {a b : Fin 4} (hab : a ≠ b) :
    (cyclePairMatroid a b).chromaticNumber = 2 := by
  have hcol2 : (cyclePairMatroid a b).Colorable 2 := by
    rw [Matroid.colorable_iff, cyclePairMatroid_ground]
    refine ⟨![({a} : Set (Fin 4))ᶜ, {a}], fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change (cyclePairMatroid a b).Indep ({a} : Set (Fin 4))ᶜ
        rw [cyclePairMatroid_indep_iff]
        have hsub : ({a} : Set (Fin 4))ᶜ ∩ {a, b} ⊆ {b} := by
          intro x ⟨hxa, hxab⟩
          rcases hxab with rfl | hxb
          · exact (hxa rfl).elim
          · exact hxb
        exact (encard_le_encard hsub).trans (by rw [encard_singleton])
      · change (cyclePairMatroid a b).Indep {a}
        rw [cyclePairMatroid_indep_iff]
        exact (encard_le_encard inter_subset_left).trans (by rw [encard_singleton])
    · ext x
      simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← mem_union, compl_union_self]
  have hnot1 : ¬ (cyclePairMatroid a b).Colorable 1 := by
    rw [Matroid.colorable_one_iff, cyclePairMatroid_ground, cyclePairMatroid_indep_iff, univ_inter,
      encard_pair hab]
    norm_num
  let _ : (cyclePairMatroid a b).Finite := ⟨by rw [cyclePairMatroid_ground]; exact toFinite _⟩
  refine le_antisymm hcol2.chromaticNumber_le ?_
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Matroid.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra! hm2
  exact hnot1 (hm.mono (by omega : m ≤ 1))

private lemma cyclePairMatroid_ne_of_pair_ne {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ({a, b} : Set (Fin 4)) ≠ {c, d}) :
    cyclePairMatroid a b ≠ cyclePairMatroid c d := by
  have hdep : ¬ (cyclePairMatroid a b).Indep {a, b} := by
    rw [cyclePairMatroid_indep_iff, inter_self, encard_pair hab]
    norm_num
  have hind : (cyclePairMatroid c d).Indep {a, b} := by
    rw [cyclePairMatroid_indep_iff, encard_le_one_iff]
    intro u v hu hv
    by_contra huv
    have huv_ab : ({u, v} : Set (Fin 4)) = {a, b} := by
      refine eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)
      · intro z hz
        rcases hz with rfl | rfl <;> [exact hu.1; exact hv.1]
      · rw [ncard_pair hab, ncard_pair huv]
    have huv_cd : ({u, v} : Set (Fin 4)) = {c, d} := by
      refine eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)
      · intro z hz
        rcases hz with rfl | rfl <;> [exact hu.2; exact hv.2]
      · rw [ncard_pair hcd, ncard_pair huv]
    exact hne (huv_ab.symm.trans huv_cd)
  exact fun hEq ↦ hdep (hEq.symm ▸ hind)

/-- Joint concrete witness on `Fin 4` (`k = 2`, `2 * k = 4`) of four pairwise non-identical finite
matroids on the nonempty ground set `Set.univ`, each with exact chromatic number `2`, verifying
simultaneously all hypotheses and conclusions of `hasCooperativeGameColoring_of_colorable`,
`exists_exact_two_covering_of_colorable`, `hasCooperativeIndicatedColoring_of_colorable`, and
`hasCooperativePainting_fin_eq_of_colorable`. -/
theorem exists_heterogeneous_cooperative_game_witness_fin_four :
    ∃ (M : Fin (2 * 2) → Matroid (Fin 4)) (_ : ∀ i, (M i).Finite),
      (Set.univ : Set (Fin 4)).Nonempty ∧
      (∀ i : Fin (2 * 2), (M i).E = Set.univ) ∧
      Pairwise (fun i j ↦ M i ≠ M j) ∧
      (∀ i : Fin (2 * 2), (M i).chromaticNumber = 2) ∧
      (∀ i : Fin (2 * 2), (M i).Colorable 2) ∧
      Matroid.HasCooperativeGameColoring M Set.univ ∧
      (∃ A : Fin (2 * 2) → Set (Fin 4),
        (∀ i : Fin (2 * 2), (M i).Indep (A i)) ∧
        (⋃ i : Fin (2 * 2), A i) = Set.univ ∧
        ∀ (e : Fin 4) [DecidablePred (fun i : Fin (2 * 2) ↦ e ∈ A i)],
          e ∈ (Set.univ : Set (Fin 4)) →
            (Finset.univ.filter (fun i : Fin (2 * 2) ↦ e ∈ A i)).card = 2) ∧
      Matroid.HasCooperativeIndicatedColoring (fun j : Fin 2 ↦ M ⟨j.1, by omega⟩) Set.univ ∧
      Matroid.HasCooperativePainting (fun j : Fin 2 ↦ M ⟨j.1, by omega⟩) Set.univ 2 := by
  let M : Fin (2 * 2) → Matroid (Fin 4) :=
    ![cyclePairMatroid 0 1, cyclePairMatroid 1 2, cyclePairMatroid 2 3, cyclePairMatroid 3 0]
  have hM_ground : ∀ i : Fin (2 * 2), (M i).E = Set.univ := fun i ↦ by
    fin_cases i <;> exact cyclePairMatroid_ground _ _
  have hM_fin : ∀ i : Fin (2 * 2), (M i).Finite := fun i ↦
    ⟨by rw [hM_ground i]; exact toFinite _⟩
  have hM_χ : ∀ i : Fin (2 * 2), (M i).chromaticNumber = 2 := fun i ↦ by
    fin_cases i
    · exact cyclePairMatroid_chromaticNumber (by decide : (0 : Fin 4) ≠ 1)
    · exact cyclePairMatroid_chromaticNumber (by decide : (1 : Fin 4) ≠ 2)
    · exact cyclePairMatroid_chromaticNumber (by decide : (2 : Fin 4) ≠ 3)
    · exact cyclePairMatroid_chromaticNumber (by decide : (3 : Fin 4) ≠ 0)
  have hM_col : ∀ i : Fin (2 * 2), (M i).Colorable 2 := fun i ↦
    (Matroid.chromaticNumber_le_iff_colorable (M i)).mp (le_of_eq (hM_χ i))
  have hp01_12 : ({0, 1} : Set (Fin 4)) ≠ {1, 2} := fun h ↦ by
    have hm : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := h ▸ by simp
    simp at hm
  have hp01_23 : ({0, 1} : Set (Fin 4)) ≠ {2, 3} := fun h ↦ by
    have hm : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ by simp
    simp at hm
  have hp01_30 : ({0, 1} : Set (Fin 4)) ≠ {3, 0} := fun h ↦ by
    have hm : (1 : Fin 4) ∈ ({3, 0} : Set (Fin 4)) := h ▸ by simp
    simp at hm
  have hp12_23 : ({1, 2} : Set (Fin 4)) ≠ {2, 3} := fun h ↦ by
    have hm : (1 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ by simp
    simp at hm
  have hp12_30 : ({1, 2} : Set (Fin 4)) ≠ {3, 0} := fun h ↦ by
    have hm : (1 : Fin 4) ∈ ({3, 0} : Set (Fin 4)) := h ▸ by simp
    simp at hm
  have hp23_30 : ({2, 3} : Set (Fin 4)) ≠ {3, 0} := fun h ↦ by
    have hm : (2 : Fin 4) ∈ ({3, 0} : Set (Fin 4)) := h ▸ by simp
    simp at hm
  have hM_pw : Pairwise (fun i j ↦ M i ≠ M j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp01_12
    · exact cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp01_23
    · exact cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp01_30
    · exact (cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp01_12).symm
    · exact (hij rfl).elim
    · exact cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp12_23
    · exact cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp12_30
    · exact (cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp01_23).symm
    · exact (cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp12_23).symm
    · exact (hij rfl).elim
    · exact cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp23_30
    · exact (cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp01_30).symm
    · exact (cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp12_30).symm
    · exact (cyclePairMatroid_ne_of_pair_ne (by decide) (by decide) hp23_30).symm
    · exact (hij rfl).elim
  let M₁ : Fin 2 → Matroid (Fin 4) := fun j ↦ M ⟨j.1, by omega⟩
  have _ : ∀ j : Fin 2, (M₁ j).Finite := fun j ↦ hM_fin ⟨j.1, by omega⟩
  have hM₁_ground : ∀ j : Fin 2, (M₁ j).E = Set.univ := fun j ↦ hM_ground ⟨j.1, by omega⟩
  have hM₁_col : ∀ j : Fin 2, (M₁ j).Colorable 2 := fun j ↦ hM_col ⟨j.1, by omega⟩
  exact ⟨M, hM_fin, ⟨0, mem_univ 0⟩, hM_ground, hM_pw, hM_χ, hM_col,
    hasCooperativeGameColoring_of_colorable (by decide : 0 < 2) M hM_ground hM_col,
    exists_exact_two_covering_of_colorable (by decide : 0 < 2) M hM_ground hM_col,
    hasCooperativeIndicatedColoring_of_colorable (by decide : 0 < 2) M₁ hM₁_ground hM₁_col,
    hasCooperativePainting_fin_eq_of_colorable (by decide : 0 < 2) M₁ hM₁_ground hM₁_col⟩

/-- Sharpness of the `2 * k` matroid count in `hasCooperativeGameColoring_of_colorable`: on `Fin 4`
with `k = 2`, there exists a system `M : Fin 2 → Matroid (Fin 4)` of only `k = 2` finite
`2`-colorable matroids on `Set.univ` that admits an offline cooperative coloring, a cooperative
indicated coloring, and an online cooperative `2`-painting, yet does **not** admit a cooperative
game coloring (`¬ Matroid.HasCooperativeGameColoring M Set.univ`). -/
theorem exists_colorable_system_not_hasCooperativeGameColoring :
    ∃ (M : Fin 2 → Matroid (Fin 4)) (_ : ∀ i, (M i).Finite),
      (∀ i : Fin 2, (M i).E = Set.univ) ∧
      (∀ i : Fin 2, (M i).Colorable 2) ∧
      Matroid.HasCooperativeColoring M Set.univ ∧
      Matroid.HasCooperativeIndicatedColoring M Set.univ ∧
      Matroid.HasCooperativePainting M Set.univ 2 ∧
      ¬ Matroid.HasCooperativeGameColoring M Set.univ := by
  obtain ⟨M, hE, hcol, hcoop, hind, hnot_game⟩ :=
    Matroid.exists_hasCooperativeColoring_not_hasCooperativeGameColoring
  have hfin : ∀ i : Fin 2, (M i).Finite := fun i ↦ ⟨hE i ▸ Set.toFinite Set.univ⟩
  exact ⟨M, hfin, hE, hcol, hcoop, hind, hcoop.hasCooperativePainting, hnot_game⟩

/-- Sharpness of the `k`-colorability bound in `hasCooperativeIndicatedColoring_of_colorable`: on
`Fin 3` with `k = 2`, two copies of `U_{1, 3}` are `(k + 1)`-colorable (`Colorable 3`), yet admit
no cooperative indicated coloring on `Set.univ`. -/
theorem exists_colorable_succ_not_hasCooperativeIndicatedColoring :
    let M : Fin 2 → Matroid (Fin 3) := fun _ ↦ Matroid.unifOn Set.univ 1
    (∀ i : Fin 2, (M i).E = Set.univ) ∧
      (∀ i : Fin 2, (M i).Colorable 3) ∧
      ¬ Matroid.HasCooperativeIndicatedColoring M Set.univ := by
  obtain ⟨hE, hcol3, hnot_coop⟩ := exists_colorable_succ_not_hasCooperativeColoring
  exact ⟨hE, hcol3, fun hind ↦ hnot_coop hind.hasCooperativeColoring⟩

/-- Sharpness of `0 < k` in `hasCooperativeIndicatedColoring_of_colorable` and
`hasCooperativeGameColoring_of_colorable` on a nonempty ground set: when `k = 0` and
`E = Set.univ : Set (Fin 1)`, `Fin.elim0` satisfies the ground-set and `0`-colorability hypotheses
vacuously, yet admits neither a cooperative indicated coloring nor a cooperative game coloring. -/
theorem exists_zero_colors_not_cooperative_games :
    let E : Set (Fin 1) := Set.univ
    let M : Fin 0 → Matroid (Fin 1) := Fin.elim0
    (∀ i : Fin 0, (M i).E = E) ∧
      (∀ i : Fin 0, (M i).Colorable 0) ∧
      ¬ Matroid.HasCooperativeIndicatedColoring M E ∧
      ¬ Matroid.HasCooperativeGameColoring M E := by
  refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_⟩
  · intro hind
    rw [Matroid.hasCooperativeIndicatedColoring_iff] at hind
    rcases hind with ⟨hcov⟩ | ⟨_, _, _, ⟨c, _⟩, _⟩
    · exact notMem_empty (0 : Fin 1) (by simpa using hcov (mem_univ 0))
    · exact c.elim0
  · intro hgame
    rw [Matroid.hasCooperativeGameColoring_iff] at hgame
    rcases hgame with ⟨hcov⟩ | ⟨_, c, _, _⟩
    · exact notMem_empty (0 : Fin 1) (by simpa using hcov (mem_univ 0))
    · exact c.elim0

end Witnesses

end Papers.arxiv_2303_08776
