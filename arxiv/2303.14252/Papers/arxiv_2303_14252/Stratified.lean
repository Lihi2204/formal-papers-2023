module

/- Source paper attribution (adapted work):
Klaas Pieter Hart, "Long chains in the Rudin-Frolík order for uncountable cardinals",
arXiv:2303.14252 (2023-03-24), https://arxiv.org/abs/2303.14252v1.
Original paper copyright (c) 2023 Klaas Pieter Hart.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. -/

public import PaperLib.Order.Filter.StratifiedMatrix

/-!
# Stratified Sets of Filters and Ultrafilter Extensions

This module recalls and instantiates Section 1.2 ("Stratified sets of filters") and Section 3
("From stratified sets of filters to stratified sets of ultrafilters") of Klaas Pieter Hart,
*Long chains in the Rudin--Frolík order for uncountable cardinals* (`arXiv:2303.14252`, dated
2023-03-24) on the shared library theory in `PaperLib.Order.Filter.StratifiedMatrix`.

## Main declarations

* `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix`,
  `Papers.arxiv_2303_14252.isStratifiedFilterMatrix_def`,
  `Papers.arxiv_2303_14252.isStratifiedFilterMatrix_iff`,
  `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix.neBot`,
  `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix.exists_pairwise_disjoint`,
  `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix.card_mem_eq`: stratified matrices of
  filters indexed by `α × K` and their basic accessors (`Filter.IsStratifiedFilterMatrix`).
* `Papers.arxiv_2303_14252.IsStratifiedUltrafilterMatrix`,
  `Papers.arxiv_2303_14252.isStratifiedUltrafilterMatrix_def`,
  `Papers.arxiv_2303_14252.isStratifiedUltrafilterMatrix_iff`,
  `Papers.arxiv_2303_14252.IsStratifiedUltrafilterMatrix.exists_pairwise_disjoint`,
  `Papers.arxiv_2303_14252.IsStratifiedUltrafilterMatrix.card_mem_eq`,
  `Papers.arxiv_2303_14252.IsStratifiedUltrafilterMatrix.isKappaDiscrete`: stratified matrices
  of ultrafilters (`Ultrafilter.IsStratifiedUltrafilterMatrix`) and $\kappa$-discreteness of each
  row under uniformity.
* `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix.isUniform_of_lt`,
  `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix.isUniform`: uniformity of all non-last rows
  in a stratified filter matrix (and of every row when `α` has `NoMaxOrder`).
* `Papers.arxiv_2303_14252.exists_stratified_refining`: single-subset stratified refinement
  without extra uniformity assumptions on a possible last row (`Filter.exists_stratified_refining`).
* `Papers.arxiv_2303_14252.exists_stratified_ultrafilter_matrix`,
  `Papers.arxiv_2303_14252.exists_stratified_uniform_ultrafilter_matrix`: transfinite
  $2^\kappa$ extension of any stratified filter matrix on a linearly ordered row index to a
  stratified ultrafilter matrix (and to uniform ultrafilters via `Filter.uniformFilter K`).
* `Papers.arxiv_2303_14252.natStratifiedMatrix`,
  `Papers.arxiv_2303_14252.natStratifiedMatrix_zero`,
  `Papers.arxiv_2303_14252.natStratifiedMatrix_one`,
  `Papers.arxiv_2303_14252.isStratifiedFilterMatrix_natStratifiedMatrix`,
  `Papers.arxiv_2303_14252.natStratifiedMatrix_le_uniformFilter`,
  `Papers.arxiv_2303_14252.exists_stratified_uniform_ultrafilter_matrix_nat`,
  `Papers.arxiv_2303_14252.not_isStratifiedFilterMatrix_const_pure`,
  `Papers.arxiv_2303_14252.not_isStratifiedFilterMatrix_unstratified_nat`: concrete
  non-vacuity and refutation witnesses on `Fin 2 × ℕ`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2303.14252`, dated 2023-03-24):
  * Section 1.2 ("Stratified sets of filters", lines 112--136):
    `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix`,
    `Papers.arxiv_2303_14252.IsStratifiedUltrafilterMatrix`,
    `Papers.arxiv_2303_14252.IsStratifiedUltrafilterMatrix.isKappaDiscrete`,
    `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix.isUniform_of_lt`,
    `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix.isUniform`.
  * Section 3, Lemma `\label{lemma.refining}` (lines 357--482):
    `Papers.arxiv_2303_14252.exists_stratified_refining`.
  * Section 3, transfinite $2^\kappa$ extension (lines 484--500):
    `Papers.arxiv_2303_14252.exists_stratified_ultrafilter_matrix`,
    `Papers.arxiv_2303_14252.exists_stratified_uniform_ultrafilter_matrix`.
-/

public section

namespace Papers.arxiv_2303_14252

open Function Set
open scoped Cardinal

section StratifiedDefs

variable {α K : Type*} [LT α]

/-- An `α × K`-indexed matrix `ℱ : α → K → Filter K` is *stratified* if every entry `ℱ β η` is
proper (`NeBot`), every row `β` admits a pairwise disjoint family `F : K → Set K` with
`F η ∈ ℱ β η`, and whenever `β < δ`, every `F ∈ ℱ β η` belongs to `#K` many filters `ℱ δ ζ` in
row `δ`. -/
abbrev IsStratifiedFilterMatrix (ℱ : α → K → Filter K) : Prop :=
  Filter.IsStratifiedFilterMatrix ℱ

/-- Definitional equality characterizing `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix`. -/
theorem isStratifiedFilterMatrix_def (ℱ : α → K → Filter K) :
    IsStratifiedFilterMatrix ℱ =
      ((∀ β η, (ℱ β η).NeBot) ∧
        (∀ β, ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ ℱ β η) ∧
        ∀ ⦃β δ : α⦄, β < δ → ∀ η : K, ∀ F ∈ ℱ β η, #({ζ : K | F ∈ ℱ δ ζ} : Set K) = #K) :=
  Filter.isStratifiedFilterMatrix_def ℱ

/-- Logical equivalence unfolding `Papers.arxiv_2303_14252.IsStratifiedFilterMatrix`. -/
theorem isStratifiedFilterMatrix_iff {ℱ : α → K → Filter K} :
    IsStratifiedFilterMatrix ℱ ↔
      (∀ β η, (ℱ β η).NeBot) ∧
        (∀ β, ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ ℱ β η) ∧
        ∀ ⦃β δ : α⦄, β < δ → ∀ η : K, ∀ F ∈ ℱ β η, #({ζ : K | F ∈ ℱ δ ζ} : Set K) = #K :=
  Filter.isStratifiedFilterMatrix_iff

/-- Every entry of a stratified filter matrix is a proper (`NeBot`) filter. -/
theorem IsStratifiedFilterMatrix.neBot {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) (β : α) (η : K) : (ℱ β η).NeBot :=
  Filter.IsStratifiedFilterMatrix.neBot hℱ β η

/-- Every row of a stratified filter matrix admits a pairwise disjoint family of member sets. -/
theorem IsStratifiedFilterMatrix.exists_pairwise_disjoint {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) (β : α) :
    ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ ℱ β η :=
  Filter.IsStratifiedFilterMatrix.exists_pairwise_disjoint hℱ β

/-- If `β < δ` in a stratified filter matrix, every `F ∈ ℱ β η` belongs to `#K` many filters in
row `δ`. -/
theorem IsStratifiedFilterMatrix.card_mem_eq {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) {β δ : α} (hβδ : β < δ) (η : K) {F : Set K}
    (hF : F ∈ ℱ β η) : #({ζ : K | F ∈ ℱ δ ζ} : Set K) = #K :=
  Filter.IsStratifiedFilterMatrix.card_mem_eq hℱ hβδ η hF

/-- Every filter in a non-maximal row `β < δ` of a stratified filter matrix is uniform (this holds
for arbitrary carrier types `K`). -/
theorem IsStratifiedFilterMatrix.isUniform_of_lt {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) {β δ : α} (hβδ : β < δ) (η : K) :
    (ℱ β η).IsUniform :=
  Filter.IsStratifiedFilterMatrix.isUniform_of_lt hℱ hβδ η

/-- When the row index `α` has no maximal element, every filter in a stratified filter matrix is
uniform. -/
theorem IsStratifiedFilterMatrix.isUniform [NoMaxOrder α] {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) (β : α) (η : K) :
    (ℱ β η).IsUniform :=
  Filter.IsStratifiedFilterMatrix.isUniform hℱ β η

/-- A matrix `U : α → K → Ultrafilter K` of ultrafilters is *stratified* if the underlying matrix
of filters `fun β η ↦ (U β η : Filter K)` is stratified. -/
abbrev IsStratifiedUltrafilterMatrix (U : α → K → Ultrafilter K) : Prop :=
  Ultrafilter.IsStratifiedUltrafilterMatrix U

/-- Definitional equality characterizing
`Papers.arxiv_2303_14252.IsStratifiedUltrafilterMatrix`. -/
theorem isStratifiedUltrafilterMatrix_def (U : α → K → Ultrafilter K) :
    IsStratifiedUltrafilterMatrix U =
      IsStratifiedFilterMatrix (fun β η ↦ (U β η : Filter K)) :=
  Ultrafilter.isStratifiedUltrafilterMatrix_def U

/-- Logical equivalence unfolding `Papers.arxiv_2303_14252.IsStratifiedUltrafilterMatrix`. -/
theorem isStratifiedUltrafilterMatrix_iff {U : α → K → Ultrafilter K} :
    IsStratifiedUltrafilterMatrix U ↔
      (∀ β, ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ U β η) ∧
        ∀ ⦃β δ : α⦄, β < δ → ∀ η : K, ∀ F ∈ U β η,
          #({ζ : K | F ∈ U δ ζ} : Set K) = #K :=
  Ultrafilter.isStratifiedUltrafilterMatrix_iff

/-- Every row of a stratified ultrafilter matrix admits a pairwise disjoint family of members. -/
theorem IsStratifiedUltrafilterMatrix.exists_pairwise_disjoint {U : α → K → Ultrafilter K}
    (hU : IsStratifiedUltrafilterMatrix U) (β : α) :
    ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ U β η :=
  Ultrafilter.IsStratifiedUltrafilterMatrix.exists_pairwise_disjoint hU β

/-- If `β < δ` in a stratified ultrafilter matrix, every `F ∈ U β η` belongs to `#K` many
ultrafilters in row `δ`. -/
theorem IsStratifiedUltrafilterMatrix.card_mem_eq {U : α → K → Ultrafilter K}
    (hU : IsStratifiedUltrafilterMatrix U) {β δ : α} (hβδ : β < δ) (η : K) {F : Set K}
    (hF : F ∈ U β η) : #({ζ : K | F ∈ U δ ζ} : Set K) = #K :=
  Ultrafilter.IsStratifiedUltrafilterMatrix.card_mem_eq hU hβδ η hF

/-- If `U` is a stratified ultrafilter matrix on an infinite type `K` and every `U β η` is uniform,
then every row `U β` is `κ`-discrete. -/
theorem IsStratifiedUltrafilterMatrix.isKappaDiscrete [Infinite K]
    {U : α → K → Ultrafilter K} (hU : IsStratifiedUltrafilterMatrix U)
    (hUnif : ∀ β η, (U β η).IsUniform) (β : α) :
    Ultrafilter.IsKappaDiscrete (U β) :=
  Ultrafilter.IsStratifiedUltrafilterMatrix.isKappaDiscrete hU hUnif β

end StratifiedDefs

section RefiningAndExtension

/-- **Single-set stratified refinement lemma**: given a stratified matrix `ℱ : α → K → Filter K`
on a linear order `α` and an infinite carrier `K`, and any subset `X : Set K`, there exists a
stratified filter matrix `𝒢` refining `ℱ` elementwise such that every `𝒢 β η` decides `X` (contains
either `X` or `Xᶜ`). No extra uniformity assumption on a possible last row is required. -/
theorem exists_stratified_refining {α K : Type*} [LinearOrder α] [Infinite K]
    {ℱ : α → K → Filter K} (hℱ : IsStratifiedFilterMatrix ℱ) (X : Set K) :
    ∃ 𝒢 : α → K → Filter K, IsStratifiedFilterMatrix 𝒢 ∧ (∀ β η, 𝒢 β η ≤ ℱ β η) ∧
      (∀ β η, X ∈ 𝒢 β η ∨ Xᶜ ∈ 𝒢 β η) :=
  Filter.exists_stratified_refining hℱ X

/-- **Stratified ultrafilter extension theorem**: every stratified filter matrix
`ℱ : α → K → Filter K` with linearly ordered row index `α` and infinite carrier `K` can be refined
to a stratified matrix `U : α → K → Ultrafilter K` of ultrafilters. -/
theorem exists_stratified_ultrafilter_matrix {α K : Type*} [LinearOrder α] [Infinite K]
    {ℱ : α → K → Filter K} (hℱ : IsStratifiedFilterMatrix ℱ) :
    ∃ U : α → K → Ultrafilter K,
      IsStratifiedUltrafilterMatrix U ∧ ∀ β η, (U β η : Filter K) ≤ ℱ β η :=
  Ultrafilter.exists_stratified_ultrafilter_matrix hℱ

/-- **Uniform stratified ultrafilter extension theorem**: if in addition every filter `ℱ β η` in a
stratified filter matrix refines `Filter.uniformFilter K`, then the resulting stratified ultrafilter
matrix `U` consists exclusively of uniform ultrafilters. -/
theorem exists_stratified_uniform_ultrafilter_matrix {α K : Type*} [LinearOrder α] [Infinite K]
    {ℱ : α → K → Filter K} (hℱ : IsStratifiedFilterMatrix ℱ)
    (hUnif : ∀ β η, ℱ β η ≤ Filter.uniformFilter K) :
    ∃ U : α → K → Ultrafilter K,
      IsStratifiedUltrafilterMatrix U ∧ (∀ β η, (U β η : Filter K) ≤ ℱ β η) ∧
        ∀ β η, (U β η).IsUniform :=
  Ultrafilter.exists_stratified_uniform_ultrafilter_matrix hℱ hUnif

end RefiningAndExtension

section Witnesses

/-- Concrete two-row stratified filter matrix on `ℕ`, recalled from
`Filter.natStratifiedMatrix`. -/
abbrev natStratifiedMatrix : Fin 2 → ℕ → Filter ℕ :=
  Filter.natStratifiedMatrix

/-- Evaluation of `Papers.arxiv_2303_14252.natStratifiedMatrix` at row `0`. -/
theorem natStratifiedMatrix_zero (η : ℕ) :
    natStratifiedMatrix 0 η = Filter.cofinite ⊓ Filter.principal {k : ℕ | k.unpair.1 = η} :=
  Filter.natStratifiedMatrix_zero η

/-- Evaluation of `Papers.arxiv_2303_14252.natStratifiedMatrix` at row `1`. -/
theorem natStratifiedMatrix_one (ζ : ℕ) :
    natStratifiedMatrix 1 ζ = Filter.cofinite ⊓
      Filter.principal {k : ℕ | k.unpair.1 = ζ.unpair.1 ∧ k.unpair.2.unpair.1 = ζ.unpair.2} :=
  Filter.natStratifiedMatrix_one ζ

/-- Positive non-vacuity witness on `Fin 2 × ℕ`: `natStratifiedMatrix` is a stratified filter
matrix. -/
theorem isStratifiedFilterMatrix_natStratifiedMatrix :
    IsStratifiedFilterMatrix natStratifiedMatrix :=
  Filter.isStratifiedFilterMatrix_natStratifiedMatrix

/-- Every entry of `natStratifiedMatrix` refines `Filter.uniformFilter ℕ`. -/
theorem natStratifiedMatrix_le_uniformFilter (β : Fin 2) (η : ℕ) :
    natStratifiedMatrix β η ≤ Filter.uniformFilter ℕ :=
  Filter.natStratifiedMatrix_le_uniformFilter β η

/-- Positive non-vacuity witness on `Fin 2 × ℕ`: `natStratifiedMatrix` refines to a stratified
matrix of uniform ultrafilters whose rows are `κ`-discrete. -/
theorem exists_stratified_uniform_ultrafilter_matrix_nat :
    ∃ U : Fin 2 → ℕ → Ultrafilter ℕ,
      IsStratifiedUltrafilterMatrix U ∧
        (∀ β η, (U β η : Filter ℕ) ≤ natStratifiedMatrix β η) ∧
        (∀ β η, (U β η).IsUniform) ∧
        (∀ β, Ultrafilter.IsKappaDiscrete (U β)) :=
  Ultrafilter.exists_stratified_uniform_ultrafilter_matrix_nat

/-- Negative witness: the constant matrix `fun _ _ ↦ (pure 0 : Filter ℕ)` is not a stratified
filter matrix because row `0` lacks pairwise disjoint member sets. -/
theorem not_isStratifiedFilterMatrix_const_pure :
    ¬ IsStratifiedFilterMatrix (fun (_ : Fin 2) (_ : ℕ) ↦ (pure 0 : Filter ℕ)) :=
  Filter.not_isStratifiedFilterMatrix_const_pure

/-- Negative witness: a matrix of pairwise disjoint cofinite-principal filters with identical rows
is not stratified because sets in row `0` belong to only one filter in row `1`. -/
theorem not_isStratifiedFilterMatrix_unstratified_nat :
    ¬ IsStratifiedFilterMatrix
      (fun (_ : Fin 2) (η : ℕ) ↦ Filter.cofinite ⊓ Filter.principal {k : ℕ | k.unpair.1 = η}) :=
  Filter.not_isStratifiedFilterMatrix_unstratified_nat

end Witnesses

end Papers.arxiv_2303_14252
