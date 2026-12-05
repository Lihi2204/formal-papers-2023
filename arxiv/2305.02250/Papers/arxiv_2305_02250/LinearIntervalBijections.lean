module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière, "On
   linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2305_02250.AltNuTreeIntervals
public import Papers.arxiv_2305_02250.NuDyckIntervals
public import Papers.arxiv_2305_02250.VerticalFlushing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bijections Between Linear Intervals in the Alt $\nu$-Tamari Lattices

For a fixed lattice path $\nu = (\nu_0, \dots, \nu_n)$ and increment vectors $\delta, \delta'$
(`w w' : Fin n → ℕ` with `hw : IsIncrementVec ν w`, `hw' : IsIncrementVec ν w'`), this module
formalizes Section 6 of Ceballos and Chenevière, *"On linear intervals in the alt $\nu$-Tamari
lattices"* (`arXiv:2305.02250v1`, `alt-nu-tamari.tex`, lines
1484–1660):

- **Horizontal flushing and left intervals (Section 6.1)**: defines
  `horizontalFlush` / `horizontalFlushEquiv` ($f^h_{\delta,\delta'} = \mathrm{flush}_{\delta',\nu}
  \circ \mathrm{flush}_{\delta,\nu}^{-1}$), establishes its unique row-vector characterization
  (`horizontalFlush_eq_iff`), builds the induced correspondence `horizontalFlushL` /
  `horizontalFlushLEquiv` on horizontal $L$-configurations, and proves Proposition 6.4
  (, `card_leftIntervals_bottom_horizontalFlush`,
  `leftIntervalEquivHorizontalFlush`, `allLeftIntervalsEquivHorizontalFlush`) and Corollary 6.5
  (, `card_leftIntervals_eq`).
- **Reduced vertical flushing and right intervals (Section 6.2)**: builds the correspondence
  `verticalFlushL` / `verticalFlushLEquiv` on vertical $L$-configurations induced by
  `verticalFlush` / `verticalFlushEquiv` ($f^v_{\delta,\delta'}$ from `VerticalFlushing`), and
  proves Proposition 6.6 (, `card_rightIntervals_top_verticalFlush`,
  `rightIntervalEquivVerticalFlush`, `allRightIntervalsEquivVerticalFlush`) and Corollary 6.7
  (, `card_rightIntervals_eq`).
- **Main enumerative theorem (Theorem 6.1, )**: combines
  Propositions 5.2, 6.4, and 6.6 into explicit length-$\ell$ bijections
  `linearIntervalsEquivWeightNuTreeTamari` and `linearIntervalsEquivWeightTamari`, proving that
  all alt $\nu$-Tamari lattices $\mathrm{Tam}_\nu(\delta)$ (and $\mathrm{Tam}^{\mathrm{tr}}_\nu
  (\delta)$, $\mathrm{Dyck}_\nu$, and $\mathrm{Tam}_\nu$) have the same number of linear
  intervals of every length $\ell \in \mathbb{N}$ (`card_linearIntervals_weightNuTreeTamari_eq`,
  `card_linearIntervals_weightTamari_eq`, `card_linearIntervals_weightTamari_eq_nuDyck`,
  `card_linearIntervals_weightTamari_eq_nuTamari`, `card_linearIntervals_nuTamari_eq_nuDyck`).
- **Concrete benchmarks & Remark 6.2 erratum repair**: deduces the Section 1 linear-interval
  distributions `(7, 8, 4, 1)` for $\nu = ENEEN$ and `(16, 24, 16, 3)` for $\nu = ENEENN$ across
  all increment vectors (`weightTamari_eneen_linearIntervals_distribution`,
  `weightTamari_eneenn_linearIntervals_distribution`), refutes the literal typo
  $\nu = \check{\nu} = (1, 2, 0)$ in Remark 6.2 (`rem_wrongcase_literal_typo_counterexample`),
  and verifies the intended sharp counterexample $\nu = (1, 1, 1)$, $\check{\nu} = (1, 2, 0)$
  having distributions `(5, 5, 2)` vs. `(5, 5, 1)` (`rem_wrongcase_repaired_witness`).

## Main declarations

- `Papers.arxiv_2305_02250.horizontalFlush`,
  `Papers.arxiv_2305_02250.horizontalFlushEquiv`,
  `Papers.arxiv_2305_02250.horizontalFlush_eq_iff`,
  `Papers.arxiv_2305_02250.horizontalFlushL`,
  `Papers.arxiv_2305_02250.horizontalFlushLEquiv`,
  `Papers.arxiv_2305_02250.card_leftIntervals_bottom_horizontalFlush`,
  `Papers.arxiv_2305_02250.leftIntervalEquivHorizontalFlush`,
  `Papers.arxiv_2305_02250.leftIntervalEquivHorizontalFlush_apply`,
  `Papers.arxiv_2305_02250.allLeftIntervalsEquivHorizontalFlush`,
  `Papers.arxiv_2305_02250.card_leftIntervals_eq`.
- `Papers.arxiv_2305_02250.verticalFlushL`,
  `Papers.arxiv_2305_02250.verticalFlushLEquiv`,
  `Papers.arxiv_2305_02250.card_rightIntervals_top_verticalFlush`,
  `Papers.arxiv_2305_02250.rightIntervalEquivVerticalFlush`,
  `Papers.arxiv_2305_02250.rightIntervalEquivVerticalFlush_apply`,
  `Papers.arxiv_2305_02250.allRightIntervalsEquivVerticalFlush`,
  `Papers.arxiv_2305_02250.card_rightIntervals_eq`.
- `Papers.arxiv_2305_02250.linearIntervalsEquivWeightNuTreeTamari`,
  `Papers.arxiv_2305_02250.card_linearIntervals_weightNuTreeTamari_eq`,
  `Papers.arxiv_2305_02250.linearIntervalsEquivWeightTamari`,
  `Papers.arxiv_2305_02250.card_linearIntervals_weightTamari_eq`,
  `Papers.arxiv_2305_02250.card_linearIntervals_weightTamari_eq_nuDyck`,
  `Papers.arxiv_2305_02250.card_linearIntervals_weightTamari_eq_nuTamari`,
  `Papers.arxiv_2305_02250.card_linearIntervals_nuTamari_eq_nuDyck`.
- `Papers.arxiv_2305_02250.weightTamari_eneen_linearIntervals_distribution`,
  `Papers.arxiv_2305_02250.weightTamari_eneenn_linearIntervals_distribution`,
  `Papers.arxiv_2305_02250.rem_wrongcase_literal_typo_counterexample`,
  `Papers.arxiv_2305_02250.rem_wrongcase_repaired_witness`,
  `Papers.arxiv_2305_02250.prop_rightintervals_reversed_endpoints_counterexample`.

## Source correspondence

Anchored to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`, Section 6):
- Theorem 6.1 (, lines 1487–1492):
  `linearIntervalsEquivWeightNuTreeTamari`, `card_linearIntervals_weightNuTreeTamari_eq`,
  `linearIntervalsEquivWeightTamari`, `card_linearIntervals_weightTamari_eq`,
  `card_linearIntervals_weightTamari_eq_nuDyck`, `card_linearIntervals_weightTamari_eq_nuTamari`.
- Remark 6.2 (, lines 1493–1497):
  `rem_wrongcase_literal_typo_counterexample`, `rem_wrongcase_repaired_witness`.
- Section 6.1, Proposition 6.4 (, lines 1509–1546), and Corollary 6.5
  (, lines 1567–1573): `horizontalFlush`, `horizontalFlushEquiv`,
  `horizontalFlush_eq_iff`, `horizontalFlushL`, `horizontalFlushLEquiv`,
  `card_leftIntervals_bottom_horizontalFlush`, `leftIntervalEquivHorizontalFlush`,
  `leftIntervalEquivHorizontalFlush_apply`, `allLeftIntervalsEquivHorizontalFlush`,
  `card_leftIntervals_eq`.
- Section 6.2, Proposition 6.6 (, lines 1576–1613), and Corollary 6.7
  (, lines 1633–1639): `verticalFlushL`, `verticalFlushLEquiv`,
  `card_rightIntervals_top_verticalFlush`, `rightIntervalEquivVerticalFlush`,
  `rightIntervalEquivVerticalFlush_apply`, `allRightIntervalsEquivVerticalFlush`,
  `card_rightIntervals_eq`.

## Formalization Notes

- Remark 6.2 (`alt-nu-tamari.tex:1496`, `arXiv:2305.02250v1`) prints `$\nu = (1,2,0)$` and
  `$\check{\nu} = (1,2,0)$` as an example with distributions `(5, 5, 1)` vs. `(5, 5, 2)`; see
  `README.md#formalization-notes`. Formalized in
  `rem_wrongcase_literal_typo_counterexample` (disproving the literal print) and
  `rem_wrongcase_repaired_witness` (verifying the intended pair $\nu = (1, 1, 1)$,
  $\check{\nu} = (1, 2, 0)$).
- Proposition 6.6 Item 2 (`alt-nu-tamari.tex:1605`, `arXiv:2305.02250v1`) prints the interval
  endpoints reversed as `[T, T-L] \to [T', T'-L']`; since `T - L ≤ T` (Lemma 5.14, line 1462),
  `prop_rightintervals_reversed_endpoints_counterexample` proves that `[T, T - L]` is empty and
  not a right interval (with a concrete non-vacuous witness), and the formalization uses the
  order-consistent `[T - L, T] ↦ [T' - L', T']`.
-/

public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Order Finset

/-! ### Section 6.1: Horizontal Flushing and Left Intervals -/

section HorizontalFlushingSec

/-- Horizontal flushing bijection $f^h_{\delta,\delta'} = \mathrm{flush}_{\delta',\nu} \circ
\mathrm{flush}_{\delta,\nu}^{-1}$ between `WeightNuTree ν w hw` and `WeightNuTree ν w' hw'`. -/
def horizontalFlushEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    WeightNuTree ν w hw ≃ WeightNuTree ν w' hw' :=
  (WeightNuTree.rightFlushEquiv hw).symm.trans (WeightNuTree.rightFlushEquiv hw')

/-- Horizontal flushing map $f^h_{\delta,\delta'}(T)$ preserving the reduced row vector `r(T)`. -/
def horizontalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) :
    WeightNuTree ν w' hw' :=
  horizontalFlushEquiv hw hw' T

/-- Definitional expansion of `horizontalFlush`. -/
theorem horizontalFlush_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) :
    horizontalFlush hw hw' T = WeightNuTree.rightFlush hw' T.leftFlush := by
  rfl

@[simp, grind =] theorem horizontalFlushEquiv_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) :
    horizontalFlushEquiv hw hw' T = horizontalFlush hw hw' T := by
  rfl

@[simp, grind =] theorem horizontalFlushEquiv_symm {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    (horizontalFlushEquiv hw hw').symm = horizontalFlushEquiv hw' hw := by
  rfl

@[simp, grind =] theorem rowCount_horizontalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) :
    (horizontalFlush hw hw' T).rowCount = T.rowCount :=
  funext fun i ↦ by
    rw [horizontalFlush_def, WeightNuTree.rowCount_rightFlush, WeightNuTree.rowSteps_leftFlush]

/-- Characterization of horizontal flushing: `horizontalFlush hw hw' T = T'` iff
`T.rowCount = T'.rowCount`. -/
theorem horizontalFlush_eq_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) (T' : WeightNuTree ν w' hw') :
    horizontalFlush hw hw' T = T' ↔ T.rowCount = T'.rowCount :=
  ⟨fun h ↦ h ▸ (rowCount_horizontalFlush hw hw' T).symm,
    fun h ↦ WeightNuTree.rowCount_injective hw' ((rowCount_horizontalFlush hw hw' T).trans h)⟩

@[simp, grind =] theorem horizontalFlush_self {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    horizontalFlush hw hw T = T := (horizontalFlush_eq_iff hw hw T T).mpr rfl

@[simp, grind =] theorem horizontalFlush_horizontalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w₁ w₂ w₃ : Fin n → ℕ} (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂)
    (hw₃ : IsIncrementVec ν w₃) (T : WeightNuTree ν w₁ hw₁) :
    horizontalFlush hw₂ hw₃ (horizontalFlush hw₁ hw₂ T) = horizontalFlush hw₁ hw₃ T :=
  WeightNuTree.rowCount_injective hw₃ (by simp)

@[simp, grind =] theorem horizontalFlushEquiv_refl {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) :
    horizontalFlushEquiv hw hw = Equiv.refl (WeightNuTree ν w hw) := by ext T; simp

theorem horizontalFlushEquiv_trans {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ w₃ : Fin n → ℕ}
    (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂) (hw₃ : IsIncrementVec ν w₃) :
    (horizontalFlushEquiv hw₁ hw₂).trans (horizontalFlushEquiv hw₂ hw₃) =
      horizontalFlushEquiv hw₁ hw₃ := by ext T; simp

private lemma rowIdx_cast_horizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T₁ T₂ : WeightNuTree ν w hw} {ℓ : ℕ}
    (h : T₁ = T₂) (L : WeightHorizontalL T₁ ℓ) : (h ▸ L).rowIdx = L.rowIdx := by
  cases h; rfl

private lemma addWeightHorizontalL_cast {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T₁ T₂ : WeightNuTree ν w hw} {ℓ : ℕ}
    (h : T₁ = T₂) (L : WeightHorizontalL T₁ ℓ) :
    addWeightHorizontalL T₂ (h ▸ L) = addWeightHorizontalL T₁ L := by
  cases h; rfl

/-- Induced horizontal flushing correspondence on horizontal $L$-configurations: sends
`L : WeightHorizontalL T ℓ` to the unique `L' : WeightHorizontalL (horizontalFlush hw hw' T) ℓ`
in the same bottom row `L.rowIdx`. -/
noncomputable def horizontalFlushL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightHorizontalL T ℓ) : WeightHorizontalL (horizontalFlush hw hw' T) ℓ :=
  Classical.choose <| exists_horizontalL_of_rowCount_ge (horizontalFlush hw hw' T) L.pos L.rowIdx <|
    by rw [rowCount_horizontalFlush]; exact (rowCount_addWeightHorizontalL T L).1

/-- `horizontalFlushL` preserves the bottom row index `L.rowIdx`. -/
@[simp, grind =] theorem rowIdx_horizontalFlushL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightHorizontalL T ℓ) :
    (horizontalFlushL hw hw' T L).rowIdx = L.rowIdx :=
  Classical.choose_spec <| exists_horizontalL_of_rowCount_ge (horizontalFlush hw hw' T) L.pos
    L.rowIdx <| by rw [rowCount_horizontalFlush]; exact (rowCount_addWeightHorizontalL T L).1

/-- Functorial composition law for `horizontalFlushL`. -/
theorem horizontalFlushL_comp {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ w₃ : Fin n → ℕ}
    (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂) (hw₃ : IsIncrementVec ν w₃)
    (T : WeightNuTree ν w₁ hw₁) {ℓ : ℕ} (L : WeightHorizontalL T ℓ) :
    horizontalFlushL hw₂ hw₃ (horizontalFlush hw₁ hw₂ T) (horizontalFlushL hw₁ hw₂ T L) =
      (horizontalFlush_horizontalFlush hw₁ hw₂ hw₃ T).symm ▸ horizontalFlushL hw₁ hw₃ T L := by
  refine horizontalL_unique_of_rowIdx _ _ _ ?_
  rw [rowIdx_horizontalFlushL, rowIdx_horizontalFlushL, rowIdx_cast_horizontalL,
    rowIdx_horizontalFlushL]

/-- Bijection between horizontal $L$-configurations of length `ℓ` on `T` and on
`horizontalFlush hw hw' T`. -/
noncomputable def horizontalFlushLEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) (ℓ : ℕ) :
    WeightHorizontalL T ℓ ≃ WeightHorizontalL (horizontalFlush hw hw' T) ℓ where
  toFun := horizontalFlushL hw hw' T
  invFun L' :=
    (horizontalFlush_horizontalFlush hw hw' hw T).trans (horizontalFlush_self hw T) ▸
      horizontalFlushL hw' hw (horizontalFlush hw hw' T) L'
  left_inv L := by
    refine horizontalL_unique_of_rowIdx T _ L ?_
    rw [rowIdx_cast_horizontalL, rowIdx_horizontalFlushL, rowIdx_horizontalFlushL]
  right_inv L' := by
    refine horizontalL_unique_of_rowIdx (horizontalFlush hw hw' T) _ L' ?_
    rw [rowIdx_horizontalFlushL, rowIdx_cast_horizontalL, rowIdx_horizontalFlushL]

/-- Proposition 6.4 Item 1: for `1 ≤ ℓ`, `T` and
`T' = horizontalFlush hw hw' T` have the same number of left intervals of length `ℓ` with bottom
element `⟨T⟩` and `⟨T'⟩`, respectively. -/
theorem card_leftIntervals_bottom_horizontalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun y : WeightNuTreeTamari ν w hw ↦
        IsWeightNuTreeLeftInterval ⟨T⟩ y ℓ).card =
      (Finset.univ.filter fun y' : WeightNuTreeTamari ν w' hw' ↦
        IsWeightNuTreeLeftInterval ⟨horizontalFlush hw hw' T⟩ y' ℓ).card := by
  rw [card_leftIntervals_bottom_eq T hℓ, card_leftIntervals_bottom_eq (horizontalFlush hw hw' T) hℓ,
    rowCount_horizontalFlush]

private noncomputable def horizontalFlushLeftPair {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') {ℓ : ℕ}
    (p : { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
      IsWeightNuTreeLeftInterval p.1 p.2 ℓ }) :
    { p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' //
      IsWeightNuTreeLeftInterval p'.1 p'.2 ℓ } :=
  let L := Classical.choose ((weightNuTree_isLeftInterval_iff_horizontalL p.1.1 p.1.2 ℓ).mp p.2)
  let T' := horizontalFlush hw hw' p.1.1.tree
  let L' := horizontalFlushL hw hw' p.1.1.tree L
  ⟨(⟨T'⟩, ⟨addWeightHorizontalL T' L'⟩),
    (weightNuTree_isLeftInterval_iff_horizontalL ⟨T'⟩ ⟨addWeightHorizontalL T' L'⟩ ℓ).mpr
      ⟨L', rfl⟩⟩

private lemma horizontalFlushLeftPair_apply_add {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') {ℓ : ℕ}
    (T : WeightNuTree ν w hw) (L : WeightHorizontalL T ℓ)
    (hp : IsWeightNuTreeLeftInterval (⟨T⟩ : WeightNuTreeTamari ν w hw)
      ⟨addWeightHorizontalL T L⟩ ℓ) :
    (horizontalFlushLeftPair hw hw' ⟨(⟨T⟩, ⟨addWeightHorizontalL T L⟩), hp⟩).1 =
      (⟨horizontalFlush hw hw' T⟩,
        ⟨addWeightHorizontalL (horizontalFlush hw hw' T) (horizontalFlushL hw hw' T L)⟩) := by
  dsimp only [horizontalFlushLeftPair]
  have hspec : addWeightHorizontalL T L = addWeightHorizontalL T
      (Classical.choose ((weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩
        ⟨addWeightHorizontalL T L⟩ ℓ).mp hp)) :=
    Classical.choose_spec ((weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩
      ⟨addWeightHorizontalL T L⟩ ℓ).mp hp)
  have hLeq := addWeightHorizontalL_inj T hspec.symm
  rw [hLeq]

/-- Proposition 6.4 Item 2: explicit bijection sending each
length-`ℓ` left interval `[T, T + L]` in `WeightNuTreeTamari ν w hw` to `[T', T' + L']` in
`WeightNuTreeTamari ν w' hw'`, where `T' = horizontalFlush hw hw' T` and
`L' = horizontalFlushL hw hw' T L`. -/
noncomputable def leftIntervalEquivHorizontalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (ℓ : ℕ) :
    { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
        IsWeightNuTreeLeftInterval p.1 p.2 ℓ } ≃
      { p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' //
        IsWeightNuTreeLeftInterval p'.1 p'.2 ℓ } where
  toFun := horizontalFlushLeftPair hw hw'
  invFun := horizontalFlushLeftPair hw' hw
  left_inv p := by
    obtain ⟨⟨⟨T⟩, ⟨U⟩⟩, hp⟩ := p
    obtain ⟨L, rfl⟩ := (weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩ ⟨U⟩ ℓ).mp hp
    apply Subtype.ext
    have h1 := horizontalFlushLeftPair_apply_add hw hw' T L hp
    have hp' : IsWeightNuTreeLeftInterval
        (⟨horizontalFlush hw hw' T⟩ : WeightNuTreeTamari ν w' hw')
        ⟨addWeightHorizontalL (horizontalFlush hw hw' T) (horizontalFlushL hw hw' T L)⟩ ℓ :=
      (weightNuTree_isLeftInterval_iff_horizontalL _ _ ℓ).mpr ⟨horizontalFlushL hw hw' T L, rfl⟩
    have hsub : horizontalFlushLeftPair hw hw' ⟨(⟨T⟩, ⟨addWeightHorizontalL T L⟩), hp⟩ =
        ⟨(⟨horizontalFlush hw hw' T⟩,
          ⟨addWeightHorizontalL (horizontalFlush hw hw' T) (horizontalFlushL hw hw' T L)⟩), hp'⟩ :=
      Subtype.ext h1
    rw [hsub, horizontalFlushLeftPair_apply_add hw' hw]
    have hT : horizontalFlush hw' hw (horizontalFlush hw hw' T) = T := by simp
    have hL : horizontalFlushL hw' hw (horizontalFlush hw hw' T) (horizontalFlushL hw hw' T L) =
        hT.symm ▸ L := by
      refine horizontalL_unique_of_rowIdx _ _ _ ?_
      rw [rowIdx_horizontalFlushL, rowIdx_horizontalFlushL, rowIdx_cast_horizontalL]
    exact Prod.ext (congrArg WeightNuTreeTamari.mk hT)
      (congrArg WeightNuTreeTamari.mk (by rw [hL, addWeightHorizontalL_cast]))
  right_inv p' := by
    obtain ⟨⟨⟨T'⟩, ⟨U'⟩⟩, hp'⟩ := p'
    obtain ⟨L', rfl⟩ := (weightNuTree_isLeftInterval_iff_horizontalL ⟨T'⟩ ⟨U'⟩ ℓ).mp hp'
    apply Subtype.ext
    have h1 := horizontalFlushLeftPair_apply_add hw' hw T' L' hp'
    have hp : IsWeightNuTreeLeftInterval
        (⟨horizontalFlush hw' hw T'⟩ : WeightNuTreeTamari ν w hw)
        ⟨addWeightHorizontalL (horizontalFlush hw' hw T') (horizontalFlushL hw' hw T' L')⟩ ℓ :=
      (weightNuTree_isLeftInterval_iff_horizontalL _ _ ℓ).mpr ⟨horizontalFlushL hw' hw T' L', rfl⟩
    have hsub : horizontalFlushLeftPair hw' hw ⟨(⟨T'⟩, ⟨addWeightHorizontalL T' L'⟩), hp'⟩ =
        ⟨(⟨horizontalFlush hw' hw T'⟩,
          ⟨addWeightHorizontalL (horizontalFlush hw' hw T') (horizontalFlushL hw' hw T' L')⟩),
          hp⟩ :=
      Subtype.ext h1
    rw [hsub, horizontalFlushLeftPair_apply_add hw hw']
    have hT : horizontalFlush hw hw' (horizontalFlush hw' hw T') = T' := by simp
    have hL : horizontalFlushL hw hw' (horizontalFlush hw' hw T') (horizontalFlushL hw' hw T' L') =
        hT.symm ▸ L' := by
      refine horizontalL_unique_of_rowIdx _ _ _ ?_
      rw [rowIdx_horizontalFlushL, rowIdx_horizontalFlushL, rowIdx_cast_horizontalL]
    exact Prod.ext (congrArg WeightNuTreeTamari.mk hT)
      (congrArg WeightNuTreeTamari.mk (by rw [hL, addWeightHorizontalL_cast]))

/-- Explicit action of `leftIntervalEquivHorizontalFlush` on `[T, T + L]`:
maps `(⟨T⟩, ⟨T + L⟩)` to `(⟨horizontalFlush hw hw' T⟩, ⟨T' + horizontalFlushL hw hw' T L⟩)`. -/
theorem leftIntervalEquivHorizontalFlush_apply {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') {ℓ : ℕ}
    (T : WeightNuTree ν w hw) (L : WeightHorizontalL T ℓ)
    (hp : IsWeightNuTreeLeftInterval (⟨T⟩ : WeightNuTreeTamari ν w hw)
      ⟨addWeightHorizontalL T L⟩ ℓ) :
    (leftIntervalEquivHorizontalFlush hw hw' ℓ
        ⟨(⟨T⟩, ⟨addWeightHorizontalL T L⟩), hp⟩).1 =
      (⟨horizontalFlush hw hw' T⟩,
        ⟨addWeightHorizontalL (horizontalFlush hw hw' T) (horizontalFlushL hw hw' T L)⟩) :=
  horizontalFlushLeftPair_apply_add hw hw' T L hp

private lemma eq_of_isLinearInterval_both {α : Type*} [PartialOrder α] {a b : α} {ℓ₁ ℓ₂ : ℕ}
    (h₁ : Order.IsLinearInterval a b ℓ₁) (h₂ : Order.IsLinearInterval a b ℓ₂) : ℓ₁ = ℓ₂ := by
  have := h₁.natCard_Icc.symm.trans h₂.natCard_Icc; omega

private lemma equiv_subtype_val_congr {α β : Type*} {P : α → ℕ → Prop} {Q : β → ℕ → Prop}
    (e : ∀ ℓ, { a : α // P a ℓ } ≃ { b : β // Q b ℓ }) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂)
    {b : β} (h₁ : Q b ℓ₁) (h₂ : Q b ℓ₂) :
    ((e ℓ₁).symm ⟨b, h₁⟩).1 = ((e ℓ₂).symm ⟨b, h₂⟩).1 := by
  subst h; rfl

private lemma equiv_subtype_val_congr_fwd {α β : Type*} {P : α → ℕ → Prop} {Q : β → ℕ → Prop}
    (e : ∀ ℓ, { a : α // P a ℓ } ≃ { b : β // Q b ℓ }) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂)
    {a : α} (h₁ : P a ℓ₁) (h₂ : P a ℓ₂) :
    (e ℓ₁ ⟨a, h₁⟩).1 = (e ℓ₂ ⟨a, h₂⟩).1 := by
  subst h; rfl

/-- Proposition 6.4 Item 2 (, ungraded form): bijection between all
left intervals of `WeightNuTreeTamari ν w hw` and all left intervals of
`WeightNuTreeTamari ν w' hw'`. -/
noncomputable def allLeftIntervalsEquivHorizontalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
        ∃ ℓ, IsWeightNuTreeLeftInterval p.1 p.2 ℓ } ≃
      { p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' //
        ∃ ℓ, IsWeightNuTreeLeftInterval p'.1 p'.2 ℓ } where
  toFun p :=
    let ℓ := Classical.choose p.2
    let hℓ := Classical.choose_spec p.2
    let q := leftIntervalEquivHorizontalFlush hw hw' ℓ ⟨p.1, hℓ⟩
    ⟨q.1, ℓ, q.2⟩
  invFun p' :=
    let ℓ := Classical.choose p'.2
    let hℓ := Classical.choose_spec p'.2
    let q := (leftIntervalEquivHorizontalFlush hw hw' ℓ).symm ⟨p'.1, hℓ⟩
    ⟨q.1, ℓ, q.2⟩
  left_inv p := by
    dsimp only
    let ℓ := Classical.choose p.2
    have hℓ : IsWeightNuTreeLeftInterval p.1.1 p.1.2 ℓ := Classical.choose_spec p.2
    let q := leftIntervalEquivHorizontalFlush hw hw' ℓ ⟨p.1, hℓ⟩
    let hex : ∃ k, IsWeightNuTreeLeftInterval q.1.1 q.1.2 k := ⟨ℓ, q.2⟩
    let ℓ' := Classical.choose hex
    have hℓ' : IsWeightNuTreeLeftInterval q.1.1 q.1.2 ℓ' := Classical.choose_spec hex
    have heq : ℓ' = ℓ := eq_of_isLinearInterval_both hℓ'.isLinearInterval q.2.isLinearInterval
    apply Subtype.ext
    refine (equiv_subtype_val_congr (leftIntervalEquivHorizontalFlush hw hw') heq hℓ' q.2).trans ?_
    exact congrArg Subtype.val ((leftIntervalEquivHorizontalFlush hw hw' ℓ).symm_apply_apply _)
  right_inv p' := by
    dsimp only
    let ℓ := Classical.choose p'.2
    have hℓ : IsWeightNuTreeLeftInterval p'.1.1 p'.1.2 ℓ := Classical.choose_spec p'.2
    let q := (leftIntervalEquivHorizontalFlush hw hw' ℓ).symm ⟨p'.1, hℓ⟩
    let hex : ∃ k, IsWeightNuTreeLeftInterval q.1.1 q.1.2 k := ⟨ℓ, q.2⟩
    let ℓ' := Classical.choose hex
    have hℓ' : IsWeightNuTreeLeftInterval q.1.1 q.1.2 ℓ' := Classical.choose_spec hex
    have heq : ℓ' = ℓ := eq_of_isLinearInterval_both hℓ'.isLinearInterval q.2.isLinearInterval
    apply Subtype.ext
    refine (equiv_subtype_val_congr_fwd (leftIntervalEquivHorizontalFlush hw hw') heq hℓ' q.2).trans
      ?_
    exact congrArg Subtype.val ((leftIntervalEquivHorizontalFlush hw hw' ℓ).apply_symm_apply _)

/-- Corollary 6.5: for every `ℓ : ℕ`, the number of left intervals
of length `ℓ` in `WeightNuTreeTamari ν w hw` equals the number of left intervals of length `ℓ`
in `WeightNuTreeTamari ν w' hw'`. -/
theorem card_leftIntervals_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (ℓ : ℕ) :
    (Finset.univ.filter fun p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw ↦
        IsWeightNuTreeLeftInterval p.1 p.2 ℓ).card =
      (Finset.univ.filter fun p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' ↦
        IsWeightNuTreeLeftInterval p'.1 p'.2 ℓ).card := by
  have h1 := Fintype.card_subtype
    (fun p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw ↦
      IsWeightNuTreeLeftInterval p.1 p.2 ℓ)
  have h2 := Fintype.card_subtype
    (fun p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' ↦
      IsWeightNuTreeLeftInterval p'.1 p'.2 ℓ)
  rw [← h1, ← h2]
  exact Fintype.card_congr (leftIntervalEquivHorizontalFlush hw hw' ℓ)

end HorizontalFlushingSec

/-! ### Section 6.2: Reduced Vertical Flushing and Right Intervals -/

section VerticalFlushingSec

private lemma reducedColIdx_cast_verticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T₁ T₂ : WeightNuTree ν w hw} {ℓ : ℕ}
    (h : T₁ = T₂) (L : WeightVerticalL T₁ ℓ) : (h ▸ L).reducedColIdx = L.reducedColIdx := by
  cases h; rfl

private lemma subWeightVerticalL_cast {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T₁ T₂ : WeightNuTree ν w hw} {ℓ : ℕ}
    (h : T₁ = T₂) (L : WeightVerticalL T₁ ℓ) :
    subWeightVerticalL T₂ (h ▸ L) = subWeightVerticalL T₁ L := by
  cases h; rfl

/-- Induced vertical flushing correspondence on vertical $L$-configurations: sends
`L : WeightVerticalL T ℓ` to the unique `L' : WeightVerticalL (verticalFlush hw hw' T) ℓ`
in the same reduced column index `L.reducedColIdx`. -/
noncomputable def verticalFlushL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) : WeightVerticalL (verticalFlush hw hw' T) ℓ :=
  Classical.choose <| exists_verticalL_of_reducedColCount_ge (verticalFlush hw hw' T) L.pos
    L.reducedColIdx <| by
      rw [reducedColCount_verticalFlush]; exact (reducedColCount_subWeightVerticalL T L).1

/-- `verticalFlushL` preserves the reduced column index `L.reducedColIdx`. -/
@[simp, grind =] theorem reducedColIdx_verticalFlushL {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w')
    (T : WeightNuTree ν w hw) {ℓ : ℕ} (L : WeightVerticalL T ℓ) :
    (verticalFlushL hw hw' T L).reducedColIdx = L.reducedColIdx :=
  Classical.choose_spec <| exists_verticalL_of_reducedColCount_ge (verticalFlush hw hw' T) L.pos
    L.reducedColIdx <| by
      rw [reducedColCount_verticalFlush]; exact (reducedColCount_subWeightVerticalL T L).1

/-- Bijection between vertical $L$-configurations of length `ℓ` on `T` and on
`verticalFlush hw hw' T`. -/
noncomputable def verticalFlushLEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) (ℓ : ℕ) :
    WeightVerticalL T ℓ ≃ WeightVerticalL (verticalFlush hw hw' T) ℓ where
  toFun := verticalFlushL hw hw' T
  invFun L' :=
    (verticalFlush_verticalFlush hw hw' hw T).trans (verticalFlush_self hw T) ▸
      verticalFlushL hw' hw (verticalFlush hw hw' T) L'
  left_inv L := by
    refine verticalL_unique_of_reducedColIdx T _ L ?_
    rw [reducedColIdx_cast_verticalL, reducedColIdx_verticalFlushL, reducedColIdx_verticalFlushL]
  right_inv L' := by
    refine verticalL_unique_of_reducedColIdx (verticalFlush hw hw' T) _ L' ?_
    rw [reducedColIdx_verticalFlushL, reducedColIdx_cast_verticalL, reducedColIdx_verticalFlushL]

/-- Proposition 6.6 Item 1: for `1 ≤ ℓ`, `T` and
`T' = verticalFlush hw hw' T` have the same number of right intervals of length `ℓ` with top
element `⟨T⟩` and `⟨T'⟩`, respectively. -/
theorem card_rightIntervals_top_verticalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun x : WeightNuTreeTamari ν w hw ↦
        IsWeightNuTreeRightInterval x ⟨T⟩ ℓ).card =
      (Finset.univ.filter fun x' : WeightNuTreeTamari ν w' hw' ↦
        IsWeightNuTreeRightInterval x' ⟨verticalFlush hw hw' T⟩ ℓ).card := by
  rw [card_rightIntervals_top_eq T hℓ, card_rightIntervals_top_eq (verticalFlush hw hw' T) hℓ,
    reducedColCount_verticalFlush]

private noncomputable def verticalFlushRightPair {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') {ℓ : ℕ}
    (p : { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
      IsWeightNuTreeRightInterval p.1 p.2 ℓ }) :
    { p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' //
      IsWeightNuTreeRightInterval p'.1 p'.2 ℓ } :=
  let L := Classical.choose ((weightNuTree_isRightInterval_iff_verticalL p.1.1 p.1.2 ℓ).mp p.2)
  let T' := verticalFlush hw hw' p.1.2.tree
  let L' := verticalFlushL hw hw' p.1.2.tree L
  ⟨(⟨subWeightVerticalL T' L'⟩, ⟨T'⟩),
    (weightNuTree_isRightInterval_iff_verticalL ⟨subWeightVerticalL T' L'⟩ ⟨T'⟩ ℓ).mpr
      ⟨L', rfl⟩⟩

private lemma verticalFlushRightPair_apply_sub {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') {ℓ : ℕ}
    (T : WeightNuTree ν w hw) (L : WeightVerticalL T ℓ)
    (hp : IsWeightNuTreeRightInterval (⟨subWeightVerticalL T L⟩ : WeightNuTreeTamari ν w hw)
      ⟨T⟩ ℓ) :
    (verticalFlushRightPair hw hw' ⟨(⟨subWeightVerticalL T L⟩, ⟨T⟩), hp⟩).1 =
      (⟨subWeightVerticalL (verticalFlush hw hw' T) (verticalFlushL hw hw' T L)⟩,
        ⟨verticalFlush hw hw' T⟩) := by
  dsimp only [verticalFlushRightPair]
  have hspec : subWeightVerticalL T L = subWeightVerticalL T
      (Classical.choose ((weightNuTree_isRightInterval_iff_verticalL
        ⟨subWeightVerticalL T L⟩ ⟨T⟩ ℓ).mp hp)) :=
    Classical.choose_spec ((weightNuTree_isRightInterval_iff_verticalL
      ⟨subWeightVerticalL T L⟩ ⟨T⟩ ℓ).mp hp)
  have hLeq := subWeightVerticalL_inj T hspec.symm
  rw [hLeq]

/-- Proposition 6.6 Item 2: explicit bijection sending each
length-`ℓ` right interval `[T - L, T]` in `WeightNuTreeTamari ν w hw` to `[T' - L', T']` in
`WeightNuTreeTamari ν w' hw'`, where `T' = verticalFlush hw hw' T` and
`L' = verticalFlushL hw hw' T L`. -/
noncomputable def rightIntervalEquivVerticalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (ℓ : ℕ) :
    { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
        IsWeightNuTreeRightInterval p.1 p.2 ℓ } ≃
      { p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' //
        IsWeightNuTreeRightInterval p'.1 p'.2 ℓ } where
  toFun := verticalFlushRightPair hw hw'
  invFun := verticalFlushRightPair hw' hw
  left_inv p := by
    obtain ⟨⟨⟨S⟩, ⟨T⟩⟩, hp⟩ := p
    obtain ⟨L, rfl⟩ := (weightNuTree_isRightInterval_iff_verticalL ⟨S⟩ ⟨T⟩ ℓ).mp hp
    apply Subtype.ext
    have h1 := verticalFlushRightPair_apply_sub hw hw' T L hp
    have hp' : IsWeightNuTreeRightInterval
        (⟨subWeightVerticalL (verticalFlush hw hw' T) (verticalFlushL hw hw' T L)⟩ :
          WeightNuTreeTamari ν w' hw')
        ⟨verticalFlush hw hw' T⟩ ℓ :=
      (weightNuTree_isRightInterval_iff_verticalL _ _ ℓ).mpr ⟨verticalFlushL hw hw' T L, rfl⟩
    have hsub : verticalFlushRightPair hw hw' ⟨(⟨subWeightVerticalL T L⟩, ⟨T⟩), hp⟩ =
        ⟨(⟨subWeightVerticalL (verticalFlush hw hw' T) (verticalFlushL hw hw' T L)⟩,
          ⟨verticalFlush hw hw' T⟩), hp'⟩ :=
      Subtype.ext h1
    rw [hsub, verticalFlushRightPair_apply_sub hw' hw]
    have hT : verticalFlush hw' hw (verticalFlush hw hw' T) = T := by simp
    have hL : verticalFlushL hw' hw (verticalFlush hw hw' T) (verticalFlushL hw hw' T L) =
        hT.symm ▸ L := by
      refine verticalL_unique_of_reducedColIdx _ _ _ ?_
      rw [reducedColIdx_verticalFlushL, reducedColIdx_verticalFlushL, reducedColIdx_cast_verticalL]
    exact Prod.ext (congrArg WeightNuTreeTamari.mk (by rw [hL, subWeightVerticalL_cast]))
      (congrArg WeightNuTreeTamari.mk hT)
  right_inv p' := by
    obtain ⟨⟨⟨S'⟩, ⟨T'⟩⟩, hp'⟩ := p'
    obtain ⟨L', rfl⟩ := (weightNuTree_isRightInterval_iff_verticalL ⟨S'⟩ ⟨T'⟩ ℓ).mp hp'
    apply Subtype.ext
    have h1 := verticalFlushRightPair_apply_sub hw' hw T' L' hp'
    have hp : IsWeightNuTreeRightInterval
        (⟨subWeightVerticalL (verticalFlush hw' hw T') (verticalFlushL hw' hw T' L')⟩ :
          WeightNuTreeTamari ν w hw)
        ⟨verticalFlush hw' hw T'⟩ ℓ :=
      (weightNuTree_isRightInterval_iff_verticalL _ _ ℓ).mpr ⟨verticalFlushL hw' hw T' L', rfl⟩
    have hsub : verticalFlushRightPair hw' hw ⟨(⟨subWeightVerticalL T' L'⟩, ⟨T'⟩), hp'⟩ =
        ⟨(⟨subWeightVerticalL (verticalFlush hw' hw T') (verticalFlushL hw' hw T' L')⟩,
          ⟨verticalFlush hw' hw T'⟩), hp⟩ :=
      Subtype.ext h1
    rw [hsub, verticalFlushRightPair_apply_sub hw hw']
    have hT : verticalFlush hw hw' (verticalFlush hw' hw T') = T' := by simp
    have hL : verticalFlushL hw hw' (verticalFlush hw' hw T') (verticalFlushL hw' hw T' L') =
        hT.symm ▸ L' := by
      refine verticalL_unique_of_reducedColIdx _ _ _ ?_
      rw [reducedColIdx_verticalFlushL, reducedColIdx_verticalFlushL, reducedColIdx_cast_verticalL]
    exact Prod.ext (congrArg WeightNuTreeTamari.mk (by rw [hL, subWeightVerticalL_cast]))
      (congrArg WeightNuTreeTamari.mk hT)

/-- Explicit action of `rightIntervalEquivVerticalFlush` on `[T - L, T]`:
maps `(⟨T - L⟩, ⟨T⟩)` to `(⟨T' - verticalFlushL hw hw' T L⟩, ⟨verticalFlush hw hw' T⟩)`. -/
theorem rightIntervalEquivVerticalFlush_apply {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') {ℓ : ℕ}
    (T : WeightNuTree ν w hw) (L : WeightVerticalL T ℓ)
    (hp : IsWeightNuTreeRightInterval (⟨subWeightVerticalL T L⟩ : WeightNuTreeTamari ν w hw)
      ⟨T⟩ ℓ) :
    (rightIntervalEquivVerticalFlush hw hw' ℓ
        ⟨(⟨subWeightVerticalL T L⟩, ⟨T⟩), hp⟩).1 =
      (⟨subWeightVerticalL (verticalFlush hw hw' T) (verticalFlushL hw hw' T L)⟩,
        ⟨verticalFlush hw hw' T⟩) :=
  verticalFlushRightPair_apply_sub hw hw' T L hp

/-- Proposition 6.6 Item 2 (, ungraded form): bijection between all
right intervals of `WeightNuTreeTamari ν w hw` and all right intervals of
`WeightNuTreeTamari ν w' hw'`. -/
noncomputable def allRightIntervalsEquivVerticalFlush {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
        ∃ ℓ, IsWeightNuTreeRightInterval p.1 p.2 ℓ } ≃
      { p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' //
        ∃ ℓ, IsWeightNuTreeRightInterval p'.1 p'.2 ℓ } where
  toFun p :=
    let ℓ := Classical.choose p.2
    let hℓ := Classical.choose_spec p.2
    let q := rightIntervalEquivVerticalFlush hw hw' ℓ ⟨p.1, hℓ⟩
    ⟨q.1, ℓ, q.2⟩
  invFun p' :=
    let ℓ := Classical.choose p'.2
    let hℓ := Classical.choose_spec p'.2
    let q := (rightIntervalEquivVerticalFlush hw hw' ℓ).symm ⟨p'.1, hℓ⟩
    ⟨q.1, ℓ, q.2⟩
  left_inv p := by
    dsimp only
    let ℓ := Classical.choose p.2
    have hℓ : IsWeightNuTreeRightInterval p.1.1 p.1.2 ℓ := Classical.choose_spec p.2
    let q := rightIntervalEquivVerticalFlush hw hw' ℓ ⟨p.1, hℓ⟩
    let hex : ∃ k, IsWeightNuTreeRightInterval q.1.1 q.1.2 k := ⟨ℓ, q.2⟩
    let ℓ' := Classical.choose hex
    have hℓ' : IsWeightNuTreeRightInterval q.1.1 q.1.2 ℓ' := Classical.choose_spec hex
    have heq : ℓ' = ℓ := eq_of_isLinearInterval_both hℓ'.isLinearInterval q.2.isLinearInterval
    apply Subtype.ext
    refine (equiv_subtype_val_congr (rightIntervalEquivVerticalFlush hw hw') heq hℓ' q.2).trans ?_
    exact congrArg Subtype.val ((rightIntervalEquivVerticalFlush hw hw' ℓ).symm_apply_apply _)
  right_inv p' := by
    dsimp only
    let ℓ := Classical.choose p'.2
    have hℓ : IsWeightNuTreeRightInterval p'.1.1 p'.1.2 ℓ := Classical.choose_spec p'.2
    let q := (rightIntervalEquivVerticalFlush hw hw' ℓ).symm ⟨p'.1, hℓ⟩
    let hex : ∃ k, IsWeightNuTreeRightInterval q.1.1 q.1.2 k := ⟨ℓ, q.2⟩
    let ℓ' := Classical.choose hex
    have hℓ' : IsWeightNuTreeRightInterval q.1.1 q.1.2 ℓ' := Classical.choose_spec hex
    have heq : ℓ' = ℓ := eq_of_isLinearInterval_both hℓ'.isLinearInterval q.2.isLinearInterval
    apply Subtype.ext
    refine (equiv_subtype_val_congr_fwd (rightIntervalEquivVerticalFlush hw hw') heq hℓ' q.2).trans
      ?_
    exact congrArg Subtype.val ((rightIntervalEquivVerticalFlush hw hw' ℓ).apply_symm_apply _)

/-- Corollary 6.7: for every `ℓ : ℕ`, the number of right intervals
of length `ℓ` in `WeightNuTreeTamari ν w hw` equals the number of right intervals of length `ℓ`
in `WeightNuTreeTamari ν w' hw'`. -/
theorem card_rightIntervals_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w w' : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (ℓ : ℕ) :
    (Finset.univ.filter fun p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw ↦
        IsWeightNuTreeRightInterval p.1 p.2 ℓ).card =
      (Finset.univ.filter fun p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' ↦
        IsWeightNuTreeRightInterval p'.1 p'.2 ℓ).card := by
  have h1 := Fintype.card_subtype
    (fun p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw ↦
      IsWeightNuTreeRightInterval p.1 p.2 ℓ)
  have h2 := Fintype.card_subtype
    (fun p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' ↦
      IsWeightNuTreeRightInterval p'.1 p'.2 ℓ)
  rw [← h1, ← h2]
  exact Fintype.card_congr (rightIntervalEquivVerticalFlush hw hw' ℓ)

end VerticalFlushingSec

/-! ### Main Theorem 6.1: Invariance of Linear Intervals Across All Alt $\nu$-Tamari Lattices -/

section MainTheoremSec

private noncomputable def linearIntervalsEquivSum {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
        Order.IsLinearInterval p.1 p.2 ℓ } ≃
      { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
          IsWeightNuTreeLeftInterval p.1 p.2 ℓ } ⊕
        { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
          IsWeightNuTreeRightInterval p.1 p.2 ℓ } := by
  classical
  refine
    { toFun := fun p ↦
        if hL : IsWeightNuTreeLeftInterval p.1.1 p.1.2 ℓ then Sum.inl ⟨p.1, hL⟩
        else Sum.inr ⟨p.1,
          ((weightNuTreeTamari_isLinearInterval_iff (by omega)).mp p.2).resolve_left hL⟩
      invFun := Sum.elim (fun p ↦ ⟨p.1, p.2.isLinearInterval⟩)
        (fun p ↦ ⟨p.1, p.2.isLinearInterval⟩)
      left_inv := fun p ↦ by
        dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨p, hL⟩ | ⟨p, hR⟩
        · dsimp only [Sum.elim]; split_ifs; rfl
        · have hnL : ¬ IsWeightNuTreeLeftInterval p.1 p.2 ℓ := fun hL ↦
            not_isWeightNuTreeLeftInterval_and_isWeightNuTreeRightInterval hℓ ⟨hL, hR⟩
          dsimp only [Sum.elim]; split_ifs; rfl }

/-- Explicit bijection between linear intervals of length `ℓ` in `WeightNuTreeTamari ν w hw` and in
`WeightNuTreeTamari ν w' hw'` for every `ℓ : ℕ`:
- for `ℓ = 0`, diagonal intervals via `horizontalFlushEquiv`;
- for `ℓ = 1`, covers via `leftIntervalEquivHorizontalFlush`;
- for `2 ≤ ℓ`, disjoint union of left and right intervals via `leftIntervalEquivHorizontalFlush`
  and `rightIntervalEquivVerticalFlush`. -/
noncomputable def linearIntervalsEquivWeightNuTreeTamari {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') :
    ∀ ℓ : ℕ,
      { p : WeightNuTreeTamari ν w hw × WeightNuTreeTamari ν w hw //
          Order.IsLinearInterval p.1 p.2 ℓ } ≃
        { p' : WeightNuTreeTamari ν w' hw' × WeightNuTreeTamari ν w' hw' //
          Order.IsLinearInterval p'.1 p'.2 ℓ }
  | 0 =>
    { toFun := fun p ↦ ⟨(⟨horizontalFlush hw hw' p.1.1.tree⟩, ⟨horizontalFlush hw hw' p.1.2.tree⟩),
        by
          have h := Order.isLinearInterval_zero_iff.mp p.2
          rw [Order.isLinearInterval_zero_iff, h]⟩
      invFun := fun p' ↦
        ⟨(⟨horizontalFlush hw' hw p'.1.1.tree⟩, ⟨horizontalFlush hw' hw p'.1.2.tree⟩),
        by
          have h := Order.isLinearInterval_zero_iff.mp p'.2
          rw [Order.isLinearInterval_zero_iff, h]⟩
      left_inv := fun ⟨⟨⟨T₁⟩, ⟨T₂⟩⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp) (by simp))
      right_inv := fun ⟨⟨⟨T₁⟩, ⟨T₂⟩⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp) (by simp)) }
  | 1 =>
    (Equiv.subtypeEquivRight fun p ↦ by
        rw [Order.isLinearInterval_one_iff, covBy_iff_isWeightNuTreeLeftInterval_one]).trans
      ((leftIntervalEquivHorizontalFlush hw hw' 1).trans
        (Equiv.subtypeEquivRight fun p' ↦ by
          rw [Order.isLinearInterval_one_iff, covBy_iff_isWeightNuTreeLeftInterval_one]).symm)
  | ℓ + 2 =>
    (linearIntervalsEquivSum hw (by omega : 2 ≤ ℓ + 2)).trans
      ((Equiv.sumCongr (leftIntervalEquivHorizontalFlush hw hw' (ℓ + 2))
        (rightIntervalEquivVerticalFlush hw hw' (ℓ + 2))).trans
        (linearIntervalsEquivSum hw' (by omega : 2 ≤ ℓ + 2)).symm)

/-- Theorem 6.1 (, tree version): for a fixed path `ν`, all
rotation lattices `WeightNuTreeTamari ν w hw` have the same number of linear intervals of every
length `ℓ : ℕ`. -/
theorem card_linearIntervals_weightNuTreeTamari_eq {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (ℓ : ℕ) :
    (Order.linearIntervalsFinset (WeightNuTreeTamari ν w hw) ℓ).card =
      (Order.linearIntervalsFinset (WeightNuTreeTamari ν w' hw') ℓ).card := by
  rw [Order.card_linearIntervalsFinset, Order.card_linearIntervalsFinset]
  exact Nat.card_congr (linearIntervalsEquivWeightNuTreeTamari hw hw' ℓ)

/-- Explicit bijection between linear intervals of length `ℓ` in `WeightTamari ν w hw` and in
`WeightTamari ν w' hw'`, obtained by conjugating `linearIntervalsEquivWeightNuTreeTamari` by the
right-flushing order isomorphisms `WeightNuTreeTamari.rightFlushOrderIso`. -/
noncomputable def linearIntervalsEquivWeightTamari {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (ℓ : ℕ) :
    { p : WeightTamari ν w hw × WeightTamari ν w hw // Order.IsLinearInterval p.1 p.2 ℓ } ≃
      { p' : WeightTamari ν w' hw' × WeightTamari ν w' hw' //
        Order.IsLinearInterval p'.1 p'.2 ℓ } :=
  ((WeightNuTreeTamari.rightFlushOrderIso hw).linearIntervalsEquiv ℓ).trans
    ((linearIntervalsEquivWeightNuTreeTamari hw hw' ℓ).trans
      ((WeightNuTreeTamari.rightFlushOrderIso hw').linearIntervalsEquiv ℓ).symm)

/-- **Theorem 6.1**: for a fixed lattice path `ν`, all alt
$\nu$-Tamari lattices `WeightTamari ν w hw` ($\mathrm{Tam}_\nu(\delta)$) have the same number of
linear intervals of every length `ℓ : ℕ`. -/
theorem card_linearIntervals_weightTamari_eq {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {w w' : Fin n → ℕ} (hw : IsIncrementVec ν w) (hw' : IsIncrementVec ν w') (ℓ : ℕ) :
    (Order.linearIntervalsFinset (WeightTamari ν w hw) ℓ).card =
      (Order.linearIntervalsFinset (WeightTamari ν w' hw') ℓ).card := by
  rw [Order.card_linearIntervalsFinset, Order.card_linearIntervalsFinset]
  exact Nat.card_congr (linearIntervalsEquivWeightTamari hw hw' ℓ)

/-- Every alt $\nu$-Tamari lattice `WeightTamari ν w hw` has the same number of linear intervals
of length `ℓ` as the $\nu$-Dyck lattice `NuDyck ν`. -/
theorem card_linearIntervals_weightTamari_eq_nuDyck {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (ℓ : ℕ) :
    (Order.linearIntervalsFinset (WeightTamari ν w hw) ℓ).card =
      (Order.linearIntervalsFinset (NuDyck ν) ℓ).card :=
  (card_linearIntervals_weightTamari_eq ν hw (IsIncrementVec.zero ν) ℓ).trans
    ((WeightTamari.zeroOrderIsoNuDyck ν).card_linearIntervals_eq ℓ)

/-- Every alt $\nu$-Tamari lattice `WeightTamari ν w hw` has the same number of linear intervals
of length `ℓ` as the classical $\nu$-Tamari lattice `NuTamari ν`. -/
theorem card_linearIntervals_weightTamari_eq_nuTamari {n : ℕ} (ν : Fin (n + 1) → ℕ)
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (ℓ : ℕ) :
    (Order.linearIntervalsFinset (WeightTamari ν w hw) ℓ).card =
      (Order.linearIntervalsFinset (NuTamari ν) ℓ).card :=
  (card_linearIntervals_weightTamari_eq ν hw (IsIncrementVec.max ν) ℓ).trans
    ((WeightTamari.maxOrderIsoNuTamari ν).card_linearIntervals_eq ℓ)

/-- The $\nu$-Tamari lattice `NuTamari ν` and the $\nu$-Dyck lattice `NuDyck ν` have the same
number of linear intervals of every length `ℓ : ℕ`. -/
theorem card_linearIntervals_nuTamari_eq_nuDyck {n : ℕ} (ν : Fin (n + 1) → ℕ) (ℓ : ℕ) :
    (Order.linearIntervalsFinset (NuTamari ν) ℓ).card =
      (Order.linearIntervalsFinset (NuDyck ν) ℓ).card :=
  (card_linearIntervals_weightTamari_eq_nuTamari ν (IsIncrementVec.zero ν) ℓ).symm.trans
    ((WeightTamari.zeroOrderIsoNuDyck ν).card_linearIntervals_eq ℓ)

end MainTheoremSec

/-! ### Section 1 & Remark 6.2 Benchmarks and Erratum Repair -/

section BenchmarksAndErrata

/-- Section 1 benchmark across all increment vectors for $\nu = ENEEN = (1, 2, 0)$: every alt
$\nu$-Tamari lattice `WeightTamari ![1, 2, 0] w hw` has linear-interval distribution
`(7, 8, 4, 1)` (and `0` for `ℓ ≥ 4`). -/
theorem weightTamari_eneen_linearIntervals_distribution {w : Fin 2 → ℕ}
    (hw : IsIncrementVec ![1, 2, 0] w) :
    (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0] w hw) 0).card = 7 ∧
    (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0] w hw) 1).card = 8 ∧
    (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0] w hw) 2).card = 4 ∧
    (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0] w hw) 3).card = 1 ∧
    ∀ ℓ ≥ 4, (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0] w hw) ℓ).card = 0 := by
  simpa only [card_linearIntervals_weightTamari_eq_nuDyck ![1, 2, 0] hw] using
    nuDyck_eneen_linearIntervals_distribution

/-- Section 1 benchmark across all increment vectors for $\nu = ENEENN = (1, 2, 0, 0)$: every alt
$\nu$-Tamari lattice `WeightTamari ![1, 2, 0, 0] w hw` has linear-interval distribution
`(16, 24, 16, 3)` (and `0` for `ℓ ≥ 4`). -/
theorem weightTamari_eneenn_linearIntervals_distribution {w : Fin 3 → ℕ}
    (hw : IsIncrementVec ![1, 2, 0, 0] w) :
    (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0, 0] w hw) 0).card = 16 ∧
    (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0, 0] w hw) 1).card = 24 ∧
    (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0, 0] w hw) 2).card = 16 ∧
    (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0, 0] w hw) 3).card = 3 ∧
    ∀ ℓ ≥ 4, (Order.linearIntervalsFinset (WeightTamari ![1, 2, 0, 0] w hw) ℓ).card = 0 := by
  simpa only [card_linearIntervals_weightTamari_eq_nuDyck ![1, 2, 0, 0] hw] using
    nuDyck_eneenn_linearIntervals_distribution

/-- Counterexample to the literal misprint in Remark 6.2 (`alt-nu-tamari.tex:1496`,
`arXiv:2305.02250v1`), which prints $\nu = (1, 2, 0)$ and $\check{\nu} = (1, 2, 0)$ and states
that $\mathrm{Tam}_\nu$ has distribution `(5, 5, 2)`: in fact $\check{\nu}_i \le \nu_i$ holds for
every $i > 0$, and `NuTamari ![1, 2, 0]` has linear-interval distribution `(7, 8, 4, 1)`, not
`(5, 5, 2)`. -/
theorem rem_wrongcase_literal_typo_counterexample :
    let ν : Fin 3 → ℕ := ![1, 2, 0]
    (∀ i : Fin 2, ν i.succ ≤ ν i.succ) ∧
    (Order.linearIntervalsFinset (NuTamari ν) 0).card = 7 ∧
    (Order.linearIntervalsFinset (NuTamari ν) 1).card = 8 ∧
    (Order.linearIntervalsFinset (NuTamari ν) 2).card = 4 ∧
    (Order.linearIntervalsFinset (NuTamari ν) 3).card = 1 ∧
    (Order.linearIntervalsFinset (NuTamari ν) 0).card ≠ 5 ∧
    (Order.linearIntervalsFinset (NuTamari ν) 2).card ≠ 2 := by
  have h := nuDyck_eneen_linearIntervals_distribution
  simp only [← card_linearIntervals_nuTamari_eq_nuDyck ![1, 2, 0]] at h
  exact ⟨fun _ ↦ le_rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega, by omega⟩

private lemma rowSteps_111_cases {r : Fin 3 → ℕ}
    (h0 : TauCeti.prefixSum 1 r ≤ 1) (h1 : TauCeti.prefixSum 2 r ≤ 2)
    (hsum : ∑ i : Fin 3, r i = 3) :
    r = ![1, 1, 1] ∨ r = ![1, 0, 2] ∨ r = ![0, 2, 1] ∨ r = ![0, 1, 2] ∨ r = ![0, 0, 3] := by
  have hp1 : TauCeti.prefixSum 1 r = r 0 := by
    rw [TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_zero, zero_add]; rfl
  have hp2 : TauCeti.prefixSum 2 r = r 0 + r 1 := by
    rw [TauCeti.prefixSum_succ (by decide), hp1]; rfl
  have hs : r 0 + r 1 + r 2 = 3 := by rw [Fin.sum_univ_three] at hsum; exact hsum
  rw [hp1] at h0; rw [hp2] at h1
  rcases (by omega :
      (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1) ∨ (r 0 = 1 ∧ r 1 = 0 ∧ r 2 = 2) ∨
      (r 0 = 0 ∧ r 1 = 2 ∧ r 2 = 1) ∨ (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 2) ∨
      (r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 3)) with
    ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
  · left; ext i; fin_cases i <;> assumption
  · right; left; ext i; fin_cases i <;> assumption
  · right; right; left; ext i; fin_cases i <;> assumption
  · right; right; right; left; ext i; fin_cases i <;> assumption
  · right; right; right; right; ext i; fin_cases i <;> assumption

private structure PentagonPoset where
  val : Fin 5
  deriving DecidableEq

private instance instFintypePentagonPoset : Fintype PentagonPoset :=
  Fintype.ofEquiv (Fin 5)
    { toFun := PentagonPoset.mk
      invFun := PentagonPoset.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

-- 0 = (1,1,1), 1 = (1,0,2), 2 = (0,2,1), 3 = (0,1,2), 4 = (0,0,3)
private def pentagonLE (a b : PentagonPoset) : Bool :=
  a.val == b.val || a.val == 0 || b.val == 4 || (a.val == 2 && b.val == 3)

private instance instPartialOrderPentagonPoset : PartialOrder PentagonPoset where
  le a b := pentagonLE a b = true
  le_refl := fun ⟨a⟩ ↦ by fin_cases a <;> rfl
  le_trans := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  le_antisymm := fun ⟨a⟩ ⟨b⟩ h1 h2 ↦ by
    congr 1; revert h1 h2; fin_cases a <;> fin_cases b <;> decide

private instance instDecidableLEPentagonPoset : DecidableLE PentagonPoset :=
  fun a b ↦ inferInstanceAs (Decidable (pentagonLE a b = true))

private structure WrongUpperPoset where
  val : Fin 5
  deriving DecidableEq

private instance instFintypeWrongUpperPoset : Fintype WrongUpperPoset :=
  Fintype.ofEquiv (Fin 5)
    { toFun := WrongUpperPoset.mk
      invFun := WrongUpperPoset.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

-- Same 5 paths, except ¬ (0 ≤ 2), i.e. (1,1,1) and (0,2,1) are both minimal.
private def wrongUpperLE (a b : WrongUpperPoset) : Bool :=
  a.val == b.val || (a.val == 0 && b.val != 2) || b.val == 4 || (a.val == 2 && b.val == 3)

private instance instPartialOrderWrongUpperPoset : PartialOrder WrongUpperPoset where
  le a b := wrongUpperLE a b = true
  le_refl := fun ⟨a⟩ ↦ by fin_cases a <;> rfl
  le_trans := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  le_antisymm := fun ⟨a⟩ ⟨b⟩ h1 h2 ↦ by
    congr 1; revert h1 h2; fin_cases a <;> fin_cases b <;> decide

private instance instDecidableLEWrongUpperPoset : DecidableLE WrongUpperPoset :=
  fun a b ↦ inferInstanceAs (Decidable (wrongUpperLE a b = true))

private def path111Vec : Fin 5 → Fin 3 → ℕ
  | 0 => ![1, 1, 1]
  | 1 => ![1, 0, 2]
  | 2 => ![0, 2, 1]
  | 3 => ![0, 1, 2]
  | 4 => ![0, 0, 3]

private lemma path111_prefix_111 (k : Fin 5) (j : Fin 3) :
    TauCeti.prefixSum (j.1 + 1) (path111Vec k) ≤ TauCeti.prefixSum (j.1 + 1) ![1, 1, 1] := by
  fin_cases k <;> fin_cases j <;> (simp only [path111Vec, TauCeti.prefixSum_def]; decide)

private lemma path111_prefix_120 (k : Fin 5) (j : Fin 3) :
    TauCeti.prefixSum (j.1 + 1) (path111Vec k) ≤ TauCeti.prefixSum (j.1 + 1) ![1, 2, 0] := by
  fin_cases k <;> fin_cases j <;> (simp only [path111Vec, TauCeti.prefixSum_def]; decide)

private lemma path111_sum (k : Fin 5) : ∑ i : Fin 3, path111Vec k i = 3 := by
  fin_cases k <;> decide

private def pentagonToNuTamari (k : PentagonPoset) : NuTamari ![1, 1, 1] :=
  ⟨⟨path111Vec k.val, path111_prefix_111 k.val, path111_sum k.val⟩⟩

private def wrongUpperToSub (k : WrongUpperPoset) : UpperNuTamari ![1, 1, 1] ![1, 2, 0] :=
  ⟨⟨⟨path111Vec k.val, path111_prefix_120 k.val, path111_sum k.val⟩⟩, path111_prefix_111 k.val⟩

private lemma nuTamari_111_le_iff (a b : PentagonPoset) :
    pentagonToNuTamari a ≤ pentagonToNuTamari b ↔ a ≤ b := by
  have h120_exc : ∀ (k : Fin 5) (r : Fin 2), (path111Vec k r.castSucc > 0) →
      (k = 0 ∧ r = 0 → nuExcursionEndRow (pentagonToNuTamari ⟨k⟩).path r = 1) ∧
      (k = 0 ∧ r = 1 → nuExcursionEndRow (pentagonToNuTamari ⟨k⟩).path r = 2) ∧
      (k = 1 ∧ r = 0 → nuExcursionEndRow (pentagonToNuTamari ⟨k⟩).path r = 2) ∧
      (k = 2 ∧ r = 1 → nuExcursionEndRow (pentagonToNuTamari ⟨k⟩).path r = 2) ∧
      (k = 3 ∧ r = 1 → nuExcursionEndRow (pentagonToNuTamari ⟨k⟩).path r = 2) := by
    intro k r _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨rfl, rfl⟩
      refine (nuExcursionEndRow_eq_iff _ _).mpr ⟨by decide, ?_, fun t ht1 ht2 ↦ ?_⟩
      · simp only [pentagonToNuTamari, nuEndAlt_def, nuAltitude_def, path111Vec,
          TauCeti.prefixSum_def]; decide
      · fin_cases t <;> first
          | exact absurd ht1 (by decide)
          | exact absurd ht2 (by decide)
          | (simp only [pentagonToNuTamari, nuEndAlt_def, nuAltitude_def, path111Vec,
              TauCeti.prefixSum_def]; decide)
  have h02 : pentagonToNuTamari ⟨0⟩ ≤ pentagonToNuTamari ⟨2⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨0, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (h120_exc 0 0 (by decide)).1 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have h01 : pentagonToNuTamari ⟨0⟩ ≤ pentagonToNuTamari ⟨1⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨1, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (h120_exc 0 1 (by decide)).2.1 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have h14 : pentagonToNuTamari ⟨1⟩ ≤ pentagonToNuTamari ⟨4⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨0, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (h120_exc 1 0 (by decide)).2.2.1 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have h23 : pentagonToNuTamari ⟨2⟩ ≤ pentagonToNuTamari ⟨3⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨1, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (h120_exc 2 1 (by decide)).2.2.2.1 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have h34 : pentagonToNuTamari ⟨3⟩ ≤ pentagonToNuTamari ⟨4⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨1, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (h120_exc 3 1 (by decide)).2.2.2.2 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have hdyck_not : ∀ (x y : Fin 5),
      ¬ (∀ j : Fin 3, TauCeti.prefixSum (j.1 + 1) (path111Vec y) ≤
          TauCeti.prefixSum (j.1 + 1) (path111Vec x)) →
      ¬ (pentagonToNuTamari ⟨x⟩ ≤ pentagonToNuTamari ⟨y⟩) := fun x y hnot hle ↦
    hnot fun j ↦ NuDyck.le_iff.mp (NuTamari.nuDyck_le hle) j
  have hnot13 : ¬ (pentagonToNuTamari ⟨1⟩ ≤ pentagonToNuTamari ⟨3⟩) := by
    intro h
    have hle : NuPath.NuTamariLE (pentagonToNuTamari ⟨1⟩).path (pentagonToNuTamari ⟨3⟩).path := h
    rw [NuPath.nuTamariLE_def] at hle
    rcases Relation.ReflTransGen.cases_head hle with heq | ⟨η, ⟨r, hk, hrot⟩, hrest⟩
    · have := congrArg (fun p : NuPath ![1, 1, 1] ↦ p.rowSteps 0) heq
      exact absurd this (by decide)
    · rcases (match r with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : r = 0 ∨ r = 1) with
        rfl | rfl
      · have he : (pentagonToNuTamari ⟨1⟩).path.nuRotate 0 hk = (pentagonToNuTamari ⟨4⟩).path := by
          ext i; rw [NuPath.rowSteps_nuRotate, (h120_exc 1 0 (by decide)).2.2.1 ⟨rfl, rfl⟩]
          fin_cases i <;> decide
        rw [he] at hrot; subst hrot
        have := NuDyck.le_iff.mp (NuPath.NuTamariLE.nuDyck_le hrest) 1
        simp only [pentagonToNuTamari, path111Vec, Fin.val_one, Nat.reduceAdd,
          TauCeti.prefixSum_def] at this; revert this; decide
      · exact absurd hk (by decide)
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  fin_cases a <;> fin_cases b <;>
    first
    | exact ⟨fun _ ↦ by decide, fun _ ↦ le_rfl⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h02⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h02.trans h23⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h01.trans h14⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h14⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h23⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h23.trans h34⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h34⟩
    | exact ⟨fun h ↦ (hnot13 h).elim, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ (hdyck_not _ _ (by
        intro hall; have h0 := hall 0; have h1 := hall 1
        simp only [path111Vec, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd,
          TauCeti.prefixSum_def] at h0 h1; revert h0 h1; decide) h).elim,
        fun h ↦ absurd h (by decide)⟩

private lemma upper_111_120_le_iff (a b : WrongUpperPoset) :
    wrongUpperToSub a ≤ wrongUpperToSub b ↔ a ≤ b := by
  have hexc : ∀ (k : Fin 5) (r : Fin 2), (path111Vec k r.castSucc > 0) →
      (k = 0 ∧ r = 0 → nuExcursionEndRow (wrongUpperToSub ⟨k⟩).1.path r = 2) ∧
      (k = 0 ∧ r = 1 → nuExcursionEndRow (wrongUpperToSub ⟨k⟩).1.path r = 2) ∧
      (k = 1 ∧ r = 0 → nuExcursionEndRow (wrongUpperToSub ⟨k⟩).1.path r = 2) ∧
      (k = 2 ∧ r = 1 → nuExcursionEndRow (wrongUpperToSub ⟨k⟩).1.path r = 2) ∧
      (k = 3 ∧ r = 1 → nuExcursionEndRow (wrongUpperToSub ⟨k⟩).1.path r = 2) := by
    intro k r _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨rfl, rfl⟩
      refine (nuExcursionEndRow_eq_iff _ _).mpr ⟨by decide, ?_, fun t ht1 ht2 ↦ ?_⟩
      · simp only [wrongUpperToSub, nuEndAlt_def, nuAltitude_def, path111Vec,
          TauCeti.prefixSum_def]; decide
      · fin_cases t <;> first
          | exact absurd ht1 (by decide)
          | exact absurd ht2 (by decide)
          | (simp only [wrongUpperToSub, nuEndAlt_def, nuAltitude_def, path111Vec,
              TauCeti.prefixSum_def]; decide)
  have h03 : wrongUpperToSub ⟨0⟩ ≤ wrongUpperToSub ⟨3⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨0, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (hexc 0 0 (by decide)).1 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have h01 : wrongUpperToSub ⟨0⟩ ≤ wrongUpperToSub ⟨1⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨1, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (hexc 0 1 (by decide)).2.1 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have h14 : wrongUpperToSub ⟨1⟩ ≤ wrongUpperToSub ⟨4⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨0, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (hexc 1 0 (by decide)).2.2.1 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have h23 : wrongUpperToSub ⟨2⟩ ≤ wrongUpperToSub ⟨3⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨1, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (hexc 2 1 (by decide)).2.2.2.1 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have h34 : wrongUpperToSub ⟨3⟩ ≤ wrongUpperToSub ⟨4⟩ := by
    refine NuTamari.le_iff.mpr (NuPath.NuTamariLE.single ⟨1, by decide, ?_⟩)
    ext i; rw [NuPath.rowSteps_nuRotate, (hexc 3 1 (by decide)).2.2.2.2 ⟨rfl, rfl⟩]
    fin_cases i <;> decide
  have hnot02 : ¬ (wrongUpperToSub ⟨0⟩ ≤ wrongUpperToSub ⟨2⟩) := by
    intro h
    have hle : NuPath.NuTamariLE (wrongUpperToSub ⟨0⟩).1.path (wrongUpperToSub ⟨2⟩).1.path := h
    rw [NuPath.nuTamariLE_def] at hle
    rcases Relation.ReflTransGen.cases_head hle with heq | ⟨η, ⟨r, hk, hrot⟩, hrest⟩
    · have := congrArg (fun p : NuPath ![1, 2, 0] ↦ p.rowSteps 0) heq
      exact absurd this (by decide)
    · rcases (match r with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : r = 0 ∨ r = 1) with
        rfl | rfl
      · have he :
            (wrongUpperToSub ⟨0⟩).1.path.nuRotate 0 hk = (wrongUpperToSub ⟨3⟩).1.path := by
          ext i; rw [NuPath.rowSteps_nuRotate, (hexc 0 0 (by decide)).1 ⟨rfl, rfl⟩]
          fin_cases i <;> decide
        rw [he] at hrot; subst hrot
        have := NuDyck.le_iff.mp (NuPath.NuTamariLE.nuDyck_le hrest) 1
        simp only [wrongUpperToSub, path111Vec, Fin.val_one, Nat.reduceAdd,
          TauCeti.prefixSum_def] at this; revert this; decide
      · have he :
            (wrongUpperToSub ⟨0⟩).1.path.nuRotate 1 hk = (wrongUpperToSub ⟨1⟩).1.path := by
          ext i; rw [NuPath.rowSteps_nuRotate, (hexc 0 1 (by decide)).2.1 ⟨rfl, rfl⟩]
          fin_cases i <;> decide
        rw [he] at hrot; subst hrot
        have := NuDyck.le_iff.mp (NuPath.NuTamariLE.nuDyck_le hrest) 1
        simp only [wrongUpperToSub, path111Vec, Fin.val_one, Nat.reduceAdd,
          TauCeti.prefixSum_def] at this; revert this; decide
  have hnot13 : ¬ (wrongUpperToSub ⟨1⟩ ≤ wrongUpperToSub ⟨3⟩) := by
    intro h
    have hle : NuPath.NuTamariLE (wrongUpperToSub ⟨1⟩).1.path (wrongUpperToSub ⟨3⟩).1.path := h
    rw [NuPath.nuTamariLE_def] at hle
    rcases Relation.ReflTransGen.cases_head hle with heq | ⟨η, ⟨r, hk, hrot⟩, hrest⟩
    · have := congrArg (fun p : NuPath ![1, 2, 0] ↦ p.rowSteps 0) heq
      exact absurd this (by decide)
    · rcases (match r with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : r = 0 ∨ r = 1) with
        rfl | rfl
      · have he :
            (wrongUpperToSub ⟨1⟩).1.path.nuRotate 0 hk = (wrongUpperToSub ⟨4⟩).1.path := by
          ext i; rw [NuPath.rowSteps_nuRotate, (hexc 1 0 (by decide)).2.2.1 ⟨rfl, rfl⟩]
          fin_cases i <;> decide
        rw [he] at hrot; subst hrot
        have := NuDyck.le_iff.mp (NuPath.NuTamariLE.nuDyck_le hrest) 1
        simp only [wrongUpperToSub, path111Vec, Fin.val_one, Nat.reduceAdd,
          TauCeti.prefixSum_def] at this; revert this; decide
      · exact absurd hk (by decide)
  have hdyck_not : ∀ (x y : Fin 5),
      ¬ (∀ j : Fin 3, TauCeti.prefixSum (j.1 + 1) (path111Vec y) ≤
          TauCeti.prefixSum (j.1 + 1) (path111Vec x)) →
      ¬ (wrongUpperToSub ⟨x⟩ ≤ wrongUpperToSub ⟨y⟩) := fun x y hnot hle ↦
    hnot fun j ↦ NuDyck.le_iff.mp (NuTamari.nuDyck_le hle) j
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  fin_cases a <;> fin_cases b <;>
    first
    | exact ⟨fun _ ↦ by decide, fun _ ↦ le_rfl⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h03⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h01.trans h14⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h14⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h23⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h23.trans h34⟩
    | exact ⟨fun _ ↦ by decide, fun _ ↦ h34⟩
    | exact ⟨fun h ↦ (hnot02 h).elim, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ (hnot13 h).elim, fun h ↦ absurd h (by decide)⟩
    | exact ⟨fun h ↦ (hdyck_not _ _ (by
        intro hall; have h0 := hall 0; have h1 := hall 1
        simp only [path111Vec, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd,
          TauCeti.prefixSum_def] at h0 h1; revert h0 h1; decide) h).elim,
        fun h ↦ absurd h (by decide)⟩

private def pentagonOrderIso : PentagonPoset ≃o NuTamari ![1, 1, 1] where
  toFun := pentagonToNuTamari
  invFun x :=
    if x.path.rowSteps 0 = 1 then
      if x.path.rowSteps 1 = 1 then ⟨0⟩ else ⟨1⟩
    else if x.path.rowSteps 1 = 2 then ⟨2⟩
    else if x.path.rowSteps 1 = 1 then ⟨3⟩ else ⟨4⟩
  left_inv := fun ⟨k⟩ ↦ by fin_cases k <;> decide
  right_inv x := by
    have h0 := x.path.prefixSum_le 0; have h1 := x.path.prefixSum_le 1
    have hp1 : TauCeti.prefixSum 1 (![1, 1, 1] : Fin 3 → ℕ) = 1 := by
      rw [TauCeti.prefixSum_def]; decide
    have hp2 : TauCeti.prefixSum 2 (![1, 1, 1] : Fin 3 → ℕ) = 2 := by
      rw [TauCeti.prefixSum_def]; decide
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, hp1, hp2] at h0 h1
    rcases rowSteps_111_cases h0 h1 (x.path.sum_eq.trans (by decide)) with h | h | h | h | h <;>
    · apply NuTamari.ext; apply NuPath.ext; dsimp only; simp only [h]; decide
  map_rel_iff' := nuTamari_111_le_iff _ _

private def wrongUpperOrderIso : WrongUpperPoset ≃o UpperNuTamari ![1, 1, 1] ![1, 2, 0] where
  toFun := wrongUpperToSub
  invFun x :=
    if x.1.path.rowSteps 0 = 1 then
      if x.1.path.rowSteps 1 = 1 then ⟨0⟩ else ⟨1⟩
    else if x.1.path.rowSteps 1 = 2 then ⟨2⟩
    else if x.1.path.rowSteps 1 = 1 then ⟨3⟩ else ⟨4⟩
  left_inv := fun ⟨k⟩ ↦ by fin_cases k <;> decide
  right_inv x := by
    have h0 := x.2 0; have h1 := x.2 1
    have hp1 : TauCeti.prefixSum 1 (![1, 1, 1] : Fin 3 → ℕ) = 1 := by
      rw [TauCeti.prefixSum_def]; decide
    have hp2 : TauCeti.prefixSum 2 (![1, 1, 1] : Fin 3 → ℕ) = 2 := by
      rw [TauCeti.prefixSum_def]; decide
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, hp1, hp2] at h0 h1
    rcases rowSteps_111_cases h0 h1 (x.1.path.sum_eq.trans (by decide)) with h | h | h | h | h <;>
    · apply Subtype.ext; apply NuTamari.ext; apply NuPath.ext; dsimp only; simp only [h]; decide
  map_rel_iff' := upper_111_120_le_iff _ _

/-- Sharp repair of Remark 6.2 (, `alt-nu-tamari.tex:1496`): for
$\nu = (1, 1, 1)$ and $\check{\nu} = (1, 2, 0)$, $\check{\nu}$ lies weakly below $\nu$ and
violates $\check{\nu}_1 \le \nu_1$; `NuTamari ![1, 1, 1]` has linear-interval distribution
`(5, 5, 2)` while `UpperNuTamari ![1, 1, 1] ![1, 2, 0]` has linear-interval distribution
`(5, 5, 1)` (and two distinct minimal elements `(1, 1, 1)` and `(0, 2, 1)`). -/
theorem rem_wrongcase_repaired_witness :
    let ν : Fin 3 → ℕ := ![1, 1, 1]
    let ν_bad : Fin 3 → ℕ := ![1, 2, 0]
    (∀ j : Fin 3, TauCeti.prefixSum (j.1 + 1) ν ≤ TauCeti.prefixSum (j.1 + 1) ν_bad) ∧
    ¬ (ν_bad 1 ≤ ν 1) ∧
    (Order.linearIntervalsFinset (NuTamari ν) 0).card = 5 ∧
    (Order.linearIntervalsFinset (NuTamari ν) 1).card = 5 ∧
    (Order.linearIntervalsFinset (NuTamari ν) 2).card = 2 ∧
    (Order.linearIntervalsFinset (UpperNuTamari ν ν_bad) 0).card = 5 ∧
    (Order.linearIntervalsFinset (UpperNuTamari ν ν_bad) 1).card = 5 ∧
    (Order.linearIntervalsFinset (UpperNuTamari ν ν_bad) 2).card = 1 ∧
    (∃ u₀ u₁ : UpperNuTamari ν ν_bad, u₀ ≠ u₁ ∧
      (∀ z : UpperNuTamari ν ν_bad, z ≤ u₀ → z = u₀) ∧
      (∀ z : UpperNuTamari ν ν_bad, z ≤ u₁ → z = u₁)) := by
  refine ⟨fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pentagonOrderIso.card_linearIntervals_eq 0]; decide
  · rw [← pentagonOrderIso.card_linearIntervals_eq 1]; decide
  · rw [← pentagonOrderIso.card_linearIntervals_eq 2]; decide
  · rw [← wrongUpperOrderIso.card_linearIntervals_eq 0]; decide
  · rw [← wrongUpperOrderIso.card_linearIntervals_eq 1]; decide
  · rw [← wrongUpperOrderIso.card_linearIntervals_eq 2]; decide
  · refine ⟨wrongUpperOrderIso ⟨0⟩, wrongUpperOrderIso ⟨2⟩,
      fun h ↦ by have := wrongUpperOrderIso.injective h; exact absurd this (by decide),
      fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hle : wrongUpperOrderIso.symm z ≤ ⟨0⟩ :=
        wrongUpperOrderIso.le_iff_le.mp (by simpa using hz)
      have heq : wrongUpperOrderIso.symm z = ⟨0⟩ := by
        rcases h : wrongUpperOrderIso.symm z with ⟨k⟩
        rw [h] at hle; congr 1; revert hle; fin_cases k <;> decide
      simpa using congrArg wrongUpperOrderIso heq
    · have hle : wrongUpperOrderIso.symm z ≤ ⟨2⟩ :=
        wrongUpperOrderIso.le_iff_le.mp (by simpa using hz)
      have heq : wrongUpperOrderIso.symm z = ⟨2⟩ := by
        rcases h : wrongUpperOrderIso.symm z with ⟨k⟩
        rw [h] at hle; congr 1; revert hle; fin_cases k <;> decide
      simpa using congrArg wrongUpperOrderIso heq

/-- Counterexample to the reversed-endpoint notation `[T, T - L]` in Proposition 6.6 Item 2
(, `alt-nu-tamari.tex:1605`): for every $(\delta, \nu)$-tree `T` and
vertical $L$-configuration `L : WeightVerticalL T ℓ` (where `1 ≤ ℓ`), `T` is not below `T - L`,
the reversed interval `Set.Icc ⟨T⟩ ⟨subWeightVerticalL T L⟩` is empty, and
`¬ IsWeightNuTreeRightInterval ⟨T⟩ ⟨subWeightVerticalL T L⟩ ℓ`; moreover, this situation is
non-vacuous, as witnessed on $\nu = (1, 1)$, $\delta = (1)$, $\ell = 1$. -/
theorem prop_rightintervals_reversed_endpoints_counterexample :
    (∀ {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
      (T : WeightNuTree ν w hw) {ℓ : ℕ} (L : WeightVerticalL T ℓ),
      ¬ ((⟨T⟩ : WeightNuTreeTamari ν w hw) ≤ ⟨subWeightVerticalL T L⟩) ∧
      Set.Icc (⟨T⟩ : WeightNuTreeTamari ν w hw) ⟨subWeightVerticalL T L⟩ = ∅ ∧
      ¬ IsWeightNuTreeRightInterval (⟨T⟩ : WeightNuTreeTamari ν w hw)
          ⟨subWeightVerticalL T L⟩ ℓ) ∧
    (∃ (hw : IsIncrementVec (![1, 1] : Fin 2 → ℕ) ![1])
      (T : WeightNuTree (![1, 1] : Fin 2 → ℕ) ![1] hw) (L : WeightVerticalL T 1),
      IsWeightNuTreeRightInterval (⟨subWeightVerticalL T L⟩ :
          WeightNuTreeTamari (![1, 1] : Fin 2 → ℕ) ![1] hw) ⟨T⟩ 1 ∧
      Set.Icc (⟨T⟩ : WeightNuTreeTamari (![1, 1] : Fin 2 → ℕ) ![1] hw)
          ⟨subWeightVerticalL T L⟩ = ∅ ∧
      ¬ IsWeightNuTreeRightInterval (⟨T⟩ : WeightNuTreeTamari (![1, 1] : Fin 2 → ℕ) ![1] hw)
          ⟨subWeightVerticalL T L⟩ 1) := by
  have hgen : ∀ {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
      (T : WeightNuTree ν w hw) {ℓ : ℕ} (L : WeightVerticalL T ℓ),
      ¬ ((⟨T⟩ : WeightNuTreeTamari ν w hw) ≤ ⟨subWeightVerticalL T L⟩) ∧
      Set.Icc (⟨T⟩ : WeightNuTreeTamari ν w hw) ⟨subWeightVerticalL T L⟩ = ∅ ∧
      ¬ IsWeightNuTreeRightInterval (⟨T⟩ : WeightNuTreeTamari ν w hw)
          ⟨subWeightVerticalL T L⟩ ℓ := by
    intro n ν w hw T ℓ L
    have hR : IsWeightNuTreeRightInterval (⟨subWeightVerticalL T L⟩ : WeightNuTreeTamari ν w hw)
        ⟨T⟩ ℓ := (weightNuTree_isRightInterval_iff_verticalL _ _ ℓ).mpr ⟨L, rfl⟩
    have hlin := hR.isLinearInterval
    have hnotle : ¬ ((⟨T⟩ : WeightNuTreeTamari ν w hw) ≤ ⟨subWeightVerticalL T L⟩) := by
      intro hle'
      have heq : (⟨subWeightVerticalL T L⟩ : WeightNuTreeTamari ν w hw) = ⟨T⟩ :=
        le_antisymm hlin.le hle'
      have hcard := hlin.natCard_Icc
      rw [heq, Set.Icc_self, Nat.card_eq_fintype_card, Set.card_singleton] at hcard
      have := L.pos; omega
    exact ⟨hnotle, Set.Icc_eq_empty hnotle, fun h ↦ hnotle h.isLinearInterval.le⟩
  refine ⟨hgen, ?_⟩
  let ν : Fin 2 → ℕ := ![1, 1]
  let w : Fin 1 → ℕ := ![1]
  have hw : IsIncrementVec ν w := fun i ↦ by fin_cases i; decide
  let μ₀ : NuPath ν := ⟨![1, 1],
    fun j ↦ by fin_cases j <;> (simp only [ν, TauCeti.prefixSum_def]; decide), by decide⟩
  let μ₁ : NuPath ν := weightRotate w hw μ₀ 0 (by decide)
  have hcov : (⟨μ₀⟩ : WeightTamari ν w hw) ⋖ ⟨μ₁⟩ :=
    WeightTamari.covBy_of_weightRotationStep ⟨0, by dsimp only [μ₀]; decide, rfl⟩
  have hcovT : (⟨WeightNuTree.rightFlush hw μ₀⟩ : WeightNuTreeTamari ν w hw) ⋖
      ⟨WeightNuTree.rightFlush hw μ₁⟩ :=
    WeightNuTreeTamari.covBy_iff.mpr
      ((WeightNuTree.rotationStep_rightFlush_iff hw).mp (WeightTamari.covBy_iff.mp hcov))
  have hR : IsWeightNuTreeRightInterval
      (⟨WeightNuTree.rightFlush hw μ₀⟩ : WeightNuTreeTamari ν w hw)
      ⟨WeightNuTree.rightFlush hw μ₁⟩ 1 :=
    covBy_iff_isWeightNuTreeRightInterval_one.mp hcovT
  obtain ⟨L, hL⟩ := (weightNuTree_isRightInterval_iff_verticalL _ _ 1).mp hR
  refine ⟨hw, WeightNuTree.rightFlush hw μ₁, L, ?_, (hgen _ L).2.1, (hgen _ L).2.2⟩
  exact (weightNuTree_isRightInterval_iff_verticalL _ _ 1).mpr ⟨L, rfl⟩

end BenchmarksAndErrata

end Papers.arxiv_2305_02250
