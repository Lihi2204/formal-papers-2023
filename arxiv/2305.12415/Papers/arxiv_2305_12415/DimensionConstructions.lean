module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedran Krčadinac, Mario Osvin Pavčević,
   Kristijan Tabak, "Three-dimensional Hadamard matrices of Paley type", arXiv:2305.12415,
   https://arxiv.org/abs/2305.12415v2, DOI: https://doi.org/10.1016/j.ffa.2023.102306. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.Equivalence
public import PaperLib.Combinatorics.HadamardMatrix.HigherDim

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Product and Dimension-Stepping Constructions for Higher-Dimensional Hadamard Matrices

This module formalizes the introductory definitions, product and dimension-stepping constructions,
and propriety dichotomies from Section 1 of Vedran Krčadinac, Mario Osvin Pavčević, and Kristijan
Tabak, *Three-dimensional Hadamard matrices of Paley type* (`arXiv:2305.12415v2`):

- **Proper `n`-dimensional Hadamard characterization**: for `2 ≤ n`, an `n`-dimensional array `H`
  is a proper Hadamard array if and only if every `2`-dimensional layer along distinct coordinates
  `j₁ ≠ j₂` is a Hadamard matrix
  (`Papers.arxiv_2305_12415.isProperHadamardArray_iff_forall_twoDimLayer_isHadamard`).
- **Yang's product construction and proper existence equivalence**:
  `Papers.arxiv_2305_12415.yangProductArray` builds an `n`-dimensional array
  `H(x_0, ..., x_{n-1}) = ∏_{j < k} h(x_j, x_k)` from a `2`-dimensional matrix `h`. Every
  `2`-dimensional layer with `j₁ < j₂` is Hadamard equivalent to `h`
  (`Papers.arxiv_2305_12415.twoDimLayer_yangProductArray_isHadamardEquiv`), yielding proper
  `n`-dimensional Hadamard arrays for `2 ≤ n`
  (`Papers.arxiv_2305_12415.isProperHadamardArray_yangProductArray`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_yangProductArray_fin`) and equivalence of
  existence between proper `n`-dimensional Hadamard arrays and `2`-dimensional Hadamard matrices of
  the same order (`Papers.arxiv_2305_12415.exists_isProperHadamardArray_iff`,
  `Papers.arxiv_2305_12415.exists_isProperHadamardArray_fin_iff`).
- **Dimension-stepping construction (`n → n + 1`)**: `Papers.arxiv_2305_12415.hadamardDimStep`
  and `Papers.arxiv_2305_12415.hadamardDimStepSucc` lift an `n`-dimensional Hadamard array `h`
  over any finite group `G` (and in particular `Fin v` with addition modulo `v`) to an
  `(n + 1)`-dimensional Hadamard array `H(x_0, ..., x_n) = h(x_0, ..., x_{n-2}, x_{n-1} + x_n)`
  (`Papers.arxiv_2305_12415.isHadamardArray_hadamardDimStep`,
  `Papers.arxiv_2305_12415.isHadamardArray_hadamardDimStep_fin`), with inductive lifting across
  all dimensions `n ≥ n₀ ≥ 1` (`Papers.arxiv_2305_12415.exists_isHadamardArray_of_le`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_of_le`).
- **Non-preservation of propriety**: `Papers.arxiv_2305_12415.hadamardDimStep` need not preserve
  propriety even when `h` is proper
  (`Papers.arxiv_2305_12415.not_isProperHadamardArray_hadamardDimStep_of_const_row`), instantiated
  explicitly at orders `2` and `4`
  (`Papers.arxiv_2305_12415.exists_proper_not_proper_hadamardDimStep_fin_two`,
  `Papers.arxiv_2305_12415.exists_proper_not_proper_hadamardDimStep_fin_four`).

## Main declarations

- `Papers.arxiv_2305_12415.isProperHadamardArray_iff_forall_twoDimLayer_isHadamard`
- `Papers.arxiv_2305_12415.yangProductArray`,
  `Papers.arxiv_2305_12415.twoDimLayer_yangProductArray_isHadamardEquiv`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_yangProductArray`,
  `Papers.arxiv_2305_12415.isHadamardArray_yangProductArray`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_yangProductArray_fin`,
  `Papers.arxiv_2305_12415.exists_isProperHadamardArray_iff`,
  `Papers.arxiv_2305_12415.exists_isProperHadamardArray_fin_iff`
- `Papers.arxiv_2305_12415.hadamardDimStep`, `Papers.arxiv_2305_12415.hadamardDimStepSucc`,
  `Papers.arxiv_2305_12415.hadamardDimStep_fin_apply_mod`,
  `Papers.arxiv_2305_12415.isHadamardArray_hadamardDimStep`,
  `Papers.arxiv_2305_12415.isHadamardArray_hadamardDimStep_fin`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_of_le`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_of_le`
- `Papers.arxiv_2305_12415.not_isProperHadamardArray_hadamardDimStep_of_const_row`,
  `Papers.arxiv_2305_12415.exists_proper_not_proper_hadamardDimStep_fin_two`,
  `Papers.arxiv_2305_12415.exists_proper_not_proper_hadamardDimStep_fin_four`

## Source correspondence

`main.tex` (`arXiv:2305.12415v2`), Section 1 (`lines 66–115`):

- Proper `n`-dimensional Hadamard matrices (`lines 78–80`):
  `Papers.arxiv_2305_12415.isProperHadamardArray_iff_forall_twoDimLayer_isHadamard`.
- Yang's proper existence equivalence (`lines 89–90`) and Product Construction (`lines 92–96`):
  `Papers.arxiv_2305_12415.yangProductArray`,
  `Papers.arxiv_2305_12415.twoDimLayer_yangProductArray_isHadamardEquiv`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_yangProductArray`,
  `Papers.arxiv_2305_12415.isHadamardArray_yangProductArray`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_yangProductArray_fin`,
  `Papers.arxiv_2305_12415.exists_isProperHadamardArray_iff`,
  `Papers.arxiv_2305_12415.exists_isProperHadamardArray_fin_iff`.
- Dimension-stepping theorem (, `lines 106–111`):
  `Papers.arxiv_2305_12415.hadamardDimStep`, `Papers.arxiv_2305_12415.hadamardDimStepSucc`,
  `Papers.arxiv_2305_12415.hadamardDimStepSucc_eq_hadamardDimStep`,
  `Papers.arxiv_2305_12415.hadamardDimStepSucc_snoc_apply`,
  `Papers.arxiv_2305_12415.hadamardDimStep_fin_apply_mod`,
  `Papers.arxiv_2305_12415.isHadamardArray_hadamardDimStep`,
  `Papers.arxiv_2305_12415.isHadamardArray_hadamardDimStep_fin`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_of_le`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_of_le`.
- Propriety non-preservation remark (`lines 113–114`):
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_hadamardDimStep_of_const_row`,
  `Papers.arxiv_2305_12415.exists_proper_not_proper_hadamardDimStep_fin_two`,
  `Papers.arxiv_2305_12415.exists_proper_not_proper_hadamardDimStep_fin_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12415

open Matrix
open scoped Kronecker

/-! ### Characterization of Proper Higher-Dimensional Hadamard Arrays -/

section ProperCharacterization

/-- Characterization of proper `n`-dimensional Hadamard arrays (`2 ≤ n`) by Hadamardness of all
`2`-dimensional layers along distinct coordinates `j₁ ≠ j₂`. -/
theorem isProperHadamardArray_iff_forall_twoDimLayer_isHadamard {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {H : (Fin n → ι) → ℤ} (hn : 2 ≤ n) :
    IsProperHadamardArray H ↔
      ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≠ j₂ → ∀ c : Fin n → ι, (twoDimLayer H j₁ j₂ c).IsHadamard :=
  ⟨fun hH _ _ hne c ↦ hH.twoDimLayer_isHadamard hne c,
    fun h2 ↦ isProperHadamardArray_of_twoDimLayer hn fun _ _ hlt c ↦ h2 hlt.ne c⟩

end ProperCharacterization

/-! ### Yang's Product Construction and Proper Existence Equivalence -/

section YangProduct

/-- Yang's product array constructed from a `2`-dimensional integer matrix `h` by multiplying
`h (x p.1) (x p.2)` over all ordered coordinate pairs `p.1 < p.2` in `Fin n`. -/
@[expose] def yangProductArray (n : ℕ) {ι : Type*} (h : Matrix ι ι ℤ) : (Fin n → ι) → ℤ :=
  fun x ↦ ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), h (x p.1) (x p.2)

/-- Definitional unfolding of `Papers.arxiv_2305_12415.yangProductArray`. -/
theorem yangProductArray_def (n : ℕ) {ι : Type*} (h : Matrix ι ι ℤ) :
    yangProductArray n h =
      fun x ↦ ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), h (x p.1) (x p.2) :=
  rfl

@[simp, grind =]
theorem yangProductArray_apply (n : ℕ) {ι : Type*} (h : Matrix ι ι ℤ) (x : Fin n → ι) :
    yangProductArray n h x =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), h (x p.1) (x p.2) :=
  rfl

/-- Every `2`-dimensional layer along `j₁ < j₂` of
`Papers.arxiv_2305_12415.yangProductArray n h` is Hadamard equivalent to `h` whenever every entry
of `h` belongs to `unitary ℤ`. -/
theorem twoDimLayer_yangProductArray_isHadamardEquiv {n : ℕ} {ι : Type*}
    {h : Matrix ι ι ℤ} (hmem : ∀ a b : ι, h a b ∈ unitary ℤ)
    {j₁ j₂ : Fin n} (hlt : j₁ < j₂) (c : Fin n → ι) :
    (twoDimLayer (yangProductArray n h) j₁ j₂ c).IsHadamardEquiv h := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hmemS : (j₁, j₂) ∈ S := by simp [S, hlt]
  let S' : Finset (Fin n × Fin n) := S.erase (j₁, j₂)
  let A₁ : Finset (Fin n × Fin n) := S'.filter (fun p ↦ p.1 = j₁ ∨ p.2 = j₁)
  let B₁ : Finset (Fin n × Fin n) := S'.filter (fun p ↦ ¬ (p.1 = j₁ ∨ p.2 = j₁))
  let u : ι → ℤ := fun x ↦ ∏ p ∈ A₁, h (Function.update c j₁ x p.1) (Function.update c j₁ x p.2)
  let w : ι → ℤ := fun y ↦ ∏ p ∈ B₁, h (Function.update c j₂ y p.1) (Function.update c j₂ y p.2)
  have hu : ∀ x : ι, u x ∈ unitary ℤ := fun _ ↦ prod_mem fun _ _ ↦ hmem _ _
  have hw : ∀ y : ι, w y ∈ unitary ℤ := fun _ ↦ prod_mem fun _ _ ↦ hmem _ _
  rw [isHadamardEquiv_trivialStar_iff]
  refine ⟨Equiv.refl ι, Equiv.refl ι, u, w, hu, hw, fun x y ↦ ?_⟩
  rw [twoDimLayer_apply, yangProductArray_apply]
  let d : Fin n → ι := Function.update (Function.update c j₁ x) j₂ y
  change (∏ p ∈ S, h (d p.1) (d p.2)) = u x * h x y * w y
  rw [← Finset.mul_prod_erase S (fun p ↦ h (d p.1) (d p.2)) hmemS]
  have hd_pair : h (d j₁) (d j₂) = h x y := by simp [d, hlt.ne]
  have hsplit : (∏ p ∈ S', h (d p.1) (d p.2)) =
      (∏ p ∈ A₁, h (d p.1) (d p.2)) * (∏ p ∈ B₁, h (d p.1) (d p.2)) :=
    (Finset.prod_filter_mul_prod_filter_not S' (fun p ↦ p.1 = j₁ ∨ p.2 = j₁)
      (fun p ↦ h (d p.1) (d p.2))).symm
  have hA₁ : (∏ p ∈ A₁, h (d p.1) (d p.2)) = u x := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp hp).1)).2
    have hp_ne : p ≠ (j₁, j₂) := Finset.ne_of_mem_erase (Finset.mem_filter.mp hp).1
    have hp_touch : p.1 = j₁ ∨ p.2 = j₁ := (Finset.mem_filter.mp hp).2
    have hp1_ne : p.1 ≠ j₂ := by
      rintro hp1
      rcases hp_touch with h1 | h2
      · exact hlt.ne (h1.symm.trans hp1)
      · exact (lt_asymm hlt (hp1 ▸ h2 ▸ hp_lt)).elim
    have hp2_ne : p.2 ≠ j₂ := by
      rintro hp2
      rcases hp_touch with h1 | h2
      · exact hp_ne (Prod.ext h1 hp2)
      · exact hlt.ne (h2.symm.trans hp2)
    simp [d, hp1_ne, hp2_ne]
  have hB₁ : (∏ p ∈ B₁, h (d p.1) (d p.2)) = w y := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_not : ¬ (p.1 = j₁ ∨ p.2 = j₁) := (Finset.mem_filter.mp hp).2
    have hd_not_j₁ : ∀ k : Fin n, k ≠ j₁ → d k = Function.update c j₂ y k := fun k hk ↦ by
      by_cases hk2 : k = j₂ <;> simp [d, hk, hk2]
    rw [hd_not_j₁ p.1 (fun h1 ↦ hp_not (Or.inl h1)),
      hd_not_j₁ p.2 (fun h2 ↦ hp_not (Or.inr h2))]
  rw [hd_pair, hsplit, hA₁, hB₁]
  ac_rfl

/-- For `2 ≤ n` and any `2`-dimensional Hadamard matrix `h` over `ℤ`, Yang's product array
`Papers.arxiv_2305_12415.yangProductArray n h` is a proper `n`-dimensional Hadamard array. -/
theorem isProperHadamardArray_yangProductArray {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ n) {h : Matrix ι ι ℤ} (hh : h.IsHadamard) :
    IsProperHadamardArray (yangProductArray n h) :=
  isProperHadamardArray_of_twoDimLayer hn fun _ _ hlt c ↦
    (twoDimLayer_yangProductArray_isHadamardEquiv hh.apply_mem hlt c).isHadamard hh

/-- For `2 ≤ n` and any `2`-dimensional Hadamard matrix `h` over `ℤ`, Yang's product array
`Papers.arxiv_2305_12415.yangProductArray n h` is an `n`-dimensional Hadamard array. -/
theorem isHadamardArray_yangProductArray {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ n) {h : Matrix ι ι ℤ} (hh : h.IsHadamard) :
    IsHadamardArray (yangProductArray n h) :=
  (isProperHadamardArray_yangProductArray hn hh).isHadamardArray

/-- Specialization of Yang's product construction to `Fin v`-indexed Hadamard matrices of order
`v`. -/
theorem isProperHadamardArray_yangProductArray_fin {n v : ℕ} (hn : 2 ≤ n)
    {h : Matrix (Fin v) (Fin v) ℤ} (hh : h.IsHadamard) :
    IsProperHadamardArray (yangProductArray n h) :=
  isProperHadamardArray_yangProductArray hn hh

/-- Yang's proper existence equivalence: on a nonempty finite index type `ι` and dimension `2 ≤ n`,
a proper `n`-dimensional Hadamard array exists if and only if a `2`-dimensional Hadamard matrix
exists of the same order. -/
theorem exists_isProperHadamardArray_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hn : 2 ≤ n) :
    (∃ H : (Fin n → ι) → ℤ, IsProperHadamardArray H) ↔
      (∃ h : Matrix ι ι ℤ, h.IsHadamard) := by
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨a⟩ := ‹Nonempty ι›
    let j₁ : Fin n := ⟨0, by omega⟩
    let j₂ : Fin n := ⟨1, by omega⟩
    have hne : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
    exact ⟨twoDimLayer H j₁ j₂ (fun _ ↦ a), hH.twoDimLayer_isHadamard hne (fun _ ↦ a)⟩
  · rintro ⟨h, hh⟩
    exact ⟨yangProductArray n h, isProperHadamardArray_yangProductArray hn hh⟩

/-- Specialization of Yang's proper existence equivalence to positive integer orders `v` (`Fin v`).
-/
theorem exists_isProperHadamardArray_fin_iff {n v : ℕ} [NeZero v] (hn : 2 ≤ n) :
    (∃ H : (Fin n → Fin v) → ℤ, IsProperHadamardArray H) ↔
      (∃ h : Matrix (Fin v) (Fin v) ℤ, h.IsHadamard) :=
  exists_isProperHadamardArray_iff hn

end YangProduct

/-! ### Dimension-Stepping Construction (`n → n + 1`) -/

section DimensionStep

/-- Lift an `n`-dimensional array `h` over an additive type `G` to an `(n + 1)`-dimensional array
by adding the last two coordinates:
`H(x_0, ..., x_n) = h(x_0, ..., x_{n-2}, x_{n-1} + x_n)`. -/
@[expose] def hadamardDimStep {n : ℕ} {G : Type*} [Add G] (h : (Fin n → G) → ℤ) :
    (Fin (n + 1) → G) → ℤ :=
  fun x ↦ h (fun k : Fin n ↦
    if k.val + 1 < n then x ⟨k.val, by omega⟩
    else x ⟨k.val, by omega⟩ + x (Fin.last n))

/-- Definitional unfolding of `Papers.arxiv_2305_12415.hadamardDimStep`. -/
theorem hadamardDimStep_def {n : ℕ} {G : Type*} [Add G] (h : (Fin n → G) → ℤ) :
    hadamardDimStep h =
      fun x ↦ h (fun k : Fin n ↦
        if k.val + 1 < n then x ⟨k.val, by omega⟩
        else x ⟨k.val, by omega⟩ + x (Fin.last n)) :=
  rfl

@[simp, grind =]
theorem hadamardDimStep_apply {n : ℕ} {G : Type*} [Add G] (h : (Fin n → G) → ℤ)
    (x : Fin (n + 1) → G) :
    hadamardDimStep h x =
      h (fun k : Fin n ↦
        if k.val + 1 < n then x ⟨k.val, by omega⟩
        else x ⟨k.val, by omega⟩ + x (Fin.last n)) :=
  rfl

/-- Successor-indexed form `(m + 1) → (m + 2)` of the dimension-stepping construction. -/
@[expose] def hadamardDimStepSucc {m : ℕ} {G : Type*} [Add G] (h : (Fin (m + 1) → G) → ℤ) :
    (Fin (m + 2) → G) → ℤ :=
  fun x ↦ h (fun k : Fin (m + 1) ↦
    if k.val < m then x ⟨k.val, by omega⟩
    else x ⟨k.val, by omega⟩ + x (Fin.last (m + 1)))

/-- Definitional unfolding of `Papers.arxiv_2305_12415.hadamardDimStepSucc`. -/
theorem hadamardDimStepSucc_def {m : ℕ} {G : Type*} [Add G] (h : (Fin (m + 1) → G) → ℤ) :
    hadamardDimStepSucc h =
      fun x ↦ h (fun k : Fin (m + 1) ↦
        if k.val < m then x ⟨k.val, by omega⟩
        else x ⟨k.val, by omega⟩ + x (Fin.last (m + 1))) :=
  rfl

@[simp, grind =]
theorem hadamardDimStepSucc_apply {m : ℕ} {G : Type*} [Add G] (h : (Fin (m + 1) → G) → ℤ)
    (x : Fin (m + 2) → G) :
    hadamardDimStepSucc h x =
      h (fun k : Fin (m + 1) ↦
        if k.val < m then x ⟨k.val, by omega⟩
        else x ⟨k.val, by omega⟩ + x (Fin.last (m + 1))) :=
  rfl

/-- `Papers.arxiv_2305_12415.hadamardDimStepSucc` agrees with
`Papers.arxiv_2305_12415.hadamardDimStep` at dimension `n = m + 1`. -/
theorem hadamardDimStepSucc_eq_hadamardDimStep {m : ℕ} {G : Type*} [Add G]
    (h : (Fin (m + 1) → G) → ℤ) :
    hadamardDimStepSucc h = hadamardDimStep h := by
  ext x
  rw [hadamardDimStepSucc_apply, hadamardDimStep_apply]
  congr 1
  ext k
  have hk : (k.val < m) ↔ (k.val + 1 < m + 1) := by omega
  by_cases hlt : k.val < m
  · simp [hlt, hk.mp hlt]
  · simp [hlt, mt hk.mpr hlt]

/-- `Fin.snoc` / `Fin.init` representation of `Papers.arxiv_2305_12415.hadamardDimStepSucc`. -/
theorem hadamardDimStepSucc_snoc_apply {m : ℕ} {G : Type*} [Add G]
    (h : (Fin (m + 1) → G) → ℤ) (x : Fin (m + 2) → G) :
    hadamardDimStepSucc h x =
      h (Fin.snoc (Fin.init (Fin.init x))
        (x (Fin.castSucc (Fin.last m)) + x (Fin.last (m + 1)))) := by
  rw [hadamardDimStepSucc_apply]
  congr 1
  ext k
  refine Fin.lastCases ?_ (fun r ↦ ?_) k
  · simp only [Fin.val_last, lt_irrefl, ↓reduceIte, Fin.snoc_last]
    rfl
  · simp only [Fin.val_castSucc, r.isLt, ↓reduceIte, Fin.snoc_castSucc, Fin.init]
    rfl

/-- On `Fin v` (`[NeZero v]`), `Papers.arxiv_2305_12415.hadamardDimStep` adds the last two
coordinates modulo `v`. -/
theorem hadamardDimStep_fin_apply_mod {n v : ℕ} [NeZero v]
    (h : (Fin n → Fin v) → ℤ) (x : Fin (n + 1) → Fin v) :
    hadamardDimStep h x =
      h (fun k : Fin n ↦
        if k.val + 1 < n then x ⟨k.val, by omega⟩
        else ⟨((x ⟨k.val, by omega⟩).val + (x (Fin.last n)).val) % v,
          Nat.mod_lt _ (NeZero.pos v)⟩) :=
  rfl

private def complLastSuccEquiv {n : ℕ} {j : Fin (n + 1)} (hj : j.val = n) :
    {k : Fin (n + 1) // k ≠ j} ≃ Fin n where
  toFun r := ⟨r.1.val, by
    have hr : r.1.val ≠ n := fun heq ↦ r.2 (Fin.ext (heq.trans hj.symm))
    have hlt := r.1.isLt
    omega⟩
  invFun k := ⟨⟨k.val, by omega⟩, fun heq ↦ by
    have hval : k.val = j.val := congrArg Fin.val heq
    have hlt := k.isLt
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def complPenultEquiv {n : ℕ} (hn : 1 ≤ n) {j : Fin (n + 1)} (hj : j.val = n - 1) :
    {k : Fin (n + 1) // k ≠ j} ≃ Fin n where
  toFun r :=
    if hlt : r.1.val < n - 1 then ⟨r.1.val, by omega⟩ else ⟨n - 1, by omega⟩
  invFun k :=
    if hk : k.val < n - 1 then
      ⟨⟨k.val, by omega⟩, fun heq ↦ by
        have hval : k.val = j.val := congrArg Fin.val heq
        omega⟩
    else
      ⟨Fin.last n, fun heq ↦ by
        have hval : n = j.val := congrArg Fin.val heq
        omega⟩
  left_inv r := by
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    by_cases hr : r.1.val < n - 1
    · simp [hr]
    · have hr_ne : r.1.val ≠ n - 1 := fun heq ↦ r.2 (Fin.ext (heq.trans hj.symm))
      have hr_eq : r.1.val = n := by have := r.1.isLt; omega
      have hnot : ¬ (n < n - 1) := by omega
      simp [hnot, Fin.last, hr_eq]
  right_inv k := by
    apply Fin.ext
    dsimp only
    by_cases hk : k.val < n - 1
    · simp [hk]
    · have hk_eq : k.val = n - 1 := by have := k.isLt; omega
      have hnot : ¬ (n < n - 1) := by omega
      simp [hnot, Fin.last, hk_eq]

private def complLtSplitEquiv {n : ℕ} {G : Type*} {j : Fin (n + 1)} (hj : j.val + 1 < n) :
    G × ({k' : Fin n // k' ≠ ⟨j.val, by omega⟩} → G) ≃
      ({k : Fin (n + 1) // k ≠ j} → G) where
  toFun p r :=
    if hr : r.1.val < n then
      p.2 ⟨⟨r.1.val, hr⟩, fun heq ↦ r.2 (Fin.ext (by simpa using congrArg Fin.val heq))⟩
    else p.1
  invFun f :=
    (f ⟨Fin.last n, fun heq ↦ by
      have hval := congrArg Fin.val heq
      simp only [Fin.val_last] at hval
      omega⟩,
      fun k' ↦ f ⟨⟨k'.1.val, by omega⟩,
        fun heq ↦ k'.2 (Fin.ext (by simpa using congrArg Fin.val heq))⟩)
  left_inv := fun ⟨z, w⟩ ↦ by
    ext1
    · simp [Fin.last]
    · ext k'
      simp [k'.1.isLt]
  right_inv f := by
    ext ⟨k, hk⟩
    by_cases hlt : k.val < n
    · simp [hlt]
    · have hkeq : k = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hkeq
      simp [Fin.last]

private def shiftAtCoordEquiv {α G : Type*} [DecidableEq α] [AddGroup G] (m : α) (z : G) :
    (α → G) ≃ (α → G) where
  toFun w := Function.update w m (w m + z)
  invFun w := Function.update w m (w m - z)
  left_inv w := by ext r; by_cases hr : r = m <;> simp [hr]
  right_inv w := by ext r; by_cases hr : r = m <;> simp [hr]

/-- Lifting an `n`-dimensional Hadamard array (`1 ≤ n`) over a finite group `G` via
`Papers.arxiv_2305_12415.hadamardDimStep` produces an `(n + 1)`-dimensional Hadamard array of the
same order. -/
theorem isHadamardArray_hadamardDimStep {n : ℕ} {G : Type*} [AddGroup G] [Fintype G]
    (hn : 1 ≤ n) {h : (Fin n → G) → ℤ} (hh : IsHadamardArray h) :
    IsHadamardArray (hadamardDimStep h) := by
  rw [isHadamardArray_iff]
  refine ⟨fun x ↦ hh.apply_mem _, fun j a b hab ↦ ?_⟩
  let lastN : Fin n := ⟨n - 1, by omega⟩
  by_cases hj_lt : j.val + 1 < n
  · let j₀ : Fin n := ⟨j.val, by omega⟩
    have hlast_ne : lastN ≠ j₀ := by simp [lastN, j₀, Fin.ext_iff]; omega
    let m : {k' : Fin n // k' ≠ j₀} := ⟨lastN, hlast_ne⟩
    let E := complLtSplitEquiv (G := G) hj_lt
    rw [← E.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hstep : ∀ (c : G) (w : {k' : Fin n // k' ≠ j₀} → G),
        hadamardDimStep h (insertCoord j c (E (z, w))) =
          h (insertCoord j₀ c (shiftAtCoordEquiv m z w)) := fun c w ↦ by
      rw [hadamardDimStep_apply]
      congr 1
      ext k
      by_cases hk_lt : k.val + 1 < n
      · have hkm : ∀ (hk0 : k ≠ j₀), (⟨k, hk0⟩ : {k' : Fin n // k' ≠ j₀}) ≠ m := fun _ heq ↦ by
          have hval := congrArg (fun u : {k' : Fin n // k' ≠ j₀} ↦ u.1.val) heq
          simp only [m, lastN] at hval
          omega
        by_cases hkj : k = j₀
        · subst hkj
          have hk1 : (⟨j₀.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext rfl
          simp [hk_lt, hk1]
        · have hk1 : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ j := fun heq ↦
            hkj (Fin.ext (by simpa using congrArg Fin.val heq))
          have hk_n : k.val < n := k.isLt
          simp [hk_lt, hkj, hk1, E, complLtSplitEquiv, hk_n, shiftAtCoordEquiv, hkm hkj]
      · have hkeq : k = lastN := Fin.ext (by simp [lastN]; omega)
        subst hkeq
        have hk1 : (⟨lastN.val, by omega⟩ : Fin (n + 1)) ≠ j := by
          simp [lastN, Fin.ext_iff]; omega
        have hlast1 : Fin.last n ≠ j := by simp [Fin.last, Fin.ext_iff]; omega
        have hlast_n : lastN.val < n := lastN.isLt
        simp [hk_lt, hlast_ne, hk1, hlast1, E, complLtSplitEquiv, hlast_n,
          shiftAtCoordEquiv, m]
    simp_rw [hstep]
    rw [(shiftAtCoordEquiv m z).sum_comp
      (fun w' ↦ h (insertCoord j₀ a w') * h (insertCoord j₀ b w'))]
    exact hh.orthog_ne j₀ hab
  · by_cases hj_pen : j.val = n - 1
    · let eFin := complPenultEquiv hn hj_pen
      let E : G × ({k' : Fin n // k' ≠ lastN} → G) ≃ ({k : Fin (n + 1) // k ≠ j} → G) :=
        (insertCoordEquiv n G lastN).trans (Equiv.arrowCongr eFin.symm (Equiv.refl G))
      rw [← E.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hstep : ∀ (c : G) (w : {k' : Fin n // k' ≠ lastN} → G),
          hadamardDimStep h (insertCoord j c (E (z, w))) =
            h (insertCoord lastN (c + z) w) := fun c w ↦ by
        rw [hadamardDimStep_apply]
        congr 1
        ext k
        by_cases hk_lt : k.val + 1 < n
        · have hk_ne : k ≠ lastN := by simp [lastN, Fin.ext_iff]; omega
          have hk1 : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ j := by
            simp [Fin.ext_iff]; omega
          have heFin : eFin ⟨⟨k.val, by omega⟩, hk1⟩ = k := by
            apply Fin.ext
            simp [eFin, complPenultEquiv, show k.val < n - 1 by omega]
          simp [hk_lt, hk_ne, hk1, E, heFin]
        · have hkeq : k = lastN := Fin.ext (by simp [lastN]; omega)
          subst hkeq
          have hj_eq : (⟨lastN.val, by omega⟩ : Fin (n + 1)) = j :=
            Fin.ext (by simp [lastN, hj_pen])
          have hlast1 : Fin.last n ≠ j := by simp [Fin.last, Fin.ext_iff, hj_pen]; omega
          have heFin : eFin ⟨Fin.last n, hlast1⟩ = lastN := by
            apply Fin.ext
            have hnot : ¬ (n < n - 1) := by omega
            simp [eFin, complPenultEquiv, Fin.last, lastN, hnot]
          simp [hk_lt, hj_eq, hlast1, E, heFin]
      simp_rw [hstep]
      exact hh.orthog_ne lastN (fun heq ↦ hab (add_right_cancel heq))
    · have hj_last : j.val = n := by have := j.isLt; omega
      let eFin := complLastSuccEquiv hj_last
      let E : G × ({k' : Fin n // k' ≠ lastN} → G) ≃ ({k : Fin (n + 1) // k ≠ j} → G) :=
        (insertCoordEquiv n G lastN).trans (Equiv.arrowCongr eFin.symm (Equiv.refl G))
      rw [← E.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hstep : ∀ (c : G) (w : {k' : Fin n // k' ≠ lastN} → G),
          hadamardDimStep h (insertCoord j c (E (y, w))) =
            h (insertCoord lastN (y + c) w) := fun c w ↦ by
        rw [hadamardDimStep_apply]
        congr 1
        ext k
        by_cases hk_lt : k.val + 1 < n
        · have hk_ne : k ≠ lastN := by simp [lastN, Fin.ext_iff]; omega
          have hk1 : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ j := by
            simp [Fin.ext_iff, hj_last]; omega
          have heFin : eFin ⟨⟨k.val, by omega⟩, hk1⟩ = k := rfl
          simp [hk_lt, hk_ne, hk1, E, heFin]
        · have hkeq : k = lastN := Fin.ext (by simp [lastN]; omega)
          subst hkeq
          have hk1 : (⟨lastN.val, by omega⟩ : Fin (n + 1)) ≠ j := by
            simp [lastN, Fin.ext_iff, hj_last]; omega
          have hj_eq : Fin.last n = j := Fin.ext (by simp [Fin.last, hj_last])
          have heFin : eFin ⟨⟨lastN.val, by omega⟩, hk1⟩ = lastN := rfl
          simp [hk_lt, hk1, hj_eq, E, heFin]
      simp_rw [hstep]
      exact hh.orthog_ne lastN (fun heq ↦ hab (add_left_cancel heq))

/-- Specialization of `Papers.arxiv_2305_12415.isHadamardArray_hadamardDimStep` to `Fin v`
(`[NeZero v]`), where addition is taken modulo `v`. -/
theorem isHadamardArray_hadamardDimStep_fin {n v : ℕ} [NeZero v] (hn : 1 ≤ n)
    {h : (Fin n → Fin v) → ℤ} (hh : IsHadamardArray h) :
    IsHadamardArray (hadamardDimStep h) :=
  isHadamardArray_hadamardDimStep hn hh

/-- Iterative dimension-stepping: if an `n₀`-dimensional Hadamard array exists over a finite group
`G` with `1 ≤ n₀`, then an `n`-dimensional Hadamard array over `G` exists for every `n ≥ n₀`. -/
theorem exists_isHadamardArray_of_le {n₀ n : ℕ} {G : Type*} [AddGroup G] [Fintype G]
    (hn₀ : 1 ≤ n₀) (hle : n₀ ≤ n)
    (h : ∃ H₀ : (Fin n₀ → G) → ℤ, IsHadamardArray H₀) :
    ∃ H : (Fin n → G) → ℤ, IsHadamardArray H := by
  induction n, hle using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    rcases ih with ⟨H, hH⟩
    exact ⟨hadamardDimStep H, isHadamardArray_hadamardDimStep (hn₀.trans hm) hH⟩

/-- Specialization of iterative dimension-stepping to `Fin v` (`[NeZero v]`). -/
theorem exists_isHadamardArray_fin_of_le {n₀ n v : ℕ} [NeZero v] (hn₀ : 1 ≤ n₀) (hle : n₀ ≤ n)
    (h : ∃ H₀ : (Fin n₀ → Fin v) → ℤ, IsHadamardArray H₀) :
    ∃ H : (Fin n → Fin v) → ℤ, IsHadamardArray H :=
  exists_isHadamardArray_of_le hn₀ hle h

end DimensionStep

/-! ### Non-Preservation of Propriety under Dimension-Stepping -/

section NonProper

/-- If a proper `2`-dimensional Hadamard array `h` over a nontrivial finite group `G` possesses a
constant row, then `Papers.arxiv_2305_12415.hadamardDimStep h` is a `3`-dimensional Hadamard
array that is not proper. -/
theorem not_isProperHadamardArray_hadamardDimStep_of_const_row {G : Type*} [AddGroup G]
    [Fintype G] [DecidableEq G] (hcard : 1 < Fintype.card G) {h : (Fin 2 → G) → ℤ}
    (hh : IsProperHadamardArray h) {c : ℤ} (hrow : ∃ r : G, ∀ y : G, h ![r, y] = c) :
    IsHadamardArray (hadamardDimStep h) ∧ ¬ IsProperHadamardArray (hadamardDimStep h) := by
  refine ⟨isHadamardArray_hadamardDimStep (by decide) hh.isHadamardArray, fun hprop ↦ ?_⟩
  rcases hrow with ⟨r, hr⟩
  have : Nonempty G := ⟨r⟩
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  let M : Matrix G G ℤ := twoDimLayer (hadamardDimStep h) 1 2 ![r, 0, 0]
  have hlayerHad : M.IsHadamard :=
    hprop.twoDimLayer_isHadamard (by decide) ![r, 0, 0]
  have hconst : ∀ x y : G, M x y = c := fun x y ↦ by
    dsimp only [M]
    rw [twoDimLayer_fin_three_12, hadamardDimStep_apply]
    dsimp only [Matrix.cons_val_zero]
    have hvec : (fun k : Fin 2 ↦
        if k.val + 1 < 2 then (![r, x, y] : Fin 3 → G) ⟨k.val, by omega⟩
        else (![r, x, y] : Fin 3 → G) ⟨k.val, by omega⟩ + (![r, x, y] : Fin 3 → G) (Fin.last 2)) =
        ![r, x + y] := by
      ext k; fin_cases k <;> rfl
    rw [hvec]
    exact hr (x + y)
  have hcc : c * c = 1 := by
    rw [← hr 0]
    exact hh.isHadamardArray.apply_mul_self ![r, 0]
  have horth : ∑ y : G, M a y * M b y = 0 := by
    have hm := congr($hlayerHad.mul_conjTranspose a b)
    rw [Matrix.mul_apply] at hm
    simpa [hab] using hm
  simp_rw [hconst, hcc] at horth
  simp at horth

/-- Concrete order-`2` propriety counterexample on `Fin 2`: lifting the `2 × 2` Sylvester Hadamard
array via `Papers.arxiv_2305_12415.hadamardDimStep` yields an improper `3`-dimensional Hadamard
array. -/
theorem exists_proper_not_proper_hadamardDimStep_fin_two :
    ∃ h : (Fin 2 → Fin 2) → ℤ,
      IsProperHadamardArray h ∧
        IsHadamardArray (hadamardDimStep h) ∧
        ¬ IsProperHadamardArray (hadamardDimStep h) := by
  let h : (Fin 2 → Fin 2) → ℤ := fun x ↦ sylvesterTwoInt (x 0) (x 1)
  have hh : IsProperHadamardArray h :=
    isProperHadamardArray_fin_two_iff.mpr isHadamard_sylvesterTwoInt
  have hrow : ∃ r : Fin 2, ∀ y : Fin 2, h ![r, y] = 1 :=
    ⟨0, fun y ↦ by simp [h, sylvesterTwoInt_apply]⟩
  exact ⟨h, hh, not_isProperHadamardArray_hadamardDimStep_of_const_row (by simp) hh hrow⟩

/-- Concrete order-`4` propriety counterexample on `Fin 4`: lifting the `4 × 4` Sylvester Kronecker
Hadamard array via `Papers.arxiv_2305_12415.hadamardDimStep` yields an improper `3`-dimensional
Hadamard array. -/
theorem exists_proper_not_proper_hadamardDimStep_fin_four :
    ∃ h : (Fin 2 → Fin 4) → ℤ,
      IsProperHadamardArray h ∧
        IsHadamardArray (hadamardDimStep h) ∧
        ¬ IsProperHadamardArray (hadamardDimStep h) := by
  let e₄ : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let A₄ : Matrix (Fin 4) (Fin 4) ℤ := (sylvesterTwoInt ⊗ₖ sylvesterTwoInt).reindex e₄ e₄
  have hA₄ : A₄.IsHadamard :=
    (isHadamard_sylvesterTwoInt.kronecker isHadamard_sylvesterTwoInt).reindex e₄ e₄
  let h : (Fin 2 → Fin 4) → ℤ := fun x ↦ A₄ (x 0) (x 1)
  have hh : IsProperHadamardArray h := isProperHadamardArray_fin_two_iff.mpr hA₄
  have hrow : ∃ r : Fin 4, ∀ y : Fin 4, h ![r, y] = 1 := by
    refine ⟨0, fun y ↦ ?_⟩
    have h0 : e₄.symm 0 = (0, 0) := by decide
    simp [h, A₄, h0, sylvesterTwoInt_apply]
  exact ⟨h, hh, not_isProperHadamardArray_hadamardDimStep_of_const_row (by simp) hh hrow⟩

end NonProper

end Papers.arxiv_2305_12415
