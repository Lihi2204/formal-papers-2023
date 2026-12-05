module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer,
"Freezing and Cold Sets for Digital Cones and Suspensions", arXiv:2304.07365 (v4),
https://arxiv.org/abs/2304.07365v4 (arXiv math.GT, 2026-07-20).
Original paper copyright (c) 2023-2026 Laurence Boxer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Papers.arxiv_2304_07365.RectangleAndPyramidColdSets

/-!
# Freezing Sets and Minimality Refutations for Digital Pyramid Suspensions

This module formalizes Section 5 (lines 1291–1408) of Laurence Boxer, *"Freezing and Cold Sets for
Digital Cones and Suspensions"* (`mainJuly20.tex`,
`arXiv:2304.07365v4`), directly on `Fin 3 → ℤ` (`ℤ³`) with $26$-adjacency
`SimpleGraph.digitalGridGraph 3 3`:

1. **Reflected pyramids, suspensions, and connectedness**:
   `Papers.arxiv_2304_07365.digitalPyramidReflected` ($P_n'$),
   `Papers.arxiv_2304_07365.digitalSolidPyramidReflected` ($Q_n'$),
   `Papers.arxiv_2304_07365.digitalPyramidSuspension` ($H_n = P_n \cup P_n'$), and
   `Papers.arxiv_2304_07365.digitalSolidPyramidSuspension` ($K_n = Q_n \cup Q_n'$), together with
   vertical reflection graph isomorphisms
   `Papers.arxiv_2304_07365.digitalPyramidReflectedIso` and
   `Papers.arxiv_2304_07365.digitalSolidPyramidReflectedIso`, and standing connectedness
   witnesses `Papers.arxiv_2304_07365.connected_digitalPyramidSuspension` and
   `Papers.arxiv_2304_07365.connected_digitalSolidPyramidSuspension`.
2. **Surface pyramid suspensions $(H_n, c_3)$ (`Theorem 5.1`)**:
   - freezing of `{U, L} ∪ T_n`
     (`Papers.arxiv_2304_07365.isFreezingSet_digitalPyramidSuspension`),
   - strict-subset freezing of `({U, L} ∪ T_n) \ {(0, -n, 0)}` for `1 ≤ n`
     (`Papers.arxiv_2304_07365.isFreezingSet_digitalPyramidSuspension_sdiff_midpoint`), and
   - formal refutations of the minimality claim of `Theorem 5.1`
     (`Papers.arxiv_2304_07365.not_isMinimalFreezingSet_digitalPyramidSuspension`,
     `Papers.arxiv_2304_07365.not_thm5_1_minimalFreezingSet_digitalPyramidSuspension`).
3. **Solid pyramid suspensions $(K_n, c_3)$ (eq. `(5.2)`, `Theorem 5.2`)**:
   - necessity of `{U, L} ∪ T_n` in every freezing set for `K_n` when `1 ≤ n`
     (`poles_union_pyramidSlice_subset_of_isFreezingSet_digitalSolidPyramidSuspension`),
   - repaired unique minimal freezing set `{U, L} ∪ T_n` for `K_n`
     (`Papers.arxiv_2304_07365.isFreezingSet_digitalSolidPyramidSuspension`,
     `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalSolidPyramidSuspension`,
     `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalSolidPyramidSuspension`), and
   - true freezing claim and formal minimality refutations of `Theorem 5.2` for `{U, L} ∪ W_n`
     (`isFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension`,
     `not_isMinimalFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension`,
     `Papers.arxiv_2304_07365.not_thm5_2_minimalFreezingSet_digitalSolidPyramidSuspension`).
4. **Cold sets for pyramid suspensions (`Remark 5.3`, lines 1395–1408)**:
   - `1`-coldness of `{U, L} ∪ (T_n \ A)` for `(H_n, c_3)` whenever `A ⊆ T_n'`
     (`isSColdSet_poles_union_pyramidSlice_sdiff_digitalPyramidSuspension`), and
   - `1`-coldness of `{U, L} ∪ (W_n \ A)` for `(K_n, c_3)` whenever `A ⊆ T_n'`
     (`isSColdSet_poles_union_solidPyramidSlice_sdiff_digitalSolidPyramidSuspension`).
5. **Concrete witnesses**: non-degenerate `n = 2` membership and non-freezing checks matching
   Figures 1–3 of `mainJuly20.tex`, plus `n = 0` sharpness for `1 ≤ n`.

## Main declarations

* **Suspensions, reflections, and connectedness**:
  `Papers.arxiv_2304_07365.digitalPyramidReflected`,
  `Papers.arxiv_2304_07365.digitalSolidPyramidReflected`,
  `Papers.arxiv_2304_07365.digitalPyramidSuspension`,
  `Papers.arxiv_2304_07365.digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.digitalPyramidReflectedIso`,
  `Papers.arxiv_2304_07365.digitalSolidPyramidReflectedIso`,
  `Papers.arxiv_2304_07365.connected_digitalPyramidSuspension`,
  `Papers.arxiv_2304_07365.connected_digitalSolidPyramidSuspension`.
* **Section 5 theorems and refutations**:
  `Papers.arxiv_2304_07365.isFreezingSet_digitalPyramidSuspension`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalPyramidSuspension_sdiff_midpoint`,
  `Papers.arxiv_2304_07365.not_isMinimalFreezingSet_digitalPyramidSuspension`,
  `Papers.arxiv_2304_07365.not_thm5_1_minimalFreezingSet_digitalPyramidSuspension`,
  `poles_union_pyramidSlice_subset_of_isFreezingSet_digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalSolidPyramidSuspension`,
  `isFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension`,
  `not_isMinimalFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.not_thm5_2_minimalFreezingSet_digitalSolidPyramidSuspension`,
  `isSColdSet_poles_union_pyramidSlice_sdiff_digitalPyramidSuspension`,
  `isSColdSet_poles_union_solidPyramidSlice_sdiff_digitalSolidPyramidSuspension`.
* **Witnesses**: `Papers.arxiv_2304_07365.pyramid_two_witness`,
  `Papers.arxiv_2304_07365.solidPyramid_two_witness`,
  `Papers.arxiv_2304_07365.suspension_two_witness`,
  `Papers.arxiv_2304_07365.isFreezingSet_empty_digitalPyramid_zero`,
  `Papers.arxiv_2304_07365.not_isFreezingSet_pyramidSlice_diff_corner_two`,
  `Papers.arxiv_2304_07365.not_isFreezingSet_solidPyramidSlice_two`,
  `Papers.arxiv_2304_07365.not_isFreezingSet_apex_union_pyramidSlice_suspension_two`.

## Source correspondence

Corresponds to Section 5 (lines 1291–1408) of `mainJuly20.tex`
(`arXiv:2304.07365v4`):
* Lines 1291–1320 ($P_n', Q_n', H_n, K_n, U, L$):
  `Papers.arxiv_2304_07365.digitalPyramidReflected`,
  `Papers.arxiv_2304_07365.digitalSolidPyramidReflected`,
  `Papers.arxiv_2304_07365.digitalPyramidSuspension`,
  `Papers.arxiv_2304_07365.digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.connected_digitalPyramidSuspension`,
  `Papers.arxiv_2304_07365.connected_digitalSolidPyramidSuspension`.
* `Theorem 5.1` (`\label{H_nFreeze}`, lines 1334–1364):
  `Papers.arxiv_2304_07365.isFreezingSet_digitalPyramidSuspension`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalPyramidSuspension_sdiff_midpoint`,
  `Papers.arxiv_2304_07365.not_isMinimalFreezingSet_digitalPyramidSuspension`,
  `Papers.arxiv_2304_07365.not_thm5_1_minimalFreezingSet_digitalPyramidSuspension`.
* eq. `(5.2)` (`\label{polesAndT_nInK_nFreezingSet}`, lines 1368–1382):
  `poles_union_pyramidSlice_subset_of_isFreezingSet_digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.isFreezingSet_digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.isMinimalFreezingSet_digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.eq_of_isMinimalFreezingSet_digitalSolidPyramidSuspension`.
* `Theorem 5.2` (`\label{minK_nFreezingSet}`, lines 1384–1393):
  `isFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension`,
  `not_isMinimalFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension`,
  `Papers.arxiv_2304_07365.not_thm5_2_minimalFreezingSet_digitalSolidPyramidSuspension`.
* `Remark 5.3` (lines 1395–1408):
  `isSColdSet_poles_union_pyramidSlice_sdiff_digitalPyramidSuspension`,
  `isSColdSet_poles_union_solidPyramidSlice_sdiff_digitalSolidPyramidSuspension`.

## Scope note

* **Positive-height hypothesis `1 ≤ n`**: Following the paper's convention `ℕ = {1, 2, ...}`,
  when `n = 0` we have `H_0 = K_0 = {(0, 0, 0)}`, whose unique minimal freezing set is `∅`,
  whereas `{U, L} ∪ T_0 = {U, L} ∪ W_0 = {(0, 0, 0)}`. Hence `1 ≤ n` is needed for necessity and
  uniqueness.
* **Equatorial displacement witness**: Contracting
  `y = (a, b, 0) ∈ T_n` horizontally inside `W_n` at height `z = 0` via
  `(a, b, 0) ↦ (shrinkCoord n a, shrinkCoord n b, 0)` remains in `W_n ⊆ K_n` and preserves
  `c_3`-adjacency with neighbors in both `Q_n` and `Q_n'`.
-/

public section

namespace Papers.arxiv_2304_07365

open SimpleGraph

/-! ### 1. Reflected Halves and Suspension-Like Images -/

section SuspensionDefinitions

/-- Reflected lower surface pyramid `P_n' = {(a, b, c) ∈ ℤ³ | (a, b, -c) ∈ P_n}`. -/
@[expose] def digitalPyramidReflected (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | gridPt (p 0) (p 1) (-p 2) ∈ digitalPyramid n}

lemma digitalPyramidReflected_def (n : ℕ) :
    digitalPyramidReflected n = {p | gridPt (p 0) (p 1) (-p 2) ∈ digitalPyramid n} := rfl

lemma mem_digitalPyramidReflected {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalPyramidReflected n ↔ gridPt (p 0) (p 1) (-p 2) ∈ digitalPyramid n :=
  Iff.rfl

/-- Coordinate characterization of `digitalPyramidReflected`. -/
theorem mem_digitalPyramidReflected_iff_coords {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalPyramidReflected n ↔
      -(n : ℤ) ≤ p 2 ∧ p 2 ≤ 0 ∧ max |p 0| |p 1| = (n : ℤ) + p 2 := by
  rw [mem_digitalPyramidReflected, mem_digitalPyramid_iff_coords]
  simp only [gridPt_zero, gridPt_one, gridPt_two]
  omega

/-- Reflected lower solid pyramid `Q_n' = {(a, b, c) ∈ ℤ³ | (a, b, -c) ∈ Q_n}`. -/
@[expose] def digitalSolidPyramidReflected (n : ℕ) : Set (Fin 3 → ℤ) :=
  {p | gridPt (p 0) (p 1) (-p 2) ∈ digitalSolidPyramid n}

lemma digitalSolidPyramidReflected_def (n : ℕ) :
    digitalSolidPyramidReflected n = {p | gridPt (p 0) (p 1) (-p 2) ∈ digitalSolidPyramid n} :=
  rfl

lemma mem_digitalSolidPyramidReflected {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalSolidPyramidReflected n ↔ gridPt (p 0) (p 1) (-p 2) ∈ digitalSolidPyramid n :=
  Iff.rfl

/-- Coordinate characterization of `digitalSolidPyramidReflected`. -/
theorem mem_digitalSolidPyramidReflected_iff_coords {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalSolidPyramidReflected n ↔
      -(n : ℤ) ≤ p 2 ∧ p 2 ≤ 0 ∧ |p 0| ≤ (n : ℤ) + p 2 ∧ |p 1| ≤ (n : ℤ) + p 2 := by
  rw [mem_digitalSolidPyramidReflected, mem_digitalSolidPyramid_iff_coords]
  simp only [gridPt_zero, gridPt_one, gridPt_two]
  omega

/-- Suspension-like surface digital image `H_n = P_n ∪ P_n'`. -/
@[expose] def digitalPyramidSuspension (n : ℕ) : Set (Fin 3 → ℤ) :=
  digitalPyramid n ∪ digitalPyramidReflected n

lemma digitalPyramidSuspension_def (n : ℕ) :
    digitalPyramidSuspension n = digitalPyramid n ∪ digitalPyramidReflected n := rfl

lemma mem_digitalPyramidSuspension {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalPyramidSuspension n ↔ p ∈ digitalPyramid n ∨ p ∈ digitalPyramidReflected n :=
  Iff.rfl

/-- Coordinate characterization of `digitalPyramidSuspension`. -/
theorem mem_digitalPyramidSuspension_iff_coords {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalPyramidSuspension n ↔ |p 2| ≤ (n : ℤ) ∧ max |p 0| |p 1| = (n : ℤ) - |p 2| := by
  rw [mem_digitalPyramidSuspension, mem_digitalPyramid_iff_coords,
    mem_digitalPyramidReflected_iff_coords, abs_le]
  by_cases hp2 : 0 ≤ p 2
  · rw [abs_of_nonneg hp2]
    constructor
    · rintro (⟨_, h2, h3⟩ | ⟨_, h2, h3⟩)
      · exact ⟨⟨by omega, h2⟩, h3⟩
      · have hpz : p 2 = 0 := by omega
        rw [hpz, sub_zero]
        rw [hpz, add_zero] at h3
        exact ⟨⟨by omega, by omega⟩, h3⟩
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact Or.inl ⟨hp2, h2, h3⟩
  · have hneg : p 2 < 0 := by omega
    rw [abs_of_neg hneg]
    constructor
    · rintro (⟨h1, _, _⟩ | ⟨h1, _, h3⟩)
      · omega
      · exact ⟨⟨h1, by omega⟩, by simpa [sub_neg_eq_add] using h3⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact Or.inr ⟨h1, hneg.le, by simpa [sub_neg_eq_add] using h3⟩

/-- Suspension-like solid digital image `K_n = Q_n ∪ Q_n'`. -/
@[expose] def digitalSolidPyramidSuspension (n : ℕ) : Set (Fin 3 → ℤ) :=
  digitalSolidPyramid n ∪ digitalSolidPyramidReflected n

lemma digitalSolidPyramidSuspension_def (n : ℕ) :
    digitalSolidPyramidSuspension n = digitalSolidPyramid n ∪ digitalSolidPyramidReflected n :=
  rfl

lemma mem_digitalSolidPyramidSuspension {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalSolidPyramidSuspension n ↔
      p ∈ digitalSolidPyramid n ∨ p ∈ digitalSolidPyramidReflected n :=
  Iff.rfl

/-- Coordinate characterization of `digitalSolidPyramidSuspension`. -/
theorem mem_digitalSolidPyramidSuspension_iff_coords {n : ℕ} {p : Fin 3 → ℤ} :
    p ∈ digitalSolidPyramidSuspension n ↔
      |p 2| ≤ (n : ℤ) ∧ |p 0| ≤ (n : ℤ) - |p 2| ∧ |p 1| ≤ (n : ℤ) - |p 2| := by
  rw [mem_digitalSolidPyramidSuspension, mem_digitalSolidPyramid_iff_coords,
    mem_digitalSolidPyramidReflected_iff_coords,
    show |p 2| ≤ (n : ℤ) ↔ -(n : ℤ) ≤ p 2 ∧ p 2 ≤ (n : ℤ) from abs_le]
  by_cases hp2 : 0 ≤ p 2
  · rw [abs_of_nonneg hp2]
    constructor
    · rintro (⟨_, h2, h3, h4⟩ | ⟨_, h2, h3, h4⟩)
      · exact ⟨⟨by omega, h2⟩, h3, h4⟩
      · have hpz : p 2 = 0 := by omega
        rw [hpz, sub_zero]
        rw [hpz, add_zero] at h3 h4
        exact ⟨⟨by omega, by omega⟩, h3, h4⟩
    · rintro ⟨⟨_, h2⟩, h3, h4⟩
      exact Or.inl ⟨hp2, h2, h3, h4⟩
  · have hneg : p 2 < 0 := by omega
    rw [abs_of_neg hneg]
    constructor
    · rintro (⟨h1, _, _⟩ | ⟨h1, _, h3, h4⟩)
      · omega
      · exact ⟨⟨h1, by omega⟩, by simpa [sub_neg_eq_add] using h3,
          by simpa [sub_neg_eq_add] using h4⟩
    · rintro ⟨⟨h1, _⟩, h3, h4⟩
      exact Or.inr ⟨h1, hneg.le, by simpa [sub_neg_eq_add] using h3,
        by simpa [sub_neg_eq_add] using h4⟩

lemma digitalPyramidSuspension_subset_digitalSolidPyramidSuspension (n : ℕ) :
    digitalPyramidSuspension n ⊆ digitalSolidPyramidSuspension n := by
  intro p hp
  rw [mem_digitalPyramidSuspension_iff_coords] at hp
  rw [mem_digitalSolidPyramidSuspension_iff_coords]
  exact ⟨hp.1, le_max_left _ _ |>.trans_eq hp.2, le_max_right _ _ |>.trans_eq hp.2⟩

lemma pyramidApex_mem_digitalPyramidSuspension (n : ℕ) :
    pyramidApex n ∈ digitalPyramidSuspension n :=
  Or.inl (pyramidApex_mem_digitalPyramid n)

lemma pyramidNadir_mem_digitalPyramidSuspension (n : ℕ) :
    pyramidNadir n ∈ digitalPyramidSuspension n := by
  simp [mem_digitalPyramidSuspension_iff_coords, pyramidNadir_def]

lemma pyramidApex_mem_digitalSolidPyramidSuspension (n : ℕ) :
    pyramidApex n ∈ digitalSolidPyramidSuspension n :=
  Or.inl (pyramidApex_mem_digitalSolidPyramid n)

lemma pyramidNadir_mem_digitalSolidPyramidSuspension (n : ℕ) :
    pyramidNadir n ∈ digitalSolidPyramidSuspension n :=
  digitalPyramidSuspension_subset_digitalSolidPyramidSuspension n
    (pyramidNadir_mem_digitalPyramidSuspension n)

/-- Invariance of `c₃`-adjacency in `ℤ³` under reflection across the `z = 0` plane. -/
lemma adj_gridPt_neg_two_iff (p₁ p₂ : Fin 3 → ℤ) :
    (digitalGridGraph 3 3).Adj (gridPt (p₁ 0) (p₁ 1) (-p₁ 2))
        (gridPt (p₂ 0) (p₂ 1) (-p₂ 2)) ↔
      (digitalGridGraph 3 3).Adj p₁ p₂ := by
  rw [digitalGridGraph_three_three_adj_iff, digitalGridGraph_three_three_adj_iff]
  simp only [gridPt_zero, gridPt_one, gridPt_two]
  constructor
  · rintro ⟨hne, h0, h1, h2⟩
    refine ⟨fun heq ↦ hne (by simp [heq]), h0, h1, ?_⟩
    rw [abs_le] at h2 ⊢; omega
  · rintro ⟨hne, h0, h1, h2⟩
    refine ⟨fun heq ↦ hne ?_, h0, h1, ?_⟩
    · have hz0 := congrFun heq 0; have hz1 := congrFun heq 1; have hz2 := congrFun heq 2
      simp only [gridPt_zero, gridPt_one, gridPt_two] at hz0 hz1 hz2
      rw [eq_gridPt p₁, eq_gridPt p₂]; congr 1
      omega
    · rw [abs_le] at h2 ⊢; omega

/-- Vertical reflection isomorphism `(a, b, c) ↦ (a, b, -c)` from `(P_n, c_3)` to `(P_n', c_3)`. -/
@[expose] def digitalPyramidReflectedIso (n : ℕ) :
    (digitalGridGraph 3 3).induce (digitalPyramid n) ≃g
      (digitalGridGraph 3 3).induce (digitalPyramidReflected n) where
  toFun p := ⟨gridPt (p.1 0) (p.1 1) (-p.1 2), by
    rw [mem_digitalPyramidReflected]; simp [← eq_gridPt, p.2]⟩
  invFun q := ⟨gridPt (q.1 0) (q.1 1) (-q.1 2), by
    have hq := q.2; rwa [mem_digitalPyramidReflected] at hq⟩
  left_inv p := Subtype.ext (by rw [eq_gridPt p.1]; simp)
  right_inv q := Subtype.ext (by rw [eq_gridPt q.1]; simp)
  map_rel_iff' {p₁ p₂} := adj_gridPt_neg_two_iff p₁.1 p₂.1

@[simp, grind =]
lemma digitalPyramidReflectedIso_apply (n : ℕ) (p : digitalPyramid n) :
    (digitalPyramidReflectedIso n p).1 = gridPt (p.1 0) (p.1 1) (-p.1 2) :=
  rfl

@[simp, grind =]
lemma digitalPyramidReflectedIso_symm_apply (n : ℕ) (q : digitalPyramidReflected n) :
    ((digitalPyramidReflectedIso n).symm q).1 = gridPt (q.1 0) (q.1 1) (-q.1 2) :=
  rfl

/-- Vertical reflection isomorphism `(a, b, c) ↦ (a, b, -c)` from `(Q_n, c_3)` to `(Q_n', c_3)`. -/
@[expose] def digitalSolidPyramidReflectedIso (n : ℕ) :
    (digitalGridGraph 3 3).induce (digitalSolidPyramid n) ≃g
      (digitalGridGraph 3 3).induce (digitalSolidPyramidReflected n) where
  toFun p := ⟨gridPt (p.1 0) (p.1 1) (-p.1 2), by
    rw [mem_digitalSolidPyramidReflected]; simp [← eq_gridPt, p.2]⟩
  invFun q := ⟨gridPt (q.1 0) (q.1 1) (-q.1 2), by
    have hq := q.2; rwa [mem_digitalSolidPyramidReflected] at hq⟩
  left_inv p := Subtype.ext (by rw [eq_gridPt p.1]; simp)
  right_inv q := Subtype.ext (by rw [eq_gridPt q.1]; simp)
  map_rel_iff' {p₁ p₂} := adj_gridPt_neg_two_iff p₁.1 p₂.1

@[simp, grind =]
lemma digitalSolidPyramidReflectedIso_apply (n : ℕ) (p : digitalSolidPyramid n) :
    (digitalSolidPyramidReflectedIso n p).1 = gridPt (p.1 0) (p.1 1) (-p.1 2) :=
  rfl

@[simp, grind =]
lemma digitalSolidPyramidReflectedIso_symm_apply (n : ℕ) (q : digitalSolidPyramidReflected n) :
    ((digitalSolidPyramidReflectedIso n).symm q).1 = gridPt (q.1 0) (q.1 1) (-q.1 2) :=
  rfl

end SuspensionDefinitions

/-! ### 2. Freezing and Minimal Freezing Theorems for $H_n$ and $K_n$ -/

section SuspensionTheorems

private lemma edist_suspension_pyramid_le_sub (n : ℕ) (x : digitalPyramidSuspension n)
    (hx : x.1 ∈ digitalPyramid n) :
    ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).edist
        x ⟨pyramidApex n, pyramidApex_mem_digitalPyramidSuspension n⟩ ≤
      ((n : ℤ) - x.1 2).toNat := by
  let ι : (digitalGridGraph 3 3).induce (digitalPyramid n) →g
      (digitalGridGraph 3 3).induce (digitalPyramidSuspension n) :=
    ⟨fun p ↦ ⟨p.1, Or.inl p.2⟩, fun hadj ↦ hadj⟩
  exact (ι.edist_le ⟨x.1, hx⟩ ⟨pyramidApex n, pyramidApex_mem_digitalPyramid n⟩).trans
    (edist_digitalPyramid_le_sub n ⟨x.1, hx⟩)

private lemma edist_solidSuspension_le_sub_apex (n : ℕ) (x : digitalSolidPyramidSuspension n) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist
        x ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩ ≤
      ((n : ℤ) - x.1 2).toNat := by
  let ι : (digitalGridGraph 3 3).induce (digitalSolidPyramid n) →g
      (digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n) :=
    ⟨fun p ↦ ⟨p.1, Or.inl p.2⟩, fun hadj ↦ hadj⟩
  by_cases hx : x.1 ∈ digitalSolidPyramid n
  · exact (ι.edist_le ⟨x.1, hx⟩ ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramid n⟩).trans
      (edist_digitalSolidPyramid_le_sub n ⟨x.1, hx⟩)
  · have hxm := x.2
    rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le] at hxm
    have hxneg : x.1 2 ≤ 0 := by
      rw [mem_digitalSolidPyramid_iff_coords] at hx
      by_contra! hpos
      exact hx ⟨hpos.le, by omega,
        hxm.2.1.trans (by rw [abs_of_nonneg hpos.le]),
        hxm.2.2.trans (by rw [abs_of_nonneg hpos.le])⟩
    have hup : ∀ m : ℕ, ∀ y : digitalSolidPyramidSuspension n, y.1 2 ≤ 0 →
        (-y.1 2).toNat = m →
        ∃ w : digitalSolidPyramidSuspension n, w.1 2 = 0 ∧
          ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist y w ≤ m := by
      intro m
      induction m with
      | zero =>
        intro y hy0 hm0
        exact ⟨y, by omega, by simp⟩
      | succ m ih =>
        intro y hy0 hm
        have hylt : y.1 2 < 0 := by omega
        have hym := y.2
        rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le] at hym
        rw [abs_of_neg hylt] at hym
        let y' : Fin 3 → ℤ := gridPt (y.1 0) (y.1 1) (y.1 2 + 1)
        have hy'm : y' ∈ digitalSolidPyramidSuspension n := by
          rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le]
          simp only [y', gridPt_zero, gridPt_one, gridPt_two]
          have ha : |y.1 2 + 1| = -(y.1 2 + 1) := abs_of_nonpos (by omega)
          rw [ha]
          exact ⟨⟨by omega, by omega⟩, hym.2.1.trans (by omega), hym.2.2.trans (by omega)⟩
        have hadj : ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).Adj
            y ⟨y', hy'm⟩ := by
          change (digitalGridGraph 3 3).Adj y.1 y'
          rw [digitalGridGraph_three_three_adj_iff]
          refine ⟨fun h ↦ by have h2 := congrFun h 2; simp [y'] at h2, ?_, ?_, ?_⟩ <;>
            simp [y']
        obtain ⟨w, hw0, hdw⟩ := ih ⟨y', hy'm⟩ (by simp [y']; omega) (by simp [y']; omega)
        refine ⟨w, hw0, ?_⟩
        calc ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist y w
            ≤ ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist y ⟨y', hy'm⟩ +
                ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist
                  ⟨y', hy'm⟩ w := SimpleGraph.edist_triangle
          _ ≤ 1 + (m : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hadj).le hdw
          _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]
    obtain ⟨w, hw0, hdw⟩ := hup (-x.1 2).toNat x hxneg rfl
    have hwQ : w.1 ∈ digitalSolidPyramid n := by
      have hwm := w.2
      rw [mem_digitalSolidPyramidSuspension_iff_coords, hw0, abs_zero, sub_zero] at hwm
      rw [mem_digitalSolidPyramid_iff_coords, hw0, sub_zero]
      exact ⟨le_rfl, Int.natCast_nonneg n, hwm.2.1, hwm.2.2⟩
    have hwU1 : ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist
        w ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩ ≤
        ((digitalGridGraph 3 3).induce (digitalSolidPyramid n)).edist
          ⟨w.1, hwQ⟩ ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramid n⟩ :=
      ι.edist_le ⟨w.1, hwQ⟩ ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramid n⟩
    have hwU2 := edist_digitalSolidPyramid_le_sub n ⟨w.1, hwQ⟩
    have hwU : ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist
        w ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩ ≤ n := by
      have hsub : ((n : ℤ) - w.1 2).toNat = n := by omega
      simpa [hsub] using hwU1.trans hwU2
    calc ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist
          x ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩
        ≤ ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist x w +
            ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist
              w ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩ :=
          SimpleGraph.edist_triangle
      _ ≤ ((-x.1 2).toNat : ℕ∞) + (n : ℕ∞) := add_le_add hdw hwU
      _ = (((n : ℤ) - x.1 2).toNat : ℕ∞) := by norm_cast; omega

private def pyramidSuspensionReflIso (n : ℕ) :
    (digitalGridGraph 3 3).induce (digitalPyramidSuspension n) ≃g
      (digitalGridGraph 3 3).induce (digitalPyramidSuspension n) where
  toFun p := ⟨gridPt (p.1 0) (p.1 1) (-p.1 2), by
    have hp := p.2; rw [mem_digitalPyramidSuspension_iff_coords] at hp ⊢; simpa using hp⟩
  invFun p := ⟨gridPt (p.1 0) (p.1 1) (-p.1 2), by
    have hp := p.2; rw [mem_digitalPyramidSuspension_iff_coords] at hp ⊢; simpa using hp⟩
  left_inv p := Subtype.ext (by rw [eq_gridPt p.1]; simp)
  right_inv p := Subtype.ext (by rw [eq_gridPt p.1]; simp)
  map_rel_iff' {p₁ p₂} := adj_gridPt_neg_two_iff p₁.1 p₂.1

private lemma pyramidSuspensionReflIso_apply (n : ℕ) (p : digitalPyramidSuspension n) :
    (pyramidSuspensionReflIso n p).1 = gridPt (p.1 0) (p.1 1) (-p.1 2) :=
  rfl

private lemma edist_suspension_nadir_le_add (n : ℕ) (x : digitalPyramidSuspension n)
    (hx : x.1 ∈ digitalPyramidReflected n) :
    ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).edist
        x ⟨pyramidNadir n, pyramidNadir_mem_digitalPyramidSuspension n⟩ ≤
      ((n : ℤ) + x.1 2).toNat := by
  let U : digitalPyramidSuspension n := ⟨pyramidApex n, pyramidApex_mem_digitalPyramidSuspension n⟩
  let L : digitalPyramidSuspension n :=
    ⟨pyramidNadir n, pyramidNadir_mem_digitalPyramidSuspension n⟩
  let r := pyramidSuspensionReflIso n
  have hxP'_c := mem_digitalPyramidReflected_iff_coords.mp hx
  have hx_refl : (r x).1 ∈ digitalPyramid n := by
    rw [mem_digitalPyramid_iff_coords]
    simp only [r, pyramidSuspensionReflIso_apply, gridPt_zero, gridPt_one, gridPt_two]
    exact ⟨by omega, by omega, by simpa [sub_neg_eq_add] using hxP'_c.2.2⟩
  have hL_eq : r L = U := Subtype.ext (by
    simp [r, pyramidSuspensionReflIso_apply, L, U, pyramidApex_def])
  have h_eq := r.edist_eq x L
  rw [hL_eq] at h_eq
  rw [← h_eq]
  have hsub := edist_suspension_pyramid_le_sub n (r x) hx_refl
  have h2eq : (n : ℤ) - (r x).1 2 = (n : ℤ) + x.1 2 := by
    rw [show (r x).1 = gridPt (x.1 0) (x.1 1) (-x.1 2) from pyramidSuspensionReflIso_apply n x]
    simp [sub_neg_eq_add]
  rwa [h2eq] at hsub

private def solidPyramidSuspensionReflIso (n : ℕ) :
    (digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n) ≃g
      (digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n) where
  toFun p := ⟨gridPt (p.1 0) (p.1 1) (-p.1 2), by
    have hp := p.2; rw [mem_digitalSolidPyramidSuspension_iff_coords] at hp ⊢; simpa using hp⟩
  invFun p := ⟨gridPt (p.1 0) (p.1 1) (-p.1 2), by
    have hp := p.2; rw [mem_digitalSolidPyramidSuspension_iff_coords] at hp ⊢; simpa using hp⟩
  left_inv p := Subtype.ext (by rw [eq_gridPt p.1]; simp)
  right_inv p := Subtype.ext (by rw [eq_gridPt p.1]; simp)
  map_rel_iff' {p₁ p₂} := adj_gridPt_neg_two_iff p₁.1 p₂.1

private lemma solidPyramidSuspensionReflIso_apply (n : ℕ)
    (p : digitalSolidPyramidSuspension n) :
    (solidPyramidSuspensionReflIso n p).1 = gridPt (p.1 0) (p.1 1) (-p.1 2) :=
  rfl

private lemma edist_solidSuspension_le_add_nadir (n : ℕ)
    (x : digitalSolidPyramidSuspension n) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).edist
        x ⟨pyramidNadir n, pyramidNadir_mem_digitalSolidPyramidSuspension n⟩ ≤
      ((n : ℤ) + x.1 2).toNat := by
  let U : digitalSolidPyramidSuspension n :=
    ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩
  let L : digitalSolidPyramidSuspension n :=
    ⟨pyramidNadir n, pyramidNadir_mem_digitalSolidPyramidSuspension n⟩
  let r := solidPyramidSuspensionReflIso n
  have hL_eq : r L = U := Subtype.ext (by
    simp [r, solidPyramidSuspensionReflIso_apply, L, U, pyramidApex_def])
  have h_eq := r.edist_eq x L
  rw [hL_eq] at h_eq
  rw [← h_eq]
  have hsub := edist_solidSuspension_le_sub_apex n (r x)
  have h2eq : (n : ℤ) - (r x).1 2 = (n : ℤ) + x.1 2 := by
    rw [show (r x).1 = gridPt (x.1 0) (x.1 1) (-x.1 2) from solidPyramidSuspensionReflIso_apply n x]
    simp [sub_neg_eq_add]
  rwa [h2eq] at hsub

private lemma digitalContinuous_induce_restrict {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hXY : X ⊆ Y) {f : Y → Y}
    (hf : (G.induce Y).DigitalContinuous (G.induce Y) f)
    (hmaps : ∀ x : Y, x.1 ∈ X → (f x).1 ∈ X) :
    (G.induce X).DigitalContinuous (G.induce X)
      (fun p : X ↦ ⟨(f ⟨p.1, hXY p.2⟩).1, hmaps ⟨p.1, hXY p.2⟩ p.2⟩) := by
  intro p₁ p₂ hp
  rcases hf (show (G.induce Y).Adj ⟨p₁.1, hXY p₁.2⟩ ⟨p₂.1, hXY p₂.2⟩ from hp) with heq | hadj
  · exact Or.inl (Subtype.ext (by dsimp only; exact congrArg Subtype.val heq))
  · exact Or.inr hadj

private lemma restrict_eq_self {V : Type*} {X Y : Set V} (hXY : X ⊆ Y) {f : Y → Y}
    {hmaps : ∀ x : Y, x.1 ∈ X → (f x).1 ∈ X} {p : X}
    (hp : f ⟨p.1, hXY p.2⟩ = ⟨p.1, hXY p.2⟩) :
    (⟨(f ⟨p.1, hXY p.2⟩).1, hmaps ⟨p.1, hXY p.2⟩ p.2⟩ : X) = p :=
  Subtype.ext (by dsimp only; exact congrArg Subtype.val hp)

private lemma edist_induce_mono {V : Type*} {G : SimpleGraph V} {X Y : Set V} (hXY : X ⊆ Y)
    (x y : X) : (G.induce Y).edist ⟨x.1, hXY x.2⟩ ⟨y.1, hXY y.2⟩ ≤ (G.induce X).edist x y := by
  let ι : G.induce X →g G.induce Y := ⟨fun p ↦ ⟨p.1, hXY p.2⟩, fun hadj ↦ hadj⟩
  exact ι.edist_le x y

private lemma image_digitalPyramidReflectedIso_of_two_eq_zero (n : ℕ)
    {S : Set (Fin 3 → ℤ)} (hS : ∀ p ∈ S, p 2 = 0) :
    (digitalPyramidReflectedIso n) '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' S := by
  ext p
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨q, hqS, rfl⟩
    have hqeq : (digitalPyramidReflectedIso n q).1 = q.1 := by
      rw [digitalPyramidReflectedIso_apply]
      conv_rhs => rw [eq_gridPt q.1]
      rw [hS q.1 hqS, neg_zero]
    rwa [hqeq]
  · intro hpS
    have hpeq : ((digitalPyramidReflectedIso n).symm p).1 = p.1 := by
      rw [digitalPyramidReflectedIso_symm_apply]
      conv_rhs => rw [eq_gridPt p.1]
      rw [hS p.1 hpS, neg_zero]
    refine ⟨(digitalPyramidReflectedIso n).symm p, by rwa [hpeq],
      (digitalPyramidReflectedIso n).apply_symm_apply p⟩

private lemma image_digitalSolidPyramidReflectedIso_insert_of_two_eq_zero (n : ℕ)
    {S : Set (Fin 3 → ℤ)} (hS : ∀ p ∈ S, p 2 = 0) :
    (digitalSolidPyramidReflectedIso n) '' (Subtype.val ⁻¹' insert (pyramidApex n) S) =
      Subtype.val ⁻¹' insert (pyramidNadir n) S := by
  ext p
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff]
  constructor
  · rintro ⟨q, hqU | hqS, rfl⟩
    · left
      rw [digitalSolidPyramidReflectedIso_apply, hqU, pyramidApex_zero, pyramidApex_one,
        pyramidApex_two, pyramidNadir_def]
    · right
      have hqeq : (digitalSolidPyramidReflectedIso n q).1 = q.1 := by
        rw [digitalSolidPyramidReflectedIso_apply]
        conv_rhs => rw [eq_gridPt q.1]
        rw [hS q.1 hqS, neg_zero]
      rwa [hqeq]
  · rintro (hpL | hpS)
    · refine ⟨(digitalSolidPyramidReflectedIso n).symm p, Or.inl ?_,
        (digitalSolidPyramidReflectedIso n).apply_symm_apply p⟩
      rw [digitalSolidPyramidReflectedIso_symm_apply, hpL, pyramidNadir_zero,
        pyramidNadir_one, pyramidNadir_two, neg_neg, pyramidApex_def]
    · have hpeq : ((digitalSolidPyramidReflectedIso n).symm p).1 = p.1 := by
        rw [digitalSolidPyramidReflectedIso_symm_apply]
        conv_rhs => rw [eq_gridPt p.1]
        rw [hS p.1 hpS, neg_zero]
      refine ⟨(digitalSolidPyramidReflectedIso n).symm p, Or.inr (by rwa [hpeq]),
        (digitalSolidPyramidReflectedIso n).apply_symm_apply p⟩

private lemma mapsTo_digitalPyramid_of_fix_apex {n : ℕ}
    {f : digitalPyramidSuspension n → digitalPyramidSuspension n}
    (hf : ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)) f)
    (hfixU : f ⟨pyramidApex n, pyramidApex_mem_digitalPyramidSuspension n⟩ =
      ⟨pyramidApex n, pyramidApex_mem_digitalPyramidSuspension n⟩) :
    ∀ x : digitalPyramidSuspension n, x.1 ∈ digitalPyramid n → (f x).1 ∈ digitalPyramid n := by
  intro x hxP
  let U : digitalPyramidSuspension n := ⟨pyramidApex n, pyramidApex_mem_digitalPyramidSuspension n⟩
  have hxP_c := mem_digitalPyramid_iff_coords.mp hxP
  have hle := (hf.edist_le x U).trans (edist_suspension_pyramid_le_sub n x hxP)
  rw [hfixU] at hle
  have h2 := abs_le.mp (abs_sub_le_of_edist_le_induce hle 2)
  have hfxm := (f x).2
  rw [mem_digitalPyramidSuspension_iff_coords, abs_le] at hfxm
  simp only [pyramidApex_two] at h2
  have hfx_nonneg : 0 ≤ (f x).1 2 := by omega
  rw [mem_digitalPyramid_iff_coords]
  refine ⟨hfx_nonneg, hfxm.1.2, ?_⟩
  simpa [abs_of_nonneg hfx_nonneg] using hfxm.2

private lemma mapsTo_digitalPyramidReflected_of_fix_nadir {n : ℕ}
    {f : digitalPyramidSuspension n → digitalPyramidSuspension n}
    (hf : ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)) f)
    (hfixL : f ⟨pyramidNadir n, pyramidNadir_mem_digitalPyramidSuspension n⟩ =
      ⟨pyramidNadir n, pyramidNadir_mem_digitalPyramidSuspension n⟩) :
    ∀ x : digitalPyramidSuspension n,
      x.1 ∈ digitalPyramidReflected n → (f x).1 ∈ digitalPyramidReflected n := by
  intro x hxP'
  let L : digitalPyramidSuspension n :=
    ⟨pyramidNadir n, pyramidNadir_mem_digitalPyramidSuspension n⟩
  have hxP'_c := mem_digitalPyramidReflected_iff_coords.mp hxP'
  have hle := (hf.edist_le x L).trans (edist_suspension_nadir_le_add n x hxP')
  rw [hfixL] at hle
  have h2 := abs_le.mp (abs_sub_le_of_edist_le_induce hle 2)
  have hfxm := (f x).2
  rw [mem_digitalPyramidSuspension_iff_coords, abs_le] at hfxm
  simp only [pyramidNadir_two] at h2
  have hfx_nonpos : (f x).1 2 ≤ 0 := by omega
  rw [mem_digitalPyramidReflected_iff_coords]
  refine ⟨hfxm.1.1, hfx_nonpos, ?_⟩
  simpa [abs_of_nonpos hfx_nonpos, sub_neg_eq_add] using hfxm.2

private lemma mapsTo_digitalSolidPyramid_of_fix_apex {n : ℕ}
    {f : digitalSolidPyramidSuspension n → digitalSolidPyramidSuspension n}
    (hf : ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)) f)
    (hfixU : f ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩ =
      ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩) :
    ∀ x : digitalSolidPyramidSuspension n,
      x.1 ∈ digitalSolidPyramid n → (f x).1 ∈ digitalSolidPyramid n := by
  intro x hxQ
  let U : digitalSolidPyramidSuspension n :=
    ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩
  have hxQ_c := mem_digitalSolidPyramid_iff_coords.mp hxQ
  have hle := (hf.edist_le x U).trans (edist_solidSuspension_le_sub_apex n x)
  rw [hfixU] at hle
  have h2 := abs_le.mp (abs_sub_le_of_edist_le_induce hle 2)
  have hfxm := (f x).2
  rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le] at hfxm
  simp only [pyramidApex_two] at h2
  have hfx_nonneg : 0 ≤ (f x).1 2 := by omega
  rw [mem_digitalSolidPyramid_iff_coords]
  exact ⟨hfx_nonneg, hfxm.1.2,
    hfxm.2.1.trans (by rw [abs_of_nonneg hfx_nonneg]),
    hfxm.2.2.trans (by rw [abs_of_nonneg hfx_nonneg])⟩

private lemma mapsTo_digitalSolidPyramidReflected_of_fix_nadir {n : ℕ}
    {f : digitalSolidPyramidSuspension n → digitalSolidPyramidSuspension n}
    (hf : ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)) f)
    (hfixL : f ⟨pyramidNadir n, pyramidNadir_mem_digitalSolidPyramidSuspension n⟩ =
      ⟨pyramidNadir n, pyramidNadir_mem_digitalSolidPyramidSuspension n⟩) :
    ∀ x : digitalSolidPyramidSuspension n,
      x.1 ∈ digitalSolidPyramidReflected n → (f x).1 ∈ digitalSolidPyramidReflected n := by
  intro x hxQ'
  let L : digitalSolidPyramidSuspension n :=
    ⟨pyramidNadir n, pyramidNadir_mem_digitalSolidPyramidSuspension n⟩
  have hxQ'_c := mem_digitalSolidPyramidReflected_iff_coords.mp hxQ'
  have hle := (hf.edist_le x L).trans (edist_solidSuspension_le_add_nadir n x)
  rw [hfixL] at hle
  have h2 := abs_le.mp (abs_sub_le_of_edist_le_induce hle 2)
  have hfxm := (f x).2
  rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le] at hfxm
  simp only [pyramidNadir_two] at h2
  have hfx_nonpos : (f x).1 2 ≤ 0 := by omega
  rw [mem_digitalSolidPyramidReflected_iff_coords]
  exact ⟨hfxm.1.1, hfx_nonpos,
    hfxm.2.1.trans (by rw [abs_of_nonpos hfx_nonpos, sub_neg_eq_add]),
    hfxm.2.2.trans (by rw [abs_of_nonpos hfx_nonpos, sub_neg_eq_add])⟩

private lemma pull_solidSuspension_coord {n : ℕ}
    {f : digitalSolidPyramidSuspension n → digitalSolidPyramidSuspension n}
    (hf : ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)) f)
    (hfixT : ∀ p : digitalSolidPyramidSuspension n, p.1 ∈ pyramidSlice n n → f p = p)
    (b : Bool) {x : digitalSolidPyramidSuspension n} (hxW : x.1 ∈ solidPyramidSlice n n) :
    (f x).1 (cond b 1 0) = x.1 (cond b 1 0) := by
  rw [mem_solidPyramidSlice_iff_abs, abs_le, abs_le] at hxW
  have hclamp : ∀ t : ℤ, -(n : ℤ) ≤ max (-(n : ℤ)) (min (n : ℤ) t) ∧
      max (-(n : ℤ)) (min (n : ℤ) t) ≤ (n : ℤ) := fun t ↦ by
    rw [max_def, min_def]; split_ifs <;> omega
  let pt : ℤ → Fin 3 → ℤ := fun t ↦ if b then gridPt (x.1 0) t 0 else gridPt t (x.1 1) 0
  let g : ℤ → digitalSolidPyramidSuspension n := fun t ↦
    ⟨pt (max (-(n : ℤ)) (min n t)), by
      rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le, abs_le, abs_le]
      have hc := hclamp t
      cases b
      · simp only [pt, Bool.false_eq_true, ↓reduceIte, gridPt_zero, gridPt_one, gridPt_two,
          abs_zero, sub_zero]
        exact ⟨⟨by omega, by omega⟩, hc, hxW.2.1⟩
      · simp only [pt, ↓reduceIte, gridPt_zero, gridPt_one, gridPt_two, abs_zero, sub_zero]
        exact ⟨⟨by omega, by omega⟩, hxW.1, hc⟩⟩
  have hgi : ∀ k, -(n : ℤ) ≤ k → k ≤ (n : ℤ) → (g k).1 (cond b 1 0) = k :=
    fun k hkl hkr ↦ by cases b <;> simp [g, pt, max_eq_right hkl, min_eq_right hkr]
  have hend : ∀ k : ℤ, k = -(n : ℤ) ∨ k = (n : ℤ) → (f (g k)).1 (cond b 1 0) = k := fun k hk ↦ by
    have hkl : -(n : ℤ) ≤ k := by rcases hk with rfl | rfl <;> omega
    have hkr : k ≤ (n : ℤ) := by rcases hk with rfl | rfl <;> omega
    have hgT : (g k).1 ∈ pyramidSlice n n := by
      rw [mem_pyramidSlice_iff_max]
      have hm : max (-(n : ℤ)) (min (n : ℤ) k) = k := by
        rw [min_eq_right hkr, max_eq_right hkl]
      have hak : |k| = (n : ℤ) := by
        rcases hk with rfl | rfl <;> simp [abs_of_nonneg (Int.natCast_nonneg n)]
      cases b
      · simp only [g, pt, hm, Bool.false_eq_true, ↓reduceIte, gridPt_zero, gridPt_one, gridPt_two,
          hak, sub_self]
        exact ⟨max_eq_left (abs_le.mpr hxW.2.1), trivial⟩
      · simp only [g, pt, hm, ↓reduceIte, gridPt_zero, gridPt_one, gridPt_two, hak, sub_self]
        exact ⟨max_eq_right (abs_le.mpr hxW.1), trivial⟩
    exact (congrArg (fun p : digitalSolidPyramidSuspension n ↦ p.1 (cond b 1 0))
      (hfixT (g k) hgT)).trans (hgi k hkl hkr)
  have heq := pull_segment_coord_eq hf (cond b 1 0) (by omega : -(n : ℤ) ≤ n) g hgi
    (fun k hkl hkr ↦ by
      rw [digitalGridGraph_three_three_adj_iff]
      cases b
      · simp only [g, pt, Bool.false_eq_true, ↓reduceIte, gridPt_zero, gridPt_one, gridPt_two,
          max_eq_right hkl, min_eq_right hkr.le, max_eq_right (by omega : -(n : ℤ) ≤ k + 1),
          min_eq_right (by omega : k + 1 ≤ (n : ℤ)), abs_le]
        exact ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · simp only [g, pt, ↓reduceIte, gridPt_zero, gridPt_one, gridPt_two, max_eq_right hkl,
          min_eq_right hkr.le, max_eq_right (by omega : -(n : ℤ) ≤ k + 1),
          min_eq_right (by omega : k + 1 ≤ (n : ℤ)), abs_le]
        exact ⟨fun h ↦ by have h1 := congrFun h 1; simp at h1,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    (hend (-n) (Or.inl rfl)) (hend n (Or.inr rfl))
    (k := x.1 (cond b 1 0)) (by cases b <;> [exact hxW.1.1; exact hxW.2.1.1])
    (by cases b <;> [exact hxW.1.2; exact hxW.2.1.2])
  have hgx : g (x.1 (cond b 1 0)) = x := by
    apply Subtype.ext
    have hx2z : x.1 2 = 0 := by omega
    cases b
    · simp only [g, pt, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [min_eq_right hxW.1.2, max_eq_right hxW.1.1, eq_gridPt x.1, hx2z]; simp
    · simp only [g, pt, Bool.cond_true, ↓reduceIte]
      rw [min_eq_right hxW.2.1.2, max_eq_right hxW.2.1.1, eq_gridPt x.1, hx2z]; simp
  rwa [hgx] at heq

/-- The suspension-like surface digital pyramid `(H_n, c_3)` is connected for every `n : ℕ`. -/
theorem connected_digitalPyramidSuspension (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).Connected := by
  let G := (digitalGridGraph 3 3).induce (digitalPyramidSuspension n)
  let U : digitalPyramidSuspension n := ⟨pyramidApex n, pyramidApex_mem_digitalPyramidSuspension n⟩
  let L : digitalPyramidSuspension n :=
    ⟨pyramidNadir n, pyramidNadir_mem_digitalPyramidSuspension n⟩
  have hMP : gridPt (n : ℤ) 0 0 ∈ digitalPyramid n := by
    rw [mem_digitalPyramid_iff_coords]
    simp only [gridPt_zero, gridPt_one, gridPt_two, abs_zero, sub_zero,
      abs_of_nonneg (Int.natCast_nonneg n)]
    exact ⟨le_rfl, Int.natCast_nonneg n, max_eq_left (Int.natCast_nonneg n)⟩
  have hMP' : gridPt (n : ℤ) 0 0 ∈ digitalPyramidReflected n := by
    rw [mem_digitalPyramidReflected_iff_coords]
    simp only [gridPt_zero, gridPt_one, gridPt_two, abs_zero, add_zero,
      abs_of_nonneg (Int.natCast_nonneg n)]
    exact ⟨by omega, le_rfl, max_eq_left (Int.natCast_nonneg n)⟩
  let M : digitalPyramidSuspension n := ⟨gridPt (n : ℤ) 0 0, Or.inl hMP⟩
  have hMU : G.Reachable M U :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (edist_suspension_pyramid_le_sub n M hMP))
  have hML : G.Reachable M L :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (edist_suspension_nadir_le_add n M hMP'))
  have hLU : G.Reachable L U := hML.symm.trans hMU
  have hxU : ∀ x : digitalPyramidSuspension n, G.Reachable x U := by
    intro x
    rcases x.2 with hxP | hxP'
    · exact reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (edist_suspension_pyramid_le_sub n x hxP))
    · exact (reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (edist_suspension_nadir_le_add n x hxP'))).trans hLU
  exact { preconnected := fun x y ↦ (hxU x).trans (hxU y).symm, nonempty := ⟨U⟩ }

/-- The suspension-like solid digital pyramid `(K_n, c_3)` is connected for every `n : ℕ`. -/
theorem connected_digitalSolidPyramidSuspension (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).Connected :=
  { preconnected := fun x y ↦
      (reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (edist_solidSuspension_le_sub_apex n x))).trans
        (reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
          (edist_solidSuspension_le_sub_apex n y))).symm
    nonempty := ⟨⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩⟩ }

/-- `{U, L} ∪ T_n` is a freezing set for `(H_n, c_3)` for every `n : ℕ`. -/
theorem isFreezingSet_digitalPyramidSuspension (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).IsFreezingSet
      (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n)) := by
  intro f hf hfix
  have hmaps_P := mapsTo_digitalPyramid_of_fix_apex hf (hfix _ (Or.inl (Or.inl rfl)))
  have hmaps_P' := mapsTo_digitalPyramidReflected_of_fix_nadir hf (hfix _ (Or.inl (Or.inr rfl)))
  funext x
  rcases x.2 with hxP | hxP'
  · let fP : digitalPyramid n → digitalPyramid n := fun p ↦
      ⟨(f ⟨p.1, Or.inl p.2⟩).1, hmaps_P ⟨p.1, Or.inl p.2⟩ p.2⟩
    have hfP := digitalContinuous_induce_restrict (fun _ ↦ Or.inl) hf hmaps_P
    have hfP_fix : ∀ p ∈ Subtype.val ⁻¹' pyramidSlice n n, fP p = p := fun p hp ↦
      restrict_eq_self (fun _ ↦ Or.inl) (hfix ⟨p.1, Or.inl p.2⟩ (Or.inr hp))
    exact Subtype.ext (congrArg (fun g : digitalPyramid n → digitalPyramid n ↦ (g ⟨x.1, hxP⟩).1)
      (isFreezingSet_digitalPyramid n fP hfP hfP_fix))
  · let fP' : digitalPyramidReflected n → digitalPyramidReflected n := fun p ↦
      ⟨(f ⟨p.1, Or.inr p.2⟩).1, hmaps_P' ⟨p.1, Or.inr p.2⟩ p.2⟩
    have hfP' := digitalContinuous_induce_restrict (fun _ ↦ Or.inr) hf hmaps_P'
    have hfreezP' : ((digitalGridGraph 3 3).induce (digitalPyramidReflected n)).IsFreezingSet
        (Subtype.val ⁻¹' pyramidSlice n n) := by
      have himg := image_digitalPyramidReflectedIso_of_two_eq_zero n (S := pyramidSlice n n)
        (fun _ hp ↦ by rw [(mem_pyramidSlice.mp hp).2, sub_self])
      have h := (digitalPyramidReflectedIso n).isFreezingSet_image_iff.mpr
        (isFreezingSet_digitalPyramid n)
      rwa [himg] at h
    have hfP'_fix : ∀ p ∈ Subtype.val ⁻¹' pyramidSlice n n, fP' p = p := fun p hp ↦
      restrict_eq_self (fun _ ↦ Or.inr) (hfix ⟨p.1, Or.inr p.2⟩ (Or.inr hp))
    exact Subtype.ext (congrArg (fun g : digitalPyramidReflected n → digitalPyramidReflected n ↦
      (g ⟨x.1, hxP'⟩).1) (hfreezP' fP' hfP' hfP'_fix))

/-- For `1 ≤ n`, removing the non-corner midpoint `(0, -n, 0) ∈ T_n` from `{U, L} ∪ T_n` still
freezes `(H_n, c_3)`. -/
theorem isFreezingSet_digitalPyramidSuspension_sdiff_midpoint {n : ℕ} (hn : 1 ≤ n) :
    ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).IsFreezingSet
      (Subtype.val ⁻¹' (({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n) \
        {gridPt 0 (-(n : ℤ)) 0})) := by
  intro f hf hfix
  let G := (digitalGridGraph 3 3).induce (digitalPyramidSuspension n)
  let U : digitalPyramidSuspension n := ⟨pyramidApex n, pyramidApex_mem_digitalPyramidSuspension n⟩
  let L : digitalPyramidSuspension n :=
    ⟨pyramidNadir n, pyramidNadir_mem_digitalPyramidSuspension n⟩
  have hyP : gridPt 0 (-(n : ℤ)) 0 ∈ digitalPyramid n := by
    rw [mem_digitalPyramid_iff_coords]
    simp only [gridPt_zero, gridPt_one, gridPt_two, abs_zero, abs_neg, sub_zero,
      abs_of_nonneg (Int.natCast_nonneg n)]
    exact ⟨le_rfl, Int.natCast_nonneg n, max_eq_right (Int.natCast_nonneg n)⟩
  have hyP' : gridPt 0 (-(n : ℤ)) 0 ∈ digitalPyramidReflected n := by
    rw [mem_digitalPyramidReflected_iff_coords]
    simp only [gridPt_zero, gridPt_one, gridPt_two, abs_zero, abs_neg, add_zero,
      abs_of_nonneg (Int.natCast_nonneg n)]
    exact ⟨by omega, le_rfl, max_eq_right (Int.natCast_nonneg n)⟩
  let y : digitalPyramidSuspension n := ⟨gridPt 0 (-(n : ℤ)) 0, Or.inl hyP⟩
  have hfixU : f U = U := hfix U ⟨Or.inl (Or.inl rfl), fun h ↦ by
    have h2 := congrFun h 2; simp [U, pyramidApex_two, gridPt_two] at h2; omega⟩
  have hfixL : f L = L := hfix L ⟨Or.inl (Or.inr rfl), fun h ↦ by
    have h2 := congrFun h 2; simp [L, pyramidNadir_two, gridPt_two] at h2; omega⟩
  have hUle : G.edist (f y) U ≤ n := by
    calc G.edist (f y) U
        = G.edist (f y) (f U) := by rw [hfixU]
      _ ≤ G.edist y U := hf.edist_le y U
      _ ≤ ((n : ℤ) - y.1 2).toNat := edist_suspension_pyramid_le_sub n y hyP
      _ = n := by simp [y]
  have hLle : G.edist (f y) L ≤ n := by
    calc G.edist (f y) L
        = G.edist (f y) (f L) := by rw [hfixL]
      _ ≤ G.edist y L := hf.edist_le y L
      _ ≤ ((n : ℤ) + y.1 2).toNat := edist_suspension_nadir_le_add n y hyP'
      _ = n := by simp [y]
  have hU2 := abs_le.mp (abs_sub_le_of_edist_le_induce hUle 2)
  have hL2 := abs_le.mp (abs_sub_le_of_edist_le_induce hLle 2)
  simp only [U, L, pyramidApex_two, pyramidNadir_two] at hU2 hL2
  have hfy2 : (f y).1 2 = 0 := by omega
  have ha_slice : gridPt 1 (-(n : ℤ)) 0 ∈ pyramidSlice n n := by
    rw [mem_pyramidSlice_iff_max]
    simp only [gridPt_zero, gridPt_one, gridPt_two, abs_one, abs_neg,
      abs_of_nonneg (Int.natCast_nonneg n)]
    exact ⟨max_eq_right (by omega), (sub_self _).symm⟩
  have hb_slice : gridPt (-1) (-(n : ℤ)) 0 ∈ pyramidSlice n n := by
    rw [mem_pyramidSlice_iff_max]
    simp only [gridPt_zero, gridPt_one, gridPt_two, abs_neg, abs_one,
      abs_of_nonneg (Int.natCast_nonneg n)]
    exact ⟨max_eq_right (by omega), (sub_self _).symm⟩
  let a : digitalPyramidSuspension n :=
    ⟨gridPt 1 (-(n : ℤ)) 0, Or.inl (pyramidSlice_subset_digitalPyramid le_rfl ha_slice)⟩
  let b : digitalPyramidSuspension n :=
    ⟨gridPt (-1) (-(n : ℤ)) 0, Or.inl (pyramidSlice_subset_digitalPyramid le_rfl hb_slice)⟩
  have hfix_a : f a = a := hfix a ⟨Or.inr ha_slice, fun h ↦ by
    have h0 := congrFun h 0; simp [a, gridPt_zero] at h0⟩
  have hfix_b : f b = b := hfix b ⟨Or.inr hb_slice, fun h ↦ by
    have h0 := congrFun h 0; simp [b, gridPt_zero] at h0⟩
  have hadj_ay : G.Adj a y := by
    change (digitalGridGraph 3 3).Adj a.1 y.1
    rw [digitalGridGraph_three_three_adj_iff]
    refine ⟨fun h ↦ by have h0 := congrFun h 0; simp [a, y, gridPt_zero] at h0, ?_, ?_, ?_⟩ <;>
      simp [a, y]
  have hadj_by : G.Adj b y := by
    change (digitalGridGraph 3 3).Adj b.1 y.1
    rw [digitalGridGraph_three_three_adj_iff]
    refine ⟨fun h ↦ by have h0 := congrFun h 0; simp [b, y, gridPt_zero] at h0, ?_, ?_, ?_⟩ <;>
      simp [b, y]
  have ha_coords : |a.1 0 - (f y).1 0| ≤ 1 ∧ |a.1 1 - (f y).1 1| ≤ 1 ∧ |a.1 2 - (f y).1 2| ≤ 1 := by
    rw [← eq_or_adj_digitalGridGraph_three_iff]
    rcases hf hadj_ay with heq | hadj'
    · exact Or.inl (by rw [hfix_a] at heq; exact congrArg Subtype.val heq)
    · exact Or.inr (by rwa [hfix_a] at hadj')
  have hb_coords : |b.1 0 - (f y).1 0| ≤ 1 ∧ |b.1 1 - (f y).1 1| ≤ 1 ∧ |b.1 2 - (f y).1 2| ≤ 1 := by
    rw [← eq_or_adj_digitalGridGraph_three_iff]
    rcases hf hadj_by with heq | hadj'
    · exact Or.inl (by rw [hfix_b] at heq; exact congrArg Subtype.val heq)
    · exact Or.inr (by rwa [hfix_b] at hadj')
  have ha0 := abs_le.mp ha_coords.1
  have ha1 := abs_le.mp ha_coords.2.1
  have hb0 := abs_le.mp hb_coords.1
  simp only [a, b, gridPt_zero, gridPt_one] at ha0 ha1 hb0
  have hfy0 : (f y).1 0 = 0 := by omega
  have hfym := (f y).2
  rw [mem_digitalPyramidSuspension_iff_coords, hfy2, abs_zero, sub_zero, hfy0, abs_zero,
    max_eq_right (abs_nonneg _), abs_eq (Int.natCast_nonneg n)] at hfym
  have hfy1 : (f y).1 1 = -(n : ℤ) := by rcases hfym.2 with h | h <;> omega
  have hfix_y : f y = y := by
    apply Subtype.ext
    rw [eq_gridPt (f y).1, eq_gridPt y.1, hfy0, hfy1, hfy2]
    simp [y]
  refine isFreezingSet_digitalPyramidSuspension n f hf fun x hx ↦ ?_
  by_cases hxy : x.1 = gridPt 0 (-(n : ℤ)) 0
  · have hxeq : x = y := Subtype.ext hxy
    simpa [hxeq] using hfix_y
  · exact hfix x ⟨hx, hxy⟩

private lemma isFreezingSet_empty_digitalPyramidSuspension_zero :
    ((digitalGridGraph 3 3).induce (digitalPyramidSuspension 0)).IsFreezingSet ∅ := by
  intro f _ _; funext x; apply Subtype.ext
  have hx := x.2; have hfx := (f x).2
  rw [mem_digitalPyramidSuspension_iff_coords, Nat.cast_zero] at hx hfx
  have hx2 : x.1 2 = 0 := abs_nonpos_iff.mp hx.1
  have hfx2 : (f x).1 2 = 0 := abs_nonpos_iff.mp hfx.1
  rw [hx2, abs_zero, sub_zero] at hx
  rw [hfx2, abs_zero, sub_zero] at hfx
  have hx0 : x.1 0 = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans_eq hx.2)
  have hx1 : x.1 1 = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans_eq hx.2)
  have hfx0 : (f x).1 0 = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans_eq hfx.2)
  have hfx1 : (f x).1 1 = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans_eq hfx.2)
  change (f x).1 = x.1
  rw [eq_gridPt (f x).1, eq_gridPt x.1, hfx0, hfx1, hfx2, hx0, hx1, hx2]

/-- `{U, L} ∪ T_n` is never a minimal freezing set for `(H_n, c_3)`: for `n = 0`, `∅` is a strict
freezing subset; for `1 ≤ n`, removing `(0, -n, 0)` still freezes `H_n`. -/
theorem not_isMinimalFreezingSet_digitalPyramidSuspension (n : ℕ) :
    ¬ ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).IsMinimalFreezingSet
        (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n)) := by
  intro hmin
  rcases n with _ | n
  · refine hmin.2 ∅ ⟨Set.empty_subset _, fun hsub ↦ ?_⟩
      isFreezingSet_empty_digitalPyramidSuspension_zero
    exact Set.notMem_empty _ (hsub (show (⟨pyramidApex 0,
      pyramidApex_mem_digitalPyramidSuspension 0⟩ : digitalPyramidSuspension 0) ∈
      Subtype.val ⁻¹' ({pyramidApex 0,
        pyramidNadir 0} ∪ pyramidSlice 0 0) from Or.inl (Or.inl rfl)))
  · let B : Set (digitalPyramidSuspension (n + 1)) :=
      Subtype.val ⁻¹' (({pyramidApex (n + 1), pyramidNadir (n + 1)} ∪
        pyramidSlice (n + 1) (n + 1)) \ {gridPt 0 (-((n + 1 : ℕ) : ℤ)) 0})
    have hy_mem : gridPt 0 (-((n + 1 : ℕ) : ℤ)) 0 ∈ digitalPyramidSuspension (n + 1) := by
      rw [mem_digitalPyramidSuspension_iff_coords]
      simp only [gridPt_zero, gridPt_one, gridPt_two, abs_zero, abs_neg, sub_zero,
        abs_of_nonneg (Int.natCast_nonneg (n + 1))]
      exact ⟨Int.natCast_nonneg (n + 1), max_eq_right (Int.natCast_nonneg (n + 1))⟩
    have hy_slice : gridPt 0 (-((n + 1 : ℕ) : ℤ)) 0 ∈ pyramidSlice (n + 1) (n + 1) := by
      rw [mem_pyramidSlice_iff_max]
      simp only [gridPt_zero, gridPt_one, gridPt_two, abs_zero, abs_neg,
        abs_of_nonneg (Int.natCast_nonneg (n + 1))]
      exact ⟨max_eq_right (Int.natCast_nonneg (n + 1)), (sub_self _).symm⟩
    have hB_ssub : B ⊂ Subtype.val ⁻¹' ({pyramidApex (n + 1), pyramidNadir (n + 1)} ∪
        pyramidSlice (n + 1) (n + 1)) := by
      refine ⟨fun x hx ↦ hx.1, fun hsub ↦ ?_⟩
      have hy_in := hsub (show (⟨gridPt 0 (-((n + 1 : ℕ) : ℤ)) 0, hy_mem⟩ :
        digitalPyramidSuspension (n + 1)) ∈ Subtype.val ⁻¹'
          ({pyramidApex (n + 1), pyramidNadir (n + 1)} ∪ pyramidSlice (n + 1) (n + 1)) from
        Or.inr hy_slice)
      exact hy_in.2 rfl
    exact hmin.2 B hB_ssub
      (isFreezingSet_digitalPyramidSuspension_sdiff_midpoint (Nat.succ_pos n))

/-- Formal refutation of the minimality claim of Theorem 5.1
even under positive height `1 ≤ n` and connectedness of `(H_n, c_3)`. -/
theorem not_thm5_1_minimalFreezingSet_digitalPyramidSuspension :
    ¬ ∀ (n : ℕ), 1 ≤ n →
      ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).Connected →
      ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).IsMinimalFreezingSet
        (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n)) :=
  fun h ↦ not_isMinimalFreezingSet_digitalPyramidSuspension 2
    (h 2 (by decide) (connected_digitalPyramidSuspension 2))

/-- For `1 ≤ n`, every freezing set for `(K_n, c_3)` contains `{U, L} ∪ T_n`. -/
theorem poles_union_pyramidSlice_subset_of_isFreezingSet_digitalSolidPyramidSuspension
    {n : ℕ} (hn : 1 ≤ n) {A : Set (digitalSolidPyramidSuspension n)}
    (hA : ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).IsFreezingSet A) :
    Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n) ⊆ A := by
  intro y hy
  by_contra hy_nmem
  rcases hy with (hyU | hyL) | hyT
  · have hy_eq : y.1 = pyramidApex n := hyU
    let dPt : Fin 3 → ℤ := gridPt 0 0 ((n : ℤ) - 1)
    have hd_mem : dPt ∈ digitalSolidPyramidSuspension n := by
      rw [mem_digitalSolidPyramidSuspension_iff_coords]
      simp only [dPt, gridPt_zero, gridPt_one, gridPt_two, abs_zero]
      rw [abs_of_nonneg (by omega : 0 ≤ (n : ℤ) - 1)]
      exact ⟨by omega, by omega, by omega⟩
    have hne : (⟨dPt, hd_mem⟩ : digitalSolidPyramidSuspension n) ≠ y := fun heq ↦ by
      have h2 := congrArg (fun p : digitalSolidPyramidSuspension n ↦ p.1 2) heq
      simp only [dPt, gridPt_two, hy_eq, pyramidApex_two] at h2; omega
    refine not_isFreezingSet_of_displace_coords y ⟨dPt, hd_mem⟩ hy_nmem hne (fun z hz ↦ ?_) hA
    have hz_mem := z.2
    rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le, abs_le, abs_le] at hz_mem
    have hadj := digitalGridGraph_three_three_adj_iff.mp hz; rw [hy_eq] at hadj
    have h0 := abs_le.mp hadj.2.1; have h1 := abs_le.mp hadj.2.2.1; have h2 := abs_le.mp hadj.2.2.2
    simp only [dPt, gridPt_zero, gridPt_one, gridPt_two, pyramidApex_zero, pyramidApex_one,
      pyramidApex_two, zero_sub, abs_le] at h0 h1 h2 ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hy_eq : y.1 = pyramidNadir n := hyL
    let dPt : Fin 3 → ℤ := gridPt 0 0 (-((n : ℤ) - 1))
    have hd_mem : dPt ∈ digitalSolidPyramidSuspension n := by
      rw [mem_digitalSolidPyramidSuspension_iff_coords]
      simp only [dPt, gridPt_zero, gridPt_one, gridPt_two, abs_zero, abs_neg]
      rw [abs_of_nonneg (by omega : 0 ≤ (n : ℤ) - 1)]
      exact ⟨by omega, by omega, by omega⟩
    have hne : (⟨dPt, hd_mem⟩ : digitalSolidPyramidSuspension n) ≠ y := fun heq ↦ by
      have h2 := congrArg (fun p : digitalSolidPyramidSuspension n ↦ p.1 2) heq
      simp only [dPt, gridPt_two, hy_eq, pyramidNadir_two] at h2; omega
    refine not_isFreezingSet_of_displace_coords y ⟨dPt, hd_mem⟩ hy_nmem hne (fun z hz ↦ ?_) hA
    have hz_mem := z.2
    rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le, abs_le, abs_le] at hz_mem
    have hadj := digitalGridGraph_three_three_adj_iff.mp hz; rw [hy_eq] at hadj
    have h0 := abs_le.mp hadj.2.1; have h1 := abs_le.mp hadj.2.2.1; have h2 := abs_le.mp hadj.2.2.2
    simp only [dPt, gridPt_zero, gridPt_one, gridPt_two, pyramidNadir_zero, pyramidNadir_one,
      pyramidNadir_two, zero_sub, abs_le] at h0 h1 h2 ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hyT' : y.1 ∈ pyramidSlice n n := hyT
    rw [mem_pyramidSlice_iff_max] at hyT'
    have hy0_bound : |y.1 0| ≤ (n : ℤ) := le_max_left _ _ |>.trans_eq hyT'.1
    have hy1_bound : |y.1 1| ≤ (n : ℤ) := le_max_right _ _ |>.trans_eq hyT'.1
    let dPt : Fin 3 → ℤ := gridPt (shrinkCoord n (y.1 0)) (shrinkCoord n (y.1 1)) 0
    have hd_mem : dPt ∈ digitalSolidPyramidSuspension n := by
      rw [mem_digitalSolidPyramidSuspension_iff_coords]
      simp only [dPt, gridPt_zero, gridPt_one, gridPt_two, abs_zero, sub_zero]
      exact ⟨Int.natCast_nonneg n,
        (abs_shrinkCoord_le hn hy0_bound).trans (by omega),
        (abs_shrinkCoord_le hn hy1_bound).trans (by omega)⟩
    have hne : (⟨dPt, hd_mem⟩ : digitalSolidPyramidSuspension n) ≠ y := by
      intro heq
      have h0 := congrArg (fun p : digitalSolidPyramidSuspension n ↦ p.1 0) heq
      have h1 := congrArg (fun p : digitalSolidPyramidSuspension n ↦ p.1 1) heq
      simp only [dPt, gridPt_zero, gridPt_one] at h0 h1
      have hmax : |y.1 0| = (n : ℤ) ∨ |y.1 1| = (n : ℤ) := by
        rcases max_eq_iff.mp hyT'.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> tauto
      rcases hmax with ha | hb
      · have heq' := abs_shrinkCoord_eq_of_eq hn ha
        rw [h0] at heq'
        have h0s := abs_le.mp heq'.le
        rw [abs_eq (by omega)] at ha
        omega
      · have heq' := abs_shrinkCoord_eq_of_eq hn hb
        rw [h1] at heq'
        have h1s := abs_le.mp heq'.le
        rw [abs_eq (by omega)] at hb
        omega
    refine not_isFreezingSet_of_displace_coords y ⟨dPt, hd_mem⟩ hy_nmem hne (fun z hz ↦ ?_) hA
    have hz_mem := z.2
    rw [mem_digitalSolidPyramidSuspension_iff_coords] at hz_mem
    have hz_nonneg : 0 ≤ |z.1 2| := abs_nonneg _
    have hz0 : |z.1 0| ≤ (n : ℤ) := hz_mem.2.1.trans (by omega)
    have hz1 : |z.1 1| ≤ (n : ℤ) := hz_mem.2.2.trans (by omega)
    have hadj := digitalGridGraph_three_three_adj_iff.mp hz
    have hadj0 : |z.1 0 - y.1 0| ≤ 1 := by rw [abs_sub_comm]; exact hadj.2.1
    have hadj1 : |z.1 1 - y.1 1| ≤ 1 := by rw [abs_sub_comm]; exact hadj.2.2.1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [show dPt 0 = shrinkCoord n (y.1 0) from rfl, abs_sub_comm]
      exact abs_sub_shrinkCoord_le_one hz0 hadj0
    · dsimp only; rw [show dPt 1 = shrinkCoord n (y.1 1) from rfl, abs_sub_comm]
      exact abs_sub_shrinkCoord_le_one hz1 hadj1
    · simp only [dPt, gridPt_two]
      rw [abs_le]; have h2 := abs_le.mp hadj.2.2.2; omega

/-- `{U, L} ∪ T_n` is a freezing set for `(K_n, c_3)` for every `n : ℕ`. -/
theorem isFreezingSet_digitalSolidPyramidSuspension (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).IsFreezingSet
      (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n)) := by
  intro f hf hfix
  have hfixU : f ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩ =
      ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩ :=
    hfix _ (Or.inl (Or.inl rfl))
  have hfixL : f ⟨pyramidNadir n, pyramidNadir_mem_digitalSolidPyramidSuspension n⟩ =
      ⟨pyramidNadir n, pyramidNadir_mem_digitalSolidPyramidSuspension n⟩ :=
    hfix _ (Or.inl (Or.inr rfl))
  have hcoord2 : ∀ x : digitalSolidPyramidSuspension n, (f x).1 2 = x.1 2 := by
    intro x
    let U : digitalSolidPyramidSuspension n :=
      ⟨pyramidApex n, pyramidApex_mem_digitalSolidPyramidSuspension n⟩
    let L : digitalSolidPyramidSuspension n :=
      ⟨pyramidNadir n, pyramidNadir_mem_digitalSolidPyramidSuspension n⟩
    have hUle := (hf.edist_le x U).trans (edist_solidSuspension_le_sub_apex n x)
    rw [hfixU] at hUle
    have hLle := (hf.edist_le x L).trans (edist_solidSuspension_le_add_nadir n x)
    rw [hfixL] at hLle
    have hxm := x.2
    have hfxm := (f x).2
    rw [mem_digitalSolidPyramidSuspension_iff_coords, abs_le] at hxm hfxm
    have hU2 := abs_le.mp (abs_sub_le_of_edist_le_induce hUle 2)
    have hL2 := abs_le.mp (abs_sub_le_of_edist_le_induce hLle 2)
    simp only [pyramidApex_two, pyramidNadir_two] at hU2 hL2
    omega
  have hfix_W : ∀ x : digitalSolidPyramidSuspension n, x.1 ∈ solidPyramidSlice n n → f x = x := by
    intro x hxW
    have h0 := pull_solidSuspension_coord hf (fun p hp ↦ hfix p (Or.inr hp)) false hxW
    have h1 := pull_solidSuspension_coord hf (fun p hp ↦ hfix p (Or.inr hp)) true hxW
    simp only [Bool.cond_false] at h0
    simp only [Bool.cond_true] at h1
    exact Subtype.ext (by rw [eq_gridPt (f x).1, eq_gridPt x.1, h0, h1, hcoord2 x])
  have hmaps_Q := mapsTo_digitalSolidPyramid_of_fix_apex hf hfixU
  have hmaps_Q' := mapsTo_digitalSolidPyramidReflected_of_fix_nadir hf hfixL
  funext x
  rcases x.2 with hxQ | hxQ'
  · let fQ : digitalSolidPyramid n → digitalSolidPyramid n := fun p ↦
      ⟨(f ⟨p.1, Or.inl p.2⟩).1, hmaps_Q ⟨p.1, Or.inl p.2⟩ p.2⟩
    have hfQ := digitalContinuous_induce_restrict (fun _ ↦ Or.inl) hf hmaps_Q
    have hfQ_fix : ∀ p ∈ Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n),
        fQ p = p := by
      rintro p (hpU | hpW)
      · exact restrict_eq_self (fun _ ↦ Or.inl) (hfix ⟨p.1, Or.inl p.2⟩ (Or.inl (Or.inl hpU)))
      · exact restrict_eq_self (fun _ ↦ Or.inl) (hfix_W ⟨p.1, Or.inl p.2⟩ hpW)
    exact Subtype.ext (congrArg (fun g : digitalSolidPyramid n → digitalSolidPyramid n ↦
      (g ⟨x.1, hxQ⟩).1) (isFreezingSet_digitalSolidPyramid n fQ hfQ hfQ_fix))
  · let fQ' : digitalSolidPyramidReflected n → digitalSolidPyramidReflected n := fun p ↦
      ⟨(f ⟨p.1, Or.inr p.2⟩).1, hmaps_Q' ⟨p.1, Or.inr p.2⟩ p.2⟩
    have hfQ' := digitalContinuous_induce_restrict (fun _ ↦ Or.inr) hf hmaps_Q'
    have hfreezQ' : ((digitalGridGraph 3 3).induce (digitalSolidPyramidReflected n)).IsFreezingSet
        (Subtype.val ⁻¹' insert (pyramidNadir n) (solidPyramidSlice n n)) := by
      have himg := image_digitalSolidPyramidReflectedIso_insert_of_two_eq_zero n
        (S := solidPyramidSlice n n)
        (fun _ hp ↦ by rw [(mem_solidPyramidSlice.mp hp).2.2.2.2, sub_self])
      have h := (digitalSolidPyramidReflectedIso n).isFreezingSet_image_iff.mpr
        (isFreezingSet_digitalSolidPyramid n)
      rwa [himg] at h
    have hfQ'_fix : ∀ p ∈ Subtype.val ⁻¹' insert (pyramidNadir n) (solidPyramidSlice n n),
        fQ' p = p := by
      rintro p (hpL | hpW)
      · exact restrict_eq_self (fun _ ↦ Or.inr) (hfix ⟨p.1, Or.inr p.2⟩ (Or.inl (Or.inr hpL)))
      · exact restrict_eq_self (fun _ ↦ Or.inr) (hfix_W ⟨p.1, Or.inr p.2⟩ hpW)
    exact Subtype.ext (congrArg (fun g : digitalSolidPyramidReflected n →
      digitalSolidPyramidReflected n ↦ (g ⟨x.1, hxQ'⟩).1) (hfreezQ' fQ' hfQ' hfQ'_fix))

/-- For `1 ≤ n`, `{U, L} ∪ T_n` is a minimal freezing set for `(K_n, c_3)`. -/
theorem isMinimalFreezingSet_digitalSolidPyramidSuspension {n : ℕ} (hn : 1 ≤ n) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).IsMinimalFreezingSet
      (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n)) := by
  refine ⟨isFreezingSet_digitalSolidPyramidSuspension n, fun A' hA' hfreeze ↦ ?_⟩
  exact hA'.2 (poles_union_pyramidSlice_subset_of_isFreezingSet_digitalSolidPyramidSuspension
    hn hfreeze)

/-- For `1 ≤ n`, `{U, L} ∪ T_n` is the unique minimal freezing set for `(K_n, c_3)`. -/
theorem eq_of_isMinimalFreezingSet_digitalSolidPyramidSuspension {n : ℕ} (hn : 1 ≤ n)
    {A : Set (digitalSolidPyramidSuspension n)}
    (hA : ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).IsMinimalFreezingSet
      A) :
    A = Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n) := by
  have hsub :=
    poles_union_pyramidSlice_subset_of_isFreezingSet_digitalSolidPyramidSuspension hn hA.1
  by_contra hne
  exact hA.2 (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ pyramidSlice n n))
    (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne h.symm⟩)
    (isFreezingSet_digitalSolidPyramidSuspension n)

/-- `{U, L} ∪ W_n` is a freezing set for `(K_n, c_3)` for every `n : ℕ` (the true freezing
assertion of Theorem 5.2). -/
theorem isFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension (n : ℕ) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).IsFreezingSet
      (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ solidPyramidSlice n n)) :=
  (isFreezingSet_digitalSolidPyramidSuspension n).mono
    (Set.preimage_mono (Set.union_subset_union_right _ (pyramidSlice_subset_solidPyramidSlice n n)))

private lemma isFreezingSet_empty_digitalSolidPyramidSuspension_zero :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension 0)).IsFreezingSet ∅ := by
  intro f _ _; funext x; apply Subtype.ext
  have hx := x.2; have hfx := (f x).2
  rw [mem_digitalSolidPyramidSuspension_iff_coords, Nat.cast_zero] at hx hfx
  have hx2 : x.1 2 = 0 := abs_nonpos_iff.mp hx.1
  have hfx2 : (f x).1 2 = 0 := abs_nonpos_iff.mp hfx.1
  rw [hx2, abs_zero, sub_zero, abs_le, abs_le] at hx
  rw [hfx2, abs_zero, sub_zero, abs_le, abs_le] at hfx
  change (f x).1 = x.1
  rw [eq_gridPt (f x).1, eq_gridPt x.1]
  congr 1 <;> omega

/-- `{U, L} ∪ W_n` is never a minimal freezing set for `(K_n, c_3)`: for `n = 0`, `∅` is a strict
freezing subset; for `1 ≤ n`, `{U, L} ∪ T_n` is a strict freezing subset missing `(0, 0, 0)`. -/
theorem not_isMinimalFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension
    (n : ℕ) :
    ¬ ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).IsMinimalFreezingSet
        (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ solidPyramidSlice n n)) := by
  intro hmin
  rcases n with _ | n
  · refine hmin.2 ∅ ⟨Set.empty_subset _, fun hsub ↦ ?_⟩
      isFreezingSet_empty_digitalSolidPyramidSuspension_zero
    exact Set.notMem_empty _ (hsub (show (⟨pyramidApex 0,
      pyramidApex_mem_digitalSolidPyramidSuspension 0⟩ : digitalSolidPyramidSuspension 0) ∈
      Subtype.val ⁻¹' ({pyramidApex 0, pyramidNadir 0} ∪ solidPyramidSlice 0 0) from
      Or.inl (Or.inl rfl)))
  · let B : Set (digitalSolidPyramidSuspension (n + 1)) :=
      Subtype.val ⁻¹' ({pyramidApex (n + 1), pyramidNadir (n + 1)} ∪ pyramidSlice (n + 1) (n + 1))
    have hz_mem : gridPt 0 0 0 ∈ digitalSolidPyramidSuspension (n + 1) := by
      rw [mem_digitalSolidPyramidSuspension_iff_coords]
      simp only [gridPt_zero, gridPt_one, gridPt_two, abs_zero, sub_zero]
      exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    have hz_W : gridPt 0 0 0 ∈ solidPyramidSlice (n + 1) (n + 1) := by
      rw [mem_solidPyramidSlice_iff_abs]
      simp only [gridPt_zero, gridPt_one, gridPt_two, abs_zero]
      exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, (sub_self _).symm⟩
    have hB_ssub : B ⊂ Subtype.val ⁻¹' ({pyramidApex (n + 1), pyramidNadir (n + 1)} ∪
        solidPyramidSlice (n + 1) (n + 1)) := by
      refine ⟨Set.preimage_mono
          (Set.union_subset_union_right _ (pyramidSlice_subset_solidPyramidSlice (n + 1) (n + 1))),
        fun hsub ↦ ?_⟩
      rcases hsub (show (⟨gridPt 0 0 0, hz_mem⟩ : digitalSolidPyramidSuspension (n + 1)) ∈
          Subtype.val ⁻¹' ({pyramidApex (n + 1), pyramidNadir (n + 1)} ∪
            solidPyramidSlice (n + 1) (n + 1)) from Or.inr hz_W) with (hU | hL) | hT
      · have h2 := congrFun hU 2; simp [pyramidApex_two, gridPt_two] at h2; omega
      · have h2 := congrFun hL 2; simp [pyramidNadir_two, gridPt_two] at h2; omega
      · rw [mem_pyramidSlice_iff_max] at hT
        simp only [gridPt_zero, gridPt_one, abs_zero, max_self] at hT
        omega
    exact hmin.2 B hB_ssub (isFreezingSet_digitalSolidPyramidSuspension (n + 1))

/-- Formal refutation of the minimality claim of Theorem 5.2
even under positive height `1 ≤ n` and connectedness of `(K_n, c_3)`. -/
theorem not_thm5_2_minimalFreezingSet_digitalSolidPyramidSuspension :
    ¬ ∀ (n : ℕ), 1 ≤ n →
      ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).Connected →
      ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).IsMinimalFreezingSet
        (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ solidPyramidSlice n n)) :=
  fun h ↦ not_isMinimalFreezingSet_poles_union_solidPyramidSlice_digitalSolidPyramidSuspension 2
    (h 2 (by decide) (connected_digitalSolidPyramidSuspension 2))

/-- Remark 5.3 (surface half, `mainJuly20.tex:1395–1408`): for every `n : ℕ` and every subset
`A ⊆ pyramidSliceCorners n n`, `{U, L} ∪ (T_n \ A)` is a `1`-cold set for `(H_n, c_3)`. -/
theorem isSColdSet_poles_union_pyramidSlice_sdiff_digitalPyramidSuspension (n : ℕ)
    {A : Set (Fin 3 → ℤ)} (hA : A ⊆ pyramidSliceCorners n n) :
    ((digitalGridGraph 3 3).induce (digitalPyramidSuspension n)).IsSColdSet
      (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ (pyramidSlice n n \ A))) 1 := by
  rw [isSColdSet_iff]
  intro f hf hfix x
  have hmaps_P := mapsTo_digitalPyramid_of_fix_apex hf (hfix _ (Or.inl (Or.inl rfl)))
  have hmaps_P' := mapsTo_digitalPyramidReflected_of_fix_nadir hf (hfix _ (Or.inl (Or.inr rfl)))
  rcases x.2 with hxP | hxP'
  · let fP : digitalPyramid n → digitalPyramid n := fun p ↦
      ⟨(f ⟨p.1, Or.inl p.2⟩).1, hmaps_P ⟨p.1, Or.inl p.2⟩ p.2⟩
    have hfP := digitalContinuous_induce_restrict (fun _ ↦ Or.inl) hf hmaps_P
    have hfP_fix : ∀ p ∈ Subtype.val ⁻¹' (pyramidSlice n n \ A), fP p = p := fun p hp ↦
      restrict_eq_self (fun _ ↦ Or.inl) (hfix ⟨p.1, Or.inl p.2⟩ (Or.inr hp))
    have hcold := isSColdSet_pyramidSlice_sdiff_digitalPyramid n hA fP hfP hfP_fix ⟨x.1, hxP⟩
    exact (edist_induce_mono (fun _ ↦ Or.inl) ⟨x.1, hxP⟩ (fP ⟨x.1, hxP⟩)).trans hcold
  · let fP' : digitalPyramidReflected n → digitalPyramidReflected n := fun p ↦
      ⟨(f ⟨p.1, Or.inr p.2⟩).1, hmaps_P' ⟨p.1, Or.inr p.2⟩ p.2⟩
    have hfP' := digitalContinuous_induce_restrict (fun _ ↦ Or.inr) hf hmaps_P'
    have hcoldP' : ((digitalGridGraph 3 3).induce (digitalPyramidReflected n)).IsSColdSet
        (Subtype.val ⁻¹' (pyramidSlice n n \ A)) 1 := by
      have himg := image_digitalPyramidReflectedIso_of_two_eq_zero n (S := pyramidSlice n n \ A)
        (fun _ hp ↦ by rw [(mem_pyramidSlice.mp hp.1).2, sub_self])
      have h := (digitalPyramidReflectedIso n).isSColdSet_image_iff.mpr
        (isSColdSet_pyramidSlice_sdiff_digitalPyramid n hA)
      rwa [himg] at h
    have hfP'_fix : ∀ p ∈ Subtype.val ⁻¹' (pyramidSlice n n \ A), fP' p = p := fun p hp ↦
      restrict_eq_self (fun _ ↦ Or.inr) (hfix ⟨p.1, Or.inr p.2⟩ (Or.inr hp))
    have hcold := hcoldP' fP' hfP' hfP'_fix ⟨x.1, hxP'⟩
    exact (edist_induce_mono (fun _ ↦ Or.inr) ⟨x.1, hxP'⟩ (fP' ⟨x.1, hxP'⟩)).trans hcold

/-- Remark 5.3 (solid half, `mainJuly20.tex:1395–1408`): for every `n : ℕ` and every subset
`A ⊆ pyramidSliceCorners n n`, `{U, L} ∪ (W_n \ A)` is a `1`-cold set for `(K_n, c_3)`. -/
theorem isSColdSet_poles_union_solidPyramidSlice_sdiff_digitalSolidPyramidSuspension (n : ℕ)
    {A : Set (Fin 3 → ℤ)} (hA : A ⊆ pyramidSliceCorners n n) :
    ((digitalGridGraph 3 3).induce (digitalSolidPyramidSuspension n)).IsSColdSet
      (Subtype.val ⁻¹' ({pyramidApex n, pyramidNadir n} ∪ (solidPyramidSlice n n \ A))) 1 := by
  rw [isSColdSet_iff]
  intro f hf hfix x
  have hmaps_Q := mapsTo_digitalSolidPyramid_of_fix_apex hf (hfix _ (Or.inl (Or.inl rfl)))
  have hmaps_Q' :=
    mapsTo_digitalSolidPyramidReflected_of_fix_nadir hf (hfix _ (Or.inl (Or.inr rfl)))
  rcases x.2 with hxQ | hxQ'
  · let fQ : digitalSolidPyramid n → digitalSolidPyramid n := fun p ↦
      ⟨(f ⟨p.1, Or.inl p.2⟩).1, hmaps_Q ⟨p.1, Or.inl p.2⟩ p.2⟩
    have hfQ := digitalContinuous_induce_restrict (fun _ ↦ Or.inl) hf hmaps_Q
    have hfQ_fix : ∀ p ∈ Subtype.val ⁻¹' insert (pyramidApex n) (solidPyramidSlice n n \ A),
        fQ p = p := by
      rintro p (hpU | hpW)
      · exact restrict_eq_self (fun _ ↦ Or.inl) (hfix ⟨p.1, Or.inl p.2⟩ (Or.inl (Or.inl hpU)))
      · exact restrict_eq_self (fun _ ↦ Or.inl) (hfix ⟨p.1, Or.inl p.2⟩ (Or.inr hpW))
    have hcold :=
      isSColdSet_insert_apex_solidPyramidSlice_sdiff_digitalSolidPyramid n hA fQ hfQ hfQ_fix
        ⟨x.1, hxQ⟩
    exact (edist_induce_mono (fun _ ↦ Or.inl) ⟨x.1, hxQ⟩ (fQ ⟨x.1, hxQ⟩)).trans hcold
  · let fQ' : digitalSolidPyramidReflected n → digitalSolidPyramidReflected n := fun p ↦
      ⟨(f ⟨p.1, Or.inr p.2⟩).1, hmaps_Q' ⟨p.1, Or.inr p.2⟩ p.2⟩
    have hfQ' := digitalContinuous_induce_restrict (fun _ ↦ Or.inr) hf hmaps_Q'
    have hcoldQ' : ((digitalGridGraph 3 3).induce (digitalSolidPyramidReflected n)).IsSColdSet
        (Subtype.val ⁻¹' insert (pyramidNadir n) (solidPyramidSlice n n \ A)) 1 := by
      have himg := image_digitalSolidPyramidReflectedIso_insert_of_two_eq_zero n
        (S := solidPyramidSlice n n \ A)
        (fun _ hp ↦ by rw [(mem_solidPyramidSlice.mp hp.1).2.2.2.2, sub_self])
      have h := (digitalSolidPyramidReflectedIso n).isSColdSet_image_iff.mpr
        (isSColdSet_insert_apex_solidPyramidSlice_sdiff_digitalSolidPyramid n hA)
      rwa [himg] at h
    have hfQ'_fix : ∀ p ∈ Subtype.val ⁻¹' insert (pyramidNadir n) (solidPyramidSlice n n \ A),
        fQ' p = p := by
      rintro p (hpL | hpW)
      · exact restrict_eq_self (fun _ ↦ Or.inr) (hfix ⟨p.1, Or.inr p.2⟩ (Or.inl (Or.inr hpL)))
      · exact restrict_eq_self (fun _ ↦ Or.inr) (hfix ⟨p.1, Or.inr p.2⟩ (Or.inr hpW))
    have hcold := hcoldQ' fQ' hfQ' hfQ'_fix ⟨x.1, hxQ'⟩
    exact (edist_induce_mono (fun _ ↦ Or.inr) ⟨x.1, hxQ'⟩ (fQ' ⟨x.1, hxQ'⟩)).trans hcold

end SuspensionTheorems

/-! ### 3. Concrete `n = 2` Witnesses and `n = 0` Sharpness Checks -/

section Witnesses

/-- Non-degenerate `n = 2` surface pyramid witness matching Figures 1 and 2 of `mainJuly20.tex`. -/
theorem pyramid_two_witness :
    gridPt 2 (-2) 0 ∈ pyramidSlice 2 2 ∧
      gridPt (-2) (-2) 0 ∈ pyramidEdgeLR 2 ∧
      gridPt 0 0 2 ∈ digitalPyramid 2 ∧
      gridPt 1 0 1 ∈ pyramidFaceF 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mem_pyramidSlice]
  · simp [mem_pyramidEdgeLR]
  · simp [mem_digitalPyramid_iff_coords]
  · simp [mem_pyramidFaceF]

/-- Non-degenerate `n = 2` solid pyramid witness distinguishing `W_2` from `P_2`. -/
theorem solidPyramid_two_witness :
    gridPt 0 0 0 ∈ solidPyramidSlice 2 2 ∧
      gridPt 0 0 0 ∈ digitalSolidPyramid 2 ∧
      gridPt 0 0 0 ∉ digitalPyramid 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mem_solidPyramidSlice]
  · simp [mem_digitalSolidPyramid_iff_coords]
  · simp [mem_digitalPyramid_iff_coords]

/-- Non-degenerate `n = 2` suspension witness matching Figure 3 of `mainJuly20.tex`. -/
theorem suspension_two_witness :
    gridPt 1 (-1) (-1) ∈ digitalPyramidSuspension 2 ∧
      gridPt 0 0 (-2) ∈ digitalPyramidSuspension 2 ∧
      gridPt 0 0 0 ∈ digitalSolidPyramidSuspension 2 ∧
      gridPt 0 0 (-2) ∈ digitalSolidPyramidSuspension 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mem_digitalPyramidSuspension_iff_coords]
  · simp [mem_digitalPyramidSuspension_iff_coords]
  · simp [mem_digitalSolidPyramidSuspension_iff_coords]
  · simp [mem_digitalSolidPyramidSuspension_iff_coords]

/-- Sharpness witness at `n = 0`: `∅` freezes `P_0 = {(0, 0, 0)}`, so `1 ≤ n` is essential for
necessity and minimality of `T_0 = {(0, 0, 0)}`. -/
theorem isFreezingSet_empty_digitalPyramid_zero :
    ((digitalGridGraph 3 3).induce (digitalPyramid 0)).IsFreezingSet ∅ := by
  intro f _ _
  funext x
  apply Subtype.ext
  change (f x).1 = x.1
  have hx := x.2; have hfx := (f x).2
  rw [mem_digitalPyramid_iff_coords] at hx hfx
  have hx2 : x.1 2 = 0 := by omega
  have hfx2 : (f x).1 2 = 0 := by omega
  have hx0 : (f x).1 0 = 0 := abs_eq_zero.mp (le_antisymm
    (le_max_left _ _ |>.trans_eq hfx.2.2 |>.trans (by omega)) (abs_nonneg _))
  have hx1 : (f x).1 1 = 0 := abs_eq_zero.mp (le_antisymm
    (le_max_right _ _ |>.trans_eq hfx.2.2 |>.trans (by omega)) (abs_nonneg _))
  have hy0 : x.1 0 = 0 := abs_eq_zero.mp (le_antisymm
    (le_max_left _ _ |>.trans_eq hx.2.2 |>.trans (by omega)) (abs_nonneg _))
  have hy1 : x.1 1 = 0 := abs_eq_zero.mp (le_antisymm
    (le_max_right _ _ |>.trans_eq hx.2.2 |>.trans (by omega)) (abs_nonneg _))
  rw [eq_gridPt (f x).1, eq_gridPt x.1, hx0, hx1, hx2, hy0, hy1, hfx2]

/-- Negative witness on `P_2`: removing `(2, -2, 0)` from `T_2` breaks freezing. -/
theorem not_isFreezingSet_pyramidSlice_diff_corner_two :
    ¬ ((digitalGridGraph 3 3).induce (digitalPyramid 2)).IsFreezingSet
        (Subtype.val ⁻¹' (pyramidSlice 2 2 \ {gridPt 2 (-2) 0})) := by
  intro hfreeze
  have hsub := pyramidSlice_subset_of_isFreezingSet_digitalPyramid (n := 2) (by decide) hfreeze
  have hc_mem : gridPt 2 (-2) 0 ∈ digitalPyramid 2 := by
    simp [mem_digitalPyramid_iff_coords]
  have hc_slice : (⟨gridPt 2 (-2) 0, hc_mem⟩ : digitalPyramid 2) ∈
      Subtype.val ⁻¹' pyramidSlice 2 2 := by
    simp [mem_pyramidSlice]
  have hdiff := hsub hc_slice
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
    and_false] at hdiff

/-- Negative witness on `Q_2`: the base `W_2` alone (missing `U = (0, 0, 2)`) fails to freeze
`Q_2`. -/
theorem not_isFreezingSet_solidPyramidSlice_two :
    ¬ ((digitalGridGraph 3 3).induce (digitalSolidPyramid 2)).IsFreezingSet
        (Subtype.val ⁻¹' solidPyramidSlice 2 2) := by
  intro hfreeze
  have hsub :=
    insert_apex_solidPyramidSlice_subset_of_isFreezingSet_digitalSolidPyramid (n := 2) (by decide)
      hfreeze
  have hU_mem : (⟨pyramidApex 2, pyramidApex_mem_digitalSolidPyramid 2⟩ :
      digitalSolidPyramid 2) ∈ Subtype.val ⁻¹' insert (pyramidApex 2) (solidPyramidSlice 2 2) :=
    Or.inl rfl
  have hU := hsub hU_mem
  simp [pyramidApex_def, mem_solidPyramidSlice] at hU

/-- Negative witness on `H_2`: `{U} ∪ T_2` (missing `L = (0, 0, -2)`) fails to freeze `H_2`, via
the upper fold `(a, b, c) ↦ (a, b, |c|)`. -/
theorem not_isFreezingSet_apex_union_pyramidSlice_suspension_two :
    ¬ ((digitalGridGraph 3 3).induce (digitalPyramidSuspension 2)).IsFreezingSet
        (Subtype.val ⁻¹' (insert (pyramidApex 2) (pyramidSlice 2 2))) := by
  intro hfreeze
  let f : digitalPyramidSuspension 2 → digitalPyramidSuspension 2 := fun p ↦
    ⟨gridPt (p.1 0) (p.1 1) |p.1 2|, by
      have hp := p.2
      rw [mem_digitalPyramidSuspension_iff_coords] at hp ⊢
      simpa using hp⟩
  have hf_cont : ((digitalGridGraph 3 3).induce (digitalPyramidSuspension 2)).DigitalContinuous
      ((digitalGridGraph 3 3).induce (digitalPyramidSuspension 2)) f := by
    intro u v huv
    rw [← Subtype.coe_inj]
    change (f u).1 = (f v).1 ∨ (digitalGridGraph 3 3).Adj (f u).1 (f v).1
    rw [eq_or_adj_digitalGridGraph_three_iff]
    have hadj := digitalGridGraph_three_three_adj_iff.mp huv
    simp only [f, gridPt_zero, gridPt_one, gridPt_two]
    exact ⟨hadj.2.1, hadj.2.2.1,
      (abs_abs_sub_abs_le_abs_sub (u.1 2) (v.1 2)).trans hadj.2.2.2⟩
  have hfix : ∀ x ∈ Subtype.val ⁻¹' (insert (pyramidApex 2) (pyramidSlice 2 2)), f x = x := by
    rintro x (hxU | hxT)
    · apply Subtype.ext
      have hx : x.1 = pyramidApex 2 := hxU
      rw [eq_gridPt (f x).1, eq_gridPt x.1]
      simp [f, hx]
    · rw [mem_pyramidSlice_iff_max] at hxT
      apply Subtype.ext
      rw [eq_gridPt (f x).1, eq_gridPt x.1]
      simp only [f, gridPt_zero, gridPt_one, gridPt_two, hxT.2]
      norm_num
  have hid := hfreeze f hf_cont hfix
  let L : digitalPyramidSuspension 2 :=
    ⟨pyramidNadir 2, pyramidNadir_mem_digitalPyramidSuspension 2⟩
  have hL := congrArg (fun p : digitalPyramidSuspension 2 ↦ p.1 2) (congrFun hid L)
  simp [f, L, pyramidNadir_two] at hL

end Witnesses

end Papers.arxiv_2304_07365
