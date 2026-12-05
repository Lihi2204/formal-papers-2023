/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.SymmDiff
public import Papers.arxiv_2305_01724.BipartiteQuiver

/-!
# Minor Distance, Adjacency, Violations, and Defect Combinatorics

This module formalizes the foundational distance, adjacency, violation, and defect definitions for
bipartite and single determinantal ideals, together with the coordinate-level equivalence between
defects and bidirectional violations:

1. **Minor variable supports, distance, and adjacency:** `minorVars ord P` is the variable
   support `V_P` of `LM(P)` under `lexOrder ord`. The distance `minorDistance ord M N` is
   `|V_M ∆ V_N| = |V_M| + |V_N| - 2 |V_M ∩ V_N|`. The bounded divisor sets
   `divMinorSet Q m K ord γ u L` (`D_u^L(A_γ)`) are finite, and `IsABAdjacent`, `IsAAdjacent`,
   and `IsAAdjacentInL` formalize `(A, B)`- and `A`-adjacency.

2. **Bipartite and single-matrix violations:** `IsViolationTriple`, `HasPointViolation`,
   `HasViolation`, and `HasStrictViolation` formalize violations between a sink minor and a
   source minor (`mem_sdiff_of_isViolationTriple` proves the violating points lie outside the
   intersection). On a single vertex matrix `A_γ`, `HasSingleViolation` and
   `HasSingleStrictViolation` operate in `(RowIdx Q m γ, ColIdx Q m γ)` coordinates (`minorCoords`).

3. **Defects, maximal defects, and transplant helpers:** `IsDefectTypeI`, `IsDefectTypeII`,
   `HasDefectTypeI`, `HasDefectTypeII`, `IsDefective`, and `IsMaximalDefectTypeI` formalize defects
   and their northwest-maximal representatives (`exists_maximalDefectTypeI`). The lemma
   `isDefective_iff_violations` proves that `(M, N)` is defective iff both `(M, N)` and `(N, M)`
   admit single-matrix violations. Shared interval transplant lemmas
   (`transplant_distance_identity`, `strictMono_transplant_coord`) support the single-matrix and
   bipartite minor transplants in `AdjacencyTransplant`.

## Main declarations

* `Papers.arxiv_2305_01724.minorVars`, `Papers.arxiv_2305_01724.minorDistance`,
  `Papers.arxiv_2305_01724.minorDistance_eq`, `Papers.arxiv_2305_01724.minorDistance_pos_iff_ne`
* `Papers.arxiv_2305_01724.divMinorSet`, `Papers.arxiv_2305_01724.minorSet_div_finite`,
  `Papers.arxiv_2305_01724.IsABAdjacent`, `Papers.arxiv_2305_01724.IsAAdjacent`,
  `Papers.arxiv_2305_01724.IsAAdjacentInL`
* `Papers.arxiv_2305_01724.IsViolationTriple`, `Papers.arxiv_2305_01724.HasPointViolation`,
  `Papers.arxiv_2305_01724.HasViolation`, `Papers.arxiv_2305_01724.HasStrictViolation`,
  `Papers.arxiv_2305_01724.mem_sdiff_of_isViolationTriple`
* `Papers.arxiv_2305_01724.minorCoords`, `Papers.arxiv_2305_01724.HasSingleViolation`,
  `Papers.arxiv_2305_01724.HasDefectTypeI`, `Papers.arxiv_2305_01724.HasDefectTypeII`,
  `Papers.arxiv_2305_01724.IsDefective`, `Papers.arxiv_2305_01724.isDefective_iff_violations`
* `Papers.arxiv_2305_01724.IsMaximalDefectTypeI`,
  `Papers.arxiv_2305_01724.IsMaximalDefectTypeII`,
  `Papers.arxiv_2305_01724.exists_maximalDefectTypeI`,
  `Papers.arxiv_2305_01724.transplant_distance_identity`,
  `Papers.arxiv_2305_01724.strictMono_fin_of_lt_succ`,
  `Papers.arxiv_2305_01724.strictMono_transplant_coord`

## Source correspondence

Corresponds to `arXiv:2305.01724v3` (`main.tex`), Sections 2.5,
2.7, and 2.8:
* Definition  and line 1407 remark → `IsViolationTriple`, `HasViolation`,
  `HasStrictViolation`, `mem_sdiff_of_isViolationTriple`.
* Definition  → `minorVars`, `minorDistance`, `minorDistance_eq`,
  `minorDistance_comm`, `minorDistance_self`, `minorDistance_pos_iff_ne`.
* Definition  → `divMinorSet`, `minorSet_div_finite`, `IsABAdjacent`,
  `IsAAdjacent`, `IsAAdjacentInL`.
* Definition  → `HasDefectTypeI`, `HasDefectTypeII`, `IsDefective`,
  `IsMaximalDefectTypeI`, `exists_maximalDefectTypeI`.
* Lemma  (first part) → `isDefective_iff_violations`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset
open scoped MonomialOrder symmDiff

/-! ### Section 1: Distance, `D_u^L(A_γ)`, and adjacency (Section 2.7) -/

section DistanceAndAdjacency

variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*}

/-- The finite set `V_P` of variables dividing the leading monomial of `P` under
`lexOrder ord`. -/
noncomputable def minorVars [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (P : MvPolynomial (LatticePoint Q m) K) : Finset (LatticePoint Q m) :=
  ((lexOrder ord).degree P).support

theorem minorVars_def [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (P : MvPolynomial (LatticePoint Q m) K) :
    minorVars ord P = ((lexOrder ord).degree P).support :=
  rfl

@[simp]
theorem minorVars_zero [CommSemiring K] (ord : LinearOrder (LatticePoint Q m)) :
    minorVars ord (0 : MvPolynomial (LatticePoint Q m) K) = ∅ := by
  simp [minorVars]

/-- The symmetric-difference distance `d(P, R) = |V_P ∆ V_R|` between the leading-monomial
variable sets of two polynomials. -/
noncomputable def minorDistance [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (P R : MvPolynomial (LatticePoint Q m) K) : ℕ :=
  (minorVars ord P ∆ minorVars ord R).card

theorem minorDistance_def [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (P R : MvPolynomial (LatticePoint Q m) K) :
    minorDistance ord P R = (minorVars ord P ∆ minorVars ord R).card :=
  rfl

/-- Symmetric-difference cardinality identity `|A ∆ B| + 2 |A ∩ B| = |A| + |B|`. -/
theorem card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α]
    (A B : Finset α) : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega

/-- Additive distance-intersection identity `d(P, R) + 2 |V_P ∩ V_R| = |V_P| + |V_R|`. -/
theorem minorDistance_add_two_mul_inter [CommSemiring K]
    (ord : LinearOrder (LatticePoint Q m)) (P R : MvPolynomial (LatticePoint Q m) K) :
    minorDistance ord P R + 2 * (minorVars ord P ∩ minorVars ord R).card =
      (minorVars ord P).card + (minorVars ord R).card :=
  card_symmDiff_add_two_mul_inter (minorVars ord P) (minorVars ord R)

/-- Explicit cardinality formula `d(P, R) = |V_P| + |V_R| - 2 |V_P ∩ V_R|`. -/
theorem minorDistance_eq [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (P R : MvPolynomial (LatticePoint Q m) K) :
    minorDistance ord P R =
      (minorVars ord P).card + (minorVars ord R).card -
        2 * (minorVars ord P ∩ minorVars ord R).card := by
  have h := minorDistance_add_two_mul_inter ord P R
  omega

/-- Symmetry of the minor distance. -/
theorem minorDistance_comm [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (P R : MvPolynomial (LatticePoint Q m) K) :
    minorDistance ord P R = minorDistance ord R P := by
  simp [minorDistance, symmDiff_comm]

/-- Distance from a polynomial to itself is zero. -/
@[simp]
theorem minorDistance_self [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (P : MvPolynomial (LatticePoint Q m) K) :
    minorDistance ord P P = 0 := by
  simp [minorDistance]

theorem minorDistance_eq_zero_iff_support_eq [CommSemiring K]
    (ord : LinearOrder (LatticePoint Q m)) (P R : MvPolynomial (LatticePoint Q m) K) :
    minorDistance ord P R = 0 ↔ minorVars ord P = minorVars ord R := by
  rw [minorDistance, Finset.card_eq_zero, Finset.symmDiff_eq_empty]

theorem minorDistance_pos_iff_support_ne [CommSemiring K]
    (ord : LinearOrder (LatticePoint Q m)) (P R : MvPolynomial (LatticePoint Q m) K) :
    0 < minorDistance ord P R ↔ minorVars ord P ≠ minorVars ord R := by
  rw [Nat.pos_iff_ne_zero, ne_eq, minorDistance_eq_zero_iff_support_eq]

/-- Two polynomials with positive minor distance are distinct. -/
theorem ne_of_minorDistance_pos [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    {P R : MvPolynomial (LatticePoint Q m) K} (h : 0 < minorDistance ord P R) :
    P ≠ R := by
  intro heq; subst heq; simp at h

/-- Leading variable support of a strict minor under a consistent order equals its diagonal. -/
theorem minorVars_pseudoMinor [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    minorVars ord (pseudoMinor Q m K γ rows cols) =
      Finset.univ.image fun i : Fin u ↦ phi Q m γ (rows i, cols i) := by
  rw [minorVars, degree_pseudoMinor K hord hrows hcols, support_diagExp]

/-- Every exponent in the leading monomial of a strict minor is at most `1`. -/
theorem degree_apply_le_one_of_mem_minorSet [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {P : MvPolynomial (LatticePoint Q m) K}
    (hP : P ∈ minorSet Q m K γ u) (x : LatticePoint Q m) :
    (lexOrder ord).degree P x ≤ 1 := by
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · simp
  · rcases hP with ⟨rows, cols, hrows, hcols, rfl⟩
    rw [degree_pseudoMinor K hord hrows hcols]
    exact diagExp_apply_le_one hrows x

/-- The leading exponent of a strict minor is the sum of unit basis vectors over `minorVars`. -/
theorem degree_eq_sum_single_minorVars [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {P : MvPolynomial (LatticePoint Q m) K}
    (hP : P ∈ minorSet Q m K γ u) :
    (lexOrder ord).degree P = ∑ p ∈ minorVars ord P, Finsupp.single p 1 := by
  ext x
  rw [Finset.sum_apply']
  by_cases hx : x ∈ minorVars ord P
  · have hsum : ∑ p ∈ minorVars ord P, (Finsupp.single p 1) x = 1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro p _ hne; exact Finsupp.single_eq_of_ne hne.symm
      · intro h; exact (h hx).elim
    rw [hsum]
    have hpos : 0 < (lexOrder ord).degree P x := by
      simpa [minorVars, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero] using hx
    exact le_antisymm (degree_apply_le_one_of_mem_minorSet hord hP x) hpos
  · have hzero : (lexOrder ord).degree P x = 0 := by
      simpa [minorVars, Finsupp.mem_support_iff] using hx
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ Finsupp.single_eq_of_ne ?_
    intro h; subst h; exact hx hp

/-- The leading variable set of a strict `u`-minor has cardinality `u`. -/
theorem card_minorVars_of_mem_minorSet [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {P : MvPolynomial (LatticePoint Q m) K}
    (hP : P ∈ minorSet Q m K γ u) :
    (minorVars ord P).card = u := by
  rcases hP with ⟨rows, cols, hrows, hcols, rfl⟩
  rw [minorVars, degree_pseudoMinor K hord hrows hcols]
  exact card_support_diagExp hrows

/-- Every variable in `minorVars ord P` for a minor `P` of `A_γ` lies in `Set.range (phi Q m γ)`. -/
theorem mem_range_phi_of_mem_minorVars [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {P : MvPolynomial (LatticePoint Q m) K}
    (hP : P ∈ minorSet Q m K γ u) {p : LatticePoint Q m} (hp : p ∈ minorVars ord P) :
    p ∈ Set.range (phi Q m γ) := by
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · rw [minorVars, MonomialOrder.degree_of_subsingleton, Finsupp.support_zero] at hp
    exact (Finset.notMem_empty _ hp).elim
  · rcases hP with ⟨rows, cols, hrows, hcols, rfl⟩
    rw [minorVars_pseudoMinor hord hrows hcols] at hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(rows i, cols i), rfl⟩

/-- Any two distinct variables in `minorVars ord P` for `P ∈ D_u(A_γ)` are in NW-SE position. -/
theorem isNWSE_of_mem_minorVars [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {P : MvPolynomial (LatticePoint Q m) K}
    (hP : P ∈ minorSet Q m K γ u) {p q : LatticePoint Q m}
    (hp : p ∈ minorVars ord P) (hq : q ∈ minorVars ord P) (hne : p ≠ q)
    {a b : RowIdx Q m γ × ColIdx Q m γ} (ha : phi Q m γ a = p) (hb : phi Q m γ b = q) :
    IsNWSE a b := by
  rcases subsingleton_or_nontrivial K with hsub | hnontriv
  · rw [minorVars, MonomialOrder.degree_of_subsingleton, Finsupp.support_zero] at hp
    exact (Finset.notMem_empty _ hp).elim
  · rcases hP with ⟨rows, cols, hrows, hcols, rfl⟩
    rw [minorVars_pseudoMinor hord hrows hcols] at hp hq
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hq
    have hij : i ≠ j := fun h ↦ by subst h; exact hne (hi.symm.trans hj)
    have ha' : a = (rows i, cols i) := phi_injective Q m γ (ha.trans hi.symm)
    have hb' : b = (rows j, cols j) := phi_injective Q m γ (hb.trans hj.symm)
    rw [ha', hb']
    exact isNWSE_diag hrows hcols hij

/-- Two strict minors of the same vertex matrix `A_γ` have positive distance iff they are
distinct polynomials. -/
theorem minorDistance_pos_iff_ne [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u₁ u₂ : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u₁) (hN : N ∈ minorSet Q m K γ u₂) :
    0 < minorDistance ord M N ↔ M ≠ N := by
  constructor
  · exact ne_of_minorDistance_pos ord
  · intro hne
    rw [minorDistance_pos_iff_support_ne]
    intro hsup
    rcases subsingleton_or_nontrivial K with hsub | hnontriv
    · exact hne (Subsingleton.elim M N)
    · have hcard : u₁ = u₂ := by
        rw [← card_minorVars_of_mem_minorSet hord hM, hsup,
          card_minorVars_of_mem_minorSet hord hN]
      subst hcard
      rcases hM with ⟨r₁, c₁, hr₁, hc₁, rfl⟩
      rcases hN with ⟨r₂, c₂, hr₂, hc₂, rfl⟩
      have hdeg : (lexOrder ord).degree (pseudoMinor Q m K γ r₁ c₁) =
          (lexOrder ord).degree (pseudoMinor Q m K γ r₂ c₂) := by
        rw [degree_eq_sum_single_minorVars hord ⟨r₁, c₁, hr₁, hc₁, rfl⟩, hsup,
          ← degree_eq_sum_single_minorVars hord ⟨r₂, c₂, hr₂, hc₂, rfl⟩]
      exact hne (pseudoMinor_eq_of_degree_eq K hord hr₁ hc₁ hr₂ hc₂ hdeg).2.2

/-- The bounded minor set `D_u^L(A_γ)` consisting of strict `u × u` minors of `A_γ` whose
leading monomial divides `L`. -/
def divMinorSet (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*) [CommRing K]
    (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices) (u : ℕ)
    (L : LatticePoint Q m →₀ ℕ) : Set (MvPolynomial (LatticePoint Q m) K) :=
  { P ∈ minorSet Q m K γ u | (lexOrder ord).degree P ≤ L }

theorem mem_divMinorSet_iff [CommRing K] (ord : LinearOrder (LatticePoint Q m))
    (γ : Fin Q.numVertices) (u : ℕ) (L : LatticePoint Q m →₀ ℕ)
    (P : MvPolynomial (LatticePoint Q m) K) :
    P ∈ divMinorSet Q m K ord γ u L ↔
      P ∈ minorSet Q m K γ u ∧ (lexOrder ord).degree P ≤ L :=
  Iff.rfl

theorem mem_divMinorSet_iff_subset [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {L : LatticePoint Q m →₀ ℕ}
    {P : MvPolynomial (LatticePoint Q m) K} :
    P ∈ divMinorSet Q m K ord γ u L ↔
      P ∈ minorSet Q m K γ u ∧ minorVars ord P ⊆ L.support := by
  rw [mem_divMinorSet_iff]
  constructor
  · rintro ⟨hP, hle⟩
    refine ⟨hP, fun x hx ↦ ?_⟩
    rw [minorVars, Finsupp.mem_support_iff] at hx
    rw [Finsupp.mem_support_iff]
    exact Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pos_iff_ne_zero.mpr hx) (hle x))
  · rintro ⟨hP, hsub⟩
    refine ⟨hP, fun x ↦ ?_⟩
    by_cases hx : x ∈ minorVars ord P
    · have hxL : 0 < L x := Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hsub hx))
      exact le_trans (degree_apply_le_one_of_mem_minorSet hord hP x) hxL
    · have hx0 : (lexOrder ord).degree P x = 0 := by
        simpa [minorVars, Finsupp.mem_support_iff] using hx
      rw [hx0]; exact Nat.zero_le _

/-- Each bounded minor set `D_u^L(A_γ)` is finite. -/
theorem minorSet_div_finite [CommRing K] (ord : LinearOrder (LatticePoint Q m))
    (γ : Fin Q.numVertices) (u : ℕ) (L : LatticePoint Q m →₀ ℕ) :
    (divMinorSet Q m K ord γ u L).Finite :=
  (minorSet_finite Q m K γ u).subset fun _ h ↦ h.1

/-- Two minors `M ∈ D_u(A_{γ₁})` and `N ∈ D_v(A_{γ₂})` are `(A, B)`-adjacent if `M ≠ N` and no
minor in `D_u^L(A_{γ₁})` or `D_v^L(A_{γ₂})` (`L = LCM(LM(M), LM(N))`) is strictly closer to the
other. -/
def IsABAdjacent (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*) [CommRing K]
    (ord : LinearOrder (LatticePoint Q m)) (γ₁ γ₂ : Fin Q.numVertices) (u v : ℕ)
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  let L := (lexOrder ord).degree M ⊔ (lexOrder ord).degree N
  M ≠ N ∧
    (∀ P ∈ divMinorSet Q m K ord γ₁ u L, ¬ minorDistance ord P N < minorDistance ord M N) ∧
    (∀ Q' ∈ divMinorSet Q m K ord γ₂ v L, ¬ minorDistance ord M Q' < minorDistance ord M N)

/-- Two minors `M, N ∈ D_u(A_γ)` are `A`-adjacent if `M ≠ N` and no `P ∈ D_u(A_γ)` has both
`d(M, P) < d(M, N)` and `d(P, N) < d(M, N)`. -/
def IsAAdjacent (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*) [CommRing K]
    (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices) (u : ℕ)
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  M ≠ N ∧
    ∀ P ∈ minorSet Q m K γ u,
      ¬ (minorDistance ord M P < minorDistance ord M N ∧
          minorDistance ord P N < minorDistance ord M N)

/-- Restricted `A`-adjacency within `D_u^L(A_γ)` where `L = LCM(LM(M), LM(N))`. -/
def IsAAdjacentInL (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*) [CommRing K]
    (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices) (u : ℕ)
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  let L := (lexOrder ord).degree M ⊔ (lexOrder ord).degree N
  M ≠ N ∧
    ∀ P ∈ divMinorSet Q m K ord γ u L,
      ¬ (minorDistance ord M P < minorDistance ord M N ∧
          minorDistance ord P N < minorDistance ord M N)

/-- `A`-adjacency implies restricted `A`-adjacency within `D_u^L(A_γ)`. -/
theorem isAAdjacentInL_of_isAAdjacent [CommRing K] (ord : LinearOrder (LatticePoint Q m))
    {γ : Fin Q.numVertices} {u : ℕ} {M N : MvPolynomial (LatticePoint Q m) K}
    (h : IsAAdjacent Q m K ord γ u M N) :
    IsAAdjacentInL Q m K ord γ u M N :=
  ⟨h.1, fun P hP ↦ h.2 P hP.1⟩

end DistanceAndAdjacency

/-! ### Section 2: Bipartite violations, single-matrix violations, and defects -/

section ViolationsAndDefects

variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {K : Type*}

/-- Predicate on three lattice points `(p_i, p_j, p_k)` forming a violation: pairwise distinct,
on the same page, with `p_i.row ≤ p_j.row < p_k.row` and `p_j.col ≤ p_i.col < p_k.col`. -/
def IsViolationTriple (p_i p_j p_k : LatticePoint Q m) : Prop :=
  p_i ≠ p_j ∧ p_j ≠ p_k ∧ p_i ≠ p_k ∧
    p_i.page = p_j.page ∧ p_j.page = p_k.page ∧
    p_i.row.val ≤ p_j.row.val ∧ p_j.row.val < p_k.row.val ∧
    p_j.col.val ≤ p_i.col.val ∧ p_i.col.val < p_k.col.val

/-- Predicate on three lattice points `(p_i, p_j, p_k)` forming a strict violation. -/
def IsStrictViolationTriple (p_i p_j p_k : LatticePoint Q m) : Prop :=
  p_i.page = p_j.page ∧ p_j.page = p_k.page ∧
    p_i.row.val < p_j.row.val ∧ p_j.row.val < p_k.row.val ∧
    p_j.col.val < p_i.col.val ∧ p_i.col.val < p_k.col.val

/-- Every strict violation triple is a violation triple. -/
theorem IsStrictViolationTriple.toViolation {p_i p_j p_k : LatticePoint Q m}
    (h : IsStrictViolationTriple p_i p_j p_k) : IsViolationTriple p_i p_j p_k := by
  refine ⟨?_, ?_, ?_, h.1, h.2.1, h.2.2.1.le, h.2.2.2.1, h.2.2.2.2.1.le, h.2.2.2.2.2⟩
  · intro heq; subst heq; exact lt_irrefl _ h.2.2.1
  · intro heq; subst heq; exact lt_irrefl _ h.2.2.2.1
  · intro heq; subst heq; exact lt_irrefl _ h.2.2.2.2.2

/-- Existence of a violation triple for two variable sets `V_M` and `V_N`. -/
def HasPointViolation (V_M V_N : Finset (LatticePoint Q m)) : Prop :=
  ∃ p_i ∈ V_M, ∃ p_j ∈ V_N, ∃ p_k ∈ V_M ∩ V_N, IsViolationTriple p_i p_j p_k

/-- Existence of a strict violation triple for two variable sets `V_M` and `V_N`. -/
def HasStrictPointViolation (V_M V_N : Finset (LatticePoint Q m)) : Prop :=
  ∃ p_i ∈ V_M, ∃ p_j ∈ V_N, ∃ p_k ∈ V_M ∩ V_N, IsStrictViolationTriple p_i p_j p_k

/-- Existence of a strict point violation implies existence of a point violation. -/
theorem hasPointViolation_of_hasStrictPointViolation {V_M V_N : Finset (LatticePoint Q m)}
    (h : HasStrictPointViolation V_M V_N) : HasPointViolation V_M V_N := by
  rcases h with ⟨p_i, hi, p_j, hj, p_k, hk, htri⟩
  exact ⟨p_i, hi, p_j, hj, p_k, hk, htri.toViolation⟩

/-- Existence of a violation of `(M, N)` with respect to `lexOrder ord`. -/
def HasViolation [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  HasPointViolation (minorVars ord M) (minorVars ord N)

/-- Existence of a strict violation of `(M, N)` with respect to `lexOrder ord`. -/
def HasStrictViolation [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  HasStrictPointViolation (minorVars ord M) (minorVars ord N)

/-- A strict violation of `(M, N)` is in particular a violation of `(M, N)`. -/
theorem hasViolation_of_hasStrictViolation [CommSemiring K]
    {ord : LinearOrder (LatticePoint Q m)} {M N : MvPolynomial (LatticePoint Q m) K}
    (h : HasStrictViolation ord M N) : HasViolation ord M N :=
  hasPointViolation_of_hasStrictPointViolation h

/-- Page coordinate of `φ_γ (r, c)` when `γ` is a sink. -/
theorem page_phiSink {γ : Fin Q.numVertices} (hγ : Q.isSink γ = true)
    (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    (phi Q m γ (r, c)).page = inArrows Q γ (colIdxSinkIso Q m hγ c).arrowIdx := by
  rw [phi_sink Q m hγ]; rfl

/-- Row coordinate of `φ_γ (r, c)` when `γ` is a sink. -/
theorem row_val_phiSink {γ : Fin Q.numVertices} (hγ : Q.isSink γ = true)
    (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    (phi Q m γ (r, c)).row.val = (rowIdxSinkIso Q m hγ r).val := by
  rw [phi_sink Q m hγ]; rfl

/-- Column coordinate of `φ_γ (r, c)` when `γ` is a sink. -/
theorem col_val_phiSink {γ : Fin Q.numVertices} (hγ : Q.isSink γ = true)
    (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    (phi Q m γ (r, c)).col.val = (colIdxSinkIso Q m hγ c).col.val := by
  rw [phi_sink Q m hγ]; rfl

/-- Page coordinate of `φ_γ (r, c)` when `γ` is a source. -/
theorem page_phiSource {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false)
    (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    (phi Q m γ (r, c)).page = outArrows Q γ (rowIdxSourceIso Q m hγ r).arrowIdx := by
  rw [phi_source Q m hγ]; rfl

/-- Row coordinate of `φ_γ (r, c)` when `γ` is a source. -/
theorem row_val_phiSource {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false)
    (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    (phi Q m γ (r, c)).row.val = (rowIdxSourceIso Q m hγ r).row.val := by
  rw [phi_source Q m hγ]; rfl

/-- Column coordinate of `φ_γ (r, c)` when `γ` is a source. -/
theorem col_val_phiSource {γ : Fin Q.numVertices} (hγ : Q.isSink γ = false)
    (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    (phi Q m γ (r, c)).col.val = (colIdxSourceIso Q m hγ c).val := by
  rw [phi_source Q m hγ]; rfl

/-- On a fixed page, coordinate order in `A_γ` agrees with natural-number `(row, col)` order. -/
theorem coord_lt_iff_val_lt_same_page {γ : Fin Q.numVertices}
    {a b : RowIdx Q m γ × ColIdx Q m γ}
    (hpage : (phi Q m γ a).page = (phi Q m γ b).page) :
    (a.1 < b.1 ↔ (phi Q m γ a).row.val < (phi Q m γ b).row.val) ∧
      (a.2 < b.2 ↔ (phi Q m γ a).col.val < (phi Q m γ b).col.val) := by
  cases hγ : Q.isSink γ
  · have har : (rowIdxSourceIso Q m hγ a.1).arrowIdx = (rowIdxSourceIso Q m hγ b.1).arrowIdx := by
      apply (outArrows Q γ).injective
      rw [← page_phiSource hγ a.1 a.2, ← page_phiSource hγ b.1 b.2]; exact hpage
    constructor
    · rw [← (rowIdxSourceIso Q m hγ).lt_iff_lt, SourceRowIdx.lt_iff,
        row_val_phiSource hγ a.1 a.2, row_val_phiSource hγ b.1 b.2]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact (lt_irrefl _ (har ▸ h)).elim
        · exact h
      · exact fun h ↦ Or.inr ⟨har, h⟩
    · rw [← (colIdxSourceIso Q m hγ).lt_iff_lt, Fin.lt_def, col_val_phiSource hγ,
        col_val_phiSource hγ]
  · have har : (colIdxSinkIso Q m hγ a.2).arrowIdx = (colIdxSinkIso Q m hγ b.2).arrowIdx := by
      apply (inArrows Q γ).injective
      rw [← page_phiSink hγ a.1 a.2, ← page_phiSink hγ b.1 b.2]; exact hpage
    constructor
    · rw [← (rowIdxSinkIso Q m hγ).lt_iff_lt, Fin.lt_def, row_val_phiSink hγ, row_val_phiSink hγ]
    · rw [← (colIdxSinkIso Q m hγ).lt_iff_lt, SinkColIdx.lt_iff,
        col_val_phiSink hγ a.1 a.2, col_val_phiSink hγ b.1 b.2]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact (lt_irrefl _ (har ▸ h)).elim
        · exact h
      · exact fun h ↦ Or.inr ⟨har, h⟩

/-- Two NW-SE positions in `A_γ` on the same page satisfy strict `(row, col)` inequalities. -/
theorem same_page_nwse_of_isNWSE {γ : Fin Q.numVertices}
    {a b : RowIdx Q m γ × ColIdx Q m γ}
    (hpage : (phi Q m γ a).page = (phi Q m γ b).page) (hnwse : IsNWSE a b) :
    ((phi Q m γ a).row.val < (phi Q m γ b).row.val ∧
        (phi Q m γ a).col.val < (phi Q m γ b).col.val) ∨
      ((phi Q m γ b).row.val < (phi Q m γ a).row.val ∧
        (phi Q m γ b).col.val < (phi Q m γ a).col.val) := by
  obtain ⟨hr, hc⟩ := coord_lt_iff_val_lt_same_page hpage
  obtain ⟨hr', hc'⟩ := coord_lt_iff_val_lt_same_page hpage.symm
  rcases hnwse with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hr.mp h1, hc.mp h2⟩
  · exact Or.inr ⟨hr'.mp h1, hc'.mp h2⟩

/-- For pairwise NW-SE variable sets `V_M` in `A_{γ₁}` and `V_N` in `A_{γ₂}`, any violation
triple `(p_i, p_j, p_k)` satisfies `p_i ∈ V_M \ V_N` and `p_j ∈ V_N \ V_M`. -/
theorem mem_sdiff_of_isViolationTriple {γ₁ γ₂ : Fin Q.numVertices}
    {V_M V_N : Finset (LatticePoint Q m)}
    (hM_nwse : ∀ p ∈ V_M, ∀ q ∈ V_M, p ≠ q →
      ∃ a b, phi Q m γ₁ a = p ∧ phi Q m γ₁ b = q ∧ IsNWSE a b)
    (hN_nwse : ∀ p ∈ V_N, ∀ q ∈ V_N, p ≠ q →
      ∃ a b, phi Q m γ₂ a = p ∧ phi Q m γ₂ b = q ∧ IsNWSE a b)
    {p_i p_j p_k : LatticePoint Q m}
    (hi : p_i ∈ V_M) (hj : p_j ∈ V_N) (htri : IsViolationTriple p_i p_j p_k) :
    p_i ∈ V_M \ V_N ∧ p_j ∈ V_N \ V_M := by
  rcases htri with ⟨hij_ne, -, -, hij_page, -, hrow, -, hcol, -⟩
  constructor
  · refine Finset.mem_sdiff.mpr ⟨hi, fun hiN ↦ ?_⟩
    obtain ⟨a, b, rfl, rfl, hnwse⟩ := hN_nwse p_i hiN p_j hj hij_ne
    rcases same_page_nwse_of_isNWSE hij_page hnwse with ⟨_, hc⟩ | ⟨hr, _⟩ <;> omega
  · refine Finset.mem_sdiff.mpr ⟨hj, fun hjM ↦ ?_⟩
    obtain ⟨a, b, rfl, rfl, hnwse⟩ := hM_nwse p_i hi p_j hjM hij_ne
    rcases same_page_nwse_of_isNWSE hij_page hnwse with ⟨_, hc⟩ | ⟨hr, _⟩ <;> omega

section CoordinateCombinatorics

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Two pairs in `α × β` are in NW-SE position when one is strictly northwest of the other. -/
def IsNWSEPair (a b : α × β) : Prop :=
  (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2)

/-- Coordinate-level single-matrix violation triple `(p, q, t)`. -/
def IsSingleViolationTriple (p q t : α × β) : Prop :=
  p ≠ q ∧ q ≠ t ∧ p ≠ t ∧ p.1 ≤ q.1 ∧ q.1 < t.1 ∧ q.2 ≤ p.2 ∧ p.2 < t.2

/-- Coordinate-level strict single-matrix violation triple `(p, q, t)`. -/
def IsSingleStrictViolationTriple (p q t : α × β) : Prop :=
  p.1 < q.1 ∧ q.1 < t.1 ∧ q.2 < p.2 ∧ p.2 < t.2

/-- Every strict single-matrix violation triple is a single-matrix violation triple. -/
theorem IsSingleStrictViolationTriple.toViolation {p q t : α × β}
    (h : IsSingleStrictViolationTriple p q t) : IsSingleViolationTriple p q t := by
  refine ⟨?_, ?_, ?_, h.1.le, h.2.1, h.2.2.1.le, h.2.2.2⟩
  · intro heq; subst heq; exact lt_irrefl _ h.1
  · intro heq; subst heq; exact lt_irrefl _ h.2.1
  · intro heq; subst heq; exact lt_irrefl _ h.2.2.2

/-- Existence of a coordinate-level single-matrix violation of `(S_M, S_N)`. -/
def HasSinglePointViolation (S_M S_N : Finset (α × β)) : Prop :=
  ∃ p ∈ S_M, ∃ q ∈ S_N, ∃ t ∈ S_M ∩ S_N, IsSingleViolationTriple p q t

/-- Existence of a coordinate-level strict single-matrix violation of `(S_M, S_N)`. -/
def HasSingleStrictPointViolation (S_M S_N : Finset (α × β)) : Prop :=
  ∃ p ∈ S_M, ∃ q ∈ S_N, ∃ t ∈ S_M ∩ S_N, IsSingleStrictViolationTriple p q t

/-- For pairwise NW-SE coordinate sets `S_M, S_N`, any single-matrix violation `(p, q, t)` has
`p ∈ S_M \ S_N` and `q ∈ S_N \ S_M`. -/
theorem mem_sdiff_of_isSingleViolationTriple {S_M S_N : Finset (α × β)}
    (hM : (S_M : Set (α × β)).Pairwise IsNWSEPair)
    (hN : (S_N : Set (α × β)).Pairwise IsNWSEPair)
    {p q t : α × β} (hp : p ∈ S_M) (hq : q ∈ S_N)
    (htri : IsSingleViolationTriple p q t) :
    p ∈ S_M \ S_N ∧ q ∈ S_N \ S_M := by
  rcases htri with ⟨hpq, -, -, hr1, -, hc2, -⟩
  constructor
  · refine Finset.mem_sdiff.mpr ⟨hp, fun hpN ↦ ?_⟩
    rcases hN hpN hq hpq with ⟨_, h⟩ | ⟨h, _⟩
    · exact not_lt_of_ge hc2 h
    · exact not_lt_of_ge hr1 h
  · refine Finset.mem_sdiff.mpr ⟨hq, fun hqM ↦ ?_⟩
    rcases hM hp hqM hpq with ⟨_, h⟩ | ⟨h, _⟩
    · exact not_lt_of_ge hc2 h
    · exact not_lt_of_ge hr1 h

/-- Coordinate inequalities defining a 5-point defect `(p_j, p_k, p_r, p_s, p_t)`:
`p_j.1 ≤ p_k.1 < p_r.1 ≤ p_s.1 < p_t.1` and `p_k.2 ≤ p_j.2 < p_s.2 ≤ p_r.2 < p_t.2`. -/
def IsDefectCoords (p_j p_k p_r p_s p_t : α × β) : Prop :=
  p_j.1 ≤ p_k.1 ∧ p_k.1 < p_r.1 ∧ p_r.1 ≤ p_s.1 ∧ p_s.1 < p_t.1 ∧
    p_k.2 ≤ p_j.2 ∧ p_j.2 < p_s.2 ∧ p_s.2 ≤ p_r.2 ∧ p_r.2 < p_t.2

/-- A 5-tuple `(p_j, p_k, p_r, p_s, p_t)` is a Type I defect of `(S_M, S_N)`. -/
def IsDefectTypeI (S_M S_N : Finset (α × β)) (p_j p_k p_r p_s p_t : α × β) : Prop :=
  p_j ∈ S_M \ S_N ∧ p_s ∈ S_M \ S_N ∧ p_k ∈ S_N \ S_M ∧ p_r ∈ S_N \ S_M ∧
    p_t ∈ S_M ∩ S_N ∧ IsDefectCoords p_j p_k p_r p_s p_t

/-- A 5-tuple `(p_j, p_k, p_r, p_s, p_t)` is a Type II defect of `(S_M, S_N)` (equivalently, a
Type I defect of `(S_N, S_M)`). -/
def IsDefectTypeII (S_M S_N : Finset (α × β)) (p_j p_k p_r p_s p_t : α × β) : Prop :=
  IsDefectTypeI S_N S_M p_j p_k p_r p_s p_t

theorem isDefectTypeII_iff (S_M S_N : Finset (α × β)) (p_j p_k p_r p_s p_t : α × β) :
    IsDefectTypeII S_M S_N p_j p_k p_r p_s p_t ↔
      p_j ∈ S_N \ S_M ∧ p_s ∈ S_N \ S_M ∧ p_k ∈ S_M \ S_N ∧ p_r ∈ S_M \ S_N ∧
        p_t ∈ S_M ∩ S_N ∧ IsDefectCoords p_j p_k p_r p_s p_t := by
  simp [IsDefectTypeII, IsDefectTypeI, Finset.inter_comm]

/-- A pair `(S_M, S_N)` is point-defective if it has a Type I or Type II defect. -/
def IsPointDefective (S_M S_N : Finset (α × β)) : Prop :=
  (∃ p_j p_k p_r p_s p_t, IsDefectTypeI S_M S_N p_j p_k p_r p_s p_t) ∨
    (∃ p_j p_k p_r p_s p_t, IsDefectTypeII S_M S_N p_j p_k p_r p_s p_t)

/-- Symmetry of coordinate-level defectiveness. -/
theorem isPointDefective_comm {S_M S_N : Finset (α × β)} :
    IsPointDefective S_M S_N ↔ IsPointDefective S_N S_M := by
  rw [IsPointDefective, IsPointDefective]; simp only [IsDefectTypeII]; exact or_comm

/-- The first three components `(p_j, p_k, p_t)` of a Type I defect form a violation of
`(S_M, S_N)`. -/
theorem IsDefectTypeI.left_violation {S_M S_N : Finset (α × β)}
    {p_j p_k p_r p_s p_t : α × β} (h : IsDefectTypeI S_M S_N p_j p_k p_r p_s p_t) :
    IsSingleViolationTriple p_j p_k p_t := by
  rcases h with ⟨hj, -, hk, -, -, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, ?_, ?_, h1, lt_of_lt_of_le h2 (le_trans h3 h4.le), h5,
    lt_trans h6 (lt_of_le_of_lt h7 h8)⟩
  · intro heq; subst heq; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hj).1
  · intro heq; subst heq; exact (lt_trans h2 (lt_of_le_of_lt h3 h4)).ne rfl
  · intro heq; subst heq; exact (lt_of_le_of_lt h1 (lt_trans h2 (lt_of_le_of_lt h3 h4))).ne rfl

/-- The last three components `(p_r, p_s, p_t)` of a Type I defect form a violation of
`(S_N, S_M)`. -/
theorem IsDefectTypeI.right_violation {S_M S_N : Finset (α × β)}
    {p_j p_k p_r p_s p_t : α × β} (h : IsDefectTypeI S_M S_N p_j p_k p_r p_s p_t) :
    IsSingleViolationTriple p_r p_s p_t := by
  rcases h with ⟨-, hs, -, hr, -, _, _, h3, h4, _, _, h7, h8⟩
  refine ⟨?_, ?_, ?_, h3, h4, h7, h8⟩
  · intro heq; subst heq; exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_sdiff.mp hs).1
  · intro heq; subst heq; exact h4.ne rfl
  · intro heq; subst heq; exact (lt_of_le_of_lt h3 h4).ne rfl

private theorem isPointDefective_of_violations {S_M S_N : Finset (α × β)}
    (hM : (S_M : Set (α × β)).Pairwise IsNWSEPair)
    (hN : (S_N : Set (α × β)).Pairwise IsNWSEPair)
    (hv1 : HasSinglePointViolation S_M S_N) (hv2 : HasSinglePointViolation S_N S_M) :
    IsPointDefective S_M S_N := by
  rcases hv1 with ⟨p₁, hp₁, q₁, hq₁, t₁, ht₁, htri₁⟩
  rcases hv2 with ⟨q₂, hq₂, p₂, hp₂, t₂, ht₂, htri₂⟩
  rw [Finset.inter_comm] at ht₂
  obtain ⟨hp₁_sd, hq₁_sd⟩ := mem_sdiff_of_isSingleViolationTriple hM hN hp₁ hq₁ htri₁
  obtain ⟨hq₂_sd, hp₂_sd⟩ := mem_sdiff_of_isSingleViolationTriple hN hM hq₂ hp₂ htri₂
  let t : α × β := if t₁.1 ≤ t₂.1 then t₂ else t₁
  have ht_inter : t ∈ S_M ∩ S_N := by dsimp [t]; split_ifs <;> [exact ht₂; exact ht₁]
  have hle_t : ∀ x ∈ S_M, x.1 ≤ t.1 → x.2 ≤ t.2 := fun x hx hle ↦ by
    by_cases heq : x = t
    · subst heq; exact le_rfl
    · rcases hM hx (Finset.mem_inter.mp ht_inter).1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.le
      · exact (not_lt_of_ge hle h1).elim
  have ht₁_1 : t₁.1 ≤ t.1 := by dsimp [t]; split_ifs with h <;> [exact h; exact le_rfl]
  have ht₂_1 : t₂.1 ≤ t.1 := by
    dsimp [t]; split_ifs with h <;> [exact le_rfl; exact (lt_of_not_ge h).le]
  have ht₁_2 := hle_t t₁ (Finset.mem_inter.mp ht₁).1 ht₁_1
  have ht₂_2 := hle_t t₂ (Finset.mem_inter.mp ht₂).1 ht₂_1
  rcases htri₁ with ⟨-, -, -, hpq₁_1, hqt₁_1, hqp₁_2, hpt₁_2⟩
  rcases htri₂ with ⟨-, -, -, hqp₂_1, hpt₂_1, hpq₂_2, hqt₂_2⟩
  have hqt₁_1' := lt_of_lt_of_le hqt₁_1 ht₁_1
  have hpt₁_2' := lt_of_lt_of_le hpt₁_2 ht₁_2
  have hpt₂_1' := lt_of_lt_of_le hpt₂_1 ht₂_1
  have hqt₂_2' := lt_of_lt_of_le hqt₂_2 ht₂_2
  have hp_ne : p₁ ≠ p₂ := by
    rintro rfl
    have hq_1 := le_trans hqp₂_1 hpq₁_1
    have hq_2 := le_trans hqp₁_2 hpq₂_2
    by_cases hq_eq : q₁ = q₂
    · subst hq_eq
      have hpeq : p₁ = q₁ := Prod.ext (le_antisymm hpq₁_1 hqp₂_1) (le_antisymm hpq₂_2 hqp₁_2)
      exact (Finset.mem_sdiff.mp hp₁_sd).2 (hpeq ▸ hq₁)
    · rcases hN hq₁ hq₂ hq_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact not_lt_of_ge hq_1 h1
      · exact not_lt_of_ge hq_2 h2
  rcases hM hp₁ hp₂ hp_ne with ⟨hp12_1, hp12_2⟩ | ⟨hp21_1, hp21_2⟩
  · have hq12_2 := lt_of_le_of_lt hqp₁_2 (lt_of_lt_of_le hp12_2 hpq₂_2)
    have hq12_1 : q₁.1 < q₂.1 := by
      rcases hN hq₁ hq₂ (fun h ↦ (h ▸ hq12_2).false) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact (lt_asymm hq12_2 h2).elim
    exact Or.inl ⟨p₁, q₁, q₂, p₂, t, hp₁_sd, hp₂_sd, hq₁_sd, hq₂_sd, ht_inter,
      hpq₁_1, hq12_1, hqp₂_1, hpt₂_1', hqp₁_2, hp12_2, hpq₂_2, hqt₂_2'⟩
  · have hq21_1 := lt_of_le_of_lt hqp₂_1 (lt_of_lt_of_le hp21_1 hpq₁_1)
    have hq21_2 : q₂.2 < q₁.2 := by
      rcases hN hq₂ hq₁ (fun h ↦ (h ▸ hq21_1).false) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (lt_asymm hq21_1 h1).elim
    exact Or.inr ⟨q₂, p₂, p₁, q₁, t, hq₂_sd, hq₁_sd, hp₂_sd, hp₁_sd,
      by rwa [Finset.inter_comm], hqp₂_1, hp21_1, hpq₁_1, hqt₁_1',
      hpq₂_2, hq21_2, hqp₁_2, hpt₁_2'⟩

/-- Coordinate-level equivalence between defects and bidirectional single-matrix violations. -/
theorem isPointDefective_iff_violations {S_M S_N : Finset (α × β)}
    (hM : (S_M : Set (α × β)).Pairwise IsNWSEPair)
    (hN : (S_N : Set (α × β)).Pairwise IsNWSEPair) :
    IsPointDefective S_M S_N ↔
      HasSinglePointViolation S_M S_N ∧ HasSinglePointViolation S_N S_M := by
  constructor
  · rintro (⟨p_j, p_k, p_r, p_s, p_t, hdef⟩ | ⟨p_j, p_k, p_r, p_s, p_t, hdef⟩)
    · exact ⟨⟨p_j, (Finset.mem_sdiff.mp hdef.1).1, p_k, (Finset.mem_sdiff.mp hdef.2.2.1).1,
        p_t, hdef.2.2.2.2.1, hdef.left_violation⟩,
        ⟨p_r, (Finset.mem_sdiff.mp hdef.2.2.2.1).1, p_s, (Finset.mem_sdiff.mp hdef.2.1).1,
        p_t, Finset.inter_comm S_M S_N ▸ hdef.2.2.2.2.1, hdef.right_violation⟩⟩
    · exact ⟨⟨p_r, (Finset.mem_sdiff.mp hdef.2.2.2.1).1, p_s, (Finset.mem_sdiff.mp hdef.2.1).1,
        p_t, Finset.inter_comm S_N S_M ▸ hdef.2.2.2.2.1, hdef.right_violation⟩,
        ⟨p_j, (Finset.mem_sdiff.mp hdef.1).1, p_k, (Finset.mem_sdiff.mp hdef.2.2.1).1,
        p_t, hdef.2.2.2.2.1, hdef.left_violation⟩⟩
  · rintro ⟨hv1, hv2⟩; exact isPointDefective_of_violations hM hN hv1 hv2

/-- A maximal Type I defect `(p_j, p_k, p_r, p_s, p_t)` of `(S_M, S_N)`: both `(p_j, p_k)` and
`(p_r, p_s)` are chosen as far northwest as possible. -/
def IsMaximalDefectTypeI (S_M S_N : Finset (α × β)) (p_j p_k p_r p_s p_t : α × β) : Prop :=
  IsDefectTypeI S_M S_N p_j p_k p_r p_s p_t ∧
    (∀ p_j' ∈ S_M, ∀ p_k' ∈ S_N, p_j'.1 ≤ p_j.1 → p_k'.1 ≤ p_k.1 →
      IsSingleViolationTriple p_j' p_k' p_t → p_j' = p_j ∧ p_k' = p_k) ∧
    (∀ p_r' ∈ S_N \ S_M, ∀ p_s' ∈ S_M \ S_N,
      p_k.1 < p_r'.1 → p_r'.1 ≤ p_r.1 → p_j.1 < p_s'.1 → p_s'.1 ≤ p_s.1 →
      IsDefectTypeI S_M S_N p_j p_k p_r' p_s' p_t → p_r' = p_r ∧ p_s' = p_s)

/-- A maximal Type II defect of `(S_M, S_N)`. -/
def IsMaximalDefectTypeII (S_M S_N : Finset (α × β)) (p_j p_k p_r p_s p_t : α × β) : Prop :=
  IsMaximalDefectTypeI S_N S_M p_j p_k p_r p_s p_t

private theorem snd_le_of_fst_le {S : Finset (α × β)}
    (hS : (S : Set (α × β)).Pairwise IsNWSEPair) {x y : α × β}
    (hx : x ∈ S) (hy : y ∈ S) (hle : x.1 ≤ y.1) : x.2 ≤ y.2 := by
  by_cases heq : x = y
  · subst heq; exact le_rfl
  · rcases hS hx hy heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2.le; exact (not_lt_of_ge hle h1).elim]

private theorem fst_lt_of_snd_lt {S : Finset (α × β)}
    (hS : (S : Set (α × β)).Pairwise IsNWSEPair) {x y : α × β}
    (hx : x ∈ S) (hy : y ∈ S) (hlt : x.2 < y.2) : x.1 < y.1 := by
  rcases hS hx hy (fun h ↦ (h ▸ hlt).false) with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact (lt_asymm hlt h2).elim

private theorem fst_le_of_snd_le {S : Finset (α × β)}
    (hS : (S : Set (α × β)).Pairwise IsNWSEPair) {x y : α × β}
    (hx : x ∈ S) (hy : y ∈ S) (hle : x.2 ≤ y.2) : x.1 ≤ y.1 := by
  by_cases heq : x = y
  · subst heq; exact le_rfl
  · rcases hS hx hy heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1.le; exact (not_lt_of_ge hle h2).elim]

private theorem rank_min_pair_eq {S₁ S₂ : Finset (α × β)}
    (hS₁ : (S₁ : Set (α × β)).Pairwise IsNWSEPair)
    (hS₂ : (S₂ : Set (α × β)).Pairwise IsNWSEPair)
    {a a' b b' : α × β} (ha' : a' ∈ S₁) (ha : a ∈ S₁) (hb' : b' ∈ S₂) (hb : b ∈ S₂)
    (ha_le : a'.1 ≤ a.1) (hb_le : b'.1 ≤ b.1)
    (hsum : (S₁.filter fun y ↦ y.1 < a.1).card + (S₂.filter fun y ↦ y.1 < b.1).card ≤
      (S₁.filter fun y ↦ y.1 < a'.1).card + (S₂.filter fun y ↦ y.1 < b'.1).card) :
    a' = a ∧ b' = b := by
  have hle1 : (S₁.filter fun y ↦ y.1 < a'.1).card ≤ (S₁.filter fun y ↦ y.1 < a.1).card :=
    Finset.card_le_card fun z hz ↦ by
      simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_of_lt_of_le hz.2 ha_le⟩
  have hle2 : (S₂.filter fun y ↦ y.1 < b'.1).card ≤ (S₂.filter fun y ↦ y.1 < b.1).card :=
    Finset.card_le_card fun z hz ↦ by
      simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_of_lt_of_le hz.2 hb_le⟩
  have hlt_card : ∀ {S : Finset (α × β)} {x y : α × β}, x ∈ S → x.1 < y.1 →
      (S.filter fun z ↦ z.1 < x.1).card < (S.filter fun z ↦ z.1 < y.1).card := fun hx hlt ↦
    Finset.card_lt_card ⟨fun z hz ↦ by
      simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩,
      fun hs ↦ lt_irrefl _ (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hx, hlt⟩))).2⟩
  constructor
  · by_contra hne
    have hlt : a'.1 < a.1 := by
      rcases hS₁ ha' ha hne with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact (not_lt_of_ge ha_le h1).elim
    have := hlt_card ha' hlt
    omega
  · by_contra hne
    have hlt : b'.1 < b.1 := by
      rcases hS₂ hb' hb hne with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact (not_lt_of_ge hb_le h1).elim
    have := hlt_card hb' hlt
    omega

/-- Existence of a maximal Type I defect whenever a Type I defect exists. -/
theorem exists_maximalDefectTypeI {S_M S_N : Finset (α × β)}
    (hM : (S_M : Set (α × β)).Pairwise IsNWSEPair)
    (hN : (S_N : Set (α × β)).Pairwise IsNWSEPair)
    {p_j₀ p_k₀ p_r₀ p_s₀ p_t : α × β}
    (hdef : IsDefectTypeI S_M S_N p_j₀ p_k₀ p_r₀ p_s₀ p_t) :
    ∃ p_j p_k p_r p_s, IsMaximalDefectTypeI S_M S_N p_j p_k p_r p_s p_t := by
  classical
  let rankM : α × β → ℕ := fun x ↦ (S_M.filter fun y ↦ y.1 < x.1).card
  let rankN : α × β → ℕ := fun x ↦ (S_N.filter fun y ↦ y.1 < x.1).card
  let C₁ := (S_M ×ˢ S_N).filter fun pq ↦
    pq.1.1 ≤ p_j₀.1 ∧ pq.2.1 ≤ p_k₀.1 ∧ IsSingleViolationTriple pq.1 pq.2 p_t
  obtain ⟨⟨p_j, p_k⟩, hjk_mem, hjk_min⟩ := Finset.exists_min_image C₁
    (fun pq ↦ rankM pq.1 + rankN pq.2) ⟨(p_j₀, p_k₀), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hdef.1).1,
        (Finset.mem_sdiff.mp hdef.2.2.1).1⟩, le_rfl, le_rfl, hdef.left_violation⟩⟩
  rw [Finset.mem_filter, Finset.mem_product] at hjk_mem
  rcases hjk_mem with ⟨⟨hjM, hkN⟩, hj_le, hk_le, htri_jk⟩
  obtain ⟨hj_sd, hk_sd⟩ := mem_sdiff_of_isSingleViolationTriple hM hN hjM hkN htri_jk
  have hj_2 := snd_le_of_fst_le hM hjM (Finset.mem_sdiff.mp hdef.1).1 hj_le
  have hk_2 := snd_le_of_fst_le hN hkN (Finset.mem_sdiff.mp hdef.2.2.1).1 hk_le
  rcases hdef with ⟨_, hs₀, _, hr₀, ht, _, hk_r₀, hr_s₀, hs_t₀, _, hj_s₀, hs_r₀, hr_t₀⟩
  rcases htri_jk with ⟨-, -, -, hjk_1, -, hkj_2, -⟩
  have hdef' : IsDefectTypeI S_M S_N p_j p_k p_r₀ p_s₀ p_t :=
    ⟨hj_sd, hs₀, hk_sd, hr₀, ht, hjk_1, lt_of_le_of_lt hk_le hk_r₀, hr_s₀, hs_t₀,
      hkj_2, lt_of_le_of_lt hj_2 hj_s₀, hs_r₀, hr_t₀⟩
  let C₂ := ((S_N \ S_M) ×ˢ (S_M \ S_N)).filter fun rs ↦ IsDefectTypeI S_M S_N p_j p_k rs.1 rs.2 p_t
  obtain ⟨⟨p_r, p_s⟩, hrs_mem, hrs_min⟩ := Finset.exists_min_image C₂
    (fun rs ↦ rankN rs.1 + rankM rs.2) ⟨(p_r₀, p_s₀), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hr₀, hs₀⟩, hdef'⟩⟩
  rw [Finset.mem_filter, Finset.mem_product] at hrs_mem
  refine ⟨p_j, p_k, p_r, p_s, hrs_mem.2, ?_, ?_⟩
  · intro p_j' hj'M p_k' hk'N hj'_le hk'_le htri'
    exact rank_min_pair_eq hM hN hj'M hjM hk'N hkN hj'_le hk'_le
      (hjk_min (p_j', p_k') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj'M, hk'N⟩,
        le_trans hj'_le hj_le, le_trans hk'_le hk_le, htri'⟩))
  · intro p_r' hr'_sd p_s' hs'_sd _ hr'_le _ hs'_le hdef_rs'
    exact rank_min_pair_eq hN hM (Finset.mem_sdiff.mp hr'_sd).1
      (Finset.mem_sdiff.mp hrs_mem.1.1).1 (Finset.mem_sdiff.mp hs'_sd).1
      (Finset.mem_sdiff.mp hrs_mem.1.2).1 hr'_le hs'_le
      (hrs_min (p_r', p_s') (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hr'_sd, hs'_sd⟩, hdef_rs'⟩))

/-- Transpose symmetry (`Prod.swap` + swapping `S_M` and `S_N`) preserves maximal Type I
defects. -/
theorem isMaximalDefectTypeI_swap {S_M S_N : Finset (α × β)}
    (hM : (S_M : Set (α × β)).Pairwise IsNWSEPair)
    (hN : (S_N : Set (α × β)).Pairwise IsNWSEPair)
    {p_j p_k p_r p_s p_t : α × β}
    (hmax : IsMaximalDefectTypeI S_M S_N p_j p_k p_r p_s p_t) :
    IsMaximalDefectTypeI (S_N.image Prod.swap) (S_M.image Prod.swap)
      p_k.swap p_j.swap p_s.swap p_r.swap p_t.swap := by
  have hsd : ∀ {A B : Finset (α × β)} {x : α × β},
      x.swap ∈ A.image Prod.swap \ B.image Prod.swap ↔ x ∈ A \ B := fun {A B x} ↦ by
    simp [Finset.mem_sdiff, Finset.mem_image]
  have hin : ∀ {A B : Finset (α × β)} {x : α × β},
      x.swap ∈ A.image Prod.swap ∩ B.image Prod.swap ↔ x ∈ A ∩ B := fun {A B x} ↦ by
    simp [Finset.mem_inter, Finset.mem_image]
  rcases hmax with ⟨⟨hj_sd, hs_sd, hk_sd, hr_sd, ht_mem, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    hmax1, hmax2⟩
  refine ⟨⟨hsd.mpr hk_sd, hsd.mpr hr_sd, hsd.mpr hj_sd, hsd.mpr hs_sd,
    hin.mpr (Finset.inter_comm S_M S_N ▸ ht_mem), h5, h6, h7, h8, h1, h2, h3, h4⟩, ?_, ?_⟩
  · intro p' hp' q' hq' hp_le hq_le htri
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    rcases htri with ⟨hne1, hne2, hne3, hc1, hc2, hc3, hc4⟩
    have htri' : IsSingleViolationTriple q p p_t :=
      ⟨fun h ↦ hne1 (congrArg Prod.swap h.symm), fun h ↦ hne3 (congrArg Prod.swap h),
        fun h ↦ hne2 (congrArg Prod.swap h), hc3, hc4, hc1, hc2⟩
    obtain ⟨hq_eq, hp_eq⟩ := hmax1 q hq p hp
      (fst_le_of_snd_le hM hq (Finset.mem_sdiff.mp hj_sd).1 hq_le)
      (fst_le_of_snd_le hN hp (Finset.mem_sdiff.mp hk_sd).1 hp_le) htri'
    exact ⟨congrArg Prod.swap hp_eq, congrArg Prod.swap hq_eq⟩
  · intro r' hr' s' hs' hjr' hr'r hks' hs's hdef'
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hr').1
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hs').1
    rcases hdef' with ⟨-, -, -, -, -, c1, c2, c3, c4, c5, c6, c7, c8⟩
    have hdef₁ : IsDefectTypeI S_M S_N p_j p_k r₁ s₁ p_t :=
      ⟨hj_sd, hsd.mp hr', hk_sd, hsd.mp hs', ht_mem, c5, c6, c7, c8, c1, c2, c3, c4⟩
    obtain ⟨hr_eq, hs_eq⟩ := hmax2 r₁ (hsd.mp hs') s₁ (hsd.mp hr')
      (fst_lt_of_snd_lt hN (Finset.mem_sdiff.mp hk_sd).1 hr₁ hks')
      (fst_le_of_snd_le hN hr₁ (Finset.mem_sdiff.mp hr_sd).1 hs's)
      (fst_lt_of_snd_lt hM (Finset.mem_sdiff.mp hj_sd).1 hs₁ hjr')
      (fst_le_of_snd_le hM hs₁ (Finset.mem_sdiff.mp hs_sd).1 hr'r) hdef₁
    exact ⟨congrArg Prod.swap hs_eq, congrArg Prod.swap hr_eq⟩

end CoordinateCombinatorics

/-! #### Lifting single-matrix violations and defects to `minorSet Q m K γ u` -/

/-- The coordinate support `S_P` of a minor `P` of `A_γ` in `RowIdx Q m γ × ColIdx Q m γ`. -/
noncomputable def minorCoords (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*)
    [CommSemiring K] (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices)
    (P : MvPolynomial (LatticePoint Q m) K) : Finset (RowIdx Q m γ × ColIdx Q m γ) :=
  Finset.univ.filter fun rc ↦ phi Q m γ rc ∈ minorVars ord P

theorem minorCoords_def [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (γ : Fin Q.numVertices) (P : MvPolynomial (LatticePoint Q m) K) :
    minorCoords Q m K ord γ P =
      Finset.univ.filter fun rc ↦ phi Q m γ rc ∈ minorVars ord P :=
  rfl

@[simp]
theorem mem_minorCoords_iff [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (γ : Fin Q.numVertices) (P : MvPolynomial (LatticePoint Q m) K)
    (rc : RowIdx Q m γ × ColIdx Q m γ) :
    rc ∈ minorCoords Q m K ord γ P ↔ phi Q m γ rc ∈ minorVars ord P := by
  simp [minorCoords]

/-- Embedding `minorCoords` via `φ_γ` recovers `minorVars` for any minor in `D_u(A_γ)`. -/
theorem image_phi_minorCoords [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {P : MvPolynomial (LatticePoint Q m) K}
    (hP : P ∈ minorSet Q m K γ u) :
    (minorCoords Q m K ord γ P).image (phi Q m γ) = minorVars ord P := by
  ext p
  simp only [Finset.mem_image, mem_minorCoords_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hp
    obtain ⟨a, ha⟩ := mem_range_phi_of_mem_minorVars hord hP hp
    exact ⟨a, ha.symm ▸ hp, ha⟩

/-- The coordinate support of a strict `u`-minor has cardinality `u`. -/
theorem card_minorCoords_of_mem_minorSet [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {P : MvPolynomial (LatticePoint Q m) K}
    (hP : P ∈ minorSet Q m K γ u) :
    (minorCoords Q m K ord γ P).card = u := by
  rw [← Finset.card_image_of_injective _ (phi_injective Q m γ),
    image_phi_minorCoords hord hP, card_minorVars_of_mem_minorSet hord hP]

/-- Coordinate support of a strict minor is pairwise NW-SE. -/
theorem isNWSEPair_minorCoords [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ} {P : MvPolynomial (LatticePoint Q m) K}
    (hP : P ∈ minorSet Q m K γ u) :
    (minorCoords Q m K ord γ P : Set (RowIdx Q m γ × ColIdx Q m γ)).Pairwise IsNWSEPair := by
  intro a ha b hb hab
  have ha' : phi Q m γ a ∈ minorVars ord P := (mem_minorCoords_iff ord γ P a).mp ha
  have hb' : phi Q m γ b ∈ minorVars ord P := (mem_minorCoords_iff ord γ P b).mp hb
  exact isNWSE_of_mem_minorVars hord hP ha' hb' (fun h ↦ hab (phi_injective Q m γ h)) rfl rfl

/-- Coordinate support of an explicit `pseudoMinor` equals the image of its diagonal indices. -/
theorem minorCoords_pseudoMinor [CommRing K] [Nontrivial K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    minorCoords Q m K ord γ (pseudoMinor Q m K γ rows cols) =
      Finset.univ.image fun i : Fin u ↦ (rows i, cols i) := by
  ext rc
  rw [mem_minorCoords_iff, minorVars_pseudoMinor hord hrows hcols]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, phi_injective Q m γ hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, congrArg (phi Q m γ) hi⟩⟩

/-- Single-matrix violation of `(M, N)` in the coordinate space of `A_γ`. -/
def HasSingleViolation (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*)
    [CommSemiring K] (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices)
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  HasSinglePointViolation (minorCoords Q m K ord γ M) (minorCoords Q m K ord γ N)

/-- Strict single-matrix violation of `(M, N)` in the coordinate space of `A_γ`. -/
def HasSingleStrictViolation (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*)
    [CommSemiring K] (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices)
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  HasSingleStrictPointViolation (minorCoords Q m K ord γ M) (minorCoords Q m K ord γ N)

/-- Existence of a Type I defect of `(M, N)` in `A_γ`. -/
def HasDefectTypeI (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*)
    [CommSemiring K] (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices)
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  ∃ p_j p_k p_r p_s p_t,
    IsDefectTypeI (minorCoords Q m K ord γ M) (minorCoords Q m K ord γ N)
      p_j p_k p_r p_s p_t

/-- Existence of a Type II defect of `(M, N)` in `A_γ`. -/
def HasDefectTypeII (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*)
    [CommSemiring K] (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices)
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  ∃ p_j p_k p_r p_s p_t,
    IsDefectTypeII (minorCoords Q m K ord γ M) (minorCoords Q m K ord γ N)
      p_j p_k p_r p_s p_t

/-- A pair `(M, N)` of minors of `A_γ` is defective if it admits a Type I or Type II defect. -/
def IsDefective (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (K : Type*)
    [CommSemiring K] (ord : LinearOrder (LatticePoint Q m)) (γ : Fin Q.numVertices)
    (M N : MvPolynomial (LatticePoint Q m) K) : Prop :=
  HasDefectTypeI Q m K ord γ M N ∨ HasDefectTypeII Q m K ord γ M N

/-- Symmetry of single-matrix defectiveness. -/
theorem isDefective_comm [CommSemiring K] (ord : LinearOrder (LatticePoint Q m))
    (γ : Fin Q.numVertices) (M N : MvPolynomial (LatticePoint Q m) K) :
    IsDefective Q m K ord γ M N ↔ IsDefective Q m K ord γ N M := by
  rw [IsDefective, IsDefective]; simp only [HasDefectTypeI, HasDefectTypeII, IsDefectTypeII]
  exact or_comm

/-- A pair `(M, N)` of minors of `A_γ` is defective iff both `(M, N)` and `(N, M)` have
single-matrix violations. -/
theorem isDefective_iff_violations [CommRing K]
    {ord : LinearOrder (LatticePoint Q m)} {γ : Fin Q.numVertices}
    (hord : IsConsistentWith Q m ord γ) {u₁ u₂ : ℕ}
    {M N : MvPolynomial (LatticePoint Q m) K}
    (hM : M ∈ minorSet Q m K γ u₁) (hN : N ∈ minorSet Q m K γ u₂) :
    IsDefective Q m K ord γ M N ↔
      HasSingleViolation Q m K ord γ M N ∧ HasSingleViolation Q m K ord γ N M :=
  isPointDefective_iff_violations (isNWSEPair_minorCoords hord hM)
    (isNWSEPair_minorCoords hord hN)

end ViolationsAndDefects

/-! ### Section 3: Shared interval-transplant and monotonicity lemmas -/

section TransplantHelpers

private theorem card_fin_interval {u j y : ℕ} (hj : j + y ≤ u) :
    (Finset.univ.filter fun i : Fin u ↦ j ≤ i.val ∧ i.val < j + y).card = y := by
  suffices h : (Finset.univ.filter fun i : Fin u ↦ j ≤ i.val ∧ i.val < j + y).card =
      (Finset.range y).card from h.trans (Finset.card_range y)
  refine (Finset.card_bij (s := Finset.range y)
    (fun l hl ↦ (⟨j + l, by rw [Finset.mem_range] at hl; omega⟩ : Fin u)) ?_ ?_ ?_).symm
  · intro l hl
    rw [Finset.mem_range] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _ _ _ heq
    have := congrArg Fin.val heq; dsimp at this; omega
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hi1 : j ≤ i.val := hi.2.1
    have hi2 : i.val < j + y := hi.2.2
    exact ⟨i.val - j, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩

/-- Distance and support inclusion identity for replacing a contiguous `y`-element block
`[j, j + y)` in `f` with `[k, k + y)` from `g` when replaced elements avoid `range g` and
inserted elements avoid `range f`. -/
theorem transplant_distance_identity {δ : Type*} [DecidableEq δ]
    {u v : ℕ} (f : Fin u → δ) (g : Fin v → δ) (hf : Function.Injective f)
    (hg : Function.Injective g) (j y k : ℕ) (hj : j + y ≤ u) (hk : k + y ≤ v)
    (h_out_g : ∀ i : Fin u, j ≤ i.val → i.val < j + y → f i ∉ Finset.univ.image g)
    (h_out_f : ∀ l (hl : l < y), g ⟨k + l, by have := hl; omega⟩ ∉ Finset.univ.image f)
    (h : Fin u → δ)
    (hh_def : ∀ i : Fin u, h i =
      if hi : j ≤ i.val ∧ i.val < j + y then
        g ⟨k + (i.val - j), by have := hi.2; omega⟩
      else f i)
    (hh_inj : Function.Injective h) :
    Finset.univ.image h ⊆ Finset.univ.image f ∪ Finset.univ.image g ∧
      (Finset.univ.image f ∆ Finset.univ.image h).card = 2 * y ∧
      (Finset.univ.image h ∆ Finset.univ.image g).card + 2 * y =
        (Finset.univ.image f ∆ Finset.univ.image g).card := by
  classical
  set S_f := Finset.univ.image f
  set S_g := Finset.univ.image g
  set S_h := Finset.univ.image h
  have hsub : S_h ⊆ S_f ∪ S_g := by
    intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hh_def i]; split_ifs
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsdiff_fh : S_f \ S_h =
      (Finset.univ.filter fun i : Fin u ↦ j ≤ i.val ∧ i.val < j + y).image f := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      S_f, S_h]
    constructor
    · rintro ⟨⟨i, rfl⟩, hnot⟩
      refine ⟨i, by_contra fun hc ↦ hnot ⟨i, ?_⟩, rfl⟩
      rw [hh_def i, dite_eq_right hc]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, fun ⟨i', hi'⟩ ↦ ?_⟩
      rw [hh_def i'] at hi'
      split_ifs at hi' with hi'_int
      · have hmem : g ⟨k + (i'.val - j), by have := hi'_int.2; omega⟩ ∈ S_g :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [hi'] at hmem
        exact h_out_g i hi.1 hi.2 hmem
      · exact hi'_int ⟨(hf hi').symm ▸ hi.1, (hf hi').symm ▸ hi.2⟩
  have hsdiff_hf : S_h \ S_f =
      (Finset.univ.filter fun i : Fin v ↦ k ≤ i.val ∧ i.val < k + y).image g := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      S_h, S_f]
    constructor
    · rintro ⟨⟨i, rfl⟩, hnot⟩
      have hi : j ≤ i.val ∧ i.val < j + y :=
        by_contra fun hc ↦ hnot ⟨i, by rw [hh_def i, dite_eq_right hc]⟩
      refine ⟨⟨k + (i.val - j), by have := hi.2; have := hk; omega⟩,
        ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      rw [hh_def i, dite_eq_left hi]
    · rintro ⟨i', hi', rfl⟩
      have hl : i'.val - k < y := by omega
      have hj_lt : j + (i'.val - k) < u := by omega
      refine ⟨⟨⟨j + (i'.val - k), hj_lt⟩, ?_⟩, fun ⟨a, ha⟩ ↦ h_out_f (i'.val - k) hl ?_⟩
      · have hcond : j ≤ (⟨j + (i'.val - k), hj_lt⟩ : Fin u).val ∧
            (⟨j + (i'.val - k), hj_lt⟩ : Fin u).val < j + y := by dsimp; omega
        rw [hh_def _, dite_eq_left hcond]
        congr 1; exact Fin.ext (by dsimp; omega)
      · have hkeq : (⟨k + (i'.val - k), by omega⟩ : Fin v) = i' := Fin.ext (by dsimp; omega)
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [hkeq]; exact ha⟩
  have hcard_fh : (S_f \ S_h).card = y := by
    rw [hsdiff_fh, Finset.card_image_of_injective _ hf, card_fin_interval hj]
  have hcard_hf : (S_h \ S_f).card = y := by
    rw [hsdiff_hf, Finset.card_image_of_injective _ hg, card_fin_interval hk]
  have hdist_fh : (S_f ∆ S_h).card = 2 * y := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, hcard_fh, hcard_hf]
    omega
  have hinter_hg : S_h ∩ S_g = (S_f ∩ S_g) ∪ (S_h \ S_f) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨fun ⟨hx_h, hx_g⟩ ↦
      if hx_f : x ∈ S_f then Or.inl ⟨hx_f, hx_g⟩ else Or.inr ⟨hx_h, hx_f⟩, ?_⟩
    rintro (⟨hx_f, hx_g⟩ | ⟨hx_h, hx_f⟩)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx_f
      have hnot : ¬ (j ≤ i.val ∧ i.val < j + y) := fun h ↦ h_out_g i h.1 h.2 hx_g
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [hh_def i, dite_eq_right hnot]⟩,
        hx_g⟩
    · refine ⟨hx_h, ?_⟩
      have hx_in : x ∈ S_h \ S_f := Finset.mem_sdiff.mpr ⟨hx_h, hx_f⟩
      rw [hsdiff_hf] at hx_in
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hx_in
      exact Finset.mem_image_of_mem g (Finset.mem_univ i')
  have hdisj_hg : Disjoint (S_f ∩ S_g) (S_h \ S_f) := by
    rw [Finset.disjoint_left]
    exact fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hcard_inter : (S_h ∩ S_g).card = (S_f ∩ S_g).card + y := by
    rw [hinter_hg, Finset.card_union_of_disjoint hdisj_hg, hcard_hf]
  have h1 := card_symmDiff_add_two_mul_inter S_h S_g
  have h2 := card_symmDiff_add_two_mul_inter S_f S_g
  have hcu : S_h.card = u := by rw [Finset.card_image_of_injective _ hh_inj, Finset.card_fin]
  have hcf : S_f.card = u := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  rw [hcu, hcard_inter] at h1; rw [hcf] at h2
  exact ⟨hsub, hdist_fh, by omega⟩

/-- A function on `Fin u` is strictly monotone if every adjacent pair increases strictly. -/
theorem strictMono_fin_of_lt_succ {α : Type*} [Preorder α] {u : ℕ} {f : Fin u → α}
    (h : ∀ (i : ℕ) (hi : i + 1 < u), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) :
    StrictMono f := by
  have aux : ∀ d (a b : Fin u), a.val < b.val → b.val - a.val - 1 = d → f a < f b := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd
      have ha1 : a.val + 1 < u := by omega
      have hstep := h a.val ha1
      have ha_eq : (⟨a.val, by omega⟩ : Fin u) = a := Fin.ext rfl
      have hb_eq : (⟨a.val + 1, ha1⟩ : Fin u) = b := Fin.ext (by dsimp; omega)
      rwa [ha_eq, hb_eq] at hstep
    | succ d ih =>
      intro a b hab hd
      have ha1 : a.val + 1 < u := by omega
      have h1 : f a < f ⟨a.val + 1, ha1⟩ := by convert h a.val ha1
      exact lt_trans h1 (ih ⟨a.val + 1, ha1⟩ b (by dsimp; omega) (by dsimp; omega))
  exact fun a b hab ↦ aux (b.val - a.val - 1) a b hab rfl

/-- Monotonicity criterion for a transplanted coordinate sequence `h`: if `f` and `g` are strictly
increasing along `φ` and the two splice boundary inequalities hold, then `φ ∘ h` is strictly
increasing. -/
theorem strictMono_transplant_coord {u v : ℕ} {δ γ : Type*} [Preorder γ]
    (φ : δ → γ) (f : Fin u → δ) (g : Fin v → δ)
    (hf : StrictMono (φ ∘ f)) (hg : StrictMono (φ ∘ g))
    (j y k : ℕ) (hy : 0 < y) (hj : j + y ≤ u) (hk : k + y ≤ v)
    (h : Fin u → δ)
    (hh_def : ∀ i : Fin u, h i =
      if hi : j ≤ i.val ∧ i.val < j + y then
        g ⟨k + (i.val - j), by have := hi.2; omega⟩
      else f i)
    (h_left : 0 < j → φ (f ⟨j - 1, by omega⟩) < φ (g ⟨k, by have := hy; have := hk; omega⟩))
    (h_right : ∀ (hju : j + y < u),
      φ (g ⟨k + y - 1, by have := hy; have := hk; omega⟩) < φ (f ⟨j + y, hju⟩)) :
    StrictMono (φ ∘ h) := by
  refine strictMono_fin_of_lt_succ fun i hi ↦ ?_
  change φ (h ⟨i, by omega⟩) < φ (h ⟨i + 1, hi⟩)
  by_cases h1 : j ≤ i ∧ i < j + y <;> by_cases h2 : j ≤ i + 1 ∧ i + 1 < j + y
  · have hlt_v : k + (i - j) < k + (i + 1 - j) := by have := h1.1; omega
    rw [hh_def _, hh_def _, dite_eq_left (by dsimp; exact h1), dite_eq_left (by dsimp; exact h2)]
    exact hg (Fin.mk_lt_mk.mpr hlt_v)
  · have hlt_u : j + y < u := by omega
    rw [hh_def _, hh_def _, dite_eq_left (by dsimp; exact h1), dite_eq_right (by dsimp; exact h2)]
    have e1 : (⟨k + (i - j), by have := h1.2; have := hk; omega⟩ : Fin v) =
        ⟨k + y - 1, by have := hy; have := hk; omega⟩ := Fin.ext (by dsimp; omega)
    have e2 : (⟨i + 1, hi⟩ : Fin u) = ⟨j + y, hlt_u⟩ := Fin.ext (by dsimp; omega)
    rw [e1, e2]; exact h_right hlt_u
  · have hpos : 0 < j := by omega
    rw [hh_def _, hh_def _, dite_eq_right (by dsimp; exact h1), dite_eq_left (by dsimp; exact h2)]
    have e1 : (⟨i, by omega⟩ : Fin u) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have e2 : (⟨k + (i + 1 - j), by have := h2.2; have := hk; omega⟩ : Fin v) =
        ⟨k, by have := hy; have := hk; omega⟩ := Fin.ext (by dsimp; omega)
    rw [e1, e2]; exact h_left hpos
  · rw [hh_def _, hh_def _, dite_eq_right (by dsimp; exact h1), dite_eq_right (by dsimp; exact h2)]
    exact hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))

end TransplantHelpers

end Papers.arxiv_2305_01724
