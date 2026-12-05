module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Christina M Cole, Chris
   Peterson, Michael Kirby, "ReLU Neural Networks, Polyhedral Decompositions, and Persistent
   Homology", arXiv:2306.17418, https://arxiv.org/abs/2306.17418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17418.Defs

import TauCeti.Analysis.Convex.Exposed

/-!
# LP Redundancy Elimination, Minimal Irredundant Subsystems, and Active Bits

Formalizes the linear-programming redundancy criterion, iterative redundancy
removal, minimal irredundant half-space subsystems `(A', c')`, geometric facet cardinality
invariance, index uniqueness under pairwise non-positively-proportional rows, the proportional-row
non-uniqueness counterexample, and active/inactive bits from Section 2.3 of
Liu–Cole–Peterson–Kirby (`arXiv:2306.17418v1`, `arXiv.tex`).

## Main declarations

- **LP redundancy criterion**: `deletedPolyhedron`, `IsRedundantRow`,
  `isRedundantRow_iff`, `isRedundantRow_iff_sSup_le`, `isRedundantRow_iff_sSup_le_of_nonempty`.
- **Minimal irredundant subsystems**: `subPolyhedron`, `IsMinimalIrredundantSubset`,
  `isMinimalIrredundantSubset_iff_erase`, `exists_isMinimalIrredundantSubset_subset`,
  `exists_isMinimalIrredundantSubset`, `isIrredundantHalfspaceRep_of_isMinimalIrredundantSubset`,
  `facetEquivOfMinimalIrredundant`, `card_eq_of_isMinimalIrredundantSubset`,
  `PairwiseNonPosProportional`, `mem_isMinimalIrredundantSubset_iff`,
  `existsUnique_isMinimalIrredundantSubset`, `exists_two_minimalIrredundantSubsets_reluFFNN`.
- **Active bits**: `ReluFFNN.IsActiveBit`, `ReluFFNN.IsActiveBitIn`,
  `ReluFFNN.isActiveBitIn_iff_isActiveBit`.

## Source correspondence

- Section 2.3 (`\label{prob:LP}`, `arXiv.tex` lines 282–298): `deletedPolyhedron`,
  `IsRedundantRow`, `isRedundantRow_iff_sSup_le`, `IsMinimalIrredundantSubset`,
  `exists_isMinimalIrredundantSubset_subset`, `card_eq_of_isMinimalIrredundantSubset`,
  `existsUnique_isMinimalIrredundantSubset`, `exists_two_minimalIrredundantSubsets_reluFFNN`,
  `ReluFFNN.IsActiveBit`, `ReluFFNN.IsActiveBitIn`, `ReluFFNN.isActiveBitIn_iff_isActiveBit`.

## Formalization notes

In Section 2.3 (`arXiv.tex` line 282), positively proportional rows in `(A, c)` yield multiple
index-minimal irredundant subsets (`exists_two_minimalIrredundantSubsets_reluFFNN`), although the
cardinality of every minimal irredundant subset equals the number of geometric facets
(`card_eq_of_isMinimalIrredundantSubset`) and `PairwiseNonPosProportional` restores exact index
uniqueness (`existsUnique_isMinimalIrredundantSubset`). See `Papers/arxiv_2306_17418/README.md`.
-/

public section

noncomputable section
open Set Filter Topology Matrix Optimization.LatticeFree
open scoped BigOperators

namespace Papers.arxiv_2306_17418

/-! ### 1. LP Redundancy Elimination and Minimal Irredundant Subsystems -/

section LPRedundancy

variable {ι : Type*} {m : ℕ}

/-- Feasible polyhedron `\tilde{A} x ≤ \tilde{c}` obtained by deleting the `i`-th inequality from
`Ax ≤ c`. -/
@[expose] def deletedPolyhedron (a : ι → Fin m → ℝ) (c : ι → ℝ) (i : ι) : Set (Fin m → ℝ) :=
  {x | ∀ j ≠ i, a j ⬝ᵥ x ≤ c j}
lemma deletedPolyhedron_def (a : ι → Fin m → ℝ) (c : ι → ℝ) (i : ι) :
    deletedPolyhedron a c i = {x | ∀ j ≠ i, a j ⬝ᵥ x ≤ c j} := rfl

@[simp, grind =] lemma mem_deletedPolyhedron_iff {a : ι → Fin m → ℝ} {c : ι → ℝ} {i : ι}
    {x : Fin m → ℝ} : x ∈ deletedPolyhedron a c i ↔ ∀ j ≠ i, a j ⬝ᵥ x ≤ c j := Iff.rfl

theorem halfspaceInter_subset_deletedPolyhedron (a : ι → Fin m → ℝ) (c : ι → ℝ) (i : ι) :
    halfspaceInter a c ⊆ deletedPolyhedron a c i :=
  fun _ hx j _ ↦ mem_halfspaceInter_iff.mp hx j

/-- Row `i` of `Ax ≤ c` is redundant if deleting it leaves the polyhedron unchanged. -/
@[expose] def IsRedundantRow (a : ι → Fin m → ℝ) (c : ι → ℝ) (i : ι) : Prop :=
  halfspaceInter a c = deletedPolyhedron a c i
lemma isRedundantRow_def (a : ι → Fin m → ℝ) (c : ι → ℝ) (i : ι) :
    IsRedundantRow a c i = (halfspaceInter a c = deletedPolyhedron a c i) := rfl

/-- Implication characterization of `IsRedundantRow`. -/
theorem isRedundantRow_iff {a : ι → Fin m → ℝ} {c : ι → ℝ} {i : ι} :
    IsRedundantRow a c i ↔ ∀ x, (∀ j ≠ i, a j ⬝ᵥ x ≤ c j) → a i ⬝ᵥ x ≤ c i := by
  classical
  rw [isRedundantRow_def]
  refine ⟨fun h x hx ↦ mem_halfspaceInter_iff.mp (h.symm ▸ hx) i,
    fun h ↦ Subset.antisymm (halfspaceInter_subset_deletedPolyhedron a c i) fun x hx ↦
      mem_halfspaceInter_iff.mpr fun j ↦ if hji : j = i then hji ▸ h x hx else hx j hji⟩

/-- **LP Redundancy Criterion**: when `deletedPolyhedron a c i` is nonempty,
row `i` is redundant iff `x ↦ a i ⬝ᵥ x` is bounded above on `deletedPolyhedron a c i` with
supremum at most `c i`. -/
theorem isRedundantRow_iff_sSup_le {a : ι → Fin m → ℝ} {c : ι → ℝ} {i : ι}
    (hne : (deletedPolyhedron a c i).Nonempty) :
    IsRedundantRow a c i ↔
      BddAbove ((fun x ↦ a i ⬝ᵥ x) '' deletedPolyhedron a c i) ∧
        sSup ((fun x ↦ a i ⬝ᵥ x) '' deletedPolyhedron a c i) ≤ c i := by
  rw [isRedundantRow_iff]
  refine ⟨fun h ↦ ⟨⟨c i, ?_⟩, csSup_le (hne.image _) ?_⟩, fun ⟨hbdd, hsup⟩ x hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx
  · exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans hsup

/-- Specialization of `isRedundantRow_iff_sSup_le` when `halfspaceInter a c` is nonempty. -/
theorem isRedundantRow_iff_sSup_le_of_nonempty {a : ι → Fin m → ℝ} {c : ι → ℝ} {i : ι}
    (hne : (halfspaceInter a c).Nonempty) :
    IsRedundantRow a c i ↔
      BddAbove ((fun x ↦ a i ⬝ᵥ x) '' deletedPolyhedron a c i) ∧
        sSup ((fun x ↦ a i ⬝ᵥ x) '' deletedPolyhedron a c i) ≤ c i :=
  isRedundantRow_iff_sSup_le (hne.mono (halfspaceInter_subset_deletedPolyhedron a c i))

/-- Sub-polyhedron `{x | ∀ i ∈ J, a i ⬝ᵥ x ≤ c i}` cut out by a finite subset of rows `J`. -/
@[expose] def subPolyhedron (a : ι → Fin m → ℝ) (c : ι → ℝ) (J : Finset ι) : Set (Fin m → ℝ) :=
  {x | ∀ i ∈ J, a i ⬝ᵥ x ≤ c i}
lemma subPolyhedron_def (a : ι → Fin m → ℝ) (c : ι → ℝ) (J : Finset ι) :
    subPolyhedron a c J = {x | ∀ i ∈ J, a i ⬝ᵥ x ≤ c i} := rfl

@[simp, grind =] lemma mem_subPolyhedron_iff {a : ι → Fin m → ℝ} {c : ι → ℝ} {J : Finset ι}
    {x : Fin m → ℝ} : x ∈ subPolyhedron a c J ↔ ∀ i ∈ J, a i ⬝ᵥ x ≤ c i := Iff.rfl

theorem subPolyhedron_antitone {a : ι → Fin m → ℝ} {c : ι → ℝ} {J₁ J₂ : Finset ι}
    (h : J₁ ⊆ J₂) : subPolyhedron a c J₂ ⊆ subPolyhedron a c J₁ :=
  fun _ hx i hi ↦ hx i (h hi)

theorem subPolyhedron_eq_halfspaceInter (a : ι → Fin m → ℝ) (c : ι → ℝ) (J : Finset ι) :
    subPolyhedron a c J = halfspaceInter (fun i : J ↦ a i.1) (fun i : J ↦ c i.1) := by
  ext x; simp [Subtype.forall]

theorem subPolyhedron_erase_eq [DecidableEq ι] (a : ι → Fin m → ℝ) (c : ι → ℝ) (J : Finset ι)
    (i : ι) : subPolyhedron a c (J.erase i) = {x | ∀ j ∈ J, j ≠ i → a j ⬝ᵥ x ≤ c j} := by
  ext x; simp only [mem_subPolyhedron_iff, Finset.mem_erase, mem_ofPred_eq]
  exact ⟨fun h j hj hne ↦ h j ⟨hne, hj⟩, fun h j ⟨hne, hj⟩ ↦ h j hj hne⟩

/-- A row subset `J` defines a minimal irredundant subsystem `(A', c')` of `(A, c)` if it cuts out
`halfspaceInter a c` and removing any single row `i ∈ J` strictly enlarges the solution set. -/
@[expose] def IsMinimalIrredundantSubset (a : ι → Fin m → ℝ) (c : ι → ℝ) (J : Finset ι) : Prop :=
  subPolyhedron a c J = halfspaceInter a c ∧
    ∀ i ∈ J, {x : Fin m → ℝ | ∀ j ∈ J, j ≠ i → a j ⬝ᵥ x ≤ c j} ≠ halfspaceInter a c

lemma isMinimalIrredundantSubset_def (a : ι → Fin m → ℝ) (c : ι → ℝ) (J : Finset ι) :
    IsMinimalIrredundantSubset a c J =
      (subPolyhedron a c J = halfspaceInter a c ∧
        ∀ i ∈ J, {x : Fin m → ℝ | ∀ j ∈ J, j ≠ i → a j ⬝ᵥ x ≤ c j} ≠ halfspaceInter a c) := rfl

/-- `Finset.erase` characterization of `IsMinimalIrredundantSubset` under `[DecidableEq ι]`. -/
theorem isMinimalIrredundantSubset_iff_erase [DecidableEq ι] {a : ι → Fin m → ℝ} {c : ι → ℝ}
    {J : Finset ι} : IsMinimalIrredundantSubset a c J ↔
      subPolyhedron a c J = halfspaceInter a c ∧
        ∀ i ∈ J, subPolyhedron a c (J.erase i) ≠ halfspaceInter a c := by
  rw [isMinimalIrredundantSubset_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
  rw [subPolyhedron_erase_eq]

/-- Iterative elimination from any `J₀` defining `halfspaceInter a c` produces a minimal
irredundant subset `J ⊆ J₀`. -/
theorem exists_isMinimalIrredundantSubset_subset {a : ι → Fin m → ℝ} {c : ι → ℝ}
    {J₀ : Finset ι} (hJ₀ : subPolyhedron a c J₀ = halfspaceInter a c) :
    ∃ J ⊆ J₀, IsMinimalIrredundantSubset a c J := by
  classical
  induction hcard : J₀.card generalizing J₀ with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard] at hJ₀ ⊢
    exact ⟨∅, Subset.rfl, hJ₀, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | succ n ih =>
    by_cases hmin : ∀ i ∈ J₀, subPolyhedron a c (J₀.erase i) ≠ halfspaceInter a c
    · exact ⟨J₀, Subset.rfl, isMinimalIrredundantSubset_iff_erase.mpr ⟨hJ₀, hmin⟩⟩
    · push Not at hmin; obtain ⟨i, hi, herase⟩ := hmin
      have hcard' : (J₀.erase i).card = n := by rw [Finset.card_erase_of_mem hi, hcard]; rfl
      obtain ⟨J, hJsub, hJmin⟩ := ih herase hcard'
      exact ⟨J, hJsub.trans (Finset.erase_subset i J₀), hJmin⟩

/-- Every finite linear inequality system admits at least one minimal irredundant subset `J`. -/
theorem exists_isMinimalIrredundantSubset [Finite ι] (a : ι → Fin m → ℝ) (c : ι → ℝ) :
    ∃ J : Finset ι, IsMinimalIrredundantSubset a c J := by
  classical
  let _ := Fintype.ofFinite ι
  have huniv : subPolyhedron a c Finset.univ = halfspaceInter a c := by ext x; simp
  obtain ⟨J, _, hJ⟩ := exists_isMinimalIrredundantSubset_subset huniv; exact ⟨J, hJ⟩

private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  have ⟨k, hk⟩ : ∃ k : Fin d, w k ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
    ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

/-- When `(interior (halfspaceInter a c)).Nonempty`, any minimal irredundant subset `J` yields an
`Optimization.LatticeFree.IsIrredundantHalfspaceRep` on `J`. -/
theorem isIrredundantHalfspaceRep_of_isMinimalIrredundantSubset
    {a : ι → Fin m → ℝ} {c : ι → ℝ} {J : Finset ι}
    (hint : (interior (halfspaceInter a c)).Nonempty) (hJ : IsMinimalIrredundantSubset a c J) :
    IsIrredundantHalfspaceRep (fun i : J ↦ a i.1) (fun i : J ↦ c i.1) := by
  classical
  obtain ⟨x₀, hx₀int⟩ := hint
  have hx₀P : x₀ ∈ subPolyhedron a c J := hJ.1 ▸ interior_subset hx₀int
  have hex_viol : ∀ i : J, ∃ z : Fin m → ℝ,
      (∀ j : J, j ≠ i → a j.1 ⬝ᵥ z ≤ c j.1) ∧ c i.1 < a i.1 ⬝ᵥ z := by
    intro i; by_contra hno; push Not at hno; apply hJ.2 i.1 i.2; rw [← hJ.1]
    refine Subset.antisymm (fun x hx j hj ↦ ?_) (fun x hx j hj _ ↦ hx j hj)
    by_cases hji : j = i.1
    · subst hji; exact hno x fun k hki ↦ hx k.1 k.2 (fun h ↦ hki (Subtype.ext h))
    · exact hx j hj hji
  have ha_ne : ∀ i : J, a i.1 ≠ 0 := fun i h0 ↦ by
    obtain ⟨z, _, hzgt⟩ := hex_viol i; have hx₀i := hx₀P i.1 i.2
    simp [h0] at hx₀i hzgt; linarith
  have hx₀_lt : ∀ i : J, a i.1 ⬝ᵥ x₀ < c i.1 := fun i ↦
    lt_of_le_of_ne (hx₀P i.1 i.2) fun heq ↦ by
      have hcont : Continuous fun t : ℝ ↦ x₀ + t • a i.1 :=
        continuous_const.add (continuous_id.smul continuous_const)
      have htend : Tendsto (fun t : ℝ ↦ x₀ + t • a i.1) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
        simpa [zero_smul, add_zero] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (htend.eventually (mem_interior_iff_mem_nhds.mp hx₀int))).exists
      have hle := (hJ.1 ▸ ht_mem : x₀ + t • a i.1 ∈ subPolyhedron a c J) i.1 i.2
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, heq] at hle
      nlinarith [mem_Ioi.mp ht_pos, dotProduct_self_pos_of_ne_zero (ha_ne i)]
  rw [isIrredundantHalfspaceRep_iff]
  refine ⟨ha_ne, ⟨x₀, hx₀_lt⟩, fun i ↦ ?_⟩
  obtain ⟨z, hzle, hzgt⟩ := hex_viol i
  have hden : 0 < a i.1 ⬝ᵥ z - a i.1 ⬝ᵥ x₀ := by linarith [hx₀_lt i]
  let t : ℝ := (c i.1 - a i.1 ⬝ᵥ x₀) / (a i.1 ⬝ᵥ z - a i.1 ⬝ᵥ x₀)
  have ht0 : 0 < t := div_pos (by linarith [hx₀_lt i]) hden
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one hden]; linarith
  refine ⟨(1 - t) • x₀ + t • z, ?_, fun j hji ↦ ?_⟩
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    dsimp [t]; field_simp; ring
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hx₀_lt j, hzle j hji]

lemma halfspaceFacet_sub_eq {a : ι → Fin m → ℝ} {c : ι → ℝ} {J : Finset ι}
    (hJ : subPolyhedron a c J = halfspaceInter a c) (i : J) :
    halfspaceFacet (fun k : J ↦ a k.1) (fun k : J ↦ c k.1) i = halfspaceFacet a c i.1 := by
  have hP : halfspaceInter (fun k : J ↦ a k.1) (fun k : J ↦ c k.1) = halfspaceInter a c := by
    rw [← subPolyhedron_eq_halfspaceInter, hJ]
  rw [halfspaceFacet_def, halfspaceFacet_def, hP]

/-- Canonical bijection between any minimal irredundant row subset `J` of a full-dimensional
polyhedron `P = halfspaceInter a c` and `{F | Convex.IsFacet P F}`. -/
def facetEquivOfMinimalIrredundant {a : ι → Fin m → ℝ} {c : ι → ℝ} {J : Finset ι}
    (hint : (interior (halfspaceInter a c)).Nonempty) (hJ : IsMinimalIrredundantSubset a c J) :
    J ≃ {F : Set (Fin m → ℝ) // Convex.IsFacet (halfspaceInter a c) F} := by
  classical
  have hirr := isIrredundantHalfspaceRep_of_isMinimalIrredundantSubset hint hJ
  have hP : halfspaceInter (fun k : J ↦ a k.1) (fun k : J ↦ c k.1) = halfspaceInter a c := by
    rw [← subPolyhedron_eq_halfspaceInter, hJ.1]
  refine Equiv.ofBijective (fun i : J ↦ ⟨halfspaceFacet a c i.1, ?_⟩) ⟨fun i j hij ↦ ?_, fun F ↦ ?_⟩
  · rw [← halfspaceFacet_sub_eq hJ.1 i, ← hP]; exact halfspaceFacet_isFacet hirr i
  · apply halfspaceFacet_injective hirr
    rw [halfspaceFacet_sub_eq hJ.1 i, halfspaceFacet_sub_eq hJ.1 j]; exact Subtype.mk.inj hij
  · have hF' : Convex.IsFacet (halfspaceInter (fun k : J ↦ a k.1) (fun k : J ↦ c k.1)) F.1 :=
      hP.symm ▸ F.2
    obtain ⟨i, hi⟩ := (isFacet_halfspaceInter_iff hirr).mp hF'
    exact ⟨i, Subtype.ext ((halfspaceFacet_sub_eq hJ.1 i).symm.trans hi.symm)⟩

/-- Any two minimal irredundant subsets `J₁, J₂` of a full-dimensional half-space system have the
exact same cardinality (namely, the number of geometric facets). -/
theorem card_eq_of_isMinimalIrredundantSubset {a : ι → Fin m → ℝ} {c : ι → ℝ} {J₁ J₂ : Finset ι}
    (hint : (interior (halfspaceInter a c)).Nonempty)
    (hJ₁ : IsMinimalIrredundantSubset a c J₁) (hJ₂ : IsMinimalIrredundantSubset a c J₂) :
    J₁.card = J₂.card := by
  classical
  simpa using Fintype.card_congr
    ((facetEquivOfMinimalIrredundant hint hJ₁).trans (facetEquivOfMinimalIrredundant hint hJ₂).symm)

/-- No two distinct rows `(a i, c i)` and `(a j, c j)` are positive scalar multiples of one
another. -/
@[expose] def PairwiseNonPosProportional (a : ι → Fin m → ℝ) (c : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ ∃ r : ℝ, 0 < r ∧ a j = r • a i ∧ c j = r * c i
lemma pairwiseNonPosProportional_def (a : ι → Fin m → ℝ) (c : ι → ℝ) :
    PairwiseNonPosProportional a c =
      (∀ i j, i ≠ j → ¬ ∃ r : ℝ, 0 < r ∧ a j = r • a i ∧ c j = r * c i) := rfl

lemma exists_pos_proportional_of_same_facet {a : ι → Fin m → ℝ} {c : ι → ℝ}
    {J : Finset ι} (hint : (interior (halfspaceInter a c)).Nonempty)
    (hJ : IsMinimalIrredundantSubset a c J) (i : J) {k : ι} (hak : a k ≠ 0)
    (hsub : halfspaceFacet a c i.1 ⊆ halfspaceFacet a c k) :
    ∃ r : ℝ, 0 < r ∧ a k = r • a i.1 ∧ c k = r * c i.1 := by
  classical
  have hirr := isIrredundantHalfspaceRep_of_isMinimalIrredundantSubset hint hJ
  obtain ⟨x₀, hx₀⟩ := hirr.2.1; obtain ⟨p, hpi, hpj⟩ := hirr.2.2 i
  have hp_mem : p ∈ halfspaceFacet a c i.1 := by
    rw [← halfspaceFacet_sub_eq hJ.1 i, mem_halfspaceFacet_iff]
    exact ⟨fun j ↦ if hj : j = i then hj ▸ hpi.le else (hpj j hj).le, hpi⟩
  have hpk : a k ⬝ᵥ p = c k := (mem_halfspaceFacet_iff.mp (hsub hp_mem)).2
  have hker : ∀ v : Fin m → ℝ, a i.1 ⬝ᵥ v = 0 → a k ⬝ᵥ v = 0 := by
    intro v hv
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ J.attach.erase i, a j.1 ⬝ᵥ (p + t • v) < c j.1 :=
      (Filter.eventually_all_finset _).mpr fun j hj ↦ by
        have hcont : Continuous fun t : ℝ ↦ a j.1 ⬝ᵥ (p + t • v) := by
          simp only [dotProduct]; fun_prop
        have hlt0 : a j.1 ⬝ᵥ (p + (0 : ℝ) • v) < c j.1 := by
          simpa using hpj j (Finset.ne_of_mem_erase hj)
        exact (hcont.continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const hlt0
    obtain ⟨t, ht_pos, ht_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (hev.filter_mono nhdsWithin_le_nhds)).exists
    have hpt : p + t • v ∈ halfspaceFacet a c i.1 := by
      rw [← halfspaceFacet_sub_eq hJ.1 i, mem_halfspaceFacet_iff]
      have hact : a i.1 ⬝ᵥ (p + t • v) = c i.1 := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpi, hv, mul_zero, add_zero]
      exact ⟨fun j ↦ if hj : j = i then hj ▸ hact.le
        else (ht_lt j (Finset.mem_erase.mpr ⟨hj, Finset.mem_attach _ j⟩)).le, hact⟩
    have hk_pt := (mem_halfspaceFacet_iff.mp (hsub hpt)).2
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpk] at hk_pt
    exact (mul_eq_zero.mp (by linarith)).resolve_left (mem_Ioi.mp ht_pos).ne'
  have hai_pos : 0 < a i.1 ⬝ᵥ a i.1 := dotProduct_self_pos_of_ne_zero (hirr.1 i)
  let r : ℝ := (a k ⬝ᵥ a i.1) / (a i.1 ⬝ᵥ a i.1)
  have hak_eq : a k = r • a i.1 := by
    have hdiff : (a k - r • a i.1) ⬝ᵥ (a k - r • a i.1) = 0 := by
      have horth : a i.1 ⬝ᵥ (a k - r • a i.1) = 0 := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm (a i.1) (a k)]
        dsimp [r]; rw [div_mul_cancel₀ _ hai_pos.ne', sub_self]
      rw [sub_dotProduct, hker _ horth, smul_dotProduct, horth, smul_zero, sub_zero]
    by_contra hne; exact (dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne)).ne' hdiff
  have hr_ne : r ≠ 0 := fun hr0 ↦ hak (by rw [hak_eq, hr0, zero_smul])
  have hx₀P : x₀ ∈ halfspaceInter a c := by
    rw [← hJ.1, mem_subPolyhedron_iff]; exact fun j hj ↦ (hx₀ ⟨j, hj⟩).le
  have hr_pos : 0 < r := by
    have hk_x₀ : a k ⬝ᵥ x₀ ≤ c k := mem_halfspaceInter_iff.mp hx₀P k
    have hpi' : a i.1 ⬝ᵥ p = c i.1 := hpi
    have hxi' : a i.1 ⬝ᵥ x₀ < c i.1 := hx₀ i
    rw [hak_eq, smul_dotProduct, smul_eq_mul] at hpk hk_x₀
    have hdiff : 0 < a i.1 ⬝ᵥ p - a i.1 ⬝ᵥ x₀ := by linarith
    by_contra hr_le
    have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr_le) hr_ne
    have hmul : r * (a i.1 ⬝ᵥ p - a i.1 ⬝ᵥ x₀) < 0 := mul_neg_of_neg_of_pos hr_neg hdiff
    linarith [mul_sub r (a i.1 ⬝ᵥ p) (a i.1 ⬝ᵥ x₀)]
  refine ⟨r, hr_pos, hak_eq, ?_⟩
  have hpi' : a i.1 ⬝ᵥ p = c i.1 := hpi
  rw [← hpk, ← hpi', hak_eq, smul_dotProduct, smul_eq_mul]

/-- Under `PairwiseNonPosProportional a c` and `(interior (halfspaceInter a c)).Nonempty`, a row
`k` belongs to a minimal irredundant subset `J` iff `k` is non-redundant, iff `halfspaceFacet a c k`
is a geometric facet of `halfspaceInter a c`. -/
theorem mem_isMinimalIrredundantSubset_iff [Finite ι] {a : ι → Fin m → ℝ} {c : ι → ℝ}
    {J : Finset ι} (hint : (interior (halfspaceInter a c)).Nonempty)
    (hprop : PairwiseNonPosProportional a c) (hJ : IsMinimalIrredundantSubset a c J) (k : ι) :
    (k ∈ J ↔ ¬ IsRedundantRow a c k) ∧
      (¬ IsRedundantRow a c k ↔ Convex.IsFacet (halfspaceInter a c) (halfspaceFacet a c k)) := by
  classical
  let _ := Fintype.ofFinite ι
  have hirr := isIrredundantHalfspaceRep_of_isMinimalIrredundantSubset hint hJ
  have hP : halfspaceInter (fun i : J ↦ a i.1) (fun i : J ↦ c i.1) = halfspaceInter a c := by
    rw [← subPolyhedron_eq_halfspaceInter, hJ.1]
  have h_mem_to_facet : k ∈ J → Convex.IsFacet (halfspaceInter a c) (halfspaceFacet a c k) := by
    intro hk; rw [← halfspaceFacet_sub_eq hJ.1 ⟨k, hk⟩, ← hP]
    exact halfspaceFacet_isFacet hirr ⟨k, hk⟩
  have h_facet_to_nonred : Convex.IsFacet (halfspaceInter a c) (halfspaceFacet a c k) →
      ¬ IsRedundantRow a c k := by
    intro hF hred
    have hak_ne : a k ≠ 0 := fun hak0 ↦ by
      obtain ⟨_, ⟨y, hyF⟩, hneP, _⟩ := Convex.isFacet_iff.mp hF
      have hyk : a k ⬝ᵥ y = c k := (mem_halfspaceFacet_iff.mp hyF).2
      rw [hak0, zero_dotProduct] at hyk
      refine hneP (Subset.antisymm (fun z hz ↦ (mem_halfspaceFacet_iff.mp hz).1) fun z hz ↦ ?_)
      rw [mem_halfspaceFacet_iff, hak0, zero_dotProduct]; exact ⟨hz, hyk⟩
    have hk_in : k ∈ J := by
      by_contra hk_not
      have hF' : Convex.IsFacet (halfspaceInter (fun i : J ↦ a i.1) (fun i : J ↦ c i.1))
          (halfspaceFacet a c k) := hP.symm ▸ hF
      obtain ⟨i, hi⟩ := (isFacet_halfspaceInter_iff hirr).mp hF'
      rw [halfspaceFacet_sub_eq hJ.1 i] at hi
      exact hprop i.1 k (fun h ↦ hk_not (h ▸ i.2))
        (exists_pos_proportional_of_same_facet hint hJ i hak_ne hi.symm.subset)
    obtain ⟨p, hpk, hpj⟩ := hirr.2.2 ⟨k, hk_in⟩
    have hpP : p ∈ halfspaceInter a c := by
      rw [← hJ.1, mem_subPolyhedron_iff]
      exact fun r hr ↦ if hrk : r = k then hrk ▸ hpk.le
        else (hpj ⟨r, hr⟩ (fun h ↦ hrk (congrArg Subtype.val h))).le
    have hlt_other : ∀ j ≠ k, a j ≠ 0 → a j ⬝ᵥ p < c j := by
      intro j hjk haj; by_cases hjJ : j ∈ J
      · exact hpj ⟨j, hjJ⟩ (fun h ↦ hjk (congrArg Subtype.val h))
      · refine lt_of_le_of_ne (mem_halfspaceInter_iff.mp hpP j) fun heq ↦ ?_
        have hp_intr : p ∈ intrinsicInterior ℝ (halfspaceFacet a c k) := by
          rw [← halfspaceFacet_sub_eq hJ.1 ⟨k, hk_in⟩,
            mem_intrinsicInterior_halfspaceFacet_iff hirr ⟨k, hk_in⟩]
          exact ⟨hpk, fun r hr ↦ hpj r hr⟩
        have hsub_le : halfspaceFacet a c k ⊆ {x | a j ⬝ᵥ x ≤ c j} :=
          fun _ hx ↦ mem_halfspaceInter_iff.mp hx.1 j
        have hexp : IsExposed ℝ (halfspaceFacet a c k)
            (halfspaceFacet a c k ∩ halfspaceFacet a c j) := by
          have h1 : halfspaceFacet a c k ∩ halfspaceFacet a c j =
              {x ∈ halfspaceFacet a c k | c j ≤ a j ⬝ᵥ x} := by
            ext x; simp only [mem_inter_iff, mem_halfspaceFacet_iff, mem_ofPred_eq]
            exact ⟨fun ⟨⟨hx, hxk⟩, _, hxj⟩ ↦ ⟨⟨hx, hxk⟩, hxj.ge⟩,
              fun ⟨⟨hx, hxk⟩, hge⟩ ↦ ⟨⟨hx, hxk⟩, hx, le_antisymm (hx j) hge⟩⟩
          rw [h1]
          let l : StrongDual ℝ (Fin m → ℝ) := ∑ r : Fin m, a j r • ContinuousLinearMap.proj r
          have hl_eq : ∀ x, l x = a j ⬝ᵥ x := fun x ↦ by simp [l, dotProduct]
          refine fun _ ↦ ⟨l, Subset.antisymm (fun x ⟨hxk, hge⟩ ↦ ⟨hxk, fun y hyk ↦ ?_⟩)
            (fun x ⟨hxk, hmax⟩ ↦ ⟨hxk, ?_⟩)⟩
          · have hyj := hsub_le hyk; rw [hl_eq x, hl_eq y]; exact le_trans hyj hge
          · have hle := hmax p (intrinsicInterior_subset hp_intr)
            rw [hl_eq x, hl_eq p, heq] at hle; exact hle
        have heq_sub : halfspaceFacet a c k ∩ halfspaceFacet a c j = halfspaceFacet a c k :=
          hexp.eq_of_mem_intrinsicInterior ⟨intrinsicInterior_subset hp_intr, hpP, heq⟩ hp_intr
        have hsub_kj : halfspaceFacet a c k ⊆ halfspaceFacet a c j := by
          rw [← heq_sub]; exact inter_subset_right
        exact hprop k j hjk.symm
          (exists_pos_proportional_of_same_facet hint hJ ⟨k, hk_in⟩ haj hsub_kj)
    let S_nz : Finset ι := (Finset.univ.erase k).filter fun j ↦ a j ≠ 0
    have hcont : ∀ j ∈ S_nz, Continuous fun t : ℝ ↦ a j ⬝ᵥ (p + t • a k) :=
      fun j _ ↦ by simp only [dotProduct]; fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ S_nz, a j ⬝ᵥ (p + t • a k) < c j :=
      (Filter.eventually_all_finset S_nz).mpr fun j hj ↦ by
        obtain ⟨hmem_er, haj⟩ := Finset.mem_filter.mp hj
        have hlt0 : a j ⬝ᵥ (p + (0 : ℝ) • a k) < c j := by
          simpa using hlt_other j (Finset.ne_of_mem_erase hmem_er) haj
        exact ((hcont j hj).continuousAt (x := (0 : ℝ))).eventually_lt continuousAt_const hlt0
    obtain ⟨t, ht_pos, ht_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (hev.filter_mono nhdsWithin_le_nhds)).exists
    have hdel : p + t • a k ∈ deletedPolyhedron a c k := fun j hjk ↦ by
      by_cases haj : a j = 0
      · simpa [haj] using mem_halfspaceInter_iff.mp hpP j
      · exact (ht_lt j (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, haj⟩)).le
    have hle := mem_halfspaceInter_iff.mp (hred ▸ hdel : p + t • a k ∈ halfspaceInter a c) k
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpk] at hle
    nlinarith [mem_Ioi.mp ht_pos, dotProduct_self_pos_of_ne_zero (hirr.1 ⟨k, hk_in⟩)]
  have h_nonred_to_mem : ¬ IsRedundantRow a c k → k ∈ J := fun hnred ↦ by
    by_contra hk_not; apply hnred; rw [isRedundantRow_iff]; intro x hx
    have hxJ : x ∈ subPolyhedron a c J := fun j hj ↦ hx j (fun h ↦ hk_not (h ▸ hj))
    exact mem_halfspaceInter_iff.mp (hJ.1 ▸ hxJ) k
  refine ⟨⟨fun hk ↦ h_facet_to_nonred (h_mem_to_facet hk), h_nonred_to_mem⟩,
    ⟨fun hnred ↦ h_mem_to_facet (h_nonred_to_mem hnred), h_facet_to_nonred⟩⟩

/-- **Exact uniqueness of minimal irredundant subsystem**: when `halfspaceInter a c` is
full-dimensional and `PairwiseNonPosProportional a c` holds, there is a unique minimal irredundant
subset `J`, equal to `{k | ¬ IsRedundantRow a c k}` and `{k | Convex.IsFacet P (halfspaceFacet
a c k)}`. -/
theorem existsUnique_isMinimalIrredundantSubset [Finite ι]
    {a : ι → Fin m → ℝ} {c : ι → ℝ} (hint : (interior (halfspaceInter a c)).Nonempty)
    (hprop : PairwiseNonPosProportional a c) :
    ∃! J : Finset ι, IsMinimalIrredundantSubset a c J := by
  obtain ⟨J₀, hJ₀⟩ := exists_isMinimalIrredundantSubset a c
  refine ⟨J₀, hJ₀, fun J hJ ↦ Finset.ext fun k ↦ ?_⟩
  rw [(mem_isMinimalIrredundantSubset_iff hint hprop hJ k).1,
    (mem_isMinimalIrredundantSubset_iff hint hprop hJ₀ k).1]

/-- **Discrepancy counterexample 4 (non-uniqueness of index subset `(A', c')`)**: a 1-hidden-layer
ReLU network `N : ReluFFNN 1` (`width = ![1, 2, 1]`, `W_1 = [[1], [2]], b_1 = [0, 0]`) with two
distinct nonzero hidden rows where for `s = fun _ ↦ false`, `N.polyhedron s = (-∞, 0]` is
full-dimensional yet admits two distinct minimal irredundant subsets `{⟨0, 0⟩}` and `{⟨0, 1⟩}`. -/
theorem exists_two_minimalIrredundantSubsets_reluFFNN :
    ∃ (N : ReluFFNN 1) (s : N.HiddenNode → Bool) (J₁ J₂ : Finset N.HiddenNode),
      (∀ j, N.hiddenWeight 0 j ≠ 0) ∧
      (interior (N.polyhedron s)).Nonempty ∧
      J₁ ≠ J₂ ∧
      IsMinimalIrredundantSubset (N.constraintRow s) (N.constraintRHS s) J₁ ∧
      IsMinimalIrredundantSubset (N.constraintRow s) (N.constraintRHS s) J₂ := by
  let W₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 1 else 2
  let W₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let N : ReluFFNN 1 :=
    { width := ![1, 2, 1]
      params := fun k ↦ match k with | ⟨0, _⟩ => (W₁, 0) | ⟨1, _⟩ => (W₂, 0) }
  let s : N.HiddenNode → Bool := fun _ ↦ false
  let j0 : Fin (N.hiddenWidth 0) := ⟨0, by decide⟩
  let j1 : Fin (N.hiddenWidth 0) := ⟨1, by decide⟩
  let r0 : Fin N.inputDim := ⟨0, by decide⟩
  let p₀ : N.HiddenNode := ⟨0, j0⟩; let p₁ : N.HiddenNode := ⟨0, j1⟩
  have hw : ∀ j, N.hiddenWeight 0 j ≠ 0 := by
    intro j h0; rw [ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def] at h0
    fin_cases j
    · have h := congrFun h0 r0; change W₁ 0 0 = 0 at h; norm_num [W₁] at h
    · have h := congrFun h0 r0; change W₁ 1 0 = 0 at h; norm_num [W₁] at h
  have hrow0 : ∀ x : Fin N.inputDim → ℝ,
      (N.constraintRow s p₀ ⬝ᵥ x ≤ N.constraintRHS s p₀) ↔ x r0 ≤ 0 := fun x ↦ by
    rw [ReluFFNN.constraintRow_dotProduct_le_iff, ReluFFNN.effectiveHiddenWeight_zero,
      ReluFFNN.effectiveHiddenBias_zero]
    have hdot : N.hiddenWeight 0 j0 ⬝ᵥ x + N.hiddenBias 0 j0 = x r0 := by
      rw [ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def, ReluFFNN.hiddenBias_def,
        ReluFFNN.bias_def]
      let x' : Fin 1 → ℝ := x
      change W₁ 0 ⬝ᵥ x' + 0 = x' 0
      simp [W₁, dotProduct]
    change signOfBit false * (N.hiddenWeight 0 j0 ⬝ᵥ x + N.hiddenBias 0 j0) ≤ 0 ↔ x r0 ≤ 0
    rw [hdot, signOfBit_false, one_mul]
  have hrow1 : ∀ x : Fin N.inputDim → ℝ,
      (N.constraintRow s p₁ ⬝ᵥ x ≤ N.constraintRHS s p₁) ↔ 2 * x r0 ≤ 0 := fun x ↦ by
    rw [ReluFFNN.constraintRow_dotProduct_le_iff, ReluFFNN.effectiveHiddenWeight_zero,
      ReluFFNN.effectiveHiddenBias_zero]
    have hdot : N.hiddenWeight 0 j1 ⬝ᵥ x + N.hiddenBias 0 j1 = 2 * x r0 := by
      rw [ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def, ReluFFNN.hiddenBias_def,
        ReluFFNN.bias_def]
      let x' : Fin 1 → ℝ := x
      change W₁ 1 ⬝ᵥ x' + 0 = 2 * x' 0
      simp [W₁, dotProduct]
    change signOfBit false * (N.hiddenWeight 0 j1 ⬝ᵥ x + N.hiddenBias 0 j1) ≤ 0 ↔ 2 * x r0 ≤ 0
    rw [hdot, signOfBit_false, one_mul]
  have hpoly_eq : N.polyhedron s = {x : Fin N.inputDim → ℝ | x r0 ≤ 0} := by
    ext x; rw [ReluFFNN.mem_polyhedron_iff]; simp only [mem_ofPred_eq]
    refine ⟨fun h ↦ (hrow0 x).mp (h p₀), fun hx ⟨i, j⟩ ↦ ?_⟩
    fin_cases i; fin_cases j <;> [exact (hrow0 x).mpr hx; exact (hrow1 x).mpr (by linarith)]
  have hint : (interior (N.polyhedron s)).Nonempty := by
    rw [hpoly_eq]
    have hsub : {z : Fin N.inputDim → ℝ | z r0 < 0} ⊆ {x : Fin N.inputDim → ℝ | x r0 ≤ 0} :=
      fun z (hz : z r0 < 0) ↦ hz.le
    exact ⟨fun _ ↦ -1, interior_maximal hsub
      (isOpen_lt (continuous_apply r0) continuous_const) (by norm_num [mem_ofPred_eq])⟩
  have hJ₁ : IsMinimalIrredundantSubset (N.constraintRow s) (N.constraintRHS s) {p₀} := by
    refine ⟨?_, fun q hq hbad ↦ ?_⟩
    · rw [← ReluFFNN.polyhedron_def, hpoly_eq]; ext x
      simp only [mem_subPolyhedron_iff, Finset.mem_singleton, forall_eq, mem_ofPred_eq]
      exact hrow0 x
    · rw [Finset.mem_singleton] at hq; subst hq
      have h1 : (fun _ : Fin N.inputDim ↦ (1 : ℝ)) ∈
          {x : Fin N.inputDim → ℝ | ∀ j ∈ ({p₀} : Finset N.HiddenNode), j ≠ p₀ →
            N.constraintRow s j ⬝ᵥ x ≤ N.constraintRHS s j} := by simp
      rw [hbad, ← ReluFFNN.polyhedron_def, hpoly_eq] at h1
      change (1 : ℝ) ≤ 0 at h1; norm_num at h1
  have hJ₂ : IsMinimalIrredundantSubset (N.constraintRow s) (N.constraintRHS s) {p₁} := by
    refine ⟨?_, fun q hq hbad ↦ ?_⟩
    · rw [← ReluFFNN.polyhedron_def, hpoly_eq]; ext x
      simp only [mem_subPolyhedron_iff, Finset.mem_singleton, forall_eq, mem_ofPred_eq, hrow1]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [Finset.mem_singleton] at hq; subst hq
      have h1 : (fun _ : Fin N.inputDim ↦ (1 : ℝ)) ∈
          {x : Fin N.inputDim → ℝ | ∀ j ∈ ({p₁} : Finset N.HiddenNode), j ≠ p₁ →
            N.constraintRow s j ⬝ᵥ x ≤ N.constraintRHS s j} := by simp
      rw [hbad, ← ReluFFNN.polyhedron_def, hpoly_eq] at h1
      change (1 : ℝ) ≤ 0 at h1; norm_num at h1
  have hne_p : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg (fun p : N.HiddenNode ↦ p.2.1) h; norm_num [p₀, p₁, j0, j1] at this
  exact ⟨N, s, {p₀}, {p₁}, hw, hint, fun h ↦ hne_p (Finset.singleton_injective h), hJ₁, hJ₂⟩

end LPRedundancy

/-! ### 2. Active Bits of Activation Polyhedra -/

namespace ReluFFNN

section ActiveBits
variable {L : ℕ} (N : ReluFFNN L)

/-- Geometric facet-defining active-bit predicate: bit `p` is **active** for `N.polyhedron s` if
its active-row face `halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p` is a geometric facet
(`Convex.IsFacet`) of `N.polyhedron s`. -/
@[expose] def IsActiveBit (s : N.HiddenNode → Bool) (p : N.HiddenNode) : Prop :=
  Convex.IsFacet (N.polyhedron s) (halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p)
lemma isActiveBit_def (s : N.HiddenNode → Bool) (p : N.HiddenNode) :
    N.IsActiveBit s p =
      Convex.IsFacet (N.polyhedron s) (halfspaceFacet (N.constraintRow s) (N.constraintRHS s) p) :=
  rfl

/-- Subsystem-membership active-bit predicate with respect to a chosen irredundant subset `J`. -/
@[expose] def IsActiveBitIn (J : Finset N.HiddenNode) (p : N.HiddenNode) : Prop := p ∈ J
lemma isActiveBitIn_def (J : Finset N.HiddenNode) (p : N.HiddenNode) :
    N.IsActiveBitIn J p = (p ∈ J) := rfl

/-- When `N.polyhedron s` is full-dimensional and `PairwiseNonPosProportional` holds for `(A, c)`,
membership in any minimal irredundant subset `J` coincides with `N.IsActiveBit s p`. -/
theorem isActiveBitIn_iff_isActiveBit {s : N.HiddenNode → Bool} {J : Finset N.HiddenNode}
    (hint : (interior (N.polyhedron s)).Nonempty)
    (hprop : PairwiseNonPosProportional (N.constraintRow s) (N.constraintRHS s))
    (hJ : IsMinimalIrredundantSubset (N.constraintRow s) (N.constraintRHS s) J)
    (p : N.HiddenNode) : N.IsActiveBitIn J p ↔ N.IsActiveBit s p := by
  have h := mem_isMinimalIrredundantSubset_iff (by rwa [← polyhedron_def]) hprop hJ p
  rw [isActiveBitIn_def, isActiveBit_def, polyhedron_def]; exact h.1.trans h.2

end ActiveBits

end ReluFFNN

end Papers.arxiv_2306_17418
