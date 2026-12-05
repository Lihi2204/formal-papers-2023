module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11883.MultipleRepresentatives

import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-!
# Symmetrization of Systems of Weighted Representatives

Formalizes Section 4 (and the weighted-representative symmetrization theorem of Section 1) of
Klyachko–Terekhov (`DOR-PR-E.TEX`):

1. **Weighted representative systems and invariant families**:
   `totalWeight`, `maxTotalWeight`, `IsWeightedRepSystem`, `IsSupportHittingRepSystem`,
   `IsWeightFamilyInvariant`, `finite_totalWeight_image_of_bddAbove`, and the explicit orbit-density
   threshold set `symmetrizeWeightedRep`.
2. **Repaired symmetrization of weighted representatives** (`symmetrizeWeightedRep_spec`,
   `symmetrizeWeightedRep_spec_maxTotalWeight`, `exists_symmetrizeWeightedRep`):
   assuming a finite weight set `W ⊂ ℚ`, nonnegative finite-support functions `U → W`, uniform total
   weight bound `M` (or `BddAbove (totalWeight '' ℱ)`), and a finite weighted representative system
   `X` (`∑_{x ∈ X} F(x) ≥ 1`), the set `Y = symmetrizeWeightedRep G M X` is finite, `G`-invariant,
   intersects the positive support of every `F ∈ ℱ` (`∃ y ∈ Y, 0 < F y`), and satisfies
   `Y.ncard ≤ (X ∩ Y).ncard * M ≤ X.ncard * M`. Proved via Section 4's clamping `min (F u) 1`,
   common denominator `D`, `(G × Equiv.Perm (Fin D))` action on `U × Fin D`, and
   `symmetrizeMultiRep_spec`.

## Main declarations

- `Papers.«arxiv-2306.11883».totalWeight`, `Papers.«arxiv-2306.11883».maxTotalWeight`,
  `Papers.«arxiv-2306.11883».IsWeightedRepSystem`,
  `Papers.«arxiv-2306.11883».IsSupportHittingRepSystem`,
  `Papers.«arxiv-2306.11883».IsWeightFamilyInvariant`,
  `Papers.«arxiv-2306.11883».symmetrizeWeightedRep`.
- `Papers.«arxiv-2306.11883».finite_totalWeight_image_of_bddAbove`,
  `Papers.«arxiv-2306.11883».totalWeight_le_maxTotalWeight`,
  `Papers.«arxiv-2306.11883».maxTotalWeight_le_of_forall`,
  `Papers.«arxiv-2306.11883».exists_totalWeight_eq_maxTotalWeight`,
  `Papers.«arxiv-2306.11883».maxTotalWeight_nonneg`.
- `Papers.«arxiv-2306.11883».symmetrizeWeightedRep_spec`,
  `Papers.«arxiv-2306.11883».symmetrizeWeightedRep_spec_maxTotalWeight`,
  `Papers.«arxiv-2306.11883».exists_symmetrizeWeightedRep`.

## Source correspondence

- `DOR-PR-E.TEX`:
  - Theorem on symmetrization of systems of weighted representatives (lines 180–215, §4 lines
    617–715): `symmetrizeWeightedRep`, `symmetrizeWeightedRep_spec`,
    `symmetrizeWeightedRep_spec_maxTotalWeight`, `exists_symmetrizeWeightedRep`.
-/

public section

namespace Papers.arxiv_2306_11883

open scoped Pointwise BigOperators

/-! ### 1. Weighted Representative Systems, Total Weight, and Orbit-Density Set -/

section Defs

variable {U : Type*}

/-- The total weight `∑ᶠ u : U, F u` of a weight function `F : U → ℚ` (defaulting to `0` if
`Function.support F` is infinite). -/
noncomputable def totalWeight (F : U → ℚ) : ℚ :=
  ∑ᶠ u : U, F u

/-- Definitional equality for `totalWeight`. -/
theorem totalWeight_def (F : U → ℚ) : totalWeight F = ∑ᶠ u : U, F u := by rfl

/-- Total weight of a finitely supported function expressed as a finite sum over its support. -/
theorem totalWeight_eq_sum {F : U → ℚ} (hF : (Function.support F).Finite) :
    totalWeight F = ∑ u ∈ hF.toFinset, F u := by
  rw [totalWeight_def, finsum_eq_sum_of_support_subset F (fun _ hx ↦ hF.mem_toFinset.mpr hx)]

/-- Total weight of a pointwise nonnegative weight function is nonnegative. -/
theorem totalWeight_nonneg {F : U → ℚ} (hnonneg : ∀ u, 0 ≤ F u) : 0 ≤ totalWeight F := by
  by_cases hfin : (Function.support F).Finite
  · rw [totalWeight_eq_sum hfin]
    exact Finset.sum_nonneg fun u _ ↦ hnonneg u
  · rw [totalWeight_def, finsum_of_infinite_support hfin]

/-- A subset `X : Set U` is a *system of weighted representatives* for a family `ℱ : Set (U → ℚ)`
if `1 ≤ ∑ᶠ u : U, X.indicator F u` for every `F ∈ ℱ`. -/
def IsWeightedRepSystem (ℱ : Set (U → ℚ)) (X : Set U) : Prop :=
  ∀ F ∈ ℱ, 1 ≤ ∑ᶠ u : U, X.indicator F u

/-- Definitional equality for `IsWeightedRepSystem`. -/
theorem isWeightedRepSystem_def (ℱ : Set (U → ℚ)) (X : Set U) :
    IsWeightedRepSystem ℱ X = ∀ F ∈ ℱ, 1 ≤ ∑ᶠ u : U, X.indicator F u := by rfl

/-- Characterization of `IsWeightedRepSystem`. -/
@[simp, grind =]
theorem isWeightedRepSystem_iff {ℱ : Set (U → ℚ)} {X : Set U} :
    IsWeightedRepSystem ℱ X ↔ ∀ F ∈ ℱ, 1 ≤ ∑ᶠ u : U, X.indicator F u := by rfl

/-- Characterization of `IsWeightedRepSystem` on a finite set `X` via finite sums. -/
theorem isWeightedRepSystem_iff_sum {ℱ : Set (U → ℚ)} {X : Set U} (hX : X.Finite) :
    IsWeightedRepSystem ℱ X ↔ ∀ F ∈ ℱ, 1 ≤ ∑ x ∈ hX.toFinset, F x := by
  rw [isWeightedRepSystem_iff]
  refine forall₂_congr fun F _ ↦ ?_
  have hsub : Function.support (X.indicator F) ⊆ hX.toFinset := by
    intro u hu
    rw [Function.mem_support] at hu
    exact hX.mem_toFinset.mpr (Set.mem_of_indicator_ne_zero hu)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hsum : (∑ x ∈ hX.toFinset, X.indicator F x) = ∑ x ∈ hX.toFinset, F x :=
    Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (hX.mem_toFinset.mp hx) F
  rw [hsum]

/-- Enlarging `X ⊆ Y` preserves `IsWeightedRepSystem` for nonnegative finitely supported
families. -/
theorem IsWeightedRepSystem.mono_set {ℱ : Set (U → ℚ)} {X Y : Set U}
    (hX : IsWeightedRepSystem ℱ X) (hXY : X ⊆ Y) (hnonneg : ∀ F ∈ ℱ, ∀ u, 0 ≤ F u)
    (hfin : ∀ F ∈ ℱ, (Function.support F).Finite) :
    IsWeightedRepSystem ℱ Y := by
  rw [isWeightedRepSystem_iff] at hX ⊢
  intro F hF
  have hsuppX : Function.support (X.indicator F) ⊆ (hfin F hF).toFinset := by
    intro u hu
    rw [Function.mem_support] at hu
    have hne : F u ≠ 0 := fun h0 ↦ hu (by simp [Set.indicator, h0])
    exact (hfin F hF).mem_toFinset.mpr hne
  have hsuppY : Function.support (Y.indicator F) ⊆ (hfin F hF).toFinset := by
    intro u hu
    rw [Function.mem_support] at hu
    have hne : F u ≠ 0 := fun h0 ↦ hu (by simp [Set.indicator, h0])
    exact (hfin F hF).mem_toFinset.mpr hne
  refine (hX F hF).trans ?_
  rw [finsum_eq_sum_of_support_subset _ hsuppX, finsum_eq_sum_of_support_subset _ hsuppY]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hu : u ∈ X
  · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (hXY hu), le_refl]
  · simp only [Set.indicator]
    split_ifs <;> [exact hnonneg F hF u; exact le_rfl]

/-- A subset `X : Set U` is a *support-hitting representative system* for a family `ℱ : Set (U → ℚ)`
if every `F ∈ ℱ` assigns strictly positive weight to at least one element of `X`. -/
def IsSupportHittingRepSystem (ℱ : Set (U → ℚ)) (X : Set U) : Prop :=
  ∀ F ∈ ℱ, ∃ u ∈ X, 0 < F u

/-- Definitional equality for `IsSupportHittingRepSystem`. -/
theorem isSupportHittingRepSystem_def (ℱ : Set (U → ℚ)) (X : Set U) :
    IsSupportHittingRepSystem ℱ X = ∀ F ∈ ℱ, ∃ u ∈ X, 0 < F u := by rfl

/-- Characterization of `IsSupportHittingRepSystem`. -/
@[simp, grind =]
theorem isSupportHittingRepSystem_iff {ℱ : Set (U → ℚ)} {X : Set U} :
    IsSupportHittingRepSystem ℱ X ↔ ∀ F ∈ ℱ, ∃ u ∈ X, 0 < F u := by rfl

/-- Enlarging `X ⊆ Y` preserves `IsSupportHittingRepSystem`. -/
theorem IsSupportHittingRepSystem.mono_set {ℱ : Set (U → ℚ)} {X Y : Set U}
    (hX : IsSupportHittingRepSystem ℱ X) (hXY : X ⊆ Y) :
    IsSupportHittingRepSystem ℱ Y := by
  rw [isSupportHittingRepSystem_iff] at hX ⊢
  exact fun F hF ↦ let ⟨u, huX, hu_pos⟩ := hX F hF; ⟨u, hXY huX, hu_pos⟩

/-- Every weighted representative system for a nonnegative family is support-hitting. -/
theorem IsWeightedRepSystem.isSupportHittingRepSystem {ℱ : Set (U → ℚ)} {X : Set U}
    (hX : IsWeightedRepSystem ℱ X) (hnonneg : ∀ F ∈ ℱ, ∀ u, 0 ≤ F u) :
    IsSupportHittingRepSystem ℱ X := by
  rw [isSupportHittingRepSystem_iff]
  intro F hF
  have h1 := (isWeightedRepSystem_iff.mp hX) F hF
  by_contra hnone
  push Not at hnone
  have hind : ∀ u : U, X.indicator F u = 0 := fun u ↦ by
    by_cases hu : u ∈ X
    · rw [Set.indicator_of_mem hu]
      exact le_antisymm (hnone u hu) (hnonneg F hF u)
    · rw [Set.indicator_of_notMem hu]
  have h0 : (∑ᶠ u : U, X.indicator F u) = 0 := by simp [hind]
  linarith

/-- Maximum total weight over a family `ℱ : Set (U → ℚ)` whenever `totalWeight '' ℱ` is nonempty
and finite (and `0` otherwise). -/
noncomputable def maxTotalWeight (ℱ : Set (U → ℚ)) : ℚ :=
  by
    classical
    exact if h : (totalWeight '' ℱ).Nonempty ∧ (totalWeight '' ℱ).Finite then
      h.2.toFinset.max' ((Set.Finite.toFinset_nonempty _).mpr h.1)
    else 0

/-- Definitional equality for `maxTotalWeight`. -/
theorem maxTotalWeight_def (ℱ : Set (U → ℚ)) :
    maxTotalWeight ℱ =
      (by
        classical
        exact if h : (totalWeight '' ℱ).Nonempty ∧ (totalWeight '' ℱ).Finite then
          h.2.toFinset.max' ((Set.Finite.toFinset_nonempty _).mpr h.1)
        else 0) := by rfl

/-- The maximum total weight of the empty family is `0`. -/
@[simp]
theorem maxTotalWeight_empty : maxTotalWeight (∅ : Set (U → ℚ)) = 0 := by
  rw [maxTotalWeight_def]
  simp

/-- For a bounded family of nonnegative finite-support weight functions taking values in a finite
set `W ⊂ ℚ`, the image `totalWeight '' ℱ` is finite. -/
theorem finite_totalWeight_image_of_bddAbove {W : Set ℚ} (hW : W.Finite)
    {ℱ : Set (U → ℚ)} (hℱ : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W)
    (hbdd : BddAbove (totalWeight '' ℱ)) :
    (totalWeight '' ℱ).Finite := by
  classical
  let Wfin : Finset ℚ := hW.toFinset
  let Wpos : Finset ℚ := Wfin.filter (0 < ·)
  rcases Wpos.eq_empty_or_nonempty with hpos_empty | hpos_ne
  · refine (Set.finite_singleton (0 : ℚ)).subset ?_
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨hF_fin, hF_wt⟩ := hℱ F hF
    rw [Set.mem_singleton_iff, totalWeight_eq_sum hF_fin]
    exact Finset.sum_eq_zero fun u hu ↦ by
      have hu0 : 0 ≤ F u := (hF_wt u).1
      have huW : F u ∈ Wfin := hW.mem_toFinset.mpr (hF_wt u).2
      by_contra hne
      have hmem : F u ∈ Wpos := Finset.mem_filter.mpr ⟨huW, lt_of_le_of_ne hu0 (Ne.symm hne)⟩
      rw [hpos_empty] at hmem
      exact (Finset.notMem_empty _) hmem
  · obtain ⟨B, hB⟩ := hbdd
    let w₀ : ℚ := Wpos.min' hpos_ne
    have hw₀_pos : 0 < w₀ := (Finset.mem_filter.mp (Wpos.min'_mem hpos_ne)).2
    let N : ℕ := Nat.floor (max B 0 / w₀)
    let eval : (Wfin → Fin (N + 1)) → ℚ := fun c ↦ ∑ w : Wfin, ((c w : ℕ) : ℚ) * w.1
    refine (Set.finite_range eval).subset ?_
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨hF_fin, hF_wt⟩ := hℱ F hF
    have hcard_le : hF_fin.toFinset.card ≤ N := by
      have hbound : (hF_fin.toFinset.card : ℚ) * w₀ ≤ max B 0 := by
        calc (hF_fin.toFinset.card : ℚ) * w₀
            = ∑ _u ∈ hF_fin.toFinset, w₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ hF_fin.toFinset, F u := Finset.sum_le_sum fun u hu ↦ by
              have hu_pos : 0 < F u :=
                lt_of_le_of_ne (hF_wt u).1 (Ne.symm (hF_fin.mem_toFinset.mp hu))
              exact Wpos.min'_le _ (Finset.mem_filter.mpr ⟨hW.mem_toFinset.mpr (hF_wt u).2, hu_pos⟩)
          _ = totalWeight F := (totalWeight_eq_sum hF_fin).symm
          _ ≤ B := hB ⟨F, hF, rfl⟩
          _ ≤ max B 0 := le_max_left _ _
      exact Nat.le_floor ((le_div_iff₀ hw₀_pos).mpr hbound)
    let c : Wfin → Fin (N + 1) := fun w ↦
      ⟨(hF_fin.toFinset.filter fun u ↦ F u = w.1).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hcard_le)⟩
    refine ⟨c, ?_⟩
    have hmaps : ∀ u ∈ hF_fin.toFinset, F u ∈ Wfin :=
      fun u _ ↦ hW.mem_toFinset.mpr (hF_wt u).2
    have hfib : ∑ w ∈ Wfin, ∑ u ∈ hF_fin.toFinset with F u = w, F u =
        ∑ u ∈ hF_fin.toFinset, F u :=
      Finset.sum_fiberwise_of_maps_to hmaps F
    calc eval c = ∑ w : Wfin, ((hF_fin.toFinset.filter fun u ↦ F u = w.1).card : ℚ) * w.1 := rfl
      _ = ∑ w ∈ Wfin, ((hF_fin.toFinset.filter fun u ↦ F u = w).card : ℚ) * w := by
          rw [← Finset.sum_coe_sort Wfin]
      _ = ∑ w ∈ Wfin, ∑ _u ∈ hF_fin.toFinset with F _u = w, w := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ w ∈ Wfin, ∑ u ∈ hF_fin.toFinset with F u = w, F u := by
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
          exact (Finset.mem_filter.mp hu).2.symm
      _ = totalWeight F := by rw [hfib, ← totalWeight_eq_sum hF_fin]

/-- Every member of a bounded finite-weight-alphabet family has total weight at most
`maxTotalWeight ℱ`. -/
theorem totalWeight_le_maxTotalWeight {W : Set ℚ} (hW : W.Finite) {ℱ : Set (U → ℚ)}
    (hℱ : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W)
    (hbdd : BddAbove (totalWeight '' ℱ)) {F : U → ℚ} (hF : F ∈ ℱ) :
    totalWeight F ≤ maxTotalWeight ℱ := by
  classical
  have hne : (totalWeight '' ℱ).Nonempty := ⟨totalWeight F, F, hF, rfl⟩
  have hfin : (totalWeight '' ℱ).Finite := finite_totalWeight_image_of_bddAbove hW hℱ hbdd
  rw [maxTotalWeight_def]
  simp only [hne, hfin, and_self, ↓reduceDIte]
  exact hfin.toFinset.le_max' (totalWeight F) (hfin.mem_toFinset.mpr ⟨F, hF, rfl⟩)

/-- If every member of `ℱ` has total weight at most `M` (`0 ≤ M`), then `maxTotalWeight ℱ ≤ M`. -/
theorem maxTotalWeight_le_of_forall {ℱ : Set (U → ℚ)} {M : ℚ} (hM0 : 0 ≤ M)
    (hM : ∀ F ∈ ℱ, totalWeight F ≤ M) :
    maxTotalWeight ℱ ≤ M := by
  classical
  rw [maxTotalWeight_def]
  split_ifs with h
  · rw [Finset.max'_le_iff]
    rintro _ hmem
    obtain ⟨F, hF, rfl⟩ := h.2.mem_toFinset.mp hmem
    exact hM F hF
  · exact hM0

/-- Any nonempty bounded finite-weight-alphabet family attains `maxTotalWeight ℱ`. -/
theorem exists_totalWeight_eq_maxTotalWeight {W : Set ℚ} (hW : W.Finite) {ℱ : Set (U → ℚ)}
    (hne : ℱ.Nonempty) (hℱ : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W)
    (hbdd : BddAbove (totalWeight '' ℱ)) :
    ∃ F ∈ ℱ, totalWeight F = maxTotalWeight ℱ := by
  classical
  have himg_ne : (totalWeight '' ℱ).Nonempty := hne.image totalWeight
  have hfin : (totalWeight '' ℱ).Finite := finite_totalWeight_image_of_bddAbove hW hℱ hbdd
  rw [maxTotalWeight_def]
  simp only [himg_ne, hfin, and_self, ↓reduceDIte]
  have hmem := hfin.toFinset.max'_mem ((Set.Finite.toFinset_nonempty _).mpr himg_ne)
  obtain ⟨F, hF, hFeq⟩ := hfin.mem_toFinset.mp hmem
  exact ⟨F, hF, hFeq⟩

/-- Maximum total weight of a nonnegative weight family is nonnegative. -/
theorem maxTotalWeight_nonneg {ℱ : Set (U → ℚ)} (hnonneg : ∀ F ∈ ℱ, ∀ u, 0 ≤ F u) :
    0 ≤ maxTotalWeight ℱ := by
  classical
  rw [maxTotalWeight_def]
  split_ifs with h
  · obtain ⟨_, F, hF, _⟩ := h.1
    exact (totalWeight_nonneg (hnonneg F hF)).trans
      (h.2.toFinset.le_max' (totalWeight F) (h.2.mem_toFinset.mpr ⟨F, hF, rfl⟩))
  · exact le_rfl

section Actions

variable (G : Type*) [Group G] [MulAction G U]

/-- A family `ℱ : Set (U → ℚ)` is *`G`-invariant* if for every `g : G` and `F ∈ ℱ`, the
pullback weight function `fun u ↦ F (g • u)` also lies in `ℱ`. -/
def IsWeightFamilyInvariant (ℱ : Set (U → ℚ)) : Prop :=
  ∀ (g : G) (F : U → ℚ), F ∈ ℱ → (fun u ↦ F (g • u)) ∈ ℱ

/-- Definitional equality for `IsWeightFamilyInvariant`. -/
theorem isWeightFamilyInvariant_def (ℱ : Set (U → ℚ)) :
    IsWeightFamilyInvariant G ℱ =
      ∀ (g : G) (F : U → ℚ), F ∈ ℱ → (fun u ↦ F (g • u)) ∈ ℱ := by rfl

/-- Explicit orbit-union set for weighted representative symmetrization, guarded with
`(MulAction.orbit G y).Finite` against `Set.ncard = 0` on infinite orbits. -/
def symmetrizeWeightedRep (M : ℚ) (X : Set U) : Set U :=
  {y : U | (MulAction.orbit G y).Finite ∧
    ((MulAction.orbit G y).ncard : ℚ) ≤ (((MulAction.orbit G y) ∩ X).ncard : ℚ) * M}

/-- Definitional equality for `symmetrizeWeightedRep`. -/
theorem symmetrizeWeightedRep_def (M : ℚ) (X : Set U) :
    symmetrizeWeightedRep G M X =
      {y : U | (MulAction.orbit G y).Finite ∧
        ((MulAction.orbit G y).ncard : ℚ) ≤ (((MulAction.orbit G y) ∩ X).ncard : ℚ) * M} := by rfl

end Actions

section ActionsAPI

variable {G : Type*} [Group G] [MulAction G U]

/-- Characterization of `IsWeightFamilyInvariant`. -/
@[simp, grind =]
theorem isWeightFamilyInvariant_iff {ℱ : Set (U → ℚ)} :
    IsWeightFamilyInvariant G ℱ ↔
      ∀ (g : G) (F : U → ℚ), F ∈ ℱ → (fun u ↦ F (g • u)) ∈ ℱ := by rfl

/-- Membership characterization for `symmetrizeWeightedRep`. -/
@[simp, grind =]
theorem mem_symmetrizeWeightedRep_iff {M : ℚ} {X : Set U} {y : U} :
    y ∈ symmetrizeWeightedRep G M X ↔
      (MulAction.orbit G y).Finite ∧
        ((MulAction.orbit G y).ncard : ℚ) ≤ (((MulAction.orbit G y) ∩ X).ncard : ℚ) * M := by rfl

end ActionsAPI

section ActionsExplicit

variable (G : Type*) [Group G] [MulAction G U]

/-- The set `symmetrizeWeightedRep G M X` is `G`-invariant. -/
theorem isInvariantSet_symmetrizeWeightedRep (M : ℚ) (X : Set U) :
    IsInvariantSet G (symmetrizeWeightedRep G M X) := by
  rw [isInvariantSet_iff_forall_mem]
  intro g y hy
  rwa [mem_symmetrizeWeightedRep_iff, MulAction.orbit_smul]

end ActionsExplicit

end Defs

/-! ### 2. Repaired Symmetrization of Weighted Representatives -/

section SymmetrizeWeighted

variable {G U : Type*} [Group G] [MulAction G U]

private lemma symmetrizeWeightedRep_finite_and_bound (M : ℚ) (hM0 : 0 ≤ M) {X : Set U}
    (hX_fin : X.Finite) :
    let Y := symmetrizeWeightedRep G M X
    Y.Finite ∧ (Y.ncard : ℚ) ≤ ((X ∩ Y).ncard : ℚ) * M ∧ (Y.ncard : ℚ) ≤ (X.ncard : ℚ) * M := by
  classical
  intro Y
  have hY_inv : IsInvariantSet G Y := isInvariantSet_symmetrizeWeightedRep G M X
  have hsub_union : Y ⊆ ⋃ x ∈ (X ∩ Y), MulAction.orbit G x := by
    intro y hy
    obtain ⟨hOfin, hle⟩ := mem_symmetrizeWeightedRep_iff.mp hy
    have hO_pos : (0 : ℚ) < ((MulAction.orbit G y).ncard : ℚ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos hOfin).mpr ⟨y, MulAction.mem_orbit_self y⟩)
    have hOX_pos : 0 < ((MulAction.orbit G y) ∩ X).ncard := by
      by_contra h0
      have heq0 : ((MulAction.orbit G y) ∩ X).ncard = 0 := by omega
      rw [heq0, Nat.cast_zero, zero_mul] at hle
      exact hO_pos.not_ge hle
    obtain ⟨x, hxO, hxX⟩ := (Set.ncard_pos (hOfin.subset Set.inter_subset_left)).mp hOX_pos
    have horb_eq : MulAction.orbit G x = MulAction.orbit G y := MulAction.orbit_eq_iff.mpr hxO
    have hxY : x ∈ Y := by
      rw [mem_symmetrizeWeightedRep_iff, horb_eq]
      exact ⟨hOfin, hle⟩
    exact Set.mem_iUnion₂.mpr ⟨x, ⟨hxX, hxY⟩, horb_eq.symm ▸ MulAction.mem_orbit_self y⟩
  have hY_fin : Y.Finite := by
    refine ((hX_fin.subset Set.inter_subset_left).biUnion ?_).subset hsub_union
    rintro x ⟨_, hxY⟩
    exact (mem_symmetrizeWeightedRep_iff.mp hxY).1
  let Yfin : Finset U := hY_fin.toFinset
  let Xfin : Finset U := hX_fin.toFinset
  let XYfin : Finset U := (hX_fin.subset (Set.inter_subset_left (s := X) (t := Y))).toFinset
  let 𝒪 : Finset (Set U) := Yfin.image (MulAction.orbit G)
  have hO_spec : ∀ O ∈ 𝒪, ∃ y ∈ Y, O = MulAction.orbit G y := by
    intro O hO
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
    exact ⟨y, hY_fin.mem_toFinset.mp hy, rfl⟩
  have hO_fin : ∀ O ∈ 𝒪, O.Finite := fun O hO ↦ by
    obtain ⟨y, hy, rfl⟩ := hO_spec O hO
    exact (mem_symmetrizeWeightedRep_iff.mp hy).1
  have hO_sub_Y : ∀ O ∈ 𝒪, O ⊆ Y := fun O hO ↦ by
    obtain ⟨y, hy, rfl⟩ := hO_spec O hO
    rintro _ ⟨g, rfl⟩
    exact (isInvariantSet_iff_forall_mem.mp hY_inv) g y hy
  have hO_disj : (𝒪 : Set (Set U)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨y₁, _, rfl⟩ := hO_spec O₁ hO₁
    obtain ⟨y₂, _, rfl⟩ := hO_spec O₂ hO₂
    exact hne ((MulAction.orbit_eq_iff.mpr hz₁).symm.trans (MulAction.orbit_eq_iff.mpr hz₂))
  have hdisj1 :
      (𝒪.attach : Set {O : Set U // O ∈ 𝒪}).PairwiseDisjoint
        fun O ↦ (hO_fin O.1 O.2).toFinset := by
    intro O₁ _ O₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hdis := hO_disj O₁.2 O₂.2 fun h ↦ hne (Subtype.ext h)
    dsimp only [Function.onFun, id] at hdis
    rw [Set.disjoint_left] at hdis
    exact hdis ((hO_fin O₁.1 O₁.2).mem_toFinset.mp hz₁)
      ((hO_fin O₂.1 O₂.2).mem_toFinset.mp hz₂)
  have hY_eq : Yfin = 𝒪.attach.biUnion fun O ↦ (hO_fin O.1 O.2).toFinset := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Set.Finite.mem_toFinset,
      Subtype.exists, Yfin]
    exact ⟨fun hy ↦ ⟨_, Finset.mem_image.mpr ⟨y, hY_fin.mem_toFinset.mpr hy, rfl⟩,
      MulAction.mem_orbit_self y⟩, fun ⟨O, hO, hyO⟩ ↦ hO_sub_Y O hO hyO⟩
  have hXY_eq : XYfin = 𝒪.attach.biUnion fun O ↦ (hO_fin O.1 O.2).toFinset ∩ Xfin := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_inter,
      Set.Finite.mem_toFinset, Subtype.exists, XYfin, Xfin]
    exact ⟨fun ⟨hxX, hxY⟩ ↦ ⟨_, Finset.mem_image.mpr ⟨x, hY_fin.mem_toFinset.mpr hxY, rfl⟩,
      MulAction.mem_orbit_self x, hxX⟩, fun ⟨O, hO, hxO, hxX⟩ ↦ ⟨hxX, hO_sub_Y O hO hxO⟩⟩
  have hY_card : Y.ncard = ∑ O ∈ 𝒪.attach, O.1.ncard := by
    rw [← hY_fin.coe_toFinset, Set.ncard_coe_finset]
    change Yfin.card = _
    rw [hY_eq, Finset.card_biUnion fun a ha b hb h ↦ hdisj1 ha hb h]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [← Set.ncard_coe_finset, (hO_fin O.1 O.2).coe_toFinset]
  have hXY_card : (X ∩ Y).ncard = ∑ O ∈ 𝒪.attach, (O.1 ∩ X).ncard := by
    rw [← (hX_fin.subset Set.inter_subset_left).coe_toFinset, Set.ncard_coe_finset]
    change XYfin.card = _
    rw [hXY_eq, Finset.card_biUnion fun a ha b hb h ↦
      (hdisj1 ha hb h).mono Finset.inter_subset_left Finset.inter_subset_left]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [← Set.ncard_coe_finset, Finset.coe_inter, (hO_fin O.1 O.2).coe_toFinset,
      hX_fin.coe_toFinset]
  have hbound_XY : (Y.ncard : ℚ) ≤ ((X ∩ Y).ncard : ℚ) * M := by
    rw [hY_card, hXY_card, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun O _ ↦ ?_
    obtain ⟨y, hy, hyO⟩ := hO_spec O.1 O.2
    exact hyO ▸ (mem_symmetrizeWeightedRep_iff.mp hy).2
  have hXY_le_X : ((X ∩ Y).ncard : ℚ) * M ≤ (X.ncard : ℚ) * M :=
    mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left hX_fin)) hM0
  exact ⟨hY_fin, hbound_XY, hbound_XY.trans hXY_le_X⟩

private lemma one_le_sum_min_one {α : Type*} {s : Finset α} {f : α → ℚ}
    (hf_nonneg : ∀ a, 0 ≤ f a) (hsum : 1 ≤ ∑ a ∈ s, f a) :
    1 ≤ ∑ a ∈ s, min (f a) 1 := by
  by_cases hex : ∃ a ∈ s, 1 ≤ f a
  · obtain ⟨a₀, ha₀, ha₀_ge⟩ := hex
    have hmin_eq : min (f a₀) 1 = 1 := min_eq_right ha₀_ge
    have hle : min (f a₀) 1 ≤ ∑ a ∈ s, min (f a) 1 :=
      Finset.single_le_sum (fun a _ ↦ le_min (hf_nonneg a) zero_le_one) ha₀
    linarith
  · push Not at hex
    have hcongr : ∑ a ∈ s, min (f a) 1 = ∑ a ∈ s, f a :=
      Finset.sum_congr rfl fun a ha ↦ min_eq_left (hex a ha).le
    rw [hcongr]
    exact hsum

private lemma ncard_fiber_prod {U : Type*} {D : ℕ} (S : Finset U) (T : Set (U × Fin D))
    (hT : T ⊆ (S : Set U) ×ˢ (Set.univ : Set (Fin D))) (hT_fin : T.Finite) :
    T.ncard = ∑ u ∈ S, ({e : Fin D | (u, e) ∈ T} : Set (Fin D)).ncard := by
  classical
  have hdisj : (S : Set U).PairwiseDisjoint
      (fun u ↦ (Set.toFinite (Prod.mk u '' {e : Fin D | (u, e) ∈ T})).toFinset) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, e⟩ h₁ h₂
    simp only [Set.Finite.mem_toFinset, Set.mem_image] at h₁ h₂
    obtain ⟨_, _, h₁eq⟩ := h₁
    obtain ⟨_, _, h₂eq⟩ := h₂
    exact hne ((Prod.ext_iff.mp h₁eq).1.trans (Prod.ext_iff.mp h₂eq).1.symm)
  have hfinset_eq : hT_fin.toFinset =
      S.biUnion fun u ↦ (Set.toFinite (Prod.mk u '' {e : Fin D | (u, e) ∈ T})).toFinset := by
    ext ⟨u, e⟩
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Set.mem_image, Set.mem_ofPred_eq,
      Prod.mk.injEq]
    exact ⟨fun hue ↦ ⟨u, (hT hue).1, e, hue, rfl, rfl⟩,
      fun ⟨w, _, e', he', hwu, hee⟩ ↦ hwu ▸ hee ▸ he'⟩
  conv_lhs =>
    rw [← hT_fin.coe_toFinset, Set.ncard_coe_finset, hfinset_eq,
      Finset.card_biUnion fun a ha b hb h ↦ hdisj ha hb h]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq u _ u _ |>.mp h).2)]

private lemma symmetrizeWeightedRep_hits {W : Set ℚ} (hW_fin : W.Finite) {ℱ : Set (U → ℚ)}
    (hℱ_inv : IsWeightFamilyInvariant G ℱ)
    (hℱ_wt : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W)
    {M : ℚ} (hM0 : 0 ≤ M) (hM : ∀ F ∈ ℱ, totalWeight F ≤ M)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsWeightedRepSystem ℱ X) :
    IsSupportHittingRepSystem ℱ (symmetrizeWeightedRep G M X) := by
  classical
  let W' : Finset ℚ := (hW_fin.image fun w : ℚ ↦ min w 1).toFinset
  let D : ℕ := ∏ w ∈ W', w.den
  have hD_pos : 0 < D := Finset.prod_pos fun w _ ↦ w.den_pos
  have hD_q_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
  let natWt : ℚ → ℕ := fun q ↦ q.num.toNat * (D / q.den)
  have hnatWt_spec : ∀ q ∈ W', 0 ≤ q → q ≤ 1 →
      (natWt q : ℚ) = (D : ℚ) * q ∧ natWt q ≤ D ∧ (0 < q → 0 < natWt q) := by
    intro q hq hq0 hq1
    have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem _ hq
    have hnum_eq : (q.num.toNat : ℚ) = (q.num : ℚ) :=
      Int.cast_natCast _ |>.trans (congrArg Int.cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)))
    have hden_eq : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hq_den_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
    have hval : (natWt q : ℚ) = (D : ℚ) * q := by
      simp only [natWt, Nat.cast_mul, hnum_eq]
      calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
          = ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
            field_simp [hq_den_pos.ne']
        _ = (D : ℚ) * q := by rw [hden_eq, Rat.num_div_den]
    have hleD : natWt q ≤ D := by
      have : ((natWt q : ℕ) : ℚ) ≤ (D : ℚ) := by rw [hval]; nlinarith
      exact Nat.cast_le.mp this
    refine ⟨hval, hleD, fun hpos ↦ ?_⟩
    have hpos_q : (0 : ℚ) < (natWt q : ℚ) := by rw [hval]; exact mul_pos hD_q_pos hpos
    exact Nat.cast_pos.mp hpos_q
  let Gtilde := G × Equiv.Perm (Fin D)
  let Utilde := U × Fin D
  let instAct : MulAction Gtilde Utilde :=
    { smul := fun g p ↦ (g.1 • p.1, g.2 p.2)
      one_smul := fun p ↦ Prod.ext (one_smul G p.1) rfl
      mul_smul := fun g h p ↦ Prod.ext (mul_smul g.1 h.1 p.1) rfl }
  let ℱtilde : Set (Set Utilde) :=
    {Ftilde : Set Utilde | ∃ F ∈ ℱ, ∀ u : U,
      ({e : Fin D | (u, e) ∈ Ftilde} : Set (Fin D)).ncard = natWt (min (F u) 1)}
  let mtilde : ℕ := Nat.floor ((D : ℚ) * M)
  let Xtilde : Set Utilde := X ×ˢ (Set.univ : Set (Fin D))
  have hℱtilde_inv : IsFamilyInvariant Gtilde ℱtilde := by
    rw [isFamilyInvariant_iff]
    rintro ⟨g, σ⟩ Ftilde ⟨F, hF, hF_fib⟩
    refine ⟨fun u ↦ F (g⁻¹ • u), (isWeightFamilyInvariant_iff.mp hℱ_inv) g⁻¹ F hF, fun u ↦ ?_⟩
    have himg : ({e : Fin D | (u, e) ∈ ((g, σ) • Ftilde : Set Utilde)} : Set (Fin D)) =
        σ '' {e : Fin D | (g⁻¹ • u, e) ∈ Ftilde} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_image]
      have hinv : (g, σ)⁻¹ • (u, e) = (g⁻¹ • u, σ⁻¹ e) := rfl
      rw [hinv]
      exact ⟨fun h ↦ ⟨σ⁻¹ e, h, σ.apply_symm_apply e⟩,
        fun ⟨e', he', heq⟩ ↦ by simpa [← heq] using he'⟩
    rw [himg, Set.ncard_image_of_injective _ σ.injective, hF_fib (g⁻¹ • u)]
  have hℱtilde_m : ∀ Ftilde ∈ ℱtilde, Ftilde.Finite ∧ Ftilde.ncard ≤ mtilde := by
    rintro Ftilde ⟨F, hF, hF_fib⟩
    obtain ⟨hF_fin, hF_wt⟩ := hℱ_wt F hF
    let S : Finset U := hF_fin.toFinset
    have hF_sub : Ftilde ⊆ (S : Set U) ×ˢ (Set.univ : Set (Fin D)) := by
      rintro ⟨u, e⟩ hue
      refine ⟨?_, trivial⟩
      by_contra huS
      have hFu0 : F u = 0 := by
        by_contra hne
        exact huS (hF_fin.mem_toFinset.mpr hne)
      have hwt0 : natWt (min (F u) 1) = 0 := by simp [natWt, hFu0]
      have hcard0 : ({e' : Fin D | (u, e') ∈ Ftilde} : Set (Fin D)).ncard = 0 :=
        (hF_fib u).trans hwt0
      have hem : ({e' : Fin D | (u, e') ∈ Ftilde} : Set (Fin D)) = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp hcard0
      exact Set.notMem_empty e (hem ▸ hue)
    have hF_fin' : Ftilde.Finite := (S.finite_toSet.prod Set.finite_univ).subset hF_sub
    have hfib_sum : Ftilde.ncard = ∑ u ∈ S, natWt (min (F u) 1) := by
      rw [ncard_fiber_prod S Ftilde hF_sub hF_fin']
      exact Finset.sum_congr rfl fun u _ ↦ hF_fib u
    have hle_q : (Ftilde.ncard : ℚ) ≤ (D : ℚ) * M := by
      have h1 : (Ftilde.ncard : ℚ) = (D : ℚ) * ∑ u ∈ S, min (F u) 1 := by
        rw [hfib_sum, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hmem : min (F u) 1 ∈ W' :=
          hW_fin.image (fun w : ℚ ↦ min w 1) |>.mem_toFinset.mpr
            ⟨F u, (hF_wt u).2, rfl⟩
        exact (hnatWt_spec _ hmem (le_min (hF_wt u).1 zero_le_one) (min_le_right _ _)).1
      calc (Ftilde.ncard : ℚ) = (D : ℚ) * ∑ u ∈ S, min (F u) 1 := h1
        _ ≤ (D : ℚ) * ∑ u ∈ S, F u := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ ↦ min_le_left _ _) hD_q_pos.le
        _ = (D : ℚ) * totalWeight F := by rw [totalWeight_eq_sum hF_fin]
        _ ≤ (D : ℚ) * M := mul_le_mul_of_nonneg_left (hM F hF) hD_q_pos.le
    exact ⟨hF_fin', Nat.le_floor hle_q⟩
  have hXtilde_fin : Xtilde.Finite := hX_fin.prod Set.finite_univ
  have hXtilde_rep : IsMultipleRepSystem D ℱtilde Xtilde := by
    rw [isMultipleRepSystem_iff]
    rintro Ftilde ⟨F, hF, hF_fib⟩
    have hXF_sub : Xtilde ∩ Ftilde ⊆
        ((hX_fin.toFinset : Set U)) ×ˢ (Set.univ : Set (Fin D)) := by
      rintro ⟨u, e⟩ ⟨huX, _⟩
      exact ⟨hX_fin.mem_toFinset.mpr huX.1, trivial⟩
    have hcard_eq : (Xtilde ∩ Ftilde).ncard = ∑ x ∈ hX_fin.toFinset, natWt (min (F x) 1) := by
      rw [ncard_fiber_prod hX_fin.toFinset (Xtilde ∩ Ftilde) hXF_sub
        (hXtilde_fin.subset Set.inter_subset_left)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hset : ({e : Fin D | (x, e) ∈ Xtilde ∩ Ftilde} : Set (Fin D)) =
          {e : Fin D | (x, e) ∈ Ftilde} := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Xtilde, Set.mem_prod, Set.mem_univ,
          and_true, and_iff_right_iff_imp]
        intro _
        exact hX_fin.mem_toFinset.mp hx
      rw [hset, hF_fib x]
    have hsum_ge1 : 1 ≤ ∑ x ∈ hX_fin.toFinset, F x :=
      (isWeightedRepSystem_iff_sum hX_fin).mp hX_rep F hF
    have hmin_ge1 : 1 ≤ ∑ x ∈ hX_fin.toFinset, min (F x) 1 :=
      one_le_sum_min_one (fun u ↦ (hℱ_wt F hF).2 u |>.1) hsum_ge1
    have hq_ge : (D : ℚ) ≤ ((Xtilde ∩ Ftilde).ncard : ℚ) := by
      rw [hcard_eq, Nat.cast_sum]
      calc (D : ℚ) = (D : ℚ) * 1 := (mul_one _).symm
        _ ≤ (D : ℚ) * ∑ x ∈ hX_fin.toFinset, min (F x) 1 :=
            mul_le_mul_of_nonneg_left hmin_ge1 hD_q_pos.le
        _ = ∑ x ∈ hX_fin.toFinset, (D : ℚ) * min (F x) 1 := Finset.mul_sum _ _ _
        _ = ∑ x ∈ hX_fin.toFinset, (natWt (min (F x) 1) : ℚ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hmem : min (F x) 1 ∈ W' :=
              hW_fin.image (fun w : ℚ ↦ min w 1) |>.mem_toFinset.mpr
                ⟨F x, ((hℱ_wt F hF).2 x).2, rfl⟩
            exact (hnatWt_spec _ hmem (le_min ((hℱ_wt F hF).2 x).1 zero_le_one)
              (min_le_right _ _)).1.symm
    exact Nat.cast_le.mp hq_ge
  have hspec := symmetrizeMultiRep_spec hℱtilde_inv hD_pos hℱtilde_m hXtilde_fin hXtilde_rep
  let Ytilde := symmetrizeMultiRep Gtilde D mtilde Xtilde
  rw [isSupportHittingRepSystem_iff]
  intro F hF
  let F0 : Set Utilde := {p : Utilde | p.2.val < natWt (min (F p.1) 1)}
  have hF0_mem : F0 ∈ ℱtilde := by
    refine ⟨F, hF, fun u ↦ ?_⟩
    have hmem : min (F u) 1 ∈ W' :=
      hW_fin.image (fun w : ℚ ↦ min w 1) |>.mem_toFinset.mpr ⟨F u, ((hℱ_wt F hF).2 u).2, rfl⟩
    have hleD := (hnatWt_spec _ hmem (le_min ((hℱ_wt F hF).2 u).1 zero_le_one)
      (min_le_right _ _)).2.1
    have himg : ({e : Fin D | (u, e) ∈ F0} : Set (Fin D)) =
        ((Finset.univ.filter fun e : Fin D ↦ e.val < natWt (min (F u) 1) : Finset (Fin D)) :
          Set (Fin D)) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rfl
    rw [himg, Set.ncard_coe_finset]
    have hcard : (Finset.univ.filter fun e : Fin D ↦ e.val < natWt (min (F u) 1)).card =
        natWt (min (F u) 1) := by
      have hbij : (Finset.univ.filter fun e : Fin D ↦ e.val < natWt (min (F u) 1)) =
          (Finset.range (natWt (min (F u) 1))).attach.map
            ⟨fun n ↦ ⟨n.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp n.2) hleD⟩,
              fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun he ↦ ⟨e.1, he, Fin.ext rfl⟩, fun ⟨_, hn, he⟩ ↦ he ▸ hn⟩
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact hcard
  have hhit_tilde := (isMultipleRepSystem_one_iff fun Ftilde hFt ↦ (hℱtilde_m Ftilde hFt).1).mp
    hspec.2.2.1 F0 hF0_mem
  obtain ⟨⟨y, e₀⟩, hy_tilde, hy_F0⟩ := hhit_tilde
  have hy_pos : 0 < F y := by
    have hwt_pos : 0 < natWt (min (F y) 1) := Nat.zero_lt_of_lt hy_F0
    by_contra hle0
    have hmin0 : min (F y) 1 = 0 := by
      have hFy0 : F y = 0 := le_antisymm (not_lt.mp hle0) ((hℱ_wt F hF).2 y).1
      simp [hFy0]
    simp [natWt, hmin0] at hwt_pos
  refine ⟨y, ?_, hy_pos⟩
  obtain ⟨hOtilde_fin, hOtilde_le⟩ := mem_symmetrizeMultiRep_iff.mp hy_tilde
  have horb_eq : MulAction.orbit Gtilde (y, e₀) =
      (MulAction.orbit G y) ×ˢ (Set.univ : Set (Fin D)) := by
    ext ⟨u, e⟩
    simp only [MulAction.mem_orbit_iff, Set.mem_prod, Set.mem_univ, and_true]
    constructor
    · rintro ⟨⟨g, σ⟩, h⟩
      exact ⟨g, (Prod.ext_iff.mp h).1⟩
    · rintro ⟨g, hg⟩
      exact ⟨(g, Equiv.swap e₀ e), Prod.ext hg (Equiv.swap_apply_left e₀ e)⟩
  have _ : Nonempty (Fin D) := ⟨e₀⟩
  have hOfin : (MulAction.orbit G y).Finite := by
    have himg : Prod.fst '' MulAction.orbit Gtilde (y, e₀) = MulAction.orbit G y := by
      rw [horb_eq, Set.fst_image_prod _ Set.univ_nonempty]
    exact himg ▸ hOtilde_fin.image Prod.fst
  have hOcard : (MulAction.orbit Gtilde (y, e₀)).ncard = (MulAction.orbit G y).ncard * D := by
    rw [horb_eq, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
  have hOXcard : ((MulAction.orbit Gtilde (y, e₀)) ∩ Xtilde).ncard =
      ((MulAction.orbit G y) ∩ X).ncard * D := by
    have hinter : (MulAction.orbit Gtilde (y, e₀)) ∩ Xtilde =
        ((MulAction.orbit G y) ∩ X) ×ˢ (Set.univ : Set (Fin D)) := by
      ext ⟨u, e⟩
      simp [horb_eq, Xtilde]
    rw [hinter, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
  rw [hOcard, hOXcard] at hOtilde_le
  have hOtilde_le' : D * (MulAction.orbit G y).ncard * D ≤
      ((MulAction.orbit G y) ∩ X).ncard * mtilde * D := by
    nlinarith
  have hD_le : D * (MulAction.orbit G y).ncard ≤ ((MulAction.orbit G y) ∩ X).ncard * mtilde :=
    Nat.le_of_mul_le_mul_right hOtilde_le' hD_pos
  have hq_le : (D : ℚ) * ((MulAction.orbit G y).ncard : ℚ) ≤
      (((MulAction.orbit G y) ∩ X).ncard : ℚ) * ((D : ℚ) * M) := by
    calc (D : ℚ) * ((MulAction.orbit G y).ncard : ℚ)
        ≤ (((MulAction.orbit G y) ∩ X).ncard : ℚ) * (mtilde : ℚ) := by exact_mod_cast hD_le
      _ ≤ (((MulAction.orbit G y) ∩ X).ncard : ℚ) * ((D : ℚ) * M) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hD_q_pos.le hM0))
            (Nat.cast_nonneg _)
  have hq_cancel : ((MulAction.orbit G y).ncard : ℚ) ≤
      (((MulAction.orbit G y) ∩ X).ncard : ℚ) * M := by
    nlinarith
  exact mem_symmetrizeWeightedRep_iff.mpr ⟨hOfin, hq_cancel⟩

/-- **Symmetrization of systems of weighted representatives (repaired explicit form)**:
given a finite weight set `W ⊂ ℚ`, a `G`-invariant family `ℱ` of finite-support nonnegative
weight functions `U → W` with uniformly bounded total weight `totalWeight F ≤ M` (`0 ≤ M`),
and a finite weighted representative system `X` (`∑_{x ∈ X} F(x) ≥ 1` for all `F ∈ ℱ`), the
explicit set `Y = symmetrizeWeightedRep G M X` is finite, `G`-invariant, meets the positive support
of every `F ∈ ℱ` (`∃ y ∈ Y, 0 < F y`), and satisfies
`(Y.ncard : ℚ) ≤ ((X ∩ Y).ncard : ℚ) * M ≤ (X.ncard : ℚ) * M`. -/
theorem symmetrizeWeightedRep_spec {W : Set ℚ} (hW_fin : W.Finite) {ℱ : Set (U → ℚ)}
    (hℱ_inv : IsWeightFamilyInvariant G ℱ)
    (hℱ_wt : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W)
    {M : ℚ} (hM0 : 0 ≤ M) (hM : ∀ F ∈ ℱ, totalWeight F ≤ M)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsWeightedRepSystem ℱ X) :
    let Y := symmetrizeWeightedRep G M X
    Y.Finite ∧ IsInvariantSet G Y ∧ IsSupportHittingRepSystem ℱ Y ∧
      (Y.ncard : ℚ) ≤ ((X ∩ Y).ncard : ℚ) * M ∧
      (Y.ncard : ℚ) ≤ (X.ncard : ℚ) * M := by
  have hfb := symmetrizeWeightedRep_finite_and_bound (G := G) M hM0 hX_fin
  have hhit := symmetrizeWeightedRep_hits hW_fin hℱ_inv hℱ_wt hM0 hM hX_fin hX_rep
  exact ⟨hfb.1, isInvariantSet_symmetrizeWeightedRep G M X, hhit, hfb.2.1, hfb.2.2⟩

/-- Exact `maxTotalWeight ℱ` version of `symmetrizeWeightedRep_spec`. -/
theorem symmetrizeWeightedRep_spec_maxTotalWeight {W : Set ℚ} (hW_fin : W.Finite)
    {ℱ : Set (U → ℚ)} (hℱ_inv : IsWeightFamilyInvariant G ℱ)
    (hℱ_wt : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W)
    (hbdd : BddAbove (totalWeight '' ℱ))
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsWeightedRepSystem ℱ X) :
    let Y := symmetrizeWeightedRep G (maxTotalWeight ℱ) X
    Y.Finite ∧ IsInvariantSet G Y ∧ IsSupportHittingRepSystem ℱ Y ∧
      (Y.ncard : ℚ) ≤ ((X ∩ Y).ncard : ℚ) * maxTotalWeight ℱ ∧
      (Y.ncard : ℚ) ≤ (X.ncard : ℚ) * maxTotalWeight ℱ :=
  symmetrizeWeightedRep_spec hW_fin hℱ_inv hℱ_wt
    (maxTotalWeight_nonneg fun F hF u ↦ (hℱ_wt F hF).2 u |>.1)
    (fun _ hF ↦ totalWeight_le_maxTotalWeight hW_fin hℱ_wt hbdd hF) hX_fin hX_rep

/-- Existence form of `symmetrizeWeightedRep_spec_maxTotalWeight`. -/
theorem exists_symmetrizeWeightedRep {W : Set ℚ} (hW_fin : W.Finite) {ℱ : Set (U → ℚ)}
    (hℱ_inv : IsWeightFamilyInvariant G ℱ)
    (hℱ_wt : ∀ F ∈ ℱ, (Function.support F).Finite ∧ ∀ u, 0 ≤ F u ∧ F u ∈ W)
    (hbdd : BddAbove (totalWeight '' ℱ))
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsWeightedRepSystem ℱ X) :
    ∃ Y : Set U, Y.Finite ∧ IsInvariantSet G Y ∧ IsSupportHittingRepSystem ℱ Y ∧
      (Y.ncard : ℚ) ≤ ((X ∩ Y).ncard : ℚ) * maxTotalWeight ℱ ∧
      (Y.ncard : ℚ) ≤ (X.ncard : ℚ) * maxTotalWeight ℱ :=
  ⟨symmetrizeWeightedRep G (maxTotalWeight ℱ) X,
    symmetrizeWeightedRep_spec_maxTotalWeight hW_fin hℱ_inv hℱ_wt hbdd hX_fin hX_rep⟩

end SymmetrizeWeighted

end Papers.arxiv_2306_11883
