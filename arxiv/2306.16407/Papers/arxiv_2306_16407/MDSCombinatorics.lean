module

/- Source paper attribution (adapted work):
   Adapted from: Alessandro Neri and Mima Stanojkovski, "A proof of the Etzion-Silberstein
   conjecture for monotone and MDS-constructible Ferrers diagrams", arXiv:2306.16407,
   https://arxiv.org/abs/2306.16407 (J. Combin. Theory Ser. A, 2024;
   https://doi.org/10.1016/j.jcta.2024.105937). Copyright © 2024 Alessandro Neri and Mima
   Stanojkovski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.InformationTheory.Coding.FerrersDiagram
public import Papers.arxiv_2306_16407.MonotoneConvex

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Combinatorics of MDS-Constructible Ferrers Diagrams

This module develops the combinatorial reduction from MDS-constructible Ferrers diagram pairs
`(D, d)` to strictly monotone Ferrers diagrams, together with the MFD code inheritance criteria
and concrete worked examples.

## Main declarations

* `RankMetric.FerrersDiagram.IsJSingleton`, `RankMetric.FerrersDiagram.exists_isJSingleton`:
  $j$-Singleton pairs $(D, d)$ attaining $\nu_{\min}(D, d) = \nu_j(D, d)$.
* `RankMetric.FerrersDiagram.regionS`, `RankMetric.FerrersDiagram.regionT`,
  `RankMetric.FerrersDiagram.regionL`, `RankMetric.FerrersDiagram.nuAt_eq_card_inter_regionS`,
  `RankMetric.FerrersDiagram.nuAt_eq_card_sub_inter_regionL`,
  `RankMetric.FerrersDiagram.card_diagCells_inter_regionS`,
  `RankMetric.FerrersDiagram.card_diagCells_inter_regionL`: the grid partition
  $S_{n,d,j} \sqcup L_{n,d,j} = [n]^2$, the upper-triangular slice $T_{n,d,j}$, and exact
  diagonal intersection counts.
* `RankMetric.FerrersDiagram.IsStrictlyMonotone.isMDSConstructible`,
  `RankMetric.FerrersDiagram.IsInitiallyConvex.isMDSConstructible`,
  `RankMetric.FerrersDiagram.isMDSConstructible_of_isStrictlyMonotone_or_isInitiallyConvex`,
  `RankMetric.FerrersDiagram.example_monotone_not_isMDSConstructible`: every strictly monotone or
  initially convex Ferrers diagram is MDS-constructible, whereas general monotone diagrams need
  not be.
* `RankMetric.FerrersDiagram.isJSingleton_of_le_of_inter_regionL_eq`: preservation of the
  $j$-Singleton property under subdiagrams agreeing on $L_{n,d,j}$.
* `RankMetric.FerrersDiagram.mds_column_properties`,
  `RankMetric.FerrersDiagram.inter_regionS_eq_inter_regionT`,
  `RankMetric.FerrersDiagram.activeDiags_eq_nonempty_inter_regionS`,
  `RankMetric.FerrersDiagram.diagCells_inter_regionL_subset`: structural characterization of
  MDS-constructible $j$-Singleton pairs on upper diagonals.
* `RankMetric.IsMFDCode.of_le_of_nuMin_eq`, `RankMetric.IsMFDCode.inf_matrixSpace`: inheritance
  of Maximum Ferrers Diagram (MFD) codes across inclusions.
* `RankMetric.FerrersDiagram.shiftedUpperTriangular`,
  `RankMetric.FerrersDiagram.isStrictlyMonotone_shiftedUpperTriangular`,
  `RankMetric.FerrersDiagram.isJSingleton_shiftedUpperTriangular`,
  `RankMetric.FerrersDiagram.exists_mds_sandwich`: shifted upper-triangular diagrams and the
  combinatorial sandwich $D' \le D$, $D' \le D''$ with $D''$ strictly monotone.
* `RankMetric.FerrersDiagram.example_fer5`, `RankMetric.FerrersDiagram.example_two_reduction`,
  `RankMetric.FerrersDiagram.example_mds_sandwich`: concrete evaluations on paper examples.

## Source correspondence

* `main.tex`:
  `\label{ex:fer5}`,
  `\label{ex:Th17}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace RankMetric
namespace FerrersDiagram

/-! ### 1. `j`-Singleton Pairs and Grid Regions -/

/-- A pair `(D, d)` is *`j`-Singleton* if `j < d` and `D.nuMin d = D.nuAt d j`. -/
def IsJSingleton {n : ℕ} (D : FerrersDiagram n) (d j : ℕ) : Prop :=
  j < d ∧ D.nuMin d = D.nuAt d j

@[simp, grind =] lemma isJSingleton_iff {n : ℕ} {D : FerrersDiagram n} {d j : ℕ} :
    D.IsJSingleton d j ↔ j < d ∧ D.nuMin d = D.nuAt d j := Iff.rfl

/-- Decidability of `FerrersDiagram.IsJSingleton`. -/
instance instDecidableIsJSingleton {n : ℕ} (D : FerrersDiagram n) (d j : ℕ) :
    Decidable (D.IsJSingleton d j) := inferInstanceAs (Decidable (_ ∧ _))

/-- Every Ferrers diagram and positive distance `1 ≤ d` admits some `j < d` such that `(D, d)`
is `j`-Singleton. -/
theorem exists_isJSingleton {n : ℕ} (D : FerrersDiagram n) {d : ℕ} (hd : 1 ≤ d) :
    ∃ j, D.IsJSingleton d j := by
  obtain ⟨j, hj, heq⟩ := D.exists_nuAt_eq_nuMin hd
  exact ⟨j, hj, heq.symm⟩

/-- The surviving rectangle `S_{n,d,j}` after removing the first `d - j - 1` rows and the last
`j` columns from an `n × n` grid (0-indexed). -/
def regionS (n d j : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j)

/-- Unfolding characterization of `FerrersDiagram.regionS`. -/
lemma regionS_def (n d j : ℕ) :
    regionS n d j = Finset.univ.filter (fun p ↦ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j) := rfl

/-- The upper-triangular part `T_{n,d,j} = S_{n,d,j} ∩ T_n` of `regionS n d j`. -/
def regionT (n d j : ℕ) : Finset (Fin n × Fin n) :=
  regionS n d j ∩ (upperTriangular n).cells

/-- Unfolding characterization of `FerrersDiagram.regionT`. -/
lemma regionT_def (n d j : ℕ) :
    regionT n d j = regionS n d j ∩ (upperTriangular n).cells := rfl

/-- The deleted L-shaped complement `L_{n,d,j} = Finset.univ \ S_{n,d,j}` of `regionS n d j`. -/
def regionL (n d j : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ \ regionS n d j

/-- Unfolding characterization of `FerrersDiagram.regionL`. -/
lemma regionL_def (n d j : ℕ) :
    regionL n d j = Finset.univ \ regionS n d j := rfl

@[simp, grind =] lemma mem_regionS {n d j : ℕ} {p : Fin n × Fin n} :
    p ∈ regionS n d j ↔ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j := by
  simp [regionS_def]

@[simp, grind =] lemma mem_regionT {n d j : ℕ} {p : Fin n × Fin n} :
    p ∈ regionT n d j ↔ d - j - 1 ≤ p.1.val ∧ p.2.val < n - j ∧ p.1 ≤ p.2 := by
  rcases p with ⟨r, c⟩
  simp [regionT_def, and_assoc]

@[simp, grind =] lemma mem_regionL {n d j : ℕ} {p : Fin n × Fin n} :
    p ∈ regionL n d j ↔ p.1.val < d - j - 1 ∨ n - j ≤ p.2.val := by
  simp only [regionL_def, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_regionS]
  omega

/-- `regionS n d j` and `regionL n d j` are disjoint. -/
lemma disjoint_regionS_regionL (n d j : ℕ) :
    Disjoint (regionS n d j) (regionL n d j) := by
  rw [regionL_def]
  exact Finset.disjoint_left.mpr fun _ hp1 hp2 ↦ (Finset.mem_sdiff.mp hp2).2 hp1

@[simp] lemma regionS_union_regionL (n d j : ℕ) :
    regionS n d j ∪ regionL n d j = Finset.univ := by
  rw [regionL_def, Finset.union_sdiff_of_subset (Finset.subset_univ _)]

/-- For `j < d`, `D.nuAt d j` equals `|(D.cells ∩ regionS n d j)|`. -/
theorem nuAt_eq_card_inter_regionS {n : ℕ} (D : FerrersDiagram n) {d j : ℕ} (hj : j < d) :
    D.nuAt d j = (D.cells ∩ regionS n d j).card := by
  rw [D.nuAt_eq_card_inter hj]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, mem_regionS]

/-- For `j < d`, `D.nuAt d j` equals `D.cells.card - (D.cells ∩ regionL n d j).card`. -/
theorem nuAt_eq_card_sub_inter_regionL {n : ℕ} (D : FerrersDiagram n) {d j : ℕ} (hj : j < d) :
    D.nuAt d j = D.cells.card - (D.cells ∩ regionL n d j).card := by
  rw [D.nuAt_eq_card_inter_regionS hj]
  have hpart : D.cells = (D.cells ∩ regionS n d j) ∪ (D.cells ∩ regionL n d j) := by
    rw [← Finset.inter_union_distrib_left, regionS_union_regionL, Finset.inter_univ]
  have hdisj : Disjoint (D.cells ∩ regionS n d j) (D.cells ∩ regionL n d j) :=
    (disjoint_regionS_regionL n d j).mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

/-- For `d ≤ n`, `j < d`, and `i.val < n - d + 1`, the `i`-th upper diagonal meets
`regionS n d j` in `n - d + 1 - i.val` cells. -/
theorem card_diagCells_inter_regionS {n d j : ℕ} (hdn : d ≤ n) (hj : j < d)
    (i : Fin n) (hi : i.val < n - d + 1) :
    (diagCells n i ∩ regionS n d j).card = n - d + 1 - i.val := by
  refine (Finset.card_bij (t := Finset.Ico (d - j - 1) (n - j - i.val))
      (fun p _ ↦ p.1.val) ?_ ?_ ?_).trans ?_
  · intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hdiag, hS⟩
    have hdiag' := (mem_diagCells i p.1 p.2).mp hdiag
    have hS' := mem_regionS.mp hS
    exact Finset.mem_Ico.mpr ⟨hS'.1, by omega⟩
  · intro p hp q hq hpq
    have hp' := (mem_diagCells i p.1 p.2).mp (Finset.mem_inter.mp hp).1
    have hq' := (mem_diagCells i q.1 q.2).mp (Finset.mem_inter.mp hq).1
    exact Prod.ext (Fin.ext hpq) (Fin.ext (by omega))
  · intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
    have hrn : r < n := by omega
    have hcn : r + i.val < n := by omega
    refine ⟨(⟨r, hrn⟩, ⟨r + i.val, hcn⟩), Finset.mem_inter.mpr ?_, rfl⟩
    exact ⟨(mem_diagCells i _ _).mpr rfl, mem_regionS.mpr ⟨hr1, by dsimp; omega⟩⟩
  · rw [Nat.card_Ico]
    omega

/-- For `d ≤ n`, `j < d`, and `i.val < n - d + 1`, the `i`-th upper diagonal meets
`regionL n d j` in `d - 1` cells. -/
theorem card_diagCells_inter_regionL {n d j : ℕ} (hdn : d ≤ n) (hj : j < d)
    (i : Fin n) (hi : i.val < n - d + 1) :
    (diagCells n i ∩ regionL n d j).card = d - 1 := by
  have hpart : diagCells n i =
      (diagCells n i ∩ regionS n d j) ∪ (diagCells n i ∩ regionL n d j) := by
    rw [← Finset.inter_union_distrib_left, regionS_union_regionL, Finset.inter_univ]
  have hdisj : Disjoint (diagCells n i ∩ regionS n d j) (diagCells n i ∩ regionL n d j) :=
    (disjoint_regionS_regionL n d j).mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, card_diagCells i,
    card_diagCells_inter_regionS hdn hj i hi] at hcard
  omega

private lemma diagCells_inter_regionS_eq_empty {n d j : ℕ} (hj : j < d) (i : Fin n)
    (hi : n - d + 1 ≤ i.val) : diagCells n i ∩ regionS n d j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases Finset.mem_inter.mp hp with ⟨hdiag, hS⟩
  have hdiag' := (mem_diagCells i p.1 p.2).mp hdiag
  have hS' := mem_regionS.mp hS
  omega

/-! ### 2. Strictly Monotone and Initially Convex Diagrams Are MDS-Constructible -/

/-- Every strictly monotone Ferrers diagram of order `n` is MDS-constructible for any distance
`1 ≤ d ≤ n`. -/
theorem IsStrictlyMonotone.isMDSConstructible {n : ℕ} {D : FerrersDiagram n}
    (hD : D.IsStrictlyMonotone) {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    D.IsMDSConstructible d := by
  classical
  rw [isMDSConstructible_iff, hD.isMonotone.nuMin_eq_nuAt_pred hd hdn,
    D.nuAt_eq_card_inter_regionS (by omega : d - 1 < d), nuMDS_eq_sum_lt]
  have hsub : D.cells ∩ regionS n d (d - 1) =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1)).biUnion
        (fun i ↦ D.cells ∩ diagCells n i ∩ regionS n d (d - 1)) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hpD, hpS⟩
      have hpT : p.1 ≤ p.2 := (mem_upperTriangular p.1 p.2).mp (hD.le_upperTriangular hpD)
      let i : Fin n := ⟨p.2.val - p.1.val, by omega⟩
      have hS' := mem_regionS.mp hpS
      refine ⟨i, by dsimp [i]; omega, ⟨hpD, (mem_diagCells i p.1 p.2).mpr ?_⟩, hpS⟩
      dsimp [i]; omega
    · rintro ⟨i, _, ⟨hpD, _⟩, hpS⟩
      exact ⟨hpD, hpS⟩
  rw [hsub, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i.val < n - d + 1 := (Finset.mem_filter.mp hi).2
    let A := D.cells ∩ diagCells n i ∩ regionS n d (d - 1)
    let B := D.cells ∩ diagCells n i ∩ regionL n d (d - 1)
    have hpart : D.cells ∩ diagCells n i = A ∪ B := by
      ext p
      simp only [A, B, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hp
        by_cases hS : p ∈ regionS n d (d - 1)
        · exact Or.inl ⟨hp, hS⟩
        · have hL : p ∈ regionL n d (d - 1) := by
            rw [regionL_def, Finset.mem_sdiff]
            exact ⟨Finset.mem_univ p, hS⟩
          exact Or.inr ⟨hp, hL⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint A B :=
      (disjoint_regionS_regionL n d (d - 1)).mono Finset.inter_subset_right
        Finset.inter_subset_right
    have hcard_part := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj] at hcard_part
    have hB_le : B.card ≤ d - 1 := by
      have hsubB : B ⊆ diagCells n i ∩ regionL n d (d - 1) := by
        intro p hp
        simp only [B, Finset.mem_inter] at hp
        exact Finset.mem_inter.mpr ⟨hp.1.2, hp.2⟩
      exact (Finset.card_le_card hsubB).trans_eq
        (card_diagCells_inter_regionL hdn (by omega : d - 1 < d) i hi')
    change A.card = (D.cells ∩ diagCells n i).card + 1 - d
    by_cases hAne : A.Nonempty
    · obtain ⟨⟨r₀, c₀⟩, hp₀⟩ := hAne
      simp only [A, Finset.mem_inter] at hp₀
      rcases hp₀ with ⟨⟨hD₀, hdiag₀⟩, hS₀⟩
      have hdiag₀' := (mem_diagCells i r₀ c₀).mp hdiag₀
      have hS₀' := mem_regionS.mp hS₀
      dsimp only at hS₀'
      have hsubL : diagCells n i ∩ regionL n d (d - 1) ⊆ B := by
        rintro ⟨r, c⟩ hp
        rcases Finset.mem_inter.mp hp with ⟨hdiag, hL⟩
        have hdiag' := (mem_diagCells i r c).mp hdiag
        have hL' := mem_regionL.mp hL
        dsimp only at hL'
        have hc_ge : c₀.val < c.val := by omega
        have hr_ge : r₀.val < r.val := by omega
        have hadd := hD.isMonotone.diag_add_mem hD₀ (t := r.val - r₀.val) (by omega) (by omega)
        have heq : ((⟨r₀.val + (r.val - r₀.val), by omega⟩ : Fin n),
            (⟨c₀.val + (r.val - r₀.val), by omega⟩ : Fin n)) = (r, c) :=
          Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨heq ▸ hadd, hdiag⟩, hL⟩
      have hBeq : B = diagCells n i ∩ regionL n d (d - 1) :=
        Finset.Subset.antisymm (fun p hp ↦ Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hp).1).2, (Finset.mem_inter.mp hp).2⟩) hsubL
      have hB_eq : B.card = d - 1 := by
        rw [hBeq]
        exact card_diagCells_inter_regionL hdn (by omega : d - 1 < d) i hi'
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      have hA0 : A.card = 0 := by rw [hAne, Finset.card_empty]
      omega
  · intro i₁ _ i₂ _ hne
    exact (disjoint_diagCells hne).mono
      (Finset.inter_subset_left.trans Finset.inter_subset_right)
      (Finset.inter_subset_left.trans Finset.inter_subset_right)

/-- Every initially convex Ferrers diagram of order `n` is MDS-constructible for any distance
`1 ≤ d ≤ n`. -/
theorem IsInitiallyConvex.isMDSConstructible {n : ℕ} {D : FerrersDiagram n}
    (hD : D.IsInitiallyConvex) {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    D.IsMDSConstructible d :=
  (isMDSConstructible_adjoint_iff D d).mp
    (((isInitiallyConvex_iff_isStrictlyMonotone_adjoint D).mp hD).isMDSConstructible hd hdn)

/-- Every strictly monotone or initially convex Ferrers diagram of order `n` is MDS-constructible
for `1 ≤ d ≤ n`. -/
theorem isMDSConstructible_of_isStrictlyMonotone_or_isInitiallyConvex {n : ℕ}
    {D : FerrersDiagram n} (hD : D.IsStrictlyMonotone ∨ D.IsInitiallyConvex)
    {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) : D.IsMDSConstructible d :=
  hD.elim (fun h ↦ h.isMDSConstructible hd hdn) (fun h ↦ h.isMDSConstructible hd hdn)

/-- Non-MDS-constructible monotone witness: `D₂ = (1, 2, 4, 5, 5)` of order `5` is monotone, not
strictly monotone, satisfies `D₂.nuMin 2 = 12` and `D₂.nuMDS 2 = 10`, and hence is not
MDS-constructible at `d = 2`. -/
theorem example_monotone_not_isMDSConstructible :
    let c : Fin 5 → ℕ := ![1, 2, 4, 5, 5]
    let D₂ : FerrersDiagram 5 := ofColHeight c (by decide)
    D₂.IsMonotone ∧ ¬ D₂.IsStrictlyMonotone ∧ D₂.nuMin 2 = 12 ∧ D₂.nuMDS 2 = 10 ∧
      ¬ D₂.IsMDSConstructible 2 := by
  intro c D₂
  have hcol : ∀ j : Fin 5, D₂.colHeight j = c j := fun j ↦
    colHeight_ofColHeight c _ (fun ⟨k, _⟩ ↦ by interval_cases k <;> simp [c]) j
  have hmono : D₂.IsMonotone := by
    intro i hi hpos hlt
    rw [hcol i, hcol ⟨i.val + 1, hi⟩]
    rcases i with ⟨i, _⟩
    interval_cases i <;> simp_all [c]
  have hnot_smono : ¬ D₂.IsStrictlyMonotone := by
    intro hsm
    have hstep := hsm ⟨3, by omega⟩ (by dsimp; omega) (by rw [hcol]; simp [c])
    rw [hcol, hcol] at hstep
    simp [c] at hstep
  have hnuMin : D₂.nuMin 2 = 12 := by
    rw [hmono.nuMin_eq_sum_colHeight (by omega) (by omega), Finset.sum_filter, Fin.sum_univ_five]
    simp [hcol, c]
  have hnuMDS : D₂.nuMDS 2 = 10 := by
    rw [nuMDS_def, Fin.sum_univ_five]
    have hdiag : ∀ i : Fin 5, (D₂.cells ∩ diagCells 5 i).card =
        (Finset.univ.filter (fun r : Fin 5 ↦
          if h : r.val + i.val < 5 then r.val < c ⟨r.val + i.val, h⟩ else False)).card := by
      intro i
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_inter.mp hp with ⟨hpD, hpi⟩
        have hdiag' := (mem_diagCells i p.1 p.2).mp hpi
        have hlt := (D₂.mem_cells_iff_lt_colHeight p.1 p.2).mp hpD
        rw [hcol] at hlt
        have hsum : p.1.val + i.val < 5 := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [hsum, ↓reduceDIte]
        convert hlt using 2
        exact Fin.ext hdiag'.symm
      · intro p hp q hq hpq
        have hp' := (mem_diagCells i p.1 p.2).mp (Finset.mem_inter.mp hp).2
        have hq' := (mem_diagCells i q.1 q.2).mp (Finset.mem_inter.mp hq).2
        exact Prod.ext hpq (Fin.ext (by omega))
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, hr1⟩
        split_ifs at hr1 with hsum
        refine ⟨(r, ⟨r.val + i.val, hsum⟩), Finset.mem_inter.mpr
          ⟨(D₂.mem_cells_iff_lt_colHeight _ _).mpr ?_, (mem_diagCells i _ _).mpr rfl⟩, rfl⟩
        rw [hcol]; exact hr1
    simp only [hdiag, Finset.card_filter, Fin.sum_univ_five]
    simp [c]
  exact ⟨hmono, hnot_smono, hnuMin, hnuMDS, by simp [isMDSConstructible_iff, hnuMin, hnuMDS]⟩

/-! ### 3. `j`-Singleton Inheritance and Structural Lemma for MDS-Constructible Pairs -/

/-- If `(D, d)` is `j`-Singleton (`1 ≤ d`), `D' ≤ D`, and `D` and `D'` agree on `regionL n d j`,
then `(D', d)` is also `j`-Singleton. -/
theorem isJSingleton_of_le_of_inter_regionL_eq {n : ℕ} {D D' : FerrersDiagram n} {d j : ℕ}
    (hd : 1 ≤ d) (hJ : D.IsJSingleton d j) (hle : D' ≤ D)
    (hL : D.cells ∩ regionL n d j = D'.cells ∩ regionL n d j) :
    D'.IsJSingleton d j := by
  have hD_card : D.cells.card = D'.cells.card + (D.cells \ D'.cells).card := by
    have h := Finset.card_sdiff_add_card_inter D.cells D'.cells
    rw [Finset.inter_eq_right.mpr hle] at h
    omega
  have hnu_j : D.nuMin d = D'.nuAt d j + (D.cells \ D'.cells).card := by
    have hj : j < d := hJ.1
    rw [hJ.2, D.nuAt_eq_card_sub_inter_regionL hj, D'.nuAt_eq_card_sub_inter_regionL hj, hL,
      hD_card]
    have hle_L : (D'.cells ∩ regionL n d j).card ≤ D'.cells.card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  have hle_all : ∀ i < d, D'.nuAt d j ≤ D'.nuAt d i := by
    intro i hi
    have h1 : D.nuMin d ≤ D.nuAt d i := D.nuMin_le_nuAt hi
    rw [D.nuAt_eq_card_sub_inter_regionL hi, hD_card] at h1
    rw [D'.nuAt_eq_card_sub_inter_regionL hi]
    have hL_sub : (D'.cells ∩ regionL n d i).card ≤ (D.cells ∩ regionL n d i).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right hle)
    have hL_le : (D'.cells ∩ regionL n d i).card ≤ D'.cells.card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  exact ⟨hJ.1, le_antisymm (D'.nuMin_le_nuAt hJ.1) ((D'.le_nuMin_iff hd).mpr hle_all)⟩

/-- Structural characterization of an MDS-constructible `j`-Singleton pair `(D, d)` on
upper diagonals and the regions `regionS`, `regionT`, `regionL`. -/
theorem mds_column_properties {n : ℕ} (D : FerrersDiagram n) {d j : ℕ}
    (hdn : d ≤ n) (hMDS : D.IsMDSConstructible d) (hJ : D.IsJSingleton d j) :
    (D.cells ∩ regionS n d j = D.cells ∩ regionT n d j) ∧
      (Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1 ∧ d ≤ (D.cells ∩ diagCells n i).card) =
        Finset.univ.filter (fun i : Fin n ↦
          i.val < n - d + 1 ∧ (D.cells ∩ diagCells n i ∩ regionS n d j).Nonempty)) ∧
      (∀ i : Fin n, i.val < n - d + 1 → (D.cells ∩ diagCells n i ∩ regionS n d j).Nonempty →
        diagCells n i ∩ regionL n d j ⊆ D.cells ∩ diagCells n i) := by
  classical
  have hj : j < d := hJ.1
  let X := Finset.univ.filter
    (fun i : Fin n ↦ i.val < n - d + 1 ∧ d ≤ (D.cells ∩ diagCells n i).card)
  let Y := Finset.univ.filter
    (fun i : Fin n ↦ i.val < n - d + 1 ∧ (D.cells ∩ diagCells n i ∩ regionS n d j).Nonempty)
  have hXY : X ⊆ Y := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hi_lt, hcard⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt, ?_⟩
    have hpart : D.cells ∩ diagCells n i =
        (D.cells ∩ diagCells n i ∩ regionS n d j) ∪
          (D.cells ∩ diagCells n i ∩ regionL n d j) := by
      rw [← Finset.inter_union_distrib_left, regionS_union_regionL, Finset.inter_univ]
    have hdisj : Disjoint (D.cells ∩ diagCells n i ∩ regionS n d j)
        (D.cells ∩ diagCells n i ∩ regionL n d j) :=
      (disjoint_regionS_regionL n d j).mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_eq := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj] at hcard_eq
    have hL_le : (D.cells ∩ diagCells n i ∩ regionL n d j).card ≤ d - 1 := by
      have hsubL : D.cells ∩ diagCells n i ∩ regionL n d j ⊆ diagCells n i ∩ regionL n d j := by
        intro p hp
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hp).1).2, (Finset.mem_inter.mp hp).2⟩
      exact (Finset.card_le_card hsubL).trans_eq (card_diagCells_inter_regionL hdn hj i hi_lt)
    exact Finset.card_pos.mp (by omega)
  have hS_eq : D.nuMin d = (D.cells ∩ regionS n d j).card := by
    rw [hJ.2, D.nuAt_eq_card_inter_regionS hj]
  have hMDS_sum : D.nuMin d =
      ∑ i ∈ X, ((D.cells ∩ diagCells n i).card - (diagCells n i ∩ regionL n d j).card) := by
    rw [hMDS, nuMDS_eq_sum_lt]
    have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1),
        ((D.cells ∩ diagCells n i).card + 1 - d) =
        ∑ i ∈ X, ((D.cells ∩ diagCells n i).card + 1 - d) := by
      symm
      refine Finset.sum_subset (fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨_, h1, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) fun i hi1 hi2 ↦ ?_
      have hi_lt : i.val < n - d + 1 := (Finset.mem_filter.mp hi1).2
      have hnot : ¬ d ≤ (D.cells ∩ diagCells n i).card := by
        intro hge
        exact hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt, hge⟩)
      omega
    rw [hsub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i.val < n - d + 1 := (Finset.mem_filter.mp hi).2.1
    rw [card_diagCells_inter_regionL hdn hj i hi_lt]
    omega
  have hterm : ∀ i ∈ X,
      (D.cells ∩ diagCells n i).card - (diagCells n i ∩ regionL n d j).card ≤
        (D.cells ∩ diagCells n i ∩ regionS n d j).card := by
    intro i hi
    have hpart : D.cells ∩ diagCells n i =
        (D.cells ∩ diagCells n i ∩ regionS n d j) ∪
          (D.cells ∩ diagCells n i ∩ regionL n d j) := by
      rw [← Finset.inter_union_distrib_left, regionS_union_regionL, Finset.inter_univ]
    have hdisj : Disjoint (D.cells ∩ diagCells n i ∩ regionS n d j)
        (D.cells ∩ diagCells n i ∩ regionL n d j) :=
      (disjoint_regionS_regionL n d j).mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_eq := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj] at hcard_eq
    have hsubL : D.cells ∩ diagCells n i ∩ regionL n d j ⊆ diagCells n i ∩ regionL n d j := by
      intro p hp
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hp).1).2, (Finset.mem_inter.mp hp).2⟩
    have hL_le := Finset.card_le_card hsubL
    omega
  have hsum_XY :
      ∑ i ∈ X, (D.cells ∩ diagCells n i ∩ regionS n d j).card ≤
        ∑ i ∈ Y, (D.cells ∩ diagCells n i ∩ regionS n d j).card :=
    Finset.sum_le_sum_of_subset hXY
  have hsum_T :
      ∑ i ∈ Y, (D.cells ∩ diagCells n i ∩ regionS n d j).card =
        (D.cells ∩ regionT n d j).card := by
    have hsum_univ :
        ∑ i ∈ Y, (D.cells ∩ diagCells n i ∩ regionS n d j).card =
          ∑ i : Fin n, (D.cells ∩ diagCells n i ∩ regionS n d j).card := by
      refine Finset.sum_subset (Finset.subset_univ Y) fun i _ hiY ↦ ?_
      by_cases hi_lt : i.val < n - d + 1
      · have hnot : ¬ (D.cells ∩ diagCells n i ∩ regionS n d j).Nonempty := fun hne ↦
          hiY (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt, hne⟩)
        rw [Finset.not_nonempty_iff_eq_empty.mp hnot, Finset.card_empty]
      · have hemp : diagCells n i ∩ regionS n d j = ∅ :=
          diagCells_inter_regionS_eq_empty hj i (by omega)
        have hzero : D.cells ∩ diagCells n i ∩ regionS n d j = ∅ := by
          rw [Finset.inter_assoc, hemp, Finset.inter_empty]
        rw [hzero, Finset.card_empty]
    rw [hsum_univ]
    have hpartT : D.cells ∩ regionT n d j =
        Finset.univ.biUnion (fun i : Fin n ↦ D.cells ∩ diagCells n i ∩ regionS n d j) := by
      rw [regionT_def, ← biUnion_diagCells_eq_upperTriangular n]
      ext p
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hpD, hpS, i, hpi⟩ ↦ ⟨i, ⟨hpD, hpi⟩, hpS⟩,
        fun ⟨i, ⟨hpD, hpi⟩, hpS⟩ ↦ ⟨hpD, hpS, i, hpi⟩⟩
    rw [hpartT, Finset.card_biUnion]
    intro i₁ _ i₂ _ hne
    exact (disjoint_diagCells hne).mono
      (Finset.inter_subset_left.trans Finset.inter_subset_right)
      (Finset.inter_subset_left.trans Finset.inter_subset_right)
  have hchain1 : ∑ i ∈ X, ((D.cells ∩ diagCells n i).card - (diagCells n i ∩ regionL n d j).card) ≤
      ∑ i ∈ X, (D.cells ∩ diagCells n i ∩ regionS n d j).card :=
    Finset.sum_le_sum hterm
  have hT_sub_S : D.cells ∩ regionT n d j ⊆ D.cells ∩ regionS n d j := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpD, hpT⟩
    have hpT' := mem_regionT.mp hpT
    exact Finset.mem_inter.mpr ⟨hpD, mem_regionS.mpr ⟨hpT'.1, hpT'.2.1⟩⟩
  have hcard_le : (D.cells ∩ regionT n d j).card ≤ (D.cells ∩ regionS n d j).card :=
    Finset.card_le_card hT_sub_S
  have hS_eq_T : D.cells ∩ regionS n d j = D.cells ∩ regionT n d j :=
    (Finset.eq_of_subset_of_card_le hT_sub_S (by omega)).symm
  have hcard_eq : (D.cells ∩ regionS n d j).card = (D.cells ∩ regionT n d j).card :=
    congrArg Finset.card hS_eq_T
  have hsum_XY_eq : ∑ i ∈ X, (D.cells ∩ diagCells n i ∩ regionS n d j).card =
      ∑ i ∈ Y, (D.cells ∩ diagCells n i ∩ regionS n d j).card := by omega
  have hX_eq_Y : X = Y := by
    refine Finset.Subset.antisymm hXY fun i hiY ↦ ?_
    by_contra hiX
    have hdiff : 0 < (D.cells ∩ diagCells n i ∩ regionS n d j).card :=
      Finset.card_pos.mpr (Finset.mem_filter.mp hiY).2.2
    have hsplit : ∑ k ∈ Y, (D.cells ∩ diagCells n k ∩ regionS n d j).card =
        ∑ k ∈ X, (D.cells ∩ diagCells n k ∩ regionS n d j).card +
          ∑ k ∈ Y \ X, (D.cells ∩ diagCells n k ∩ regionS n d j).card := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 h1),
        Finset.union_sdiff_of_subset hXY]
    have hi_in : i ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hiY, hiX⟩
    have hpos_sdiff : 0 < ∑ k ∈ Y \ X, (D.cells ∩ diagCells n k ∩ regionS n d j).card :=
      lt_of_lt_of_le hdiff
        (Finset.single_le_sum (f := fun k ↦ (D.cells ∩ diagCells n k ∩ regionS n d j).card)
          (fun _ _ ↦ Nat.zero_le _) hi_in)
    omega
  have hchain1_eq :
      ∑ i ∈ X, ((D.cells ∩ diagCells n i).card - (diagCells n i ∩ regionL n d j).card) =
        ∑ i ∈ X, (D.cells ∩ diagCells n i ∩ regionS n d j).card := by omega
  have hterm_eq : ∀ i ∈ X,
      (D.cells ∩ diagCells n i).card - (diagCells n i ∩ regionL n d j).card =
        (D.cells ∩ diagCells n i ∩ regionS n d j).card := by
    intro i hi
    by_contra hne
    have hlt : (D.cells ∩ diagCells n i).card - (diagCells n i ∩ regionL n d j).card <
        (D.cells ∩ diagCells n i ∩ regionS n d j).card :=
      lt_of_le_of_ne (hterm i hi) hne
    have hstrict := Finset.sum_lt_sum hterm ⟨i, hi, hlt⟩
    omega
  refine ⟨hS_eq_T, hX_eq_Y, fun i hi_lt hi_ne ↦ ?_⟩
  have hiX : i ∈ X := hX_eq_Y ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt, hi_ne⟩
  have hpart : D.cells ∩ diagCells n i =
      (D.cells ∩ diagCells n i ∩ regionS n d j) ∪
        (D.cells ∩ diagCells n i ∩ regionL n d j) := by
    rw [← Finset.inter_union_distrib_left, regionS_union_regionL, Finset.inter_univ]
  have hdisj : Disjoint (D.cells ∩ diagCells n i ∩ regionS n d j)
      (D.cells ∩ diagCells n i ∩ regionL n d j) :=
    (disjoint_regionS_regionL n d j).mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard_part := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj] at hcard_part
  have hL_le_D : (diagCells n i ∩ regionL n d j).card ≤ (D.cells ∩ diagCells n i).card := by
    rw [card_diagCells_inter_regionL hdn hj i hi_lt]
    have := (Finset.mem_filter.mp hiX).2.2
    omega
  have heq_card := hterm_eq i hiX
  have hL_card_eq :
      (diagCells n i ∩ regionL n d j).card = (D.cells ∩ diagCells n i ∩ regionL n d j).card := by
    omega
  have hsubL : D.cells ∩ diagCells n i ∩ regionL n d j ⊆ diagCells n i ∩ regionL n d j := by
    intro p hp
    exact Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hp).1).2, (Finset.mem_inter.mp hp).2⟩
  have hLeq : D.cells ∩ diagCells n i ∩ regionL n d j = diagCells n i ∩ regionL n d j :=
    Finset.eq_of_subset_of_card_le hsubL hL_card_eq.le
  rw [← hLeq]
  exact Finset.inter_subset_left

/-- Part 1 of `mds_column_properties`: for an MDS-constructible `j`-Singleton pair `(D, d)`,
`D.cells ∩ regionS n d j = D.cells ∩ regionT n d j`. -/
theorem inter_regionS_eq_inter_regionT {n : ℕ} (D : FerrersDiagram n) {d j : ℕ}
    (hdn : d ≤ n) (hMDS : D.IsMDSConstructible d) (hJ : D.IsJSingleton d j) :
    D.cells ∩ regionS n d j = D.cells ∩ regionT n d j :=
  (D.mds_column_properties hdn hMDS hJ).1

/-- Part 2 of `mds_column_properties`: for an MDS-constructible `j`-Singleton pair `(D, d)`,
the upper diagonals `i < n - d + 1` with `d ≤ (D.cells ∩ diagCells n i).card` coincide with
those meeting `D.cells ∩ regionS n d j`. -/
theorem activeDiags_eq_nonempty_inter_regionS {n : ℕ} (D : FerrersDiagram n) {d j : ℕ}
    (hdn : d ≤ n) (hMDS : D.IsMDSConstructible d) (hJ : D.IsJSingleton d j) :
    Finset.univ.filter (fun i : Fin n ↦ i.val < n - d + 1 ∧ d ≤ (D.cells ∩ diagCells n i).card) =
      Finset.univ.filter
        (fun i : Fin n ↦ i.val < n - d + 1 ∧ (D.cells ∩ diagCells n i ∩ regionS n d j).Nonempty) :=
  (D.mds_column_properties hdn hMDS hJ).2.1

/-- Part 3 of `mds_column_properties`: for an MDS-constructible `j`-Singleton pair `(D, d)`,
any upper diagonal `i < n - d + 1` meeting `D.cells ∩ regionS n d j` contains all of
`diagCells n i ∩ regionL n d j` inside `D.cells`. -/
theorem diagCells_inter_regionL_subset {n : ℕ} (D : FerrersDiagram n) {d j : ℕ}
    (hdn : d ≤ n) (hMDS : D.IsMDSConstructible d) (hJ : D.IsJSingleton d j) (i : Fin n)
    (hi : i.val < n - d + 1) (hne : (D.cells ∩ diagCells n i ∩ regionS n d j).Nonempty) :
    diagCells n i ∩ regionL n d j ⊆ D.cells ∩ diagCells n i :=
  (D.mds_column_properties hdn hMDS hJ).2.2 i hi hne

end FerrersDiagram

/-! ### 4. Inheritance Criteria for Maximum Ferrers Diagram Codes -/

/-- If `D' ≤ D`, `D.nuMin d = D'.nuMin d`, and `C` is an MFD code for `(D', d)`, then `C` is
also an MFD code for `(D, d)`. -/
theorem IsMFDCode.of_le_of_nuMin_eq {F : Type*} [Field F] {n : ℕ} {D D' : FerrersDiagram n}
    {d : ℕ} {C : Submodule F (Matrix (Fin n) (Fin n) F)}
    (hC : IsMFDCode F D' d C) (hle : D' ≤ D) (hnu : D.nuMin d = D'.nuMin d) :
    IsMFDCode F D d C := by
  rw [isMFDCode_iff, isFerrersCode_iff] at hC ⊢
  exact ⟨hC.1.trans (FerrersDiagram.matrixSpace_mono hle), hC.2.1.trans hnu.symm, hC.2.2.1,
    fun hne ↦ hC.2.2.2 (hnu ▸ hne)⟩

/-- If `1 ≤ d`, `D ≤ D'`, `D.nuMin d = D'.nuMin d - (D'.cells \ D.cells).card`, and `C` is an
MFD code for `(D', d)`, then `C ⊓ D.matrixSpace F` is an MFD code for `(D, d)`. -/
theorem IsMFDCode.inf_matrixSpace {F : Type*} [Field F] {n : ℕ} {D D' : FerrersDiagram n}
    {d : ℕ} {C : Submodule F (Matrix (Fin n) (Fin n) F)}
    (hC : IsMFDCode F D' d C) (hd : 1 ≤ d) (hle : D ≤ D')
    (hnu : D.nuMin d = D'.nuMin d - (D'.cells \ D.cells).card) :
    IsMFDCode F D d (C ⊓ D.matrixSpace F) := by
  rw [isMFDCode_iff_rank_ge hd]
  have hrank : ∀ A ∈ C ⊓ D.matrixSpace F, A ≠ 0 → d ≤ A.rank := fun A hA hAne ↦
    hC.2.2.1 A hA.1 hAne
  have hdim_le : Module.finrank F ↥(C ⊓ D.matrixSpace F) ≤ D.nuMin d :=
    finrank_le_nuMin D hd inf_le_right hrank
  refine ⟨inf_le_right, ?_, hrank⟩
  by_cases h0 : D.nuMin d = 0
  · omega
  · have hadd : D.nuMin d + (D'.cells \ D.cells).card = D'.nuMin d := by omega
    have hsup_le : C ⊔ D.matrixSpace F ≤ D'.matrixSpace F :=
      sup_le hC.1 (FerrersDiagram.matrixSpace_mono hle)
    have hfin_sup : Module.finrank F ↥(C ⊔ D.matrixSpace F) ≤ D'.cells.card :=
      (Submodule.finrank_mono hsup_le).trans_eq (D'.finrank_matrixSpace F)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C (D.matrixSpace F)
    have hD'_card : D'.cells.card = D.cells.card + (D'.cells \ D.cells).card := by
      have h := Finset.card_sdiff_add_card_inter D'.cells D.cells
      rw [Finset.inter_eq_right.mpr hle] at h
      omega
    rw [hC.2.1, D.finrank_matrixSpace F] at hgrass
    omega

/-! ### 5. Shifted Upper-Triangular Diagrams and the Combinatorial Sandwich Theorem -/

namespace FerrersDiagram

/-- The shifted upper-triangular Ferrers diagram `{(r, c) | r.val + l ≤ c.val}` of order `n`,
consisting of the union of the upper diagonals `diagCells n i` for `i ≥ l`. -/
def shiftedUpperTriangular (n l : ℕ) : FerrersDiagram n where
  cells := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.val + l ≤ p.2.val)
  right_closed := fun hmem hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2.trans (Fin.le_def.mp hj)⟩
  top_closed := fun hmem hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Nat.add_le_add_right (Fin.le_def.mp hi) l).trans
      (Finset.mem_filter.mp hmem).2⟩

/-- Unfolding characterization of `FerrersDiagram.shiftedUpperTriangular`. -/
lemma shiftedUpperTriangular_def (n l : ℕ) :
    (shiftedUpperTriangular n l).cells =
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.val + l ≤ p.2.val) := rfl

@[simp, grind =] lemma mem_shiftedUpperTriangular {n l : ℕ} (r c : Fin n) :
    (r, c) ∈ (shiftedUpperTriangular n l).cells ↔ r.val + l ≤ c.val := by
  simp [shiftedUpperTriangular_def]

@[simp] lemma shiftedUpperTriangular_zero (n : ℕ) :
    shiftedUpperTriangular n 0 = upperTriangular n := by
  ext ⟨r, c⟩
  simp only [mem_shiftedUpperTriangular, add_zero, mem_upperTriangular]
  exact Fin.le_def.symm

@[simp, grind =] lemma colHeight_shiftedUpperTriangular (n l : ℕ) (j : Fin n) :
    (shiftedUpperTriangular n l).colHeight j = j.val + 1 - l := by
  rw [colHeight_eq_card_rows]
  refine (Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range (j.val + 1 - l))
  · intro i hi
    have hmem := (mem_shiftedUpperTriangular i j).mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro _ _ _ _ hab
    exact Fin.ext hab
  · intro r hr
    have hr' := Finset.mem_range.mp hr
    exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_shiftedUpperTriangular _ _).mpr (by dsimp; omega)⟩, rfl⟩

/-- `shiftedUpperTriangular n l` is the union of all upper diagonals `diagCells n i` with
`l ≤ i.val`. -/
theorem cells_shiftedUpperTriangular_eq_biUnion (n l : ℕ) :
    (shiftedUpperTriangular n l).cells =
      (Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val)).biUnion (diagCells n) := by
  ext ⟨r, c⟩
  simp only [mem_shiftedUpperTriangular, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_diagCells]
  exact ⟨fun hle ↦ ⟨⟨c.val - r.val, by omega⟩, by dsimp; omega, by dsimp; omega⟩,
    fun ⟨_, hi, hrc⟩ ↦ by omega⟩

/-- Every shifted upper-triangular Ferrers diagram is strictly monotone. -/
theorem isStrictlyMonotone_shiftedUpperTriangular (n l : ℕ) :
    (shiftedUpperTriangular n l).IsStrictlyMonotone := by
  intro i hi hpos
  rw [colHeight_shiftedUpperTriangular] at hpos
  rw [colHeight_shiftedUpperTriangular, colHeight_shiftedUpperTriangular]
  change 0 < i.val + 1 - l at hpos
  change i.val + 1 - l < (i.val + 1) + 1 - l
  omega

/-- For `d ≤ n` and `j < d`, `(shiftedUpperTriangular n l).nuAt d j` is independent of `j`
and equals `∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val ∧ i.val < n - d + 1),
(n - d + 1 - i.val)`. -/
theorem nuAt_shiftedUpperTriangular {n l d j : ℕ} (hdn : d ≤ n) (hj : j < d) :
    (shiftedUpperTriangular n l).nuAt d j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val ∧ i.val < n - d + 1),
        (n - d + 1 - i.val) := by
  classical
  rw [nuAt_eq_card_inter_regionS _ hj, cells_shiftedUpperTriangular_eq_biUnion]
  have hinter :
      (Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val)).biUnion (diagCells n) ∩ regionS n d j =
        (Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val ∧ i.val < n - d + 1)).biUnion
          (fun i ↦ diagCells n i ∩ regionS n d j) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨i, hi_ge, hpi⟩, hpS⟩
      by_cases hi_lt : i.val < n - d + 1
      · exact ⟨i, ⟨hi_ge, hi_lt⟩, hpi, hpS⟩
      · have hemp : p ∈ diagCells n i ∩ regionS n d j := Finset.mem_inter.mpr ⟨hpi, hpS⟩
        rw [diagCells_inter_regionS_eq_empty hj i (by omega)] at hemp
        exact (Finset.notMem_empty p hemp).elim
    · rintro ⟨i, ⟨hi_ge, _⟩, hpi, hpS⟩
      exact ⟨⟨i, hi_ge, hpi⟩, hpS⟩
  rw [hinter, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact card_diagCells_inter_regionS hdn hj i (Finset.mem_filter.mp hi).2.2
  · intro i₁ _ i₂ _ hne
    exact (disjoint_diagCells hne).mono Finset.inter_subset_left Finset.inter_subset_left

/-- Closed-form formula for `(shiftedUpperTriangular n l).nuMin d` (`1 ≤ d ≤ n`):
`(n - d + 1 - l) * (n - d + 2 - l) / 2`. -/
theorem nuMin_shiftedUpperTriangular {n l d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (shiftedUpperTriangular n l).nuMin d = (n - d + 1 - l) * (n - d + 2 - l) / 2 := by
  have hconst : ∀ j < d,
      (shiftedUpperTriangular n l).nuAt d j = (n - d + 1 - l) * (n - d + 2 - l) / 2 := by
    intro j hj
    rw [nuAt_shiftedUpperTriangular hdn hj]
    set M := n - d + 1 - l
    have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val ∧ i.val < n - d + 1),
        (n - d + 1 - i.val) = ∑ r ∈ Finset.range M, (r + 1) := by
      refine Finset.sum_bij (fun i _ ↦ n - d - i.val) ?_ ?_ ?_ ?_
      · intro i hi
        have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have := (Finset.mem_filter.mp ha).2
        have := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        refine ⟨⟨n - d - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp; omega
        · dsimp; omega
      · intro i hi
        have := (Finset.mem_filter.mp hi).2
        omega
    have hsum2 : ∑ r ∈ Finset.range M, (r + 1) = ∑ r ∈ Finset.range (M + 1), r := by
      symm
      rw [Finset.sum_range_succ', add_zero]
    rw [hsum1, hsum2, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
    by_cases hl : l ≤ n - d + 1
    · rw [show M + 1 = n - d + 2 - l by omega]
    · rw [show M = 0 by omega]
      simp
  exact le_antisymm
    (((shiftedUpperTriangular n l).nuMin_le_nuAt hd).trans_eq (hconst 0 hd))
    (((shiftedUpperTriangular n l).le_nuMin_iff hd).mpr fun j hj ↦ (hconst j hj).ge)

/-- Every `j < d` makes `(shiftedUpperTriangular n l, d)` a `j`-Singleton pair whenever
`1 ≤ d ≤ n`. -/
theorem isJSingleton_shiftedUpperTriangular {n l d j : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hj : j < d) : (shiftedUpperTriangular n l).IsJSingleton d j := by
  refine ⟨hj, le_antisymm ((shiftedUpperTriangular n l).nuMin_le_nuAt hj)
    (((shiftedUpperTriangular n l).le_nuMin_iff hd).mpr fun k hk ↦ ?_)⟩
  rw [nuAt_shiftedUpperTriangular hdn hj, nuAt_shiftedUpperTriangular hdn hk]

/-- **Combinatorial Sandwich Theorem for MDS-Constructible Pairs**: for every MDS-constructible
pair `(D, d)` with `1 ≤ d ≤ n` and `0 < D.nuMin d`, there exist Ferrers diagrams `D', D''` of
order `n` such that `D' ≤ D`, `D' ≤ D''`, `D''` is strictly monotone, `D'.nuMin d = D.nuMin d`,
and `D'.nuMin d = D''.nuMin d - (D''.cells \ D'.cells).card`. -/
theorem exists_mds_sandwich {n : ℕ} (D : FerrersDiagram n) {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hMDS : D.IsMDSConstructible d) (hpos : 0 < D.nuMin d) :
    ∃ D' D'' : FerrersDiagram n, D' ≤ D ∧ D' ≤ D'' ∧ D''.IsStrictlyMonotone ∧
      D'.nuMin d = D.nuMin d ∧ D'.nuMin d = D''.nuMin d - (D''.cells \ D'.cells).card := by
  classical
  obtain ⟨j, hJ⟩ := D.exists_isJSingleton hd
  have hj : j < d := hJ.1
  let X := Finset.univ.filter
    (fun i : Fin n ↦ i.val < n - d + 1 ∧ d ≤ (D.cells ∩ diagCells n i).card)
  let Y := Finset.univ.filter
    (fun i : Fin n ↦ i.val < n - d + 1 ∧ (D.cells ∩ diagCells n i ∩ regionS n d j).Nonempty)
  have hXY : X = Y := D.activeDiags_eq_nonempty_inter_regionS hdn hMDS hJ
  have hY : Y.Nonempty := by
    by_contra hY0
    have hX0 : X = ∅ := hXY.trans (Finset.not_nonempty_iff_eq_empty.mp hY0)
    have hsum0 : D.nuMDS d = 0 := by
      rw [nuMDS_eq_sum_lt]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i.val < n - d + 1 := (Finset.mem_filter.mp hi).2
      have hiX : i ∉ X := by rw [hX0]; exact Finset.notMem_empty i
      have hlt_d : (D.cells ∩ diagCells n i).card < d := by
        by_contra hge
        exact hiX (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt, by omega⟩)
      omega
    rw [hMDS, hsum0] at hpos
    exact lt_irrefl 0 hpos
  let i₀ := Y.min' hY
  have hi₀_mem : i₀ ∈ Y := Y.min'_mem hY
  let l := i₀.val
  have hl_le : l ≤ n - d := by
    have := (Finset.mem_filter.mp hi₀_mem).2.1
    dsimp [l]
    omega
  have hY_iff : ∀ i : Fin n, i ∈ Y ↔ l ≤ i.val ∧ i.val < n - d + 1 := by
    intro i
    constructor
    · intro hi
      exact ⟨Fin.le_def.mp (Y.min'_le i hi), (Finset.mem_filter.mp hi).2.1⟩
    · rintro ⟨hi_ge, hi_lt⟩
      obtain ⟨⟨r, c⟩, hp₀⟩ := (Finset.mem_filter.mp hi₀_mem).2.2
      simp only [Finset.mem_inter] at hp₀
      rcases hp₀ with ⟨⟨hD₀, hdiag₀⟩, hS₀⟩
      have hdiag₀' := (mem_diagCells i₀ r c).mp hdiag₀
      have hS₀' := mem_regionS.mp hS₀
      dsimp at hS₀'
      dsimp only [l] at hi_ge
      let r' : ℕ := min r.val (n - j - 1 - i.val)
      have hr'_n : r' < n := lt_of_le_of_lt (min_le_left _ _) r.isLt
      have hc'_n : r' + i.val < n := by
        have h1 : r' ≤ n - j - 1 - i.val := min_le_right _ _
        omega
      have hr'_le : (⟨r', hr'_n⟩ : Fin n) ≤ r := Fin.le_def.mpr (min_le_left _ _)
      have hc'_ge : c ≤ (⟨r' + i.val, hc'_n⟩ : Fin n) := by
        refine Fin.le_def.mpr ?_
        dsimp [r']
        rw [Nat.min_def]
        split_ifs <;> omega
      have hmemD : (⟨r', hr'_n⟩, ⟨r' + i.val, hc'_n⟩) ∈ D.cells :=
        D.right_closed (D.top_closed hD₀ hr'_le) hc'_ge
      have hmemS : (⟨r', hr'_n⟩, ⟨r' + i.val, hc'_n⟩) ∈ regionS n d j := by
        rw [mem_regionS]
        dsimp only [r']
        exact ⟨le_min hS₀'.1 (by omega), by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt,
        ⟨(⟨r', hr'_n⟩, ⟨r' + i.val, hc'_n⟩),
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hmemD, (mem_diagCells i _ _).mpr rfl⟩,
            hmemS⟩⟩⟩
  let D'' : FerrersDiagram n := shiftedUpperTriangular n l
  let D' : FerrersDiagram n :=
    { cells := D.cells ∩ D''.cells
      right_closed := fun hmem hj' ↦ Finset.mem_inter.mpr
        ⟨D.right_closed (Finset.mem_inter.mp hmem).1 hj',
          D''.right_closed (Finset.mem_inter.mp hmem).2 hj'⟩
      top_closed := fun hmem hi' ↦ Finset.mem_inter.mpr
        ⟨D.top_closed (Finset.mem_inter.mp hmem).1 hi',
          D''.top_closed (Finset.mem_inter.mp hmem).2 hi'⟩ }
  have hS_sub : D.cells ∩ regionS n d j ⊆ D''.cells := by
    intro p hp
    have hpT : p ∈ D.cells ∩ regionT n d j :=
      (D.inter_regionS_eq_inter_regionT hdn hMDS hJ) ▸ hp
    rcases Finset.mem_inter.mp hpT with ⟨hpD, hpT'⟩
    have hpT'' := mem_regionT.mp hpT'
    have hle_rc : p.1.val ≤ p.2.val := Fin.le_def.mp hpT''.2.2
    let i : Fin n := ⟨p.2.val - p.1.val, by omega⟩
    have hi_lt : i.val < n - d + 1 := by dsimp [i]; omega
    have hiY : i ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt,
      ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨hpD, (mem_diagCells i p.1 p.2).mpr (by dsimp [i]; omega)⟩,
        (Finset.mem_inter.mp hp).2⟩⟩⟩
    have hl_i : l ≤ i.val := ((hY_iff i).mp hiY).1
    exact (mem_shiftedUpperTriangular p.1 p.2).mpr (by dsimp [i] at hl_i; omega)
  have hS_eq : D'.cells ∩ regionS n d j = D.cells ∩ regionS n d j := by
    ext p
    simp only [D', Finset.mem_inter]
    exact ⟨fun ⟨⟨hpD, _⟩, hpS⟩ ↦ ⟨hpD, hpS⟩,
      fun ⟨hpD, hpS⟩ ↦ ⟨⟨hpD, hS_sub (Finset.mem_inter.mpr ⟨hpD, hpS⟩)⟩, hpS⟩⟩
  have hL_sub : D''.cells ∩ regionL n d j ⊆ D.cells := by
    rintro ⟨r, c⟩ hp
    rcases Finset.mem_inter.mp hp with ⟨hpD'', hpL⟩
    have hrc : r.val + l ≤ c.val := (mem_shiftedUpperTriangular r c).mp hpD''
    let i : Fin n := ⟨c.val - r.val, by omega⟩
    have hdiag : (r, c) ∈ diagCells n i := (mem_diagCells i r c).mpr (by dsimp [i]; omega)
    have hl_i : l ≤ i.val := by dsimp [i]; omega
    by_cases hi_lt : i.val < n - d + 1
    · have hiY : i ∈ Y := (hY_iff i).mpr ⟨hl_i, hi_lt⟩
      have hi_ne := (Finset.mem_filter.mp hiY).2.2
      exact (Finset.mem_inter.mp
        (D.diagCells_inter_regionL_subset hdn hMDS hJ i hi_lt hi_ne
          (Finset.mem_inter.mpr ⟨hdiag, hpL⟩))).1
    · let iTop : Fin n := ⟨n - d, by omega⟩
      have hiTop_lt : iTop.val < n - d + 1 := by dsimp [iTop]; omega
      have hiTop_Y : iTop ∈ Y := (hY_iff iTop).mpr ⟨hl_le, hiTop_lt⟩
      have hiTop_ne := (Finset.mem_filter.mp hiTop_Y).2.2
      have hr_lt_d : r.val < d := by dsimp [i] at hi_lt; omega
      have hq_lt : r.val + (n - d) < n := by omega
      let q : Fin n × Fin n := (r, ⟨r.val + (n - d), hq_lt⟩)
      have hq_diag : q ∈ diagCells n iTop := (mem_diagCells iTop _ _).mpr (by dsimp [iTop, q])
      have hq_D : q ∈ D.cells := by
        by_cases hqL : q ∈ regionL n d j
        · exact (Finset.mem_inter.mp
            (D.diagCells_inter_regionL_subset hdn hMDS hJ iTop hiTop_lt hiTop_ne
              (Finset.mem_inter.mpr ⟨hq_diag, hqL⟩))).1
        · have hqS : q ∈ regionS n d j := by
            have hqU := regionS_union_regionL n d j ▸ Finset.mem_univ q
            exact (Finset.mem_union.mp hqU).resolve_right hqL
          have hqS' := mem_regionS.mp hqS
          obtain ⟨⟨r', c'⟩, hq'⟩ := hiTop_ne
          simp only [Finset.mem_inter] at hq'
          rcases hq' with ⟨⟨hq'D, hq'diag⟩, hq'S⟩
          have hq'diag' := (mem_diagCells iTop r' c').mp hq'diag
          have hq'S' := mem_regionS.mp hq'S
          dsimp [q, iTop] at hqS' hq'diag' hq'S'
          have hqq' : q = (r', c') :=
            Prod.ext (Fin.ext (by dsimp [q]; omega)) (Fin.ext (by dsimp [q]; omega))
          exact hqq' ▸ hq'D
      have hqc : q.2 ≤ c := Fin.le_def.mpr (by dsimp [q]; dsimp [i] at hi_lt; omega)
      exact D.right_closed hq_D hqc
  have hL_eq : D''.cells ∩ regionL n d j = D'.cells ∩ regionL n d j := by
    ext p
    simp only [D', Finset.mem_inter]
    exact ⟨fun ⟨hpD'', hpL⟩ ↦ ⟨⟨hL_sub (Finset.mem_inter.mpr ⟨hpD'', hpL⟩), hpD''⟩, hpL⟩,
      fun ⟨⟨_, hpD''⟩, hpL⟩ ↦ ⟨hpD'', hpL⟩⟩
  have hJ'' : D''.IsJSingleton d j := isJSingleton_shiftedUpperTriangular hd hdn hj
  have hle_D' : D' ≤ D := Finset.inter_subset_left
  have hle_D'' : D' ≤ D'' := Finset.inter_subset_right
  have hJ' : D'.IsJSingleton d j := isJSingleton_of_le_of_inter_regionL_eq hd hJ'' hle_D'' hL_eq
  have hnu_eq : D'.nuMin d = D.nuMin d := by
    rw [hJ'.2, D'.nuAt_eq_card_inter_regionS hj, hS_eq, ← D.nuAt_eq_card_inter_regionS hj,
      ← hJ.2]
  have hdiff_sub : D''.cells \ D'.cells ⊆ regionS n d j := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpD'', hpnot⟩
    by_contra hpnotS
    have hpL : p ∈ regionL n d j := by
      have hpU := regionS_union_regionL n d j ▸ Finset.mem_univ p
      exact (Finset.mem_union.mp hpU).resolve_left hpnotS
    have hpD'L : p ∈ D'.cells ∩ regionL n d j := hL_eq ▸ Finset.mem_inter.mpr ⟨hpD'', hpL⟩
    exact hpnot (Finset.mem_inter.mp hpD'L).1
  have hpart'' : D''.cells ∩ regionS n d j =
      (D'.cells ∩ regionS n d j) ∪ (D''.cells \ D'.cells) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hpD'', hpS⟩
      by_cases hpD' : p ∈ D'.cells
      · exact Or.inl ⟨hpD', hpS⟩
      · exact Or.inr ⟨hpD'', hpD'⟩
    · rintro (⟨hpD', hpS⟩ | ⟨hpD'', hpnot⟩)
      · exact ⟨hle_D'' hpD', hpS⟩
      · exact ⟨hpD'', hdiff_sub (Finset.mem_sdiff.mpr ⟨hpD'', hpnot⟩)⟩
  have hdisj'' : Disjoint (D'.cells ∩ regionS n d j) (D''.cells \ D'.cells) :=
    Finset.disjoint_left.mpr fun _ hp1 hp2 ↦
      (Finset.mem_sdiff.mp hp2).2 (Finset.mem_inter.mp hp1).1
  have hcard'' := congrArg Finset.card hpart''
  rw [Finset.card_union_of_disjoint hdisj'', ← D''.nuAt_eq_card_inter_regionS hj, ← hJ''.2,
    ← D'.nuAt_eq_card_inter_regionS hj, ← hJ'.2] at hcard''
  refine ⟨D', D'', hle_D', hle_D'', isStrictlyMonotone_shiftedUpperTriangular n l, hnu_eq,
    by omega⟩

/-! ### 6. Concrete Worked Examples -/

private lemma diagCells_card_by_colHeight {n : ℕ} (D : FerrersDiagram n) (i : Fin n) :
    (D.cells ∩ diagCells n i).card =
      (Finset.univ.filter (fun r : Fin n ↦
        if h : r.val + i.val < n then r.val < D.colHeight ⟨r.val + i.val, h⟩
        else False)).card := by
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpD, hpi⟩
    have hdiag' := (mem_diagCells i p.1 p.2).mp hpi
    have hlt := (D.mem_cells_iff_lt_colHeight p.1 p.2).mp hpD
    have hsum : p.1.val + i.val < n := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [hsum, ↓reduceDIte]
    convert hlt using 2
    exact Fin.ext hdiag'.symm
  · intro p hp q hq hpq
    have hp' := (mem_diagCells i p.1 p.2).mp (Finset.mem_inter.mp hp).2
    have hq' := (mem_diagCells i q.1 q.2).mp (Finset.mem_inter.mp hq).2
    exact Prod.ext hpq (Fin.ext (by omega))
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hr1⟩
    split_ifs at hr1 with hsum
    exact ⟨(r, ⟨r.val + i.val, hsum⟩), Finset.mem_inter.mpr
      ⟨(D.mem_cells_iff_lt_colHeight _ _).mpr hr1, (mem_diagCells i _ _).mpr rfl⟩, rfl⟩

/-- Worked example: `D = (0, 1, 1, 4, 5)` of order `5` has adjoint `(1, 2, 2, 2, 4)` and
`D.nuMin 3 = 2`. -/
theorem example_fer5 :
    let D := ofColHeight ![0, 1, 1, 4, 5] (by decide)
    D.adjoint = ofColHeight ![1, 2, 2, 2, 4] (by decide) ∧ D.nuMin 3 = 2 := by
  intro D
  have hcol : ∀ j : Fin 5, D.colHeight j = (![0, 1, 1, 4, 5] : Fin 5 → ℕ) j := fun j ↦
    colHeight_ofColHeight _ _ (fun ⟨k, _⟩ ↦ by interval_cases k <;> simp) j
  have hadj : D.adjoint = ofColHeight ![1, 2, 2, 2, 4] (by decide) := by
    rw [ext_colHeight]
    intro j
    rw [colHeight_adjoint, colHeight_ofColHeight _ _ (fun ⟨k, _⟩ ↦ by interval_cases k <;> simp) j]
    simp only [hcol, Finset.card_filter, Fin.sum_univ_five]
    rcases j with ⟨j, hj⟩
    interval_cases j <;> simp
  have hnuMin : D.nuMin 3 = 2 := by
    have hnu : ∀ j < 3, D.nuAt 3 j =
        ∑ i : Fin 5, if i.val < 5 - j then
          (![0, 1, 1, 4, 5] : Fin 5 → ℕ) i + j + 1 - 3 else 0 := fun j _ ↦ by
      rw [nuAt_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hcol i]
    have h0 : D.nuAt 3 0 = 5 := by rw [hnu 0 (by omega), Fin.sum_univ_five]; simp
    have h1 : D.nuAt 3 1 = 3 := by rw [hnu 1 (by omega), Fin.sum_univ_five]; simp
    have h2 : D.nuAt 3 2 = 2 := by rw [hnu 2 (by omega), Fin.sum_univ_five]; simp
    refine le_antisymm ((D.nuMin_le_nuAt (by omega : 2 < 3)).trans_eq h2)
      ((D.le_nuMin_iff (by omega)).mpr fun j hj ↦ ?_)
    interval_cases j <;> omega
  exact ⟨hadj, hnuMin⟩

/-- Worked example: `D = (4, 4, 4, 4, 8, 8, 8, 8)` of order `8` has `2`-height `2` and
`2`-contraction `(1, 2)`. -/
theorem example_two_reduction :
    let D := ofColHeight ![4, 4, 4, 4, 8, 8, 8, 8] (by decide)
    D.pHeight 2 = 2 ∧
      (∃ h : 8 / 2 ^ D.pHeight 2 = 2,
        (D.pContraction 2).congr h = ofColHeight ![1, 2] (by decide)) := by
  intro D
  have hcol : ∀ j : Fin 8, D.colHeight j = (![4, 4, 4, 4, 8, 8, 8, 8] : Fin 8 → ℕ) j := fun j ↦
    colHeight_ofColHeight _ _ (fun ⟨k, _⟩ ↦ by interval_cases k <;> simp) j
  have hval : ∀ k : Fin 8,
      (![4, 4, 4, 4, 8, 8, 8, 8] : Fin 8 → ℕ) k = if k.val < 4 then 4 else 8 := fun ⟨k, hk⟩ ↦ by
    interval_cases k <;> simp
  have hS2 : D.HasBlockScale (2 ^ 2) := by
    refine ⟨by omega, by omega, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hcol i, hval i]; split_ifs <;> omega
    · rw [hcol i, hcol j, hval i, hval j]
      have hiff : i.val < 4 ↔ j.val < 4 := by omega
      simp [hiff]
  have hnot3 : ¬ D.HasBlockScale (2 ^ 3) := fun h ↦ by
    have h0 := h.2.2.1 0
    rw [hcol 0, hval 0] at h0
    simp only [Fin.val_zero, Nat.ofNat_pos, ↓reduceIte] at h0
    omega
  have hp : D.pHeight 2 = 2 := by
    have hge := D.le_pHeight_of_hasBlockScale Nat.prime_two (by omega) hS2
    have hS := D.hasBlockScale_pow_pHeight 2
    have hle8 : 2 ^ D.pHeight 2 ≤ 8 := Nat.le_of_dvd (by omega) hS.2.1
    by_cases h3 : 3 ≤ D.pHeight 2
    · have hlt : D.pHeight 2 < 4 := by
        by_contra h4
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 4 ≤ D.pHeight 2)
        omega
      have heq3 : D.pHeight 2 = 3 := by omega
      exact absurd (heq3 ▸ hS) hnot3
    · omega
  have hord : 8 / 2 ^ D.pHeight 2 = 2 := by rw [hp]; rfl
  refine ⟨hp, hord, ?_⟩
  rw [ext_colHeight]
  intro j
  rw [colHeight_congr, colHeight_ofColHeight _ _ (fun ⟨k, _⟩ ↦ by interval_cases k <;> simp) j]
  fin_cases j
  · rw [D.colHeight_pContraction_eq 2 (j := ⟨0, by omega⟩) (by
      rw [Fin.val_cast]; dsimp; rw [hp]; rfl), hcol ⟨0, by omega⟩, hp]
    rfl
  · rw [D.colHeight_pContraction_eq 2 (j := ⟨4, by omega⟩) (by
      rw [Fin.val_cast]; dsimp; rw [hp]; rfl), hcol ⟨4, by omega⟩, hp]
    rfl

/-- Worked example: `D = (0, 2, 2, 3, 3, 5, 6, 8)` at `d = 4` is MDS-constructible and
`1`-Singleton with `D.nuMin 4 = 9`; its sandwich `D' = (0, 1, 2, 3, 3, 5, 6, 7)` and strictly
monotone `D'' = (0, 1, 2, 3, 4, 5, 6, 7)` satisfy `D' ≤ D`, `D' ≤ D''`, `D'.nuMin 4 = 9`, and
`D''.nuMin 4 = 10 = D'.nuMin 4 + (D''.cells \ D'.cells).card`. -/
theorem example_mds_sandwich :
    let D := ofColHeight ![0, 2, 2, 3, 3, 5, 6, 8] (by decide)
    let D' := ofColHeight ![0, 1, 2, 3, 3, 5, 6, 7] (by decide)
    let D'' := ofColHeight ![0, 1, 2, 3, 4, 5, 6, 7] (by decide)
    D.IsMDSConstructible 4 ∧ D.IsJSingleton 4 1 ∧ D.nuMin 4 = 9 ∧
      D' ≤ D ∧ D' ≤ D'' ∧ D''.IsStrictlyMonotone ∧
      D'.nuMin 4 = 9 ∧ D''.nuMin 4 = 10 ∧
      D''.nuMin 4 = D'.nuMin 4 + (D''.cells \ D'.cells).card := by
  intro D D' D''
  have hcD : ∀ j : Fin 8, D.colHeight j = (![0, 2, 2, 3, 3, 5, 6, 8] : Fin 8 → ℕ) j := fun j ↦
    colHeight_ofColHeight _ _ (fun ⟨k, _⟩ ↦ by interval_cases k <;> simp) j
  have hcD' : ∀ j : Fin 8, D'.colHeight j = (![0, 1, 2, 3, 3, 5, 6, 7] : Fin 8 → ℕ) j := fun j ↦
    colHeight_ofColHeight _ _ (fun ⟨k, _⟩ ↦ by interval_cases k <;> simp) j
  have hcD'' : ∀ j : Fin 8, D''.colHeight j = (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → ℕ) j :=
    fun j ↦ colHeight_ofColHeight _ _ (fun ⟨k, _⟩ ↦ by interval_cases k <;> simp) j
  have hD''_eq : D'' = shiftedUpperTriangular 8 1 := by
    rw [ext_colHeight]
    intro ⟨j, hj⟩
    rw [hcD'', colHeight_shiftedUpperTriangular]
    interval_cases j <;> rfl
  have hD_nuAt : ∀ j < 4, D.nuAt 4 j =
      ∑ i : Fin 8, if i.val < 8 - j then
        (![0, 2, 2, 3, 3, 5, 6, 8] : Fin 8 → ℕ) i + j + 1 - 4 else 0 := fun j _ ↦ by
    rw [nuAt_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcD i]
  have hD_0 : D.nuAt 4 0 = 10 := by rw [hD_nuAt 0 (by omega), Fin.sum_univ_eight]; simp
  have hD_1 : D.nuAt 4 1 = 9 := by rw [hD_nuAt 1 (by omega), Fin.sum_univ_eight]; simp
  have hD_2 : D.nuAt 4 2 = 10 := by rw [hD_nuAt 2 (by omega), Fin.sum_univ_eight]; simp
  have hD_3 : D.nuAt 4 3 = 10 := by rw [hD_nuAt 3 (by omega), Fin.sum_univ_eight]; simp
  have hD_nuMin : D.nuMin 4 = 9 := by
    refine le_antisymm ((D.nuMin_le_nuAt (by omega : 1 < 4)).trans_eq hD_1)
      ((D.le_nuMin_iff (by omega)).mpr fun j hj ↦ ?_)
    interval_cases j <;> omega
  have hD_j : D.IsJSingleton 4 1 := ⟨by omega, hD_nuMin.trans hD_1.symm⟩
  have hD_nuMDS : D.nuMDS 4 = 9 := by
    rw [nuMDS_def, Fin.sum_univ_eight]
    simp only [diagCells_card_by_colHeight, hcD, Finset.card_filter, Fin.sum_univ_eight]
    simp
  have hD_MDS : D.IsMDSConstructible 4 := by rw [isMDSConstructible_iff, hD_nuMin, hD_nuMDS]
  have hle1 : D' ≤ D := le_iff_colHeight.mpr fun ⟨j, hj⟩ ↦ by
    rw [hcD', hcD]; interval_cases j <;> simp
  have hle2 : D' ≤ D'' := le_iff_colHeight.mpr fun ⟨j, hj⟩ ↦ by
    rw [hcD', hcD'']; interval_cases j <;> simp
  have hD'_nuAt : ∀ j < 4, D'.nuAt 4 j =
      ∑ i : Fin 8, if i.val < 8 - j then
        (![0, 1, 2, 3, 3, 5, 6, 7] : Fin 8 → ℕ) i + j + 1 - 4 else 0 := fun j _ ↦ by
    rw [nuAt_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcD' i]
  have hD'_0 : D'.nuAt 4 0 = 9 := by rw [hD'_nuAt 0 (by omega), Fin.sum_univ_eight]; simp
  have hD'_1 : D'.nuAt 4 1 = 9 := by rw [hD'_nuAt 1 (by omega), Fin.sum_univ_eight]; simp
  have hD'_2 : D'.nuAt 4 2 = 9 := by rw [hD'_nuAt 2 (by omega), Fin.sum_univ_eight]; simp
  have hD'_3 : D'.nuAt 4 3 = 9 := by rw [hD'_nuAt 3 (by omega), Fin.sum_univ_eight]; simp
  have hD'_nuMin : D'.nuMin 4 = 9 := by
    refine le_antisymm ((D'.nuMin_le_nuAt (by omega : 0 < 4)).trans_eq hD'_0)
      ((D'.le_nuMin_iff (by omega)).mpr fun j hj ↦ ?_)
    interval_cases j <;> omega
  have hD''_nuMin : D''.nuMin 4 = 10 := by
    rw [hD''_eq, nuMin_shiftedUpperTriangular (by omega) (by omega)]
  have hdiff_card : (D''.cells \ D'.cells).card = 1 := by
    have hcard_eq : (D''.cells \ D'.cells).card + D'.cells.card = D''.cells.card := by
      have h := Finset.card_sdiff_add_card_inter D''.cells D'.cells
      rwa [Finset.inter_eq_right.mpr hle2] at h
    have hc1 : D'.cells.card = 27 := by
      rw [D'.card_eq_sum_colHeight, Fin.sum_univ_eight]
      simp [hcD']
    have hc2 : D''.cells.card = 28 := by
      rw [D''.card_eq_sum_colHeight, Fin.sum_univ_eight]
      simp [hcD'']
    omega
  exact ⟨hD_MDS, hD_j, hD_nuMin, hle1, hle2,
    hD''_eq ▸ isStrictlyMonotone_shiftedUpperTriangular 8 1, hD'_nuMin, hD''_nuMin, by omega⟩

end FerrersDiagram
end RankMetric
