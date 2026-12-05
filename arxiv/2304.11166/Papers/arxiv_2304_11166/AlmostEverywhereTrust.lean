module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Molinari, "A global accuracy
   characterisation of trust", arXiv:2304.11166 (v1), https://arxiv.org/abs/2304.11166. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11166.Defs

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Almost Everywhere Trust and Lemma 1

This module formalizes Lemma 1 and Proposition 1 of
`globalAccTrust.tex` (`arXiv:2304.11166v1`), together with the two
bounded open violation-set refinements used in the proof of Proposition 2.

## Main declarations

* `Papers.arxiv_2304_11166.open_violation_set_outside_desirable`: given a gamble `X ∉ D_π`
  violating upper Total Trust at threshold `0`, produces a bounded nonempty open subset `Y` of
  `(D_π)ᶜ` on which upper Total Trust fails at `0` and `P w y ≠ 0` for every `w : W`.
* `Papers.arxiv_2304_11166.open_violation_set_inside_desirable`: given a gamble `X ∈ D_π`
  violating strict lower Total Trust at threshold `0`, produces a bounded nonempty open subset `Y`
  of `{y | 0 < π y} ⊆ D_π` on which `0 < condPrevision π [P(y) < 0] y` and `P w y ≠ 0` for
  every `w : W`.
* `Papers.arxiv_2304_11166.open_violation_set_exists` (Lemma 1): if `π` does not totally trust
  `P`, there exists a nonempty open set `Y : Set (W → ℝ)` where `π(y | [P(y) ≥ 0]) < 0` and
  `P w y ≠ 0` for all `w : W`.
* `Papers.arxiv_2304_11166.totallyTrusts_iff_almostEverywhereTrusts` (Proposition 1): `π` totally
  trusts `P` if and only if `π` almost everywhere trusts `P` with respect to product Lebesgue
  measure on `W → ℝ`.

## Source correspondence

* Section 3, Lemma 1 (`globalAccTrust.tex:276-328`): `open_violation_set_exists`.
* Section 3, Proposition 1 (`globalAccTrust.tex:331-339`):
  `totallyTrusts_iff_almostEverywhereTrusts`.
* Section 3, Proposition 2 helpers (`globalAccTrust.tex:427-430`, `453-456`):
  `open_violation_set_outside_desirable`, `open_violation_set_inside_desirable`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2304_11166

section PerturbationHelpers

/-- Open cube `Set.pi Set.univ fun w ↦ Set.Ioo (X w) (X w + δ)` above `X` of side `δ`. -/
private def openUpperBox {W : Type*} (X : W → ℝ) (δ : ℝ) : Set (W → ℝ) :=
  Set.pi Set.univ fun w : W ↦ Set.Ioo (X w) (X w + δ)

private lemma mem_openUpperBox {W : Type*} {X y : W → ℝ} {δ : ℝ} :
    y ∈ openUpperBox X δ ↔ ∀ w : W, X w < y w ∧ y w < X w + δ := by
  simp [openUpperBox, Set.mem_pi]

private lemma isOpen_openUpperBox {W : Type*} [Finite W] (X : W → ℝ) (δ : ℝ) :
    IsOpen (openUpperBox X δ) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

private lemma openUpperBox_subset_bounded_cube {W : Type*} [Finite W] [Nonempty W]
    (X : W → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, openUpperBox X δ ⊆ Set.pi Set.univ fun _ : W ↦ Set.Ioo (-R) R := by
  classical
  have := Fintype.ofFinite W
  let R : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun w : W ↦ |X w| + δ) + 1
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hR_pos : 0 < R := by
    have h0 : 0 ≤ |X w₀| + δ := by positivity
    have hle : |X w₀| + δ ≤ Finset.univ.sup' Finset.univ_nonempty fun w : W ↦ |X w| + δ :=
      Finset.le_sup' (fun w : W ↦ |X w| + δ) (Finset.mem_univ w₀)
    linarith
  refine ⟨R, hR_pos, fun y hy w _ ↦ ?_⟩
  rw [mem_openUpperBox] at hy
  obtain ⟨hlo, hhi⟩ := hy w
  have hle : |X w| + δ ≤ Finset.univ.sup' Finset.univ_nonempty fun w' : W ↦ |X w'| + δ :=
    Finset.le_sup' (fun w' : W ↦ |X w'| + δ) (Finset.mem_univ w)
  have habs := abs_le.mp (le_rfl : |X w| ≤ |X w|)
  refine ⟨?_, ?_⟩ <;> linarith [habs.1, habs.2]

private lemma openUpperBox_inter_nonzero_nonempty {W : Type*} [Fintype W]
    {P : W → Prevision W} (hP : ∀ w, IsCoherentPrevision (P w))
    (X : W → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (openUpperBox X δ ∩ ⋂ w : W, {y : W → ℝ | P w y ≠ 0}).Nonempty := by
  classical
  let y₀ : W → ℝ := fun w ↦ X w + δ / 2
  let bad : Set ℝ := ↑(Finset.univ.image fun w : W ↦ -P w y₀)
  have hinf : (Set.Ioo (-(δ / 2)) (δ / 2)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨t, ht_Ioo, ht_not_bad⟩ := (hinf.sdiff (Finset.finite_toSet _)).nonempty
  refine ⟨y₀ + fun _ : W ↦ t, ?_, ?_⟩
  · rw [mem_openUpperBox]
    intro w
    simp only [y₀, Pi.add_apply]
    constructor <;> linarith [ht_Ioo.1, ht_Ioo.2]
  · rw [Set.mem_iInter]
    intro w hzero
    have hlin : P w (y₀ + fun _ : W ↦ t) = P w y₀ + t := by
      rw [(hP w).map_add, (hP w).apply_const]
    rw [hlin] at hzero
    have heq : -P w y₀ = t := by linarith
    exact ht_not_bad (heq ▸ Finset.mem_coe.mpr
      (Finset.mem_image_of_mem (fun w' : W ↦ -P w' y₀) (Finset.mem_univ w)))

/-- Construct a perturbation step `δ ∈ (0, δ₀]` and the open set
`Y = openUpperBox X δ ∩ ⋂ w, {y | P w y ≠ 0}` on which `expertGeEvent P y 0 = expertGeEvent P X 0`
and `expertLtEvent P y 0 = expertLtEvent P X 0`. -/
private lemma exists_perturbation_box {W : Type*} [Fintype W] [Nonempty W]
    {P : W → Prevision W} (hP : ∀ w, IsCoherentPrevision (P w))
    (X : W → ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      let Y : Set (W → ℝ) := openUpperBox X δ ∩ ⋂ w : W, {y : W → ℝ | P w y ≠ 0}
      IsOpen Y ∧ Y.Nonempty ∧
        (∃ R > 0, Y ⊆ Set.pi Set.univ fun _ : W ↦ Set.Ioo (-R) R) ∧
        (∀ y ∈ Y, expertGeEvent P y 0 = expertGeEvent P X 0) ∧
        (∀ y ∈ Y, expertLtEvent P y 0 = expertLtEvent P X 0) ∧
        (∀ y ∈ Y, ∀ w : W, P w y ≠ 0) := by
  classical
  let S : Finset W := Finset.univ.filter fun w : W ↦ P w X < 0
  let δ : ℝ := if hS : S.Nonempty then min δ₀ (S.inf' hS fun w : W ↦ -P w X) else δ₀
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hS
    · refine lt_min hδ₀ ((Finset.lt_inf'_iff hS).mpr fun w hw ↦ ?_)
      have hneg : P w X < 0 := (Finset.mem_filter.mp hw).2
      linarith
    · exact hδ₀
  have hδ_le_δ₀ : δ ≤ δ₀ := by
    dsimp [δ]
    split_ifs with hS
    · exact min_le_left _ _
    · exact le_rfl
  have hδ_le_neg : ∀ w : W, P w X < 0 → δ ≤ -P w X := by
    intro w hw
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    dsimp [δ]
    split_ifs with hS
    · exact (min_le_right _ _).trans (Finset.inf'_le _ hwS)
    · exact absurd ⟨w, hwS⟩ hS
  refine ⟨δ, hδ_pos, hδ_le_δ₀, ?_⟩
  dsimp only
  have hU_open : IsOpen (⋂ w : W, {y : W → ℝ | P w y ≠ 0}) :=
    isOpen_iInter_of_finite fun w ↦
      isOpen_compl_iff.mpr (isClosed_eq (hP w).continuous continuous_const)
  refine ⟨(isOpen_openUpperBox X δ).inter hU_open,
    openUpperBox_inter_nonzero_nonempty hP X hδ_pos, ?_, ?_, ?_, ?_⟩
  · obtain ⟨R, hR_pos, hR_sub⟩ := openUpperBox_subset_bounded_cube X hδ_pos
    exact ⟨R, hR_pos, Set.inter_subset_left.trans hR_sub⟩
  · intro y hy
    have hy_box : ∀ w : W, X w < y w ∧ y w < X w + δ := mem_openUpperBox.mp hy.1
    ext w
    simp only [mem_expertGeEvent]
    constructor
    · intro hwy
      by_contra hnot
      push Not at hnot
      let c : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w' : W ↦ y w' - X w'
      have hc_lt : c < δ := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun w' _ ↦ by
        linarith [(hy_box w').2]
      have hy_le : y ≤ X + fun _ : W ↦ c := fun w' ↦ by
        have hle : y w' - X w' ≤ c :=
          Finset.le_sup' (fun w'' : W ↦ y w'' - X w'') (Finset.mem_univ w')
        simp only [Pi.add_apply]
        linarith
      have hPy_le : P w y ≤ P w X + c := by
        have hmon := (hP w).monotone hy_le
        rwa [(hP w).map_add, (hP w).apply_const] at hmon
      have hδ_le := hδ_le_neg w hnot
      linarith
    · intro hwX
      exact hwX.trans ((hP w).monotone fun w' ↦ (hy_box w').1.le)
  · intro y hy
    have hy_box : ∀ w : W, X w < y w ∧ y w < X w + δ := mem_openUpperBox.mp hy.1
    ext w
    simp only [mem_expertLtEvent]
    constructor
    · intro hwy
      exact ((hP w).monotone fun w' ↦ (hy_box w').1.le).trans_lt hwy
    · intro hwX
      let c : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w' : W ↦ y w' - X w'
      have hc_lt : c < δ := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun w' _ ↦ by
        linarith [(hy_box w').2]
      have hy_le : y ≤ X + fun _ : W ↦ c := fun w' ↦ by
        have hle : y w' - X w' ≤ c :=
          Finset.le_sup' (fun w'' : W ↦ y w'' - X w'') (Finset.mem_univ w')
        simp only [Pi.add_apply]
        linarith
      have hPy_le : P w y ≤ P w X + c := by
        have hmon := (hP w).monotone hy_le
        rwa [(hP w).map_add, (hP w).apply_const] at hmon
      have hδ_le := hδ_le_neg w hwX
      linarith
  · intro y hy w
    exact Set.mem_iInter.mp hy.2 w

end PerturbationHelpers

section LemmaOneAndPropositionOne

variable {W : Type*} [Fintype W]

/-- Bounded open violation set outside `desirableSet π` (used in Proposition 2 when
`X ∉ D_π`): if `X ∉ desirableSet π`, `π([P(X) ≥ 0]) ≠ 0`, and `π(X | [P(X) ≥ 0]) < 0`,
there is a bounded nonempty open set `Y ⊆ (desirableSet π)ᶜ` on which upper Total Trust fails
at threshold `0` and `P w y ≠ 0` for every `w : W`. -/
theorem open_violation_set_outside_desirable
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    {X : W → ℝ} (hX_not_des : X ∉ desirableSet π)
    (hX_def : π ((expertGeEvent P X 0).indicator 1) ≠ 0)
    (hX_neg : condPrevision π (expertGeEvent P X 0) X < 0) :
    ∃ Y : Set (W → ℝ), IsOpen Y ∧ Y.Nonempty ∧
      (∃ R > 0, Y ⊆ Set.pi Set.univ fun _ : W ↦ Set.Ioo (-R) R) ∧
      Y ⊆ (desirableSet π)ᶜ ∧
      (∀ y ∈ Y, π ((expertGeEvent P y 0).indicator 1) ≠ 0 ∧
        condPrevision π (expertGeEvent P y 0) y < 0) ∧
      (∀ y ∈ Y, ∀ w : W, P w y ≠ 0) := by
  classical
  have : Nonempty W := hπ.nonempty
  have hπX_neg : π X < 0 := not_le.mp hX_not_des
  let δ₀ : ℝ := min (-condPrevision π (expertGeEvent P X 0) X) (-π X)
  have hδ₀ : 0 < δ₀ := lt_min (neg_pos.mpr hX_neg) (neg_pos.mpr hπX_neg)
  obtain ⟨δ, hδ_pos, hδ_le, hopen, hne, hbdd, hge_eq, _, hP_ne⟩ :=
    exists_perturbation_box hP X hδ₀
  refine ⟨openUpperBox X δ ∩ ⋂ w : W, {y : W → ℝ | P w y ≠ 0},
    hopen, hne, hbdd, ?_, ?_, hP_ne⟩
  · intro y hy
    have hy_box : ∀ w : W, X w < y w ∧ y w < X w + δ := mem_openUpperBox.mp hy.1
    let c : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : W ↦ y w - X w
    have hc_lt : c < δ := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun w _ ↦ by
      linarith [(hy_box w).2]
    have hy_le : y ≤ X + fun _ : W ↦ c := fun w ↦ by
      have hle : y w - X w ≤ c := Finset.le_sup' (fun w' : W ↦ y w' - X w') (Finset.mem_univ w)
      simp only [Pi.add_apply]
      linarith
    have hπy_le : π y ≤ π X + c := by
      have hmon := hπ.monotone hy_le
      rwa [hπ.map_add, hπ.apply_const] at hmon
    have hδ_le_π : δ ≤ -π X := hδ_le.trans (min_le_right _ _)
    simp only [Set.mem_compl_iff, mem_desirableSet, not_le]
    linarith
  · intro y hy
    have hev : expertGeEvent P y 0 = expertGeEvent P X 0 := hge_eq y hy
    refine ⟨by simpa only [hev] using hX_def, ?_⟩
    have hy_box : ∀ w : W, X w < y w ∧ y w < X w + δ := mem_openUpperBox.mp hy.1
    let c : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : W ↦ y w - X w
    have hc_lt : c < δ := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun w _ ↦ by
      linarith [(hy_box w).2]
    have hy_le : y ≤ X + fun _ : W ↦ c := fun w ↦ by
      have hle : y w - X w ≤ c := Finset.le_sup' (fun w' : W ↦ y w' - X w') (Finset.mem_univ w)
      simp only [Pi.add_apply]
      linarith
    have hcond_le : condPrevision π (expertGeEvent P y 0) y ≤
        condPrevision π (expertGeEvent P X 0) X + c := by
      rw [hev]
      have hmon := condPrevision_monotone hπ hX_def hy_le
      rwa [condPrevision_add hπ, condPrevision_const hπ hX_def] at hmon
    have hδ_le_c : δ ≤ -condPrevision π (expertGeEvent P X 0) X :=
      hδ_le.trans (min_le_left _ _)
    linarith

/-- Bounded open violation set inside `desirableSet π` (used in Proposition 2 when `X ∈ D_π`):
if `X ∈ desirableSet π`, `π([P(X) < 0]) ≠ 0`, and `0 < π(X | [P(X) < 0])`, there is a bounded
nonempty open set `Y ⊆ {y | 0 < π y} ⊆ desirableSet π` on which `0 < condPrevision π [P(y) < 0] y`
and `P w y ≠ 0` for every `w : W`. -/
theorem open_violation_set_inside_desirable
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    {X : W → ℝ} (hX_des : X ∈ desirableSet π)
    (hX_def : π ((expertLtEvent P X 0).indicator 1) ≠ 0)
    (hX_pos : 0 < condPrevision π (expertLtEvent P X 0) X) :
    ∃ Y : Set (W → ℝ), IsOpen Y ∧ Y.Nonempty ∧
      (∃ R > 0, Y ⊆ Set.pi Set.univ fun _ : W ↦ Set.Ioo (-R) R) ∧
      Y ⊆ desirableSet π ∧
      (∀ y ∈ Y, 0 < π y) ∧
      (∀ y ∈ Y, π ((expertLtEvent P y 0).indicator 1) ≠ 0 ∧
        0 < condPrevision π (expertLtEvent P y 0) y) ∧
      (∀ y ∈ Y, ∀ w : W, P w y ≠ 0) := by
  classical
  have : Nonempty W := hπ.nonempty
  obtain ⟨δ, hδ_pos, _, hopen, hne, hbdd, _, hlt_eq, hP_ne⟩ :=
    exists_perturbation_box hP X zero_lt_one
  have hπ_pos : ∀ y ∈ openUpperBox X δ ∩ ⋂ w : W, {y : W → ℝ | P w y ≠ 0}, 0 < π y := by
    intro y hy
    have hy_box : ∀ w : W, X w < y w ∧ y w < X w + δ := mem_openUpperBox.mp hy.1
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w : W ↦ y w - X w
    have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ by
      linarith [(hy_box w).1]
    have hle_y : X + (fun _ : W ↦ c) ≤ y := fun w ↦ by
      have hle : c ≤ y w - X w := Finset.inf'_le (fun w' : W ↦ y w' - X w') (Finset.mem_univ w)
      simp only [Pi.add_apply]
      linarith
    have hπy_ge : π X + c ≤ π y := by
      have hmon := hπ.monotone hle_y
      rwa [hπ.map_add, hπ.apply_const] at hmon
    have hπX_nonneg : 0 ≤ π X := hX_des
    linarith
  refine ⟨openUpperBox X δ ∩ ⋂ w : W, {y : W → ℝ | P w y ≠ 0},
    hopen, hne, hbdd, fun y hy ↦ (hπ_pos y hy).le, hπ_pos, ?_, hP_ne⟩
  intro y hy
  have hev : expertLtEvent P y 0 = expertLtEvent P X 0 := hlt_eq y hy
  have hy_box : ∀ w : W, X w < y w ∧ y w < X w + δ := mem_openUpperBox.mp hy.1
  refine ⟨by simpa only [hev] using hX_def, ?_⟩
  rw [hev]
  exact hX_pos.trans_le (condPrevision_monotone hπ hX_def fun w ↦ (hy_box w).1.le)

/-- **Lemma 1** (`globalAccTrust.tex`, Lemma 1): if `π` does not totally trust `P`, there exists a
nonempty open set `Y : Set (W → ℝ)` such that `π(y | [P(y) ≥ 0]) < 0` and `P w y ≠ 0` for every
`y ∈ Y` and `w : W`. -/
theorem open_violation_set_exists
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w))
    (hnot : ¬ TotallyTrusts π P) :
    ∃ Y : Set (W → ℝ), IsOpen Y ∧ Y.Nonempty ∧
      (∀ y ∈ Y, π ((expertGeEvent P y 0).indicator 1) ≠ 0 ∧
        condPrevision π (expertGeEvent P y 0) y < 0) ∧
      (∀ y ∈ Y, ∀ w : W, P w y ≠ 0) := by
  classical
  have : Nonempty W := hπ.nonempty
  have hex : ∃ X : W → ℝ, π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧
      condPrevision π (expertGeEvent P X 0) X < 0 := by
    simp only [totallyTrusts_iff, totallyTrustsWRT_iff, not_forall, not_and_or, not_le] at hnot
    obtain ⟨X₀, hcase | hcase⟩ := hnot
    · obtain ⟨t, hdef, hlt⟩ := hcase
      let X : W → ℝ := X₀ - fun _ : W ↦ t
      have hev : expertGeEvent P X 0 = expertGeEvent P X₀ t := by
        ext w
        simp only [mem_expertGeEvent, X, (hP w).map_sub, (hP w).apply_const]
        constructor <;> intro h <;> linarith
      refine ⟨X, by simpa only [hev] using hdef, ?_⟩
      rw [hev]
      have hcond : condPrevision π (expertGeEvent P X₀ t) X =
          condPrevision π (expertGeEvent P X₀ t) X₀ - t := by
        have hX_eq : X = X₀ + -(fun _ : W ↦ t) := sub_eq_add_neg X₀ (fun _ : W ↦ t)
        rw [hX_eq, condPrevision_add hπ]
        have hneg : condPrevision π (expertGeEvent P X₀ t) (-(fun _ : W ↦ t)) = -t := by
          have h1 : (-(fun _ : W ↦ t)) = (-1 : ℝ) • (fun _ : W ↦ t) := by ext; simp
          rw [h1, condPrevision_smul hπ, condPrevision_const hπ hdef]
          ring
        rw [hneg, sub_eq_add_neg]
      linarith
    · obtain ⟨t, hdef, hlt⟩ := hcase
      let X : W → ℝ := (fun _ : W ↦ t) - X₀
      have hev : expertGeEvent P X 0 = expertLeEvent P X₀ t := by
        ext w
        simp only [mem_expertGeEvent, mem_expertLeEvent, X, (hP w).map_sub, (hP w).apply_const]
        constructor <;> intro h <;> linarith
      refine ⟨X, by simpa only [hev] using hdef, ?_⟩
      rw [hev]
      have hcond : condPrevision π (expertLeEvent P X₀ t) X =
          t - condPrevision π (expertLeEvent P X₀ t) X₀ := by
        have hX_eq : X = (fun _ : W ↦ t) + -X₀ := sub_eq_add_neg (fun _ : W ↦ t) X₀
        rw [hX_eq, condPrevision_add hπ, condPrevision_const hπ hdef]
        have hneg : condPrevision π (expertLeEvent P X₀ t) (-X₀) =
            -condPrevision π (expertLeEvent P X₀ t) X₀ := by
          have h1 : (-X₀) = (-1 : ℝ) • X₀ := by ext; simp
          rw [h1, condPrevision_smul hπ]
          ring
        rw [hneg, sub_eq_add_neg]
      linarith
  obtain ⟨X, hX_def, hX_neg⟩ := hex
  obtain ⟨δ, hδ_pos, hδ_le, hopen, hne, _, hge_eq, _, hP_ne⟩ :=
    exists_perturbation_box hP X (neg_pos.mpr hX_neg)
  refine ⟨openUpperBox X δ ∩ ⋂ w : W, {y : W → ℝ | P w y ≠ 0}, hopen, hne, ?_, hP_ne⟩
  intro y hy
  have hev : expertGeEvent P y 0 = expertGeEvent P X 0 := hge_eq y hy
  refine ⟨by simpa only [hev] using hX_def, ?_⟩
  have hy_box : ∀ w : W, X w < y w ∧ y w < X w + δ := mem_openUpperBox.mp hy.1
  let c : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : W ↦ y w - X w
  have hc_lt : c < δ := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun w _ ↦ by
    linarith [(hy_box w).2]
  have hy_le : y ≤ X + fun _ : W ↦ c := fun w ↦ by
    have hle : y w - X w ≤ c := Finset.le_sup' (fun w' : W ↦ y w' - X w') (Finset.mem_univ w)
    simp only [Pi.add_apply]
    linarith
  have hcond_le : condPrevision π (expertGeEvent P y 0) y ≤
      condPrevision π (expertGeEvent P X 0) X + c := by
    rw [hev]
    have hmon := condPrevision_monotone hπ hX_def hy_le
    rwa [condPrevision_add hπ, condPrevision_const hπ hX_def] at hmon
  linarith

/-- **Proposition 1** (`globalAccTrust.tex`, Proposition 1): for coherent previsions `π` and
`P = (P_w)_{w ∈ W}`, `π` totally trusts `P` if and only if `π` almost everywhere trusts `P`
with respect to product Lebesgue measure on `W → ℝ`. -/
theorem totallyTrusts_iff_almostEverywhereTrusts
    {π : Prevision W} {P : W → Prevision W}
    (hπ : IsCoherentPrevision π) (hP : ∀ w, IsCoherentPrevision (P w)) :
    TotallyTrusts π P ↔ AlmostEverywhereTrusts π P := by
  constructor
  · intro hTT
    have hempty : {X : W → ℝ | π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧
        condPrevision π (expertGeEvent P X 0) X < 0} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hdef
      exact (hTT X).1 0 hdef
    rw [almostEverywhereTrusts_iff, hempty, measure_empty]
  · intro hAE
    by_contra hnot
    obtain ⟨Y, hY_open, hY_ne, hY_viol, _⟩ := open_violation_set_exists hπ hP hnot
    have hY_sub : Y ⊆ {X : W → ℝ | π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧
        condPrevision π (expertGeEvent P X 0) X < 0} := fun y hy ↦ hY_viol y hy
    have hpos : 0 < (volume : Measure (W → ℝ)) Y := hY_open.measure_pos volume hY_ne
    have hle : (volume : Measure (W → ℝ)) Y ≤
        (volume : Measure (W → ℝ)) {X : W → ℝ | π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧
          condPrevision π (expertGeEvent P X 0) X < 0} := measure_mono hY_sub
    rw [hAE] at hle
    exact not_lt.mpr hle hpos

end LemmaOneAndPropositionOne

end Papers.arxiv_2304_11166
