module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.Energy

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convex Inequalities and Power Kernel Concavity and Convexity

Formalization of the finite-sum Jensen and Karamata endpoint inequalities and the concavity,
convexity, and square-root scaling properties of the power potential kernel from Shiu-Yuen Cheng
and Zhongzi Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$
realizing maximum energies* (`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».jensen_concaveOn_eq_iff`
* `Papers.«arxiv-2306.10488».karamata_convexOn_sum_le`,
  `Papers.«arxiv-2306.10488».karamata_convexOn_eq_iff`,
  `Papers.«arxiv-2306.10488».karamata_convexOn_sum_eq_iff`
* `Papers.«arxiv-2306.10488».strictConcaveOn_powerKernel_Ici`,
  `Papers.«arxiv-2306.10488».strictConcaveOn_powerKernel`,
  `Papers.«arxiv-2306.10488».strictConvexOn_powerKernel_Ici`,
  `Papers.«arxiv-2306.10488».strictConvexOn_powerKernel`,
  `Papers.«arxiv-2306.10488».concaveOn_powerKernel`,
  `Papers.«arxiv-2306.10488».powerKernel_sqrt_eq`,
  `Papers.«arxiv-2306.10488».powerKernel_sqrt_of_pos_alpha`

## Source correspondence

* Section 4.1 (`Cheng-Wang_4.tex`, lines 559–576):
  - Lemma `\label{convex}` (1): `jensen_concaveOn_eq_iff`.
  - Lemma `\label{convex}` (2): `karamata_convexOn_sum_le`, `karamata_convexOn_eq_iff`,
    `karamata_convexOn_sum_eq_iff`.
  - Lemma `\label{concon}`: `strictConcaveOn_powerKernel`, `strictConvexOn_powerKernel`,
    `concaveOn_powerKernel` (monotonicity and continuity are proved in `Energy.lean`).
* Section 5 (`Cheng-Wang_4.tex`, lines 749–758):
  - `powerKernel_sqrt_eq`, `powerKernel_sqrt_of_pos_alpha`.

-/

public section

open Filter Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Jensen and Karamata Endpoint Inequalities -/

section ConvexInequalities

/-- Jensen's inequality and equality characterization for equal weights: for a nonempty
`Finset ι`, `s : Set ℝ`, `f : ℝ → ℝ` strictly concave on `s`, and `x : ι → ℝ` taking values in `s`,
`(∑ i ∈ t, f (x i)) / t.card ≤ f ((∑ i ∈ t, x i) / t.card)` with equality iff all `x i` (`i ∈ t`)
are equal. -/
theorem jensen_concaveOn_eq_iff {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {s : Set ℝ}
    {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ s f) {x : ι → ℝ} (hx : ∀ i ∈ t, x i ∈ s) :
    (∑ i ∈ t, f (x i)) / (t.card : ℝ) ≤ f ((∑ i ∈ t, x i) / (t.card : ℝ)) ∧
      ((∑ i ∈ t, f (x i)) / (t.card : ℝ) = f ((∑ i ∈ t, x i) / (t.card : ℝ)) ↔
        ∀ i ∈ t, ∀ j ∈ t, x i = x j) := by
  have hcard_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht.card_pos
  have hw_pos : ∀ i ∈ t, 0 < (t.card : ℝ)⁻¹ := fun _ _ ↦ inv_pos.mpr hcard_pos
  have hw_sum : ∑ _i ∈ t, (t.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hle_smul : (∑ i ∈ t, (t.card : ℝ)⁻¹ • f (x i)) ≤ f (∑ i ∈ t, (t.card : ℝ)⁻¹ • x i) :=
    hf.concaveOn.le_map_sum (fun i hi ↦ (hw_pos i hi).le) hw_sum hx
  have hle : (∑ i ∈ t, f (x i)) / (t.card : ℝ) ≤ f ((∑ i ∈ t, x i) / (t.card : ℝ)) := by
    simp_rw [smul_eq_mul] at hle_smul
    rw [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div, inv_mul_eq_div] at hle_smul
    exact hle_smul
  refine ⟨hle, ?_⟩
  have heq_iff := hf.map_sum_eq_iff hw_pos hw_sum hx
  simp_rw [smul_eq_mul] at heq_iff
  rw [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div, inv_mul_eq_div, eq_comm] at heq_iff
  refine heq_iff.trans ⟨fun h i hi j hj ↦ (h i hi).trans (h j hj).symm, fun h i hi ↦ ?_⟩
  have havg_eq : (∑ j ∈ t, x j) / (t.card : ℝ) = x i := by
    rw [Finset.sum_congr rfl fun j hj ↦ h j hj i hi, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hcard_pos.ne']
  rw [havg_eq]

private lemma convex_two_endpoint_le {a b x y : ℝ} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc a b) f) (hxy : x ≤ y) :
    let d := min (x - a) (b - y)
    f x + f y ≤ f (x - d) + f (y + d) := by
  intro d
  have hd_nn : 0 ≤ d := le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.2)
  have hxd_mem : x - d ∈ Set.Icc a b :=
    ⟨by linarith [min_le_left (x - a) (b - y)], by linarith [hx.2]⟩
  have hyd_mem : y + d ∈ Set.Icc a b :=
    ⟨by linarith [hy.1], by linarith [min_le_right (x - a) (b - y)]⟩
  have hden_pos : 0 < (y + d) - (x - d) ∨ x = y := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · right; rfl
    · left; linarith
  rcases hden_pos with hden | rfl
  · let t : ℝ := d / ((y + d) - (x - d))
    have ht0 : 0 ≤ t := div_nonneg hd_nn hden.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
    have hx_comb : (1 - t) • (x - d) + t • (y + d) = x := by
      simp only [smul_eq_mul]; dsimp [t]; field_simp [hden.ne']; ring
    have hy_comb : t • (x - d) + (1 - t) • (y + d) = y := by
      simp only [smul_eq_mul]; dsimp [t]; field_simp [hden.ne']; ring
    have hfx := hf.2 hxd_mem hyd_mem (sub_nonneg.mpr ht1) ht0 (by ring)
    have hfy := hf.2 hxd_mem hyd_mem ht0 (sub_nonneg.mpr ht1) (by ring)
    rw [hx_comb] at hfx
    rw [hy_comb] at hfy
    simp only [smul_eq_mul] at hfx hfy
    linarith
  · rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · simp [← hd0]
    · have hden : 0 < (x + d) - (x - d) := by linarith
      let t : ℝ := d / ((x + d) - (x - d))
      have ht0 : 0 ≤ t := div_nonneg hd_nn hden.le
      have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
      have hx_comb : (1 - t) • (x - d) + t • (x + d) = x := by
        simp only [smul_eq_mul]; dsimp [t]; field_simp [hden.ne']; ring
      have hfx := hf.2 hxd_mem hyd_mem (sub_nonneg.mpr ht1) ht0 (by ring)
      rw [hx_comb] at hfx
      simp only [smul_eq_mul] at hfx
      have ht_half : t = 1 / 2 := by dsimp [t]; field_simp [hden.ne']; ring
      rw [ht_half] at hfx
      linarith

private lemma strictConvex_two_endpoint_lt {a b x y : ℝ} (hx_in : x ∈ Set.Ioo a b)
    (hy_in : y ∈ Set.Ioo a b) {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Icc a b) f) (hxy : x ≤ y) :
    let d := min (x - a) (b - y)
    f x + f y < f (x - d) + f (y + d) := by
  intro d
  have hd_pos : 0 < d := lt_min (sub_pos.mpr hx_in.1) (sub_pos.mpr hy_in.2)
  have hxd_mem : x - d ∈ Set.Icc a b :=
    ⟨by linarith [min_le_left (x - a) (b - y)], by linarith [hx_in.2]⟩
  have hyd_mem : y + d ∈ Set.Icc a b :=
    ⟨by linarith [hy_in.1], by linarith [min_le_right (x - a) (b - y)]⟩
  have hne : x - d ≠ y + d := by linarith
  have hden : 0 < (y + d) - (x - d) := by linarith
  let t : ℝ := d / ((y + d) - (x - d))
  have ht_pos : 0 < t := div_pos hd_pos hden
  have h1t_pos : 0 < 1 - t := by
    rw [sub_pos, div_lt_one hden]
    linarith
  have hx_comb : (1 - t) • (x - d) + t • (y + d) = x := by
    simp only [smul_eq_mul]; dsimp [t]; field_simp [hden.ne']; ring
  have hy_comb : t • (x - d) + (1 - t) • (y + d) = y := by
    simp only [smul_eq_mul]; dsimp [t]; field_simp [hden.ne']; ring
  have hfx := hf.2 hxd_mem hyd_mem hne h1t_pos ht_pos (by ring)
  have hfy := hf.2 hxd_mem hyd_mem hne ht_pos h1t_pos (by ring)
  rw [hx_comb] at hfx
  rw [hy_comb] at hfy
  simp only [smul_eq_mul] at hfx hfy
  linarith

private lemma karamata_induction {a b : ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc a b) f) :
    ∀ k : ℕ, ∀ {ι : Type*} (t : Finset ι) (x : ι → ℝ),
      (∀ i ∈ t, x i ∈ Set.Icc a b) →
      (t.filter fun i ↦ a < x i ∧ x i < b).card = k →
      ∃ y : ι → ℝ, (∀ i ∈ t, y i ∈ Set.Icc a b) ∧
        (∑ i ∈ t, y i = ∑ i ∈ t, x i) ∧
        (t.filter fun i ↦ a < y i ∧ y i < b).card ≤ 1 ∧
        (∑ i ∈ t, f (x i) ≤ ∑ i ∈ t, f (y i)) ∧
        ((2 ≤ k ∧ StrictConvexOn ℝ (Set.Icc a b) f) →
          ∑ i ∈ t, f (x i) < ∑ i ∈ t, f (y i)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ι t x hx hcard
    classical
    rcases le_or_gt k 1 with hk1 | hk2
    · exact ⟨x, hx, rfl, hcard ▸ hk1, le_rfl, fun ⟨hk2, _⟩ ↦ by omega⟩
    · have h2 : 1 < (t.filter fun i ↦ a < x i ∧ x i < b).card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
      have hi_t : i ∈ t := (Finset.mem_filter.mp hi).1
      have hj_t : j ∈ t := (Finset.mem_filter.mp hj).1
      have hi_oo : x i ∈ Set.Ioo a b := (Finset.mem_filter.mp hi).2
      have hj_oo : x j ∈ Set.Ioo a b := (Finset.mem_filter.mp hj).2
      wlog hxy : x i ≤ x j generalizing i j
      · exact this j hj i hi hij.symm hj_t hi_t hj_oo hi_oo (le_of_not_ge hxy)
      set d := min (x i - a) (b - x j)
      have hd_pos : 0 < d := lt_min (sub_pos.mpr hi_oo.1) (sub_pos.mpr hj_oo.2)
      let x' : ι → ℝ := fun u ↦ if u = i then x i - d else if u = j then x j + d else x u
      have hx'_mem : ∀ u ∈ t, x' u ∈ Set.Icc a b := fun u hu ↦ by
        dsimp only [x']
        split_ifs with hui huj
        · subst hui
          exact ⟨by linarith [min_le_left (x u - a) (b - x j)], by linarith [hi_oo.2]⟩
        · subst huj
          exact ⟨by linarith [hj_oo.1], by linarith [min_le_right (x i - a) (b - x u)]⟩
        · exact hx u hu
      have hx'_sum : ∑ u ∈ t, x' u = ∑ u ∈ t, x u := by
        have ht_i := Finset.add_sum_erase t x' hi_t
        have hj_ei : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj_t⟩
        have ht_j := Finset.add_sum_erase (t.erase i) x' hj_ei
        have hsum_er : ∑ u ∈ (t.erase i).erase j, x' u = ∑ u ∈ (t.erase i).erase j, x u := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huj := (Finset.mem_erase.mp hu).1
          have hui := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          simp [x', hui, huj]
        have hx'i : x' i = x i - d := by simp [x']
        have hx'j : x' j = x j + d := by simp [x', hij.symm]
        have hx_i := Finset.add_sum_erase t x hi_t
        have hx_j := Finset.add_sum_erase (t.erase i) x hj_ei
        linarith
      have hf_le : ∑ u ∈ t, f (x u) ≤ ∑ u ∈ t, f (x' u) := by
        have ht_i := Finset.add_sum_erase t (fun u ↦ f (x' u)) hi_t
        have hj_ei : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj_t⟩
        have ht_j := Finset.add_sum_erase (t.erase i) (fun u ↦ f (x' u)) hj_ei
        have hsum_er : ∑ u ∈ (t.erase i).erase j, f (x' u) =
            ∑ u ∈ (t.erase i).erase j, f (x u) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huj := (Finset.mem_erase.mp hu).1
          have hui := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          simp [x', hui, huj]
        have hx'i : x' i = x i - d := by simp [x']
        have hx'j : x' j = x j + d := by simp [x', hij.symm]
        have hpair : f (x i) + f (x j) ≤ f (x i - d) + f (x j + d) :=
          convex_two_endpoint_le (hx i hi_t) (hx j hj_t) hf hxy
        have hxi := Finset.add_sum_erase t (fun u ↦ f (x u)) hi_t
        have hxj := Finset.add_sum_erase (t.erase i) (fun u ↦ f (x u)) hj_ei
        rw [hx'i] at ht_i
        rw [hx'j] at ht_j
        linarith
      have hcard_lt : (t.filter fun u ↦ a < x' u ∧ x' u < b).card < k := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun u hu ↦ ?_, ?_⟩
        · have hu_t := (Finset.mem_filter.mp hu).1
          have hu_oo := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨hu_t, ?_⟩
          by_cases hui : u = i
          · subst hui; exact hi_oo
          · by_cases huj : u = j
            · subst huj; exact hj_oo
            · simp only [x', hui, huj, ↓reduceIte] at hu_oo
              exact hu_oo
        · simp only [Finset.not_subset, Finset.mem_filter]
          rcases min_cases (x i - a) (b - x j) with ⟨hd_eq, _⟩ | ⟨hd_eq, _⟩
          · refine ⟨i, ⟨hi_t, hi_oo⟩, fun ⟨_, hc⟩ ↦ ?_⟩
            have : x' i = a := by simp [x', d, hd_eq]
            linarith [hc.1]
          · refine ⟨j, ⟨hj_t, hj_oo⟩, fun ⟨_, hc⟩ ↦ ?_⟩
            have : x' j = b := by simp [x', hij.symm, d, hd_eq]
            linarith [hc.2]
      obtain ⟨y, hy_mem, hy_sum, hy_card, hy_le, _⟩ :=
        ih _ hcard_lt t x' hx'_mem rfl
      refine ⟨y, hy_mem, hy_sum.trans hx'_sum, hy_card, hf_le.trans hy_le, fun ⟨_, hsc⟩ ↦ ?_⟩
      have hf_lt : ∑ u ∈ t, f (x u) < ∑ u ∈ t, f (x' u) := by
        have ht_i := Finset.add_sum_erase t (fun u ↦ f (x' u)) hi_t
        have hj_ei : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj_t⟩
        have ht_j := Finset.add_sum_erase (t.erase i) (fun u ↦ f (x' u)) hj_ei
        have hsum_er : ∑ u ∈ (t.erase i).erase j, f (x' u) =
            ∑ u ∈ (t.erase i).erase j, f (x u) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huj := (Finset.mem_erase.mp hu).1
          have hui := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          simp [x', hui, huj]
        have hx'i : x' i = x i - d := by simp [x']
        have hx'j : x' j = x j + d := by simp [x', hij.symm]
        have hpair : f (x i) + f (x j) < f (x i - d) + f (x j + d) :=
          strictConvex_two_endpoint_lt hi_oo hj_oo hsc hxy
        have hxi := Finset.add_sum_erase t (fun u ↦ f (x u)) hi_t
        have hxj := Finset.add_sum_erase (t.erase i) (fun u ↦ f (x u)) hj_ei
        rw [hx'i] at ht_i
        rw [hx'j] at ht_j
        linarith
      exact hf_lt.trans_le hy_le

private lemma endpoint_partition_sum {ι : Type*} (t : Finset ι) {a b : ℝ} (hab : a < b)
    (g : ℝ → ℝ) {u : ι → ℝ} (hu : ∀ i ∈ t, u i ∈ Set.Icc a b) :
    let sa := t.filter fun i ↦ u i = a
    let sb := t.filter fun i ↦ u i = b
    let sm := t.filter fun i ↦ a < u i ∧ u i < b
    sa.card + sb.card + sm.card = t.card ∧
      ∑ i ∈ t, g (u i) =
        (sa.card : ℝ) * g a + (sb.card : ℝ) * g b + ∑ i ∈ sm, g (u i) := by
  intro sa sb sm
  classical
  have hdisj_ab : Disjoint sa sb :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hab.ne (h1.symm.trans h2)
  have hdisj_am : Disjoint sa sm :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h2.1.ne' h1
  have hdisj_bm : Disjoint sb sm :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h2.2.ne h1
  have hdisj_ab_m : Disjoint (sa ∪ sb) sm :=
    Finset.disjoint_union_left.mpr ⟨hdisj_am, hdisj_bm⟩
  have hunion : (sa ∪ sb) ∪ sm = t := by
    ext i
    simp only [sa, sb, sm, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hmem := hu i hi
      rcases eq_or_lt_of_le hmem.1 with h1 | h1
      · exact Or.inl (Or.inl ⟨hi, h1.symm⟩)
      · rcases eq_or_lt_of_le hmem.2 with h2 | h2
        · exact Or.inl (Or.inr ⟨hi, h2⟩)
        · exact Or.inr ⟨hi, h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [← hunion, Finset.card_union_of_disjoint hdisj_ab_m,
      Finset.card_union_of_disjoint hdisj_ab]
  · rw [← hunion, Finset.sum_union hdisj_ab_m, Finset.sum_union hdisj_ab]
    have hsum_a : ∑ i ∈ sa, g (u i) = (sa.card : ℝ) * g a := by
      rw [Finset.sum_congr rfl fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
    have hsum_b : ∑ i ∈ sb, g (u i) = (sb.card : ℝ) * g b := by
      rw [Finset.sum_congr rfl fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum_a, hsum_b]

private lemma endpoint_sum_eq_of_card_le_one {ι : Type*} (t : Finset ι) {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) {z y : ι → ℝ}
    (hz : ∀ i ∈ t, z i ∈ Set.Icc a b) (hy : ∀ i ∈ t, y i ∈ Set.Icc a b)
    (hsum : ∑ i ∈ t, z i = ∑ i ∈ t, y i)
    (hz_card : (t.filter fun i ↦ a < z i ∧ z i < b).card ≤ 1)
    (hy_card : (t.filter fun i ↦ a < y i ∧ y i < b).card ≤ 1) :
    ∑ i ∈ t, f (z i) = ∑ i ∈ t, f (y i) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set saz := t.filter fun i ↦ z i = a
  set sbz := t.filter fun i ↦ z i = b
  set smz := t.filter fun i ↦ a < z i ∧ z i < b
  set say := t.filter fun i ↦ y i = a
  set sby := t.filter fun i ↦ y i = b
  set smy := t.filter fun i ↦ a < y i ∧ y i < b
  have hrz_bound : 0 ≤ ∑ i ∈ smz, (z i - a) ∧ ∑ i ∈ smz, (z i - a) < b - a := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz_card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      exact ⟨le_rfl, hba⟩
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hmem : i₀ ∈ smz := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hoo := (Finset.mem_filter.mp hmem).2
      rw [hi₀, Finset.sum_singleton]
      exact ⟨by linarith [hoo.1], by linarith [hoo.2]⟩
  have hry_bound : 0 ≤ ∑ i ∈ smy, (y i - a) ∧ ∑ i ∈ smy, (y i - a) < b - a := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy_card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      exact ⟨le_rfl, hba⟩
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hmem : i₀ ∈ smy := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hoo := (Finset.mem_filter.mp hmem).2
      rw [hi₀, Finset.sum_singleton]
      exact ⟨by linarith [hoo.1], by linarith [hoo.2]⟩
  have hz_lin := endpoint_partition_sum t hab (fun r ↦ r - a) hz
  have hy_lin := endpoint_partition_sum t hab (fun r ↦ r - a) hy
  have hshift_eq : ∑ i ∈ t, (z i - a) = ∑ i ∈ t, (y i - a) := by
    simp only [Finset.sum_sub_distrib, hsum]
  have hlin_eq : (sbz.card : ℝ) * (b - a) + ∑ i ∈ smz, (z i - a) =
      (sby.card : ℝ) * (b - a) + ∑ i ∈ smy, (y i - a) := by
    have h1 := hz_lin.2
    have h2 := hy_lin.2
    simp only [sub_self, mul_zero, zero_add] at h1 h2
    linarith
  have hsb_eq : sbz.card = sby.card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((sbz.card : ℝ) + 1) ≤ (sby.card : ℝ) := by exact_mod_cast hlt
      nlinarith [hrz_bound.2, hry_bound.1]
    · have hle : ((sby.card : ℝ) + 1) ≤ (sbz.card : ℝ) := by exact_mod_cast hgt
      nlinarith [hry_bound.2, hrz_bound.1]
  have hrem_eq : ∑ i ∈ smz, (z i - a) = ∑ i ∈ smy, (y i - a) := by
    rw [hsb_eq] at hlin_eq
    linarith
  have hsm_eq : smz.card = smy.card := by
    have hrem_zero_iff : ∀ {u : ι → ℝ} (sm : Finset ι),
        sm = (t.filter fun i ↦ a < u i ∧ u i < b) → sm.card ≤ 1 →
        (∑ i ∈ sm, (u i - a) = 0 ↔ sm.card = 0) := fun {u} sm hsm hle ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · simp [Finset.card_eq_zero.mp h0]
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        have hmem : i₀ ∈ sm := by rw [hi₀]; exact Finset.mem_singleton_self i₀
        rw [hsm] at hmem
        have hoo := (Finset.mem_filter.mp hmem).2
        rw [hi₀, Finset.sum_singleton, Finset.card_singleton]
        exact ⟨fun h ↦ absurd (by linarith [hoo.1] : False) id, fun h ↦ by omega⟩
    have hz0 := hrem_zero_iff smz rfl hz_card
    have hy0 := hrem_zero_iff smy rfl hy_card
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz_card with h0 | h1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy_card with h0' | h1'
    · omega
    · exfalso; exact absurd (hy0.mp (hrem_eq.symm.trans (hz0.mpr h0))) (by omega)
    · exfalso; exact absurd (hz0.mp (hrem_eq.trans (hy0.mpr h0'))) (by omega)
    · omega
  have hsa_eq : saz.card = say.card := by
    have h1 : saz.card + sbz.card + smz.card = t.card := hz_lin.1
    have h2 : say.card + sby.card + smy.card = t.card := hy_lin.1
    omega
  have hfz := (endpoint_partition_sum t hab f hz).2
  have hfy := (endpoint_partition_sum t hab f hy).2
  have hmid_f : ∑ i ∈ smz, f (z i) = ∑ i ∈ smy, f (y i) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz_card with h0 | h1
    · have h0' : smy.card = 0 := hsm_eq ▸ h0
      rw [Finset.card_eq_zero.mp h0, Finset.card_eq_zero.mp h0',
        Finset.sum_empty, Finset.sum_empty]
    · have h1' : smy.card = 1 := hsm_eq ▸ h1
      obtain ⟨iz, hiz⟩ := Finset.card_eq_one.mp h1
      obtain ⟨iy, hiy⟩ := Finset.card_eq_one.mp h1'
      rw [hiz, hiy, Finset.sum_singleton, Finset.sum_singleton] at hrem_eq ⊢
      exact congrArg f (by linarith)
  rw [hfz, hfy, hsa_eq, hsb_eq, hmid_f]

/-- Karamata endpoint-extremum inequality: given a convex function `f` on `[a, b]`, if `x` and `y`
take values in `[a, b]` on `t`, have the same sum on `t`, and `y` puts at most one index strictly
inside `(a, b)` (at least `t.card - 1` variables at endpoints `a` or `b`), then
`∑ i ∈ t, f (x i) ≤ ∑ i ∈ t, f (y i)`. -/
theorem karamata_convexOn_sum_le {ι : Type*} (t : Finset ι) {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) {x y : ι → ℝ}
    (hx : ∀ i ∈ t, x i ∈ Set.Icc a b) (hy : ∀ i ∈ t, y i ∈ Set.Icc a b)
    (hsum : ∑ i ∈ t, x i = ∑ i ∈ t, y i)
    (hy_end : (t.filter fun i ↦ a < y i ∧ y i < b).card ≤ 1) :
    ∑ i ∈ t, f (x i) ≤ ∑ i ∈ t, f (y i) := by
  by_cases hne : t.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    have hab : a ≤ b := (hx i₀ hi₀).1.trans (hx i₀ hi₀).2
    obtain ⟨z, hz_mem, hz_sum, hz_card, hxz, _⟩ :=
      karamata_induction hf _ t x hx rfl
    have heq : ∑ i ∈ t, f (z i) = ∑ i ∈ t, f (y i) := by
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · have hzy : ∀ i ∈ t, z i = y i := fun i hi ↦
          le_antisymm (hz_mem i hi).2 (hz_mem i hi).1 |>.trans
            (le_antisymm (hy i hi).2 (hy i hi).1).symm
        exact Finset.sum_congr rfl fun i hi ↦ congrArg f (hzy i hi)
      · exact endpoint_sum_eq_of_card_le_one t hab_lt f hz_mem hy (hz_sum.trans hsum)
          hz_card hy_end
    exact hxz.trans_eq heq
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- Karamata endpoint-extremum characterization under strict convexity: for `f` strictly convex on
`[a, b]` and `x : ι → ℝ` taking values in `[a, b]` on `t`, `x` maximizes `∑ i ∈ t, f (y i)` among
all `y : ι → ℝ` in `[a, b]` with the same sum on `t` if and only if at most one index lies strictly
inside `(a, b)`. -/
theorem karamata_convexOn_eq_iff {ι : Type*} (t : Finset ι) {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) {x : ι → ℝ} (hx : ∀ i ∈ t, x i ∈ Set.Icc a b) :
    (∀ y : ι → ℝ, (∀ i ∈ t, y i ∈ Set.Icc a b) →
        ∑ i ∈ t, y i = ∑ i ∈ t, x i → ∑ i ∈ t, f (y i) ≤ ∑ i ∈ t, f (x i)) ↔
      (t.filter fun i ↦ a < x i ∧ x i < b).card ≤ 1 := by
  constructor
  · intro hmax
    by_contra hgt
    have hk2 : 2 ≤ (t.filter fun i ↦ a < x i ∧ x i < b).card := by omega
    obtain ⟨y, hy_mem, hy_sum, _, _, hstrict⟩ := karamata_induction hf.convexOn _ t x hx rfl
    exact (hstrict ⟨hk2, hf⟩).not_ge (hmax y hy_mem hy_sum)
  · intro hx_end y hy hsum
    exact karamata_convexOn_sum_le t hf.convexOn hy hx hsum hx_end

/-- Equality characterization against a reference endpoint configuration under strict convexity: if
`y` puts at most one index strictly inside `(a, b)` and has the same sum as `x`, then
`∑ i ∈ t, f (x i) = ∑ i ∈ t, f (y i)` iff `x` also puts at most one index strictly inside
`(a, b)`. -/
theorem karamata_convexOn_sum_eq_iff {ι : Type*} (t : Finset ι) {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) {x y : ι → ℝ}
    (hx : ∀ i ∈ t, x i ∈ Set.Icc a b) (hy : ∀ i ∈ t, y i ∈ Set.Icc a b)
    (hsum : ∑ i ∈ t, x i = ∑ i ∈ t, y i)
    (hy_end : (t.filter fun i ↦ a < y i ∧ y i < b).card ≤ 1) :
    ∑ i ∈ t, f (x i) = ∑ i ∈ t, f (y i) ↔
      (t.filter fun i ↦ a < x i ∧ x i < b).card ≤ 1 := by
  constructor
  · intro heq
    refine (karamata_convexOn_eq_iff t hf hx).mp fun z hz hz_sum ↦ ?_
    rw [heq]
    exact karamata_convexOn_sum_le t hf.convexOn hz hy (hz_sum.trans hsum) hy_end
  · intro hx_end
    exact le_antisymm
      (karamata_convexOn_sum_le t hf.convexOn hx hy hsum hy_end)
      (karamata_convexOn_sum_le t hf.convexOn hy hx hsum.symm hx_end)

end ConvexInequalities

/-! ### Section 2: Power Kernel Concavity, Convexity, and Square-Root Scaling -/

section PowerKernelCalculus

private lemma deriv2_rpow_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    (deriv^[2] (fun t : ℝ ↦ t ^ α)) x = α * (α - 1) * x ^ (α - 2) := by
  have h1 : ∀ᶠ t in 𝓝 x, deriv (fun s : ℝ ↦ s ^ α) t = α * t ^ (α - 1) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).deriv
  have h2 : deriv (deriv (fun s : ℝ ↦ s ^ α)) x =
      deriv (fun t : ℝ ↦ α * t ^ (α - 1)) x :=
    Filter.EventuallyEq.deriv_eq h1
  have h3 : HasDerivAt (fun t : ℝ ↦ α * t ^ (α - 1))
      (α * ((α - 1) * x ^ ((α - 1) - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul α
  change deriv (deriv (fun s : ℝ ↦ s ^ α)) x = α * (α - 1) * x ^ (α - 2)
  rw [h2, h3.deriv]
  have hexp : α - 1 - 1 = α - 2 := by ring
  rw [hexp]
  ring

/-- For `0 < α < 1`, `powerKernel α` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_powerKernel_Ici {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (powerKernel α) := by
  have hcongr : powerKernel α = fun x : ℝ ↦ x ^ α := funext (powerKernel_pos α hα0)
  rw [hcongr]
  exact Real.strictConcaveOn_rpow hα0 hα1

/-- For every `α < 1`, `powerKernel α` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_powerKernel {α : ℝ} (hα : α < 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (powerKernel α) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · have hcongr : powerKernel α = fun x : ℝ ↦ -(x ^ α) := funext (powerKernel_neg α hneg)
    rw [hcongr]
    have hcvx : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ α) := by
      refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne') fun x hx ↦ ?_
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [deriv2_rpow_of_pos α hx0]
      have hcoef : 0 < α * (α - 1) := mul_pos_of_neg_of_neg hneg (by linarith)
      exact mul_pos hcoef (Real.rpow_pos_of_pos hx0 _)
    exact hcvx.neg
  · have hcongr : powerKernel 0 = Real.log := funext powerKernel_zero
    rw [hcongr]
    exact strictConcaveOn_log_Ioi
  · exact (strictConcaveOn_powerKernel_Ici hpos hα).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- For every `1 < α`, `powerKernel α` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_powerKernel_Ici {α : ℝ} (hα : 1 < α) :
    StrictConvexOn ℝ (Set.Ici 0) (powerKernel α) := by
  have hcongr : powerKernel α = fun x : ℝ ↦ x ^ α :=
    funext (powerKernel_pos α (zero_lt_one.trans hα))
  rw [hcongr]
  exact strictConvexOn_rpow hα

/-- For every `1 < α`, `powerKernel α` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_powerKernel {α : ℝ} (hα : 1 < α) :
    StrictConvexOn ℝ (Set.Ioi 0) (powerKernel α) :=
  (strictConvexOn_powerKernel_Ici hα).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

/-- For every `α ≤ 1`, `powerKernel α` is concave on `(0, ∞)`. -/
theorem concaveOn_powerKernel {α : ℝ} (hα : α ≤ 1) :
    ConcaveOn ℝ (Set.Ioi 0) (powerKernel α) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · have hcongr : powerKernel 1 = fun x : ℝ ↦ x := funext fun x ↦ by
      rw [powerKernel_pos 1 zero_lt_one, Real.rpow_one]
    rw [hcongr]
    exact concaveOn_id (convex_Ioi 0)
  · exact (strictConcaveOn_powerKernel hlt).concaveOn

/-- Square-root scaling identity for `powerKernel` on `(0, ∞)`:
`powerKernel α (√x) = c_α * powerKernel (α / 2) x`, where `c_0 = 1 / 2` and `c_α = 1` for
`α ≠ 0`. -/
theorem powerKernel_sqrt_eq (α : ℝ) {x : ℝ} (hx : 0 < x) :
    powerKernel α (Real.sqrt x) =
      (if α = 0 then (1 / 2 : ℝ) else 1) * powerKernel (α / 2) x := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · have hhalf : α / 2 < 0 := by linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.ne, one_mul,
      powerKernel_neg α hneg, powerKernel_neg (α / 2) hhalf,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    ring_nf
  · simp [Real.log_sqrt hx.le, div_eq_inv_mul]
  · have hhalf : 0 < α / 2 := half_pos hpos
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne', one_mul,
      powerKernel_pos α hpos, powerKernel_pos (α / 2) hhalf,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    ring_nf

/-- For `0 < α` and `0 ≤ x` (including `x = 0`), `powerKernel α (√x) = powerKernel (α / 2) x`. -/
theorem powerKernel_sqrt_of_pos_alpha {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    powerKernel α (Real.sqrt x) = powerKernel (α / 2) x := by
  have hhalf : 0 < α / 2 := half_pos hα
  rw [powerKernel_pos α hα, powerKernel_pos (α / 2) hhalf,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  ring_nf

end PowerKernelCalculus

end Papers.arxiv_2306_10488
