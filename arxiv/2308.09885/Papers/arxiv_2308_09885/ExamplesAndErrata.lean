module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.Example24Setup
public import Papers.arxiv_2308_09885.HyperplaneRestriction

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Example 2.4 Whitney Polynomials, Counterexample, and Non-vacuity

Formalization of the bivariate Whitney polynomial computations in Example 2.4 (`\label{example-1}`,
lines 368–416), the counterexample to the literal inclusion statement of Corollary 6.1
(`\label{contraction}`, lines 794–802), and a non-vacuity witness for `corollary_6_1_repaired`
for Hang Cai, Houshan Fu, and Suijie Wang, *One-element Extensions of Hyperplane Arrangements*
(`arXiv:2308.09885`), under standard Lean axioms:

- **Bivariate Whitney polynomials (`whitneyPoly_example24_*`)**: exact computation of
  `w(A + H_{α, a}; s, t)` across all six strata classes of `example24Arr` (`example24AdjointFlat`,
  from `Papers.arxiv_2308_09885.Example24Setup`).
- **Counterexample (`erratum_corollary_6_1_counterexample`)**: on `example24Arr`, for
  `H : x_2 = 0` and `H' : x_1 + x_2 = 2`, we have `X_{(0, 1, 0)} ⊆ X_{(1, 1, 2)}` in `L(Ã)`,
  yet `#L(A / H) = 3 ≠ 4 = #L(A / H')` and `χ(A / H, t) = t - 2 ≠ t - 3 = χ(A / H', t)`.
- **Repaired Corollary 6.1 non-vacuity (`corollary_6_1_repaired_nonvacuity`)**: joint
  instantiation of `corollary_6_1_repaired` on `example24Arr` with two distinct non-parallel
  hyperplanes `x_1 + x_2 = 2` and `x_1 + 2 x_2 = 5` in the top stratum `example24AdjointFlat 0`.

## Source correspondence

`Extension-Affine.tex` (`arXiv:2308.09885`, `\label{example-1}`
lines 368–416 and `\label{contraction}` lines 794–802).

## Formalization Notes

1. In Corollary 6.1 (`\label{contraction}`, lines 794–802), the hypothesis
   `X_{(α, a)} ⊆ X_{(α', a')}` does not imply `L(A / H_{α, a}) ≅ L(A / H_{α', a'})` or
   `χ(A / H_{α, a}, t) = χ(A / H_{α', a'}, t)`, as proved by `erratum_corollary_6_1_counterexample`.
2. In Example 2.4 (lines 408–412), the displayed formulas omit the `s^2` contribution
   `#L_0(A + H_{α, a}) s^2` from `0`-dimensional flats in `\eqref{Whitney-Polynomial}`; the exact
   polynomials including the `s^2` terms are proved in `whitneyPoly_example24_*`.
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module

/-! ### 3. Bivariate Whitney polynomials across the six strata classes -/

section Example24WhitneyPoly

private lemma card_directRestrictHyp_example24Arr_of_option
    (β : Fin 2 → ℝ) (b : ℝ) (hβ : β ≠ 0) (c : Fin 3 → Option (Fin 2 → ℝ))
    (hc : ∀ (i : Fin 3),
      (affineHyperplaneSet (hypPair β b) ⊆ affineHyperplaneSet (example24Arr i) → c i = none) ∧
      (¬ affineHyperplaneSet (hypPair β b) ⊆ affineHyperplaneSet (example24Arr i) →
        ∀ x : Fin 2 → ℝ,
          x ∈ affineHyperplaneSet (hypPair β b) ∧ x ∈ affineHyperplaneSet (example24Arr i) ↔
            c i = some x))
    (ptsNew : Finset (Fin 2 → ℝ)) (hptsNew : ∀ p, p ∈ ptsNew ↔ ∃ i, c i = some p)
    [Fintype {i : Fin 3 // ¬ affineHyperplaneSet (hypPair β b) ⊆
      affineHyperplaneSet (example24Arr i)}] :
    Fintype.card (AffineFlat (directRestrictHyp example24Arr β b hβ)) = ptsNew.card + 1 := by
  classical
  let H := hypFlatInExtendArr example24Arr β b hβ
  have hHset : H.set = affineHyperplaneSet (hypPair β b) :=
    set_hypFlatInExtendArr example24Arr β b hβ
  have hdim1 : finrank ℝ (dirSubspace H) = 1 :=
    Nat.add_right_cancel (finrank_dirSubspace_hypFlatInExtendArr example24Arr β b hβ)
  have hbij : (Finset.univ.filter fun Y : AffineFlat (directRestrictHyp example24Arr β b hβ) ↦
      Y ≠ ⊥).card = ptsNew.card :=
    Finset.card_bij (fun Y _ ↦ basePoint H + Y.set_nonempty.choose.1)
      (fun Y hY ↦ by
        obtain ⟨_, S, _, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
        have hS_ne : S.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
          exact (Finset.mem_filter.mp hY).2
            (AffineFlat.ext (by rw [AffineFlat.set_bot, AffineFlat.set_def, ← hSY]; simp))
        obtain ⟨⟨i, hi⟩, hrS⟩ := hS_ne
        have hw0 : Y.set_nonempty.choose ∈
            ⋂ i ∈ S, affineHyperplaneSet (directRestrictHyp example24Arr β b hβ i) :=
          Eq.mp (congrArg (Y.set_nonempty.choose ∈ ·)
            (Eq.trans (AffineFlat.set_def Y) hSY.symm))
            Y.set_nonempty.choose_spec
        have hwi := Set.mem_iInter₂.mp hw0 ⟨i, hi⟩ hrS
        rw [directRestrictHyp_eq_comp example24Arr β b hβ, arrRestrictHyp_apply,
          mem_affineHyperplaneSet_arrRestrict, directToRestrictHypEquiv_apply,
          extendArr_castSucc] at hwi
        have hwH0 : basePoint H + Y.set_nonempty.choose.1 ∈ H.set :=
          (mem_affineFlat_set_iff_add_dirSubspace H).mpr ⟨Y.set_nonempty.choose, rfl⟩
        have hwH : basePoint H + Y.set_nonempty.choose.1 ∈ affineHyperplaneSet (hypPair β b) :=
          Eq.mp (congrArg (basePoint H + Y.set_nonempty.choose.1 ∈ ·) hHset) hwH0
        exact (hptsNew _).mpr ⟨i, ((hc i).2 hi _).mp ⟨hwH, hwi⟩⟩)
      (fun Y₁ hY₁ Y₂ hY₂ heq ↦ by
        have h1 := affineFlatDim_lt_of_ne_bot (Finset.mem_filter.mp hY₁).2
        have h2 := affineFlatDim_lt_of_ne_bot (Finset.mem_filter.mp hY₂).2
        rw [hdim1] at h1 h2
        exact AffineFlat.ext ((set_eq_singleton_of_affineFlatDim_zero (by omega)).trans
          (by rw [Subtype.ext (add_left_cancel heq),
              ← set_eq_singleton_of_affineFlatDim_zero (by omega)])))
      (fun p hp ↦ by
        obtain ⟨i, hpi⟩ := (hptsNew p).mp hp
        have hi_not : ¬ affineHyperplaneSet (hypPair β b) ⊆ affineHyperplaneSet (example24Arr i) :=
          fun hsub ↦ by have hnone := (hc i).1 hsub; rw [hnone] at hpi; cases hpi
        obtain ⟨hpH, hpi_mem⟩ := ((hc i).2 hi_not p).mpr hpi
        obtain ⟨w, hw⟩ := (mem_affineFlat_set_iff_add_dirSubspace H).mp
          (Eq.mp (congrArg (p ∈ ·) hHset.symm) hpH)
        have hset_w :
            affineHyperplaneSet (directRestrictHyp example24Arr β b hβ ⟨i, hi_not⟩) = {w} := by
          ext u
          rw [directRestrictHyp_eq_comp example24Arr β b hβ, arrRestrictHyp_apply,
            mem_affineHyperplaneSet_arrRestrict, directToRestrictHypEquiv_apply,
            extendArr_castSucc, Set.mem_singleton_iff]
          have huH : basePoint H + u.1 ∈ affineHyperplaneSet (hypPair β b) :=
            Eq.mp (congrArg (basePoint H + u.1 ∈ ·) hHset)
              ((mem_affineFlat_set_iff_add_dirSubspace H).mpr ⟨u, rfl⟩)
          refine ⟨fun hui ↦ Subtype.ext (add_left_cancel
            ((Option.some.inj ((((hc i).2 hi_not _).mp ⟨huH, hui⟩).symm.trans hpi)).trans
              hw.symm)),
            fun hu ↦ by rw [hu, hw]; exact hpi_mem⟩
        have hlin_w : (directRestrictHyp example24Arr β b hβ ⟨i, hi_not⟩).1 ≠ 0 := fun h0 ↦ by
          have hm0 := mem_affineHyperplaneSet_iff.mp (hset_w.symm ▸ Set.mem_singleton w)
          rw [h0, LinearMap.zero_apply] at hm0
          have hm_all : ∀ u : ↥(dirSubspace H), u = w := fun u ↦ Set.mem_singleton_iff.mp
            (hset_w ▸ mem_affineHyperplaneSet_iff.mpr (by rw [h0, LinearMap.zero_apply, hm0]))
          have hsub0 : Subsingleton ↥(dirSubspace H) :=
            ⟨fun u v ↦ (hm_all u).trans (hm_all v).symm⟩
          have h0' : finrank ℝ ↥(dirSubspace H) = 0 := by
            let _ := hsub0; rw [← finrank_top]
            exact Submodule.finrank_eq_zero.mpr Submodule.eq_bot_of_subsingleton
          omega
        let Y := mkAffineFlat (directRestrictHyp example24Arr β b hβ) {w}
          (mem_affineFlatFinset_iff.mpr
            ⟨⟨w, rfl⟩, {⟨i, hi_not⟩}, fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ hlin_w,
             by ext u; simp only [Finset.mem_singleton, Set.mem_iInter, forall_eq]; rw [hset_w]⟩)
        have hY_ne : Y ≠ ⊥ := fun hbot ↦ not_set_eq_singleton_of_finrank_one hdim1 w Y.set
          ((congrArg AffineFlat.set hbot).trans (AffineFlat.set_bot _)) (set_mkAffineFlat _ _ _)
        have hch : Y.set_nonempty.choose = w := Set.mem_singleton_iff.mp
          (Eq.mp (congrArg (Y.set_nonempty.choose ∈ ·) (set_mkAffineFlat _ _ _))
            Y.set_nonempty.choose_spec)
        exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY_ne⟩, by rw [hch, hw]⟩)
  rw [card_filter_ne_bot] at hbij
  have hpos : 1 ≤ Fintype.card (AffineFlat (directRestrictHyp example24Arr β b hβ)) :=
    Fintype.card_pos_iff.mpr ⟨⊥⟩
  omega

/-- Characteristic polynomial `χ(example24Arr, t) = t^2 - 3 t + 2`. -/
theorem charPolyExt_example24Arr :
    charPolyExt example24Arr = Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
  classical
  have hne2 : (example24Arr (Fin.last 2)).1 ≠ 0 := by
    simp [example24Arr_def, hypPair_def, dotForm_eq_zero_iff]
  have hne1 : ((example24Arr ∘ Fin.castSucc) (Fin.last 1)).1 ≠ 0 := by
    simp [example24Arr_def, hypPair_def, dotForm_eq_zero_iff]
  have hne0 : (((example24Arr ∘ Fin.castSucc) ∘ Fin.castSucc) (Fin.last 0)).1 ≠ 0 := by
    simp [example24Arr_def, hypPair_def, dotForm_eq_zero_iff]
  rw [charPolyExt_of_not_hasAmbientHyperplane not_hasAmbientHyperplane_example24Arr,
    charPolyAffine_eq_sub_restrict example24Arr hne2
      (fun i h ↦ by
        fin_cases i
        · have hm := Set.ext_iff.mp h ![0, 1]
          simp [example24Arr_def, hypPair_def, dotForm_apply, Fin.sum_univ_two, Fin.last] at hm
        · have hm := Set.ext_iff.mp h ![1, 1]
          simp [example24Arr_def, hypPair_def, dotForm_apply, Fin.sum_univ_two, Fin.last] at hm),
    charPolyAffine_eq_sub_restrict (example24Arr ∘ Fin.castSucc) hne1
      (fun i h ↦ by
        fin_cases i; have hm := Set.ext_iff.mp h ![0, 0]
        simp [example24Arr_def, hypPair_def, dotForm_apply, Fin.sum_univ_two, Fin.last] at hm),
    charPolyAffine_eq_sub_restrict ((example24Arr ∘ Fin.castSucc) ∘ Fin.castSucc) hne0
      (fun i ↦ Fin.elim0 i),
    show (((example24Arr ∘ Fin.castSucc) ∘ Fin.castSucc) ∘ Fin.castSucc) =
      fun i : Fin 0 ↦ Fin.elim0 i from funext fun i ↦ Fin.elim0 i,
    charPolyAffine_empty, Module.finrank_fin_fun]
  have hr0 : charPolyExt (arrRestrict ((example24Arr ∘ Fin.castSucc) ∘ Fin.castSucc)
      (flatOfHyperplane _ (Fin.last 0) hne0)) = Polynomial.X := by
    have hdim0 : finrank ℝ (dirSubspace (flatOfHyperplane
        ((example24Arr ∘ Fin.castSucc) ∘ Fin.castSucc) (Fin.last 0) hne0)) = 1 := by
      have h := finrank_dirSubspace_flatOfHyperplane
        ((example24Arr ∘ Fin.castSucc) ∘ Fin.castSucc) (Fin.last 0) hne0
      rw [Module.finrank_fin_fun] at h
      exact Nat.add_right_cancel h
    rw [charPolyExt_of_finrank_one hdim0 (not_hasAmbientHyperplane_arrRestrict _ _)]
    have hcard0 : Fintype.card (AffineFlat (arrRestrict
        ((example24Arr ∘ Fin.castSucc) ∘ Fin.castSucc) (flatOfHyperplane _ (Fin.last 0) hne0))) =
        1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⊥, fun X ↦ ?_⟩
      apply AffineFlat.ext; rw [AffineFlat.set_bot]; ext v; simp only [Set.mem_univ, iff_true]
      obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
      rw [AffineFlat.set_def, ← hSX]; refine Set.mem_iInter₂.mpr fun k _ ↦ ?_
      exfalso; rcases k with ⟨j, hj⟩
      rw [Subsingleton.elim j (Fin.last 0)] at hj
      exact hj (by rw [set_flatOfHyperplane])
    rw [hcard0]; norm_num
  have hr1 : charPolyExt (arrRestrict (example24Arr ∘ Fin.castSucc)
      (flatOfHyperplane _ (Fin.last 1) hne1)) = Polynomial.X := by
    have hdim1 : finrank ℝ (dirSubspace (flatOfHyperplane (example24Arr ∘ Fin.castSucc)
        (Fin.last 1) hne1)) = 1 := by
      have h := finrank_dirSubspace_flatOfHyperplane (example24Arr ∘ Fin.castSucc) (Fin.last 1) hne1
      rw [Module.finrank_fin_fun] at h
      exact Nat.add_right_cancel h
    rw [charPolyExt_of_finrank_one hdim1 (not_hasAmbientHyperplane_arrRestrict _ _)]
    have hcard1 : Fintype.card (AffineFlat (arrRestrict (example24Arr ∘ Fin.castSucc)
        (flatOfHyperplane _ (Fin.last 1) hne1))) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⊥, fun X ↦ ?_⟩
      apply AffineFlat.ext; rw [AffineFlat.set_bot]; ext v; simp only [Set.mem_univ, iff_true]
      obtain ⟨_, S, _, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
      rw [AffineFlat.set_def, ← hSX]; refine Set.mem_iInter₂.mpr fun k hkS ↦ ?_
      obtain ⟨w, hw⟩ := X.set_nonempty
      have hw' : w ∈ ⋂ i ∈ S, affineHyperplaneSet (arrRestrict (example24Arr ∘ Fin.castSucc)
          (flatOfHyperplane (example24Arr ∘ Fin.castSucc) (Fin.last 1) hne1) i) :=
        Eq.mp (congrArg (w ∈ ·) (Eq.trans (AffineFlat.set_def X) hSX.symm)) hw
      have hwk := Set.mem_iInter₂.mp hw' k hkS
      exfalso; rcases k with ⟨j, hj⟩
      match j with
      | 0 =>
        rw [mem_affineHyperplaneSet_arrRestrict] at hwk
        have hw1 : basePoint (flatOfHyperplane (example24Arr ∘ Fin.castSucc) (Fin.last 1) hne1) +
            w.1 ∈ affineHyperplaneSet ((example24Arr ∘ Fin.castSucc) (Fin.last 1)) := by
          rw [← set_flatOfHyperplane (example24Arr ∘ Fin.castSucc) (Fin.last 1) hne1]
          exact (mem_affineFlat_set_iff_add_dirSubspace _).mpr ⟨w, rfl⟩
        change basePoint _ + w.1 ∈ affineHyperplaneSet (example24Arr 0) at hwk
        change basePoint _ + w.1 ∈ affineHyperplaneSet (example24Arr 1) at hw1
        rw [mem_affineHyperplaneSet_example24Arr_zero] at hwk
        rw [mem_affineHyperplaneSet_example24Arr_one] at hw1
        linarith
      | 1 =>
        exact hj (by
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, set_flatOfHyperplane])
    rw [hcard1]; norm_num
  have hr2 : charPolyExt (arrRestrict example24Arr
      (flatOfHyperplane example24Arr (Fin.last 2) hne2)) = Polynomial.X - 2 := by
    let H2 := flatOfHyperplane example24Arr (Fin.last 2) hne2
    have hdim2 : finrank ℝ (dirSubspace H2) = 1 := by
      have h := finrank_dirSubspace_flatOfHyperplane example24Arr (Fin.last 2) hne2
      rw [Module.finrank_fin_fun] at h
      exact Nat.add_right_cancel h
    have hH2_set : H2.set = {x : Fin 2 → ℝ | x 1 = 0} := by
      ext x; dsimp only [H2]
      rw [set_flatOfHyperplane, show Fin.last 2 = (2 : Fin 3) from rfl,
        mem_affineHyperplaneSet_example24Arr_two]
      rfl
    have hbase2 : (basePoint H2) 1 = 0 := by
      have hb := basePoint_mem H2; rw [hH2_set] at hb; exact hb
    have hdir2 : ∀ v : ↥(dirSubspace H2), v.1 1 = 0 := fun v ↦ by
      have hv := (mem_affineFlat_set_iff_add_dirSubspace H2).mpr ⟨v, rfl⟩
      rw [hH2_set] at hv; simpa [hbase2] using hv
    have hp0_mem : basePoint H2 + ![-basePoint H2 0, 0] ∈ H2.set := by
      rw [hH2_set]
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hbase2, add_zero]
    let p0 : ↥(dirSubspace H2) := ⟨![-basePoint H2 0, 0],
      let ⟨w, hw⟩ := (mem_affineFlat_set_iff_add_dirSubspace H2).mp hp0_mem
      (add_left_cancel hw) ▸ w.2⟩
    have hp1_mem : basePoint H2 + ![1 - basePoint H2 0, 0] ∈ H2.set := by
      rw [hH2_set]
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hbase2, add_zero]
    let p1 : ↥(dirSubspace H2) := ⟨![1 - basePoint H2 0, 0],
      let ⟨w, hw⟩ := (mem_affineFlat_set_iff_add_dirSubspace H2).mp hp1_mem
      (add_left_cancel hw) ▸ w.2⟩
    have h0_not : ¬ H2.set ⊆ affineHyperplaneSet (example24Arr 0) := fun hsub ↦ by
      have hm := hsub (show (![1, 0] : Fin 2 → ℝ) ∈ H2.set by rw [hH2_set]; simp)
      rw [mem_affineHyperplaneSet_example24Arr_zero] at hm; norm_num at hm
    have h1_not : ¬ H2.set ⊆ affineHyperplaneSet (example24Arr 1) := fun hsub ↦ by
      have hm := hsub (show (![0, 0] : Fin 2 → ℝ) ∈ H2.set by rw [hH2_set]; simp)
      rw [mem_affineHyperplaneSet_example24Arr_one] at hm; norm_num at hm
    have hs0 : affineHyperplaneSet (arrRestrict example24Arr H2 ⟨0, h0_not⟩) = {p0} := by
      ext v; rw [mem_affineHyperplaneSet_arrRestrict, Set.mem_singleton_iff]
      simp only [mem_affineHyperplaneSet_example24Arr_zero, Pi.add_apply, p0]
      refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by rw [h]; simp⟩
      ext j; fin_cases j <;> simp [hdir2 v]; linarith
    have hs1 : affineHyperplaneSet (arrRestrict example24Arr H2 ⟨1, h1_not⟩) = {p1} := by
      ext v; rw [mem_affineHyperplaneSet_arrRestrict, Set.mem_singleton_iff]
      simp only [mem_affineHyperplaneSet_example24Arr_one, Pi.add_apply, p1]
      refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by rw [h]; simp⟩
      ext j; fin_cases j <;> simp [hdir2 v]; linarith
    have hbij2 :
        (Finset.univ.filter fun Y : AffineFlat (arrRestrict example24Arr H2) ↦ Y ≠ ⊥).card =
          ({p0, p1} : Finset _).card :=
      Finset.card_bij (fun Y _ ↦ Y.set_nonempty.choose)
        (fun Y hY ↦ by
          obtain ⟨_, S, _, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
          have hS_ne : S.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
            exact (Finset.mem_filter.mp hY).2
              (AffineFlat.ext (by rw [AffineFlat.set_bot, AffineFlat.set_def, ← hSY]; simp))
          obtain ⟨⟨i, hi⟩, hrS⟩ := hS_ne
          have hw : Y.set_nonempty.choose ∈
              ⋂ i ∈ S, affineHyperplaneSet (arrRestrict example24Arr H2 i) :=
            Eq.mp (congrArg (Y.set_nonempty.choose ∈ ·)
              (Eq.trans (AffineFlat.set_def Y) hSY.symm))
              Y.set_nonempty.choose_spec
          have hwi := Set.mem_iInter₂.mp hw ⟨i, hi⟩ hrS
          match i with
          | 0 => rw [hs0, Set.mem_singleton_iff] at hwi; simp [hwi]
          | 1 => rw [hs1, Set.mem_singleton_iff] at hwi; simp [hwi]
          | 2 =>
            exact absurd (fun x hx ↦ by
              rw [hH2_set] at hx; rw [mem_affineHyperplaneSet_example24Arr_two]; exact hx) hi)
        (fun Y₁ hY₁ Y₂ hY₂ heq ↦ by
          have h1 := affineFlatDim_lt_of_ne_bot (Finset.mem_filter.mp hY₁).2
          have h2 := affineFlatDim_lt_of_ne_bot (Finset.mem_filter.mp hY₂).2
          exact AffineFlat.ext ((set_eq_singleton_of_affineFlatDim_zero (by omega)).trans
            (by rw [heq, ← set_eq_singleton_of_affineFlatDim_zero (by omega)])))
        (fun q hq ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          have hq_hyp : ∃ r : {i : Fin 3 // ¬ H2.set ⊆ affineHyperplaneSet (example24Arr i)},
              (arrRestrict example24Arr H2 r).1 ≠ 0 ∧
              affineHyperplaneSet (arrRestrict example24Arr H2 r) = {q} := by
            rcases hq with rfl | rfl
            · refine ⟨⟨0, h0_not⟩, fun h0 ↦ ?_, hs0⟩
              have hm := mem_affineHyperplaneSet_iff.mp (hs0.symm ▸ Set.mem_singleton p0)
              rw [h0, LinearMap.zero_apply] at hm
              have hm1 : p1 ∈ ({p0} : Set _) :=
                hs0 ▸ mem_affineHyperplaneSet_iff.mpr (by rw [h0, LinearMap.zero_apply, hm])
              have := congrArg (fun u ↦ u.1 0) (Set.mem_singleton_iff.mp hm1)
              simp only [p0, p1, Matrix.cons_val_zero] at this
              linarith
            · refine ⟨⟨1, h1_not⟩, fun h0 ↦ ?_, hs1⟩
              have hm := mem_affineHyperplaneSet_iff.mp (hs1.symm ▸ Set.mem_singleton p1)
              rw [h0, LinearMap.zero_apply] at hm
              have hm0 : p0 ∈ ({p1} : Set _) :=
                hs1 ▸ mem_affineHyperplaneSet_iff.mpr (by rw [h0, LinearMap.zero_apply, hm])
              have := congrArg (fun u ↦ u.1 0) (Set.mem_singleton_iff.mp hm0)
              simp only [p0, p1, Matrix.cons_val_zero] at this
              linarith
          obtain ⟨r, hr_lin, hrs⟩ := hq_hyp
          let P := mkAffineFlat (arrRestrict example24Arr H2) {q}
            (mem_affineFlatFinset_iff.mpr ⟨⟨q, rfl⟩, {r}, fun s hs ↦
              (Finset.mem_singleton.mp hs) ▸ hr_lin, by
                ext u; simp only [Set.mem_iInter, Finset.mem_singleton, forall_eq]
                rw [hrs]⟩)
          have hP_ne : P ≠ ⊥ := fun hbot ↦ not_set_eq_singleton_of_finrank_one hdim2 q P.set
            ((congrArg AffineFlat.set hbot).trans (AffineFlat.set_bot _)) (set_mkAffineFlat _ _ _)
          have hch : P.set_nonempty.choose = q := Set.mem_singleton_iff.mp
            (Eq.mp (congrArg (P.set_nonempty.choose ∈ ·) (set_mkAffineFlat _ _ _))
              P.set_nonempty.choose_spec)
          exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_ne⟩, hch⟩)
    have hp01 : p0 ≠ p1 := fun h ↦ by
      have := congrArg (fun u ↦ u.1 0) h
      simp only [p0, p1, Matrix.cons_val_zero] at this; linarith
    rw [card_filter_ne_bot, Finset.card_pair hp01] at hbij2
    have hpos : 1 ≤ Fintype.card (AffineFlat (arrRestrict example24Arr H2)) :=
      Fintype.card_pos_iff.mpr ⟨⊥⟩
    have hcard2 : Fintype.card (AffineFlat (arrRestrict example24Arr H2)) = 3 := by omega
    rw [charPolyExt_of_finrank_one hdim2 (not_hasAmbientHyperplane_arrRestrict _ _), hcard2]
    norm_num
  rw [charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict _ _)]
    at hr0 hr1 hr2
  rw [hr0, hr1, hr2]; ring

private lemma stratumFlat_example24Arr_eq_of_mem {y : Fin 3 → ℝ} {i : Fin 10}
    (hy : y ∈ example24AdjointFlatSet i)
    (hmin : ∀ r : Fin 4, dotForm (adjVec24 r) y = 0 →
      ∀ z ∈ example24AdjointFlatSet i, dotForm (adjVec24 r) z = 0) :
    stratumFlat (inducedAdjointArr example24Arr) y = example24AdjointFlat i := by
  obtain ⟨j, hj⟩ :=
    example24AdjointFlat_bijective.2 (stratumFlat (inducedAdjointArr example24Arr) y)
  have hy_str : y ∈ (stratumFlat (inducedAdjointArr example24Arr) y).set :=
    (le_stratumFlat_iff _ y _).mp le_rfl
  rw [← hj, set_example24AdjointFlat, mem_example24AdjointFlatSet_iff] at hy_str
  have hsub1 : example24AdjointFlatSet i ⊆ example24AdjointFlatSet j := fun z hz ↦
    (mem_example24AdjointFlatSet_iff j z).mpr fun r hr ↦ hmin r (hy_str r hr) z hz
  have hsub2 : example24AdjointFlatSet j ⊆ example24AdjointFlatSet i := by
    have hle : example24AdjointFlat i ≤ stratumFlat (inducedAdjointArr example24Arr) y :=
      (le_stratumFlat_iff _ y _).mpr ((set_example24AdjointFlat i).symm ▸ hy)
    rw [← hj] at hle
    simpa [AffineFlat.le_iff, set_example24AdjointFlat] using hle
  rw [← hj]
  exact AffineFlat.ext (by
    rw [set_example24AdjointFlat, set_example24AdjointFlat]
    exact Set.Subset.antisymm hsub2 hsub1)

private lemma stratumFlat_example24Arr_eq_of_mask {y : Fin 3 → ℝ} {i : Fin 10}
    (hmask : ∀ r : Fin 4, dotForm (adjVec24 r) y = 0 ↔ r ∈ adjMask24 i) :
    stratumFlat (inducedAdjointArr example24Arr) y = example24AdjointFlat i :=
  stratumFlat_example24Arr_eq_of_mem
    ((mem_example24AdjointFlatSet_iff i y).mpr fun r hr ↦ (hmask r).mpr hr)
    fun r hr z hz ↦ (mem_example24AdjointFlatSet_iff i z).mp hz r ((hmask r).mp hr)

/-- Extending `example24Arr` by `(α, a) = (0, 0)` introduces the ambient hyperplane `(0, 0)`. -/
theorem hasAmbientHyperplane_extendArr_example24Arr_zero :
    hasAmbientHyperplane (extendArr example24Arr ![0, 0] 0) :=
  (hasAmbientHyperplane_def _).mpr ⟨Fin.last 3, by rw [extendArr_last, hypPair_def]; ext <;> simp⟩

/-- **Example 2.4, Class 1 (`X ∈ L_0(Ã)`, line 407)**: for `(α, a) = (0, 0)`,
`X_{(0, 0, 0)} = {0}` and `w(A + H_{0, 0}; s, t) = 0`. -/
theorem whitneyPoly_example24_class0 :
    (stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![0, 0] 0)).set =
      example24AdjointFlatSet 9 ∧
    whitneyPoly (extendArr example24Arr ![0, 0] 0) = 0 := by
  classical
  refine ⟨(congrArg AffineFlat.set (stratumFlat_example24Arr_eq_of_mem (i := 9)
    ((mem_example24AdjointFlatSet_iff 9 _).mpr fun r _ ↦ by
      match r with
      | 0 => simp [adjVec24_zero, dotForm_apply, Fin.sum_univ_three]
      | 1 => simp [adjVec24_one, dotForm_apply, Fin.sum_univ_three]
      | 2 => simp [adjVec24_two, dotForm_apply, Fin.sum_univ_three]
      | 3 => simp [adjVec24_three, dotForm_apply, Fin.sum_univ_three])
    (fun r _ z hz ↦ by
      rw [mem_example24AdjointFlatSet_iff, adjMask24_apply] at hz
      have hz0 : z 0 = 0 := by
        simpa [adjVec24_zero, dotForm_apply, Fin.sum_univ_three] using hz 0 (by simp)
      have hz1 : z 1 = 0 := by
        simpa [adjVec24_one, dotForm_apply, Fin.sum_univ_three] using hz 1 (by simp)
      have hz2 : z 2 = 0 := by
        simpa [adjVec24_two, dotForm_apply, Fin.sum_univ_three] using hz 2 (by simp)
      match r with
      | 0 => simp [adjVec24_zero, dotForm_apply, Fin.sum_univ_three, hz0]
      | 1 => simp [adjVec24_one, dotForm_apply, Fin.sum_univ_three, hz1]
      | 2 => simp [adjVec24_two, dotForm_apply, Fin.sum_univ_three, hz2]
      | 3 => simp [adjVec24_three, dotForm_apply, Fin.sum_univ_three, hz0, hz2]))).trans
    (set_example24AdjointFlat 9), ?_⟩
  rw [whitneyPoly_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ((hasAmbientHyperplane_def _).mpr
    ⟨Fin.last 3, by rw [extendArr_last, hypPair_def]; ext <;> simp⟩) hnot

/-- **Example 2.4, Class 2 (`X ∈ L_1(Ã)`, line 408)**: for `(α, a) = ((0, 1), 0)` (`H_4 = H_3`),
`X_{(0, 1, 0)} = H_{\tilde{u}_1} ∩ H_{\tilde{v}_1} ∩ H_{\tilde{v}_2}` and
`w(A + H_{(0, 1), 0}; s, t) = 2 s^2 + 3 s t - 4 s + t^2 - 3 t + 2`. -/
theorem whitneyPoly_example24_class1 :
    (stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![0, 1] 0)).set =
      example24AdjointFlatSet 6 ∧
    whitneyPoly (extendArr example24Arr ![0, 1] 0) =
      2 * MvPolynomial.X 0 ^ 2 + 3 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        4 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 - 3 * MvPolynomial.X 1 + 2 := by
  classical
  refine ⟨(congrArg AffineFlat.set (stratumFlat_example24Arr_eq_of_mem (i := 6)
    ((mem_example24AdjointFlatSet_iff 6 _).mpr fun r hr ↦ by
      rw [adjMask24_apply] at hr
      match r with
      | 0 => simp [adjVec24_zero, dotForm_apply, Fin.sum_univ_three]
      | 1 => simp at hr
      | 2 => simp [adjVec24_two, dotForm_apply, Fin.sum_univ_three]
      | 3 => simp at hr)
    (fun r hr z hz ↦ by
      rw [mem_example24AdjointFlatSet_iff, adjMask24_apply] at hz
      have hz0 : z 0 = 0 := by
        simpa [adjVec24_zero, dotForm_apply, Fin.sum_univ_three] using hz 0 (by simp)
      have hz2 : z 2 = 0 := by
        simpa [adjVec24_two, dotForm_apply, Fin.sum_univ_three] using hz 2 (by simp)
      match r with
      | 0 => simp [adjVec24_zero, dotForm_apply, Fin.sum_univ_three, hz0]
      | 1 => simp [adjVec24_one, dotForm_apply, Fin.sum_univ_three] at hr
      | 2 => simp [adjVec24_two, dotForm_apply, Fin.sum_univ_three, hz2]
      | 3 => simp [adjVec24_three, dotForm_apply, Fin.sum_univ_three, hz0, hz2]))).trans
    (set_example24AdjointFlat 6), ?_⟩
  let B := extendArr example24Arr ![0, 1] 0
  have hB_lin : ∀ k : Fin 4, (B k).1 ≠ 0 := fun k ↦ by
    cases k using Fin.lastCases with
    | last =>
      dsimp only [B]; rw [extendArr_last, hypPair_def, ne_eq, dotForm_eq_zero_iff]; simp
    | cast i =>
      dsimp only [B]; rw [extendArr_castSucc]
      fin_cases i <;> simp [example24Arr_def, hypPair_def, dotForm_eq_zero_iff]
  have hB : ¬ hasAmbientHyperplane B := by
    rw [hasAmbientHyperplane_def]; rintro ⟨k, hk⟩; exact hB_lin k (by rw [hk, Prod.fst_zero])
  have hcp_B : charPolyExt B = Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
    rw [charPolyExt_of_not_hasAmbientHyperplane hB,
      charPolyAffine_eq_castSucc_of_degenerate B
        (Or.inr ⟨2, by dsimp only [B]; rw [extendArr_last, extendArr_castSucc, example24Arr_two]⟩),
      show B ∘ Fin.castSucc = example24Arr from funext fun i ↦ extendArr_castSucc _ _ _ i,
      ← charPolyExt_of_not_hasAmbientHyperplane not_hasAmbientHyperplane_example24Arr,
      charPolyExt_example24Arr]
  have hzeros_B : zeroFlats B = {![0, 0], ![1, 0]} := by
    ext p; rw [mem_zeroFlats_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun hp ↦ mem_affineFlatFinset_extendArr_of_mem
      (mem_zeroFlats_iff.mp (by rw [zeroFlats_example24Arr]; simp [hp]))⟩
    obtain ⟨_, S, _, hSp⟩ := mem_affineFlatFinset_iff.mp hp
    let S' : Finset (Fin 3) := S.biUnion fun k ↦ Fin.lastCases {2} (fun i ↦ {i}) k
    have hp' : p ∈ zeroFlats example24Arr := mem_zeroFlats_iff.mpr
      (mem_affineFlatFinset_iff.mpr ⟨⟨p, rfl⟩, S', fun i _ ↦ by
        fin_cases i <;> simp [example24Arr_def, hypPair_def, dotForm_eq_zero_iff], by
          ext x; rw [← hSp]; simp only [S', Finset.mem_biUnion, Set.mem_iInter]
          refine ⟨fun h k hk ↦ ?_, fun h j ⟨k, hk, hkj⟩ ↦ ?_⟩
          · cases k using Fin.lastCases with
            | last =>
              dsimp only [B]; rw [extendArr_last, ← example24Arr_two]
              exact h 2 ⟨Fin.last 3, hk, by
                rw [Fin.lastCases_last]; exact Finset.mem_singleton_self 2⟩
            | cast i =>
              dsimp only [B]; rw [extendArr_castSucc]
              exact h i ⟨i.castSucc, hk, by
                rw [Fin.lastCases_castSucc]; exact Finset.mem_singleton_self i⟩
          · cases k using Fin.lastCases with
            | last =>
              rw [Fin.lastCases_last, Finset.mem_singleton] at hkj; rw [hkj]
              have h3 := h (Fin.last 3) hk
              dsimp only [B] at h3; rw [extendArr_last, ← example24Arr_two] at h3; exact h3
            | cast i =>
              rw [Fin.lastCases_castSucc, Finset.mem_singleton] at hkj; rw [hkj]
              have hi := h i.castSucc hk
              dsimp only [B] at hi; rw [extendArr_castSucc] at hi; exact hi⟩)
    rwa [zeroFlats_example24Arr, Finset.mem_insert, Finset.mem_singleton] at hp'
  rw [whitneyPoly_two_dim_eq hB, hcp_B, hzeros_B, Finset.card_pair (by simp),
    lines_eq_image_flatOfHyperplane B hB_lin]
  let L0 := flatOfHyperplane B 0 (hB_lin 0)
  let L1 := flatOfHyperplane B 1 (hB_lin 1)
  let L2 := flatOfHyperplane B 2 (hB_lin 2)
  have himg : (Finset.univ.image fun k : Fin 4 ↦ flatOfHyperplane B k (hB_lin k)) =
      {L0, L1, L2} := by
    ext X; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩; cases k using Fin.lastCases with
      | last =>
        exact Or.inr (Or.inr (AffineFlat.ext (by
          rw [set_flatOfHyperplane, set_flatOfHyperplane]
          change affineHyperplaneSet (extendArr example24Arr ![0, 1] 0 (Fin.last 3)) =
            affineHyperplaneSet (extendArr example24Arr ![0, 1] 0 (Fin.castSucc 2))
          rw [extendArr_last, extendArr_castSucc, example24Arr_two])))
      | cast i =>
        fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hne : ∀ {i j : Fin 4} (hi : (B i).1 ≠ 0) (hj : (B j).1 ≠ 0) (x : Fin 2 → ℝ),
      x ∈ affineHyperplaneSet (B i) → x ∉ affineHyperplaneSet (B j) →
      flatOfHyperplane B i hi ≠ flatOfHyperplane B j hj := fun {i j} hi hj x hxi hxj h ↦
    hxj (by rw [← set_flatOfHyperplane B j hj, ← h, set_flatOfHyperplane]; exact hxi)
  have h01 : L0 ≠ L1 := hne _ _ ![0, 0]
    (by
      rw [show (0 : Fin 4) = Fin.castSucc 0 from rfl]; dsimp only [B]
      rw [extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_zero]; rfl)
    (by
      rw [show (1 : Fin 4) = Fin.castSucc 1 from rfl]; dsimp only [B]
      rw [extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_one]; norm_num)
  have h02 : L0 ≠ L2 := hne _ _ ![0, 1]
    (by
      rw [show (0 : Fin 4) = Fin.castSucc 0 from rfl]; dsimp only [B]
      rw [extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_zero]; rfl)
    (by
      rw [show (2 : Fin 4) = Fin.castSucc 2 from rfl]; dsimp only [B]
      rw [extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_two]; norm_num)
  have h12 : L1 ≠ L2 := hne _ _ ![1, 1]
    (by
      rw [show (1 : Fin 4) = Fin.castSucc 1 from rfl]; dsimp only [B]
      rw [extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_one]; rfl)
    (by
      rw [show (2 : Fin 4) = Fin.castSucc 2 from rfl]; dsimp only [B]
      rw [extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_two]; norm_num)
  rw [himg, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  have hf0 : (({![0, 0], ![1, 0]} : Finset (Fin 2 → ℝ)).filter fun p ↦ p ∈ L0.set) =
      {![0, 0]} := by
    ext p; rw [set_flatOfHyperplane, show (0 : Fin 4) = Fin.castSucc 0 from rfl]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, B, extendArr_castSucc,
      mem_affineHyperplaneSet_example24Arr_zero]
    constructor
    · rintro ⟨(rfl | rfl), h⟩
      · rfl
      · norm_num at h
    · rintro rfl; simp
  have hf1 : (({![0, 0], ![1, 0]} : Finset (Fin 2 → ℝ)).filter fun p ↦ p ∈ L1.set) =
      {![1, 0]} := by
    ext p; rw [set_flatOfHyperplane, show (1 : Fin 4) = Fin.castSucc 1 from rfl]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, B, extendArr_castSucc,
      mem_affineHyperplaneSet_example24Arr_one]
    constructor
    · rintro ⟨(rfl | rfl), h⟩
      · norm_num at h
      · rfl
    · rintro rfl; simp
  have hf2 : (({![0, 0], ![1, 0]} : Finset (Fin 2 → ℝ)).filter fun p ↦ p ∈ L2.set) =
      {![0, 0], ![1, 0]} := by
    ext p; rw [set_flatOfHyperplane, show (2 : Fin 4) = Fin.castSucc 2 from rfl]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, B, extendArr_castSucc,
      mem_affineHyperplaneSet_example24Arr_two]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro (rfl | rfl) <;> simp
  rw [hf0, hf1, hf2, Finset.card_singleton, Finset.card_singleton, Finset.card_pair (by simp),
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
  norm_num; ring

private lemma whitneyPoly_example24_eval
    (α : Fin 2 → ℝ) (a : ℝ) (hα : α ≠ 0) (c : Fin 3 → Option (Fin 2 → ℝ))
    (hc : ∀ (i : Fin 3) (x : Fin 2 → ℝ),
      x ∈ affineHyperplaneSet (hypPair α a) ∧ x ∈ affineHyperplaneSet (example24Arr i) ↔
        c i = some x)
    (ptsNew pts f0 f1 f2 f3 : Finset (Fin 2 → ℝ)) (nNew nPts n0 n1 n2 n3 : ℕ)
    (hptsNew : ∀ p, p ∈ ptsNew ↔ ∃ i, c i = some p)
    (hpts : pts = ({![0, 0], ![1, 0]} : Finset (Fin 2 → ℝ)) ∪ ptsNew)
    (hsub : (∀ p ∈ f0, p ∈ pts ∧ p 0 = 0) ∧ (∀ p ∈ f1, p ∈ pts ∧ p 0 = 1) ∧
      (∀ p ∈ f2, p ∈ pts ∧ p 1 = 0) ∧ (∀ p ∈ f3, p ∈ pts ∧ dotForm α p = a))
    (hsup : (∀ p ∈ pts, p 0 = 0 → p ∈ f0) ∧ (∀ p ∈ pts, p 0 = 1 → p ∈ f1) ∧
      (∀ p ∈ pts, p 1 = 0 → p ∈ f2) ∧ (∀ p ∈ pts, dotForm α p = a → p ∈ f3))
    (hcNew : ptsNew.card = nNew) (hcPts : pts.card = nPts)
    (hc0 : f0.card = n0) (hc1 : f1.card = n1) (hc2 : f2.card = n2) (hc3 : f3.card = n3) :
    whitneyPoly (extendArr example24Arr α a) =
      MvPolynomial.C (nPts : ℤ) * MvPolynomial.X 0 ^ 2 +
        4 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.C (n0 + n1 + n2 + n3 : ℤ) * MvPolynomial.X 0 +
        MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 1 + MvPolynomial.C (2 + (nNew : ℤ)) := by
  classical
  let B := extendArr example24Arr α a
  have hB_last : B (Fin.last 3) = hypPair α a := extendArr_last _ _ _
  have hB_cast : ∀ i : Fin 3, B i.castSucc = example24Arr i := fun i ↦ extendArr_castSucc _ _ _ i
  have hB_lin : ∀ k : Fin 4, (B k).1 ≠ 0 := fun k ↦ by
    cases k using Fin.lastCases with
    | last => rw [hB_last, hypPair_def, ne_eq, dotForm_eq_zero_iff]; exact hα
    | cast i =>
      rw [hB_cast i]; fin_cases i <;> simp [example24Arr_def, hypPair_def, dotForm_eq_zero_iff]
  have hB : ¬ hasAmbientHyperplane B := by
    rw [hasAmbientHyperplane_def]; rintro ⟨k, hk⟩; exact hB_lin k (by rw [hk, Prod.fst_zero])
  let H3 := flatOfHyperplane B (Fin.last 3) (hB_lin (Fin.last 3))
  have hdimH3 : finrank ℝ (dirSubspace H3) = 1 := by
    have h := finrank_dirSubspace_flatOfHyperplane B (Fin.last 3) (hB_lin (Fin.last 3))
    rw [Module.finrank_fin_fun] at h; dsimp only [H3]; omega
  have hnot_sub : ∀ i : Fin 3,
      ¬ affineHyperplaneSet (hypPair α a) ⊆ affineHyperplaneSet (example24Arr i) := by
    intro i hsub
    have hnt : Nontrivial ↥(dirSubspace H3) := Module.nontrivial_of_finrank_eq_succ hdimH3
    obtain ⟨v, hv⟩ := exists_ne (0 : ↥(dirSubspace H3))
    have hp0_H : basePoint H3 ∈ affineHyperplaneSet (hypPair α a) := by
      rw [← hB_last, ← set_flatOfHyperplane B (Fin.last 3) (hB_lin (Fin.last 3))]
      exact basePoint_mem H3
    have hp1_H : basePoint H3 + v.1 ∈ affineHyperplaneSet (hypPair α a) := by
      rw [← hB_last, ← set_flatOfHyperplane B (Fin.last 3) (hB_lin (Fin.last 3))]
      exact (mem_affineFlat_set_iff_add_dirSubspace H3).mpr ⟨v, rfl⟩
    have h1 := (hc i _).mp ⟨hp0_H, hsub hp0_H⟩
    have h2 := (hc i _).mp ⟨hp1_H, hsub hp1_H⟩
    have heq := Option.some.inj (h1.symm.trans h2)
    have hv0 : v.1 = 0 := (add_left_cancel ((add_zero (basePoint H3)).trans heq)).symm
    exact hv (Subtype.ext hv0)
  have hneq : ∀ i : Fin 3,
      affineHyperplaneSet (example24Arr i) ≠ affineHyperplaneSet (hypPair α a) :=
    fun i h ↦ hnot_sub i (h ▸ Set.Subset.rfl)
  have hinj : Function.Injective fun k : Fin 4 ↦ flatOfHyperplane B k (hB_lin k) := by
    intro i j h; have hs := congrArg AffineFlat.set h
    rw [set_flatOfHyperplane, set_flatOfHyperplane] at hs
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · rename_i j; exfalso; rw [hB_last, hB_cast j] at hs; exact hneq j hs.symm
    · rename_i i; exfalso; rw [hB_last, hB_cast i] at hs; exact hneq i hs
    · rename_i i j; congr 1; rw [hB_cast i, hB_cast j] at hs
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => rfl
      | 0, 1 =>
        exact absurd (mem_affineHyperplaneSet_example24Arr_one.mp
          ((Set.ext_iff.mp hs ![0, 0]).mp (mem_affineHyperplaneSet_example24Arr_zero.mpr rfl)))
          (by norm_num)
      | 0, 2 =>
        exact absurd (mem_affineHyperplaneSet_example24Arr_two.mp
          ((Set.ext_iff.mp hs ![0, 1]).mp (mem_affineHyperplaneSet_example24Arr_zero.mpr rfl)))
          (by norm_num)
      | 1, 0 =>
        exact absurd (mem_affineHyperplaneSet_example24Arr_one.mp
          ((Set.ext_iff.mp hs ![0, 0]).mpr (mem_affineHyperplaneSet_example24Arr_zero.mpr rfl)))
          (by norm_num)
      | 1, 2 =>
        exact absurd (mem_affineHyperplaneSet_example24Arr_two.mp
          ((Set.ext_iff.mp hs ![1, 1]).mp (mem_affineHyperplaneSet_example24Arr_one.mpr rfl)))
          (by norm_num)
      | 2, 0 =>
        exact absurd (mem_affineHyperplaneSet_example24Arr_two.mp
          ((Set.ext_iff.mp hs ![0, 1]).mpr (mem_affineHyperplaneSet_example24Arr_zero.mpr rfl)))
          (by norm_num)
      | 2, 1 =>
        exact absurd (mem_affineHyperplaneSet_example24Arr_two.mp
          ((Set.ext_iff.mp hs ![1, 1]).mpr (mem_affineHyperplaneSet_example24Arr_one.mpr rfl)))
          (by norm_num)
  have hR_card : Fintype.card (AffineFlat (arrRestrict B H3)) = ptsNew.card + 1 := by
    have h := card_directRestrictHyp_example24Arr_of_option α a hα c
      (fun i ↦ ⟨fun hsub ↦ False.elim (hnot_sub i hsub), fun _ ↦ hc i⟩) ptsNew hptsNew
    have hH3_eq : H3 = hypFlatInExtendArr example24Arr α a hα := AffineFlat.ext (by
      dsimp only [H3]; rw [set_flatOfHyperplane, hB_last, set_hypFlatInExtendArr])
    have heq_card : Fintype.card (AffineFlat (arrRestrict B H3)) =
        Fintype.card (AffineFlat (arrRestrictHyp example24Arr α a hα)) := by
      have hgen : ∀ (X : AffineFlat B) (hX : X = hypFlatInExtendArr example24Arr α a hα)
          [Fintype (AffineFlat (arrRestrict B X))],
          Fintype.card (AffineFlat (arrRestrict B X)) =
            Fintype.card (AffineFlat (arrRestrictHyp example24Arr α a hα)) := by
        rintro X rfl _
        exact Fintype.card_congr (affineFlatOrderIsoOfAffineEquiv (LinearEquiv.refl ℝ _)
          (Equiv.refl _) 0 (fun j ↦ by rw [arrRestrictHyp_apply]; rfl)
          (fun j w ↦ by rw [arrRestrictHyp_apply]; dsimp only [B]; simp)).toEquiv
      exact hgen H3 hH3_eq
    exact heq_card.trans
      ((Fintype.card_congr
        (affineFlatDirectToRestrictHypOrderIso example24Arr α a hα).toEquiv).symm.trans h)
  have hcp_B : charPolyExt B =
      Polynomial.X ^ 2 - 4 * Polynomial.X + Polynomial.C (2 + (ptsNew.card : ℤ)) := by
    rw [charPolyExt_of_not_hasAmbientHyperplane hB,
      charPolyAffine_eq_sub_restrict B (hB_lin (Fin.last 3))
        (fun i heq ↦ hneq i (by rw [← hB_cast i, ← hB_last]; exact heq)),
      show B ∘ Fin.castSucc = example24Arr from funext hB_cast,
      ← charPolyExt_of_not_hasAmbientHyperplane not_hasAmbientHyperplane_example24Arr,
      charPolyExt_example24Arr,
      ← charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict B H3),
      charPolyExt_of_finrank_one hdimH3 (not_hasAmbientHyperplane_arrRestrict B H3), hR_card]
    push_cast; simp only [map_add, map_sub, map_one, Polynomial.C_ofNat]; ring
  have hzeros_B : zeroFlats B = pts := by
    ext p; rw [mem_zeroFlats_iff, hpts]
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨_, S, _, hSp⟩ := mem_affineFlatFinset_iff.mp hp
      by_cases hlast : Fin.last 3 ∈ S
      · have hpH : p ∈ affineHyperplaneSet (hypPair α a) := by
          have hm : p ∈ ⋂ k ∈ S, affineHyperplaneSet (B k) := hSp.symm ▸ Set.mem_singleton p
          rw [← hB_last]; exact Set.mem_iInter₂.mp hm (Fin.last 3) hlast
        have hex : ∃ i : Fin 3, i.castSucc ∈ S := by
          by_contra hall; push Not at hall
          have hS_sub : S ⊆ {Fin.last 3} := fun k hk ↦ by
            cases k using Fin.lastCases with
            | last => exact Finset.mem_singleton_self _
            | cast i => exact absurd hk (hall i)
          have hH_sub : affineHyperplaneSet (hypPair α a) ⊆ ({p} : Set _) := fun x hx ↦ by
            rw [← hSp]; refine Set.mem_iInter₂.mpr fun k hk ↦ ?_
            rw [Finset.mem_singleton.mp (hS_sub hk), hB_last]; exact hx
          have h1 : affineFlatDim H3 = 0 := by
            rw [affineFlatDim_def]
            have hle := Submodule.finrank_mono (vectorSpan_mono ℝ
              (show H3.set ⊆ ({p} : Set _) by rw [set_flatOfHyperplane, hB_last]; exact hH_sub))
            rw [vectorSpan_singleton, finrank_bot] at hle; omega
          rw [affineFlatDim_def, vectorSpan_eq_dirSubspace, hdimH3] at h1
          contradiction
        obtain ⟨i, hiS⟩ := hex
        have hpi : p ∈ affineHyperplaneSet (example24Arr i) := by
          have hm : p ∈ ⋂ k ∈ S, affineHyperplaneSet (B k) := hSp.symm ▸ Set.mem_singleton p
          rw [← hB_cast i]; exact Set.mem_iInter₂.mp hm i.castSucc hiS
        rw [Finset.mem_union]; right
        exact (hptsNew p).mpr ⟨i, (hc i p).mp ⟨hpH, hpi⟩⟩
      · let S' : Finset (Fin 3) := S.preimage Fin.castSucc (Fin.castSucc_injective 3).injOn
        have hp0 : p ∈ zeroFlats example24Arr := mem_zeroFlats_iff.mpr
          (mem_affineFlatFinset_iff.mpr ⟨⟨p, rfl⟩, S', fun i _ ↦ by
            fin_cases i <;> simp [example24Arr_def, hypPair_def, dotForm_eq_zero_iff], by
              ext x; rw [← hSp]; simp only [S', Finset.mem_preimage, Set.mem_iInter]
              refine ⟨fun h k hk ↦ ?_, fun h i hi ↦ by rw [← hB_cast i]; exact h i.castSucc hi⟩
              cases k using Fin.lastCases with
              | last => exact absurd hk hlast
              | cast i => rw [hB_cast i]; exact h i hk⟩)
        rw [zeroFlats_example24Arr] at hp0; exact Finset.mem_union_left _ hp0
    · rcases Finset.mem_union.mp hp with hp0 | hp1
      · exact mem_affineFlatFinset_extendArr_of_mem
          (mem_zeroFlats_iff.mp (by rw [zeroFlats_example24Arr]; exact hp0))
      · obtain ⟨i, hpi⟩ := (hptsNew p).mp hp1
        refine mem_affineFlatFinset_iff.mpr ⟨⟨p, rfl⟩, {i.castSucc, Fin.last 3}, fun k hk ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hk with rfl | hk'
          exacts [hB_lin i.castSucc, (Finset.mem_singleton.mp hk') ▸ hB_lin (Fin.last 3)]
        · ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter,
            Set.mem_singleton_iff]
          refine ⟨fun h ↦ Option.some.inj (((hc i x).mp
            ⟨hB_last ▸ h (Fin.last 3) (Or.inr rfl),
             hB_cast i ▸ h i.castSucc (Or.inl rfl)⟩).symm.trans hpi), fun hx k hk ↦ ?_⟩
          subst hx; rcases hk with rfl | rfl
          exacts [hB_cast i ▸ ((hc i x).mpr hpi).2, hB_last ▸ ((hc i x).mpr hpi).1]
  have hc0' : (pts.filter fun p ↦ p ∈ (flatOfHyperplane B 0 (hB_lin 0)).set).card = n0 := by
    rw [← hc0]; congr 1; ext p
    rw [Finset.mem_filter, set_flatOfHyperplane, show (0 : Fin 4) = Fin.castSucc 0 from rfl]
    simp only [B, extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_zero]
    exact ⟨fun ⟨hp, hp0⟩ ↦ hsup.1 p hp hp0, fun hp ↦ hsub.1 p hp⟩
  have hc1' : (pts.filter fun p ↦ p ∈ (flatOfHyperplane B 1 (hB_lin 1)).set).card = n1 := by
    rw [← hc1]; congr 1; ext p
    rw [Finset.mem_filter, set_flatOfHyperplane, show (1 : Fin 4) = Fin.castSucc 1 from rfl]
    simp only [B, extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_one]
    exact ⟨fun ⟨hp, hp0⟩ ↦ hsup.2.1 p hp hp0, fun hp ↦ hsub.2.1 p hp⟩
  have hc2' : (pts.filter fun p ↦ p ∈ (flatOfHyperplane B 2 (hB_lin 2)).set).card = n2 := by
    rw [← hc2]; congr 1; ext p
    rw [Finset.mem_filter, set_flatOfHyperplane, show (2 : Fin 4) = Fin.castSucc 2 from rfl]
    simp only [B, extendArr_castSucc, mem_affineHyperplaneSet_example24Arr_two]
    exact ⟨fun ⟨hp, hp1⟩ ↦ hsup.2.2.1 p hp hp1, fun hp ↦ hsub.2.2.1 p hp⟩
  have hc3' : (pts.filter fun p ↦ p ∈ (flatOfHyperplane B 3 (hB_lin 3)).set).card = n3 := by
    rw [← hc3]; congr 1; ext p
    rw [Finset.mem_filter, set_flatOfHyperplane, show (3 : Fin 4) = Fin.last 3 from rfl]
    simp only [B, extendArr_last, mem_affineHyperplaneSet_hypPair, ← dotForm_apply]
    exact ⟨fun ⟨hp, hpd⟩ ↦ hsup.2.2.2 p hp hpd, fun hp ↦ hsub.2.2.2 p hp⟩
  rw [whitneyPoly_two_dim_eq hB, lines_eq_image_flatOfHyperplane B hB_lin,
    Finset.sum_image hinj.injOn, hcp_B, hzeros_B]
  rw [Fin.sum_univ_four, hc0', hc1', hc2', hc3', hcNew, hcPts,
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [map_add]; norm_num; ring

private lemma inter_hypPair_01_iff (a : ℝ) (ha : a ≠ 0) (i : Fin 3) (x : Fin 2 → ℝ) :
    x ∈ affineHyperplaneSet (hypPair ![0, 1] a) ∧ x ∈ affineHyperplaneSet (example24Arr i) ↔
      ![some ![0, a], some ![1, a], none] i = some x := by
  match i with
  | 0 =>
    rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]
    exact ⟨fun ⟨h2, h1⟩ ↦ congrArg some (by
      ext j; match j with | 0 => exact h1.symm | 1 => exact h2.symm),
      fun h ↦ by rw [← Option.some.inj h]; simp⟩
  | 1 =>
    rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_one]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]
    exact ⟨fun ⟨h2, h1⟩ ↦ congrArg some (by
      ext j; match j with | 0 => exact h1.symm | 1 => exact h2.symm),
      fun h ↦ by rw [← Option.some.inj h]; simp⟩
  | 2 =>
    rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_two]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]
    exact ⟨fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) ha, fun h ↦ by cases h⟩

/-- **Example 2.4, Class 3 (`X = H_{\tilde{u}_1}`, line 409)**: for `(α, a) = ((0, 1), 1)`
(`H_4 : x_2 = 1`), `X_{(0, 1, 1)} = H_{\tilde{u}_1}` and
`w(A + H_{(0, 1), 1}; s, t) = 4 s^2 + 4 s t - 8 s + t^2 - 4 t + 4`. -/
theorem whitneyPoly_example24_class2 :
    (stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![0, 1] 1)).set =
      example24AdjointFlatSet 1 ∧
    whitneyPoly (extendArr example24Arr ![0, 1] 1) =
      4 * MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        8 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 1 + 4 := by
  classical
  refine ⟨(congrArg AffineFlat.set (stratumFlat_example24Arr_eq_of_mask (i := 1) fun r ↦ by
    fin_cases r <;>
      simp [adjVec24_zero, adjVec24_one, adjVec24_two, adjVec24_three, adjMask24_apply,
        dotForm_apply, Fin.sum_univ_three])).trans (set_example24AdjointFlat 1), ?_⟩
  rw [whitneyPoly_example24_eval ![0, 1] 1 (fun h ↦ by simpa using congrFun h 1)
    ![some ![0, 1], some ![1, 1], none] (inter_hypPair_01_iff 1 one_ne_zero)
    {![0, 1], ![1, 1]} {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
    {![0, 0], ![0, 1]} {![1, 0], ![1, 1]} {![0, 0], ![1, 0]} {![0, 1], ![1, 1]} 2 4 2 2 2 2
    (by intro p; simp [Fin.exists_fin_succ, eq_comm]) (by ext p; simp; tauto)
    (by simp [dotForm_apply])
    (by simp [or_imp, forall_and, dotForm_apply])
    (Finset.card_pair (by simp))
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_pair (by simp)])
    (Finset.card_pair (by simp)) (Finset.card_pair (by simp))
    (Finset.card_pair (by simp)) (Finset.card_pair (by simp))]
  simp only [Nat.cast_ofNat, map_add, map_ofNat]; norm_num

/-- **Example 2.4, Class 4 (`X = H_{\tilde{u}_2}`, line 410)**: for `(α, a) = ((1, 0), 2)`
(`H_4 : x_1 = 2`), `X_{(1, 0, 2)} = H_{\tilde{u}_2}` and
`w(A + H_{(1, 0), 2}; s, t) = 3 s^2 + 4 s t - 6 s + t^2 - 4 t + 3`. -/
theorem whitneyPoly_example24_class3 :
    (stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 0] 2)).set =
      example24AdjointFlatSet 2 ∧
    whitneyPoly (extendArr example24Arr ![1, 0] 2) =
      3 * MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        6 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 1 + 3 := by
  classical
  refine ⟨(congrArg AffineFlat.set (stratumFlat_example24Arr_eq_of_mask (i := 2) fun r ↦ by
    fin_cases r <;>
      simp [adjVec24_zero, adjVec24_one, adjVec24_two, adjVec24_three, adjMask24_apply,
        dotForm_apply, Fin.sum_univ_three]; norm_num)).trans (set_example24AdjointFlat 2), ?_⟩
  rw [whitneyPoly_example24_eval ![1, 0] 2 (fun h ↦ by simpa using congrFun h 0)
    ![none, none, some ![2, 0]]
    (fun i x ↦ by
      match i with
      | 0 =>
        rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_zero]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]
        exact ⟨fun ⟨h1, h2⟩ ↦ absurd (h2.symm.trans h1) (by norm_num), fun h ↦ by cases h⟩
      | 1 =>
        rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_one]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]
        exact ⟨fun ⟨h1, h2⟩ ↦ absurd (h2.symm.trans h1) (by norm_num), fun h ↦ by cases h⟩
      | 2 =>
        rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_two]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]
        exact ⟨fun ⟨h1, h2⟩ ↦ congrArg some (by
          ext j; match j with | 0 => exact h1.symm | 1 => exact h2.symm),
          fun h ↦ by rw [← Option.some.inj h]; simp⟩)
    {![2, 0]} {![0, 0], ![1, 0], ![2, 0]}
    {![0, 0]} {![1, 0]} {![0, 0], ![1, 0], ![2, 0]} {![2, 0]} 1 3 1 1 3 1
    (by intro p; simp [Fin.exists_fin_succ, eq_comm]) (by ext p; simp)
    (by simp [dotForm_apply])
    (by simp [or_imp, forall_and, dotForm_apply])
    (Finset.card_singleton _)
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)])
    (Finset.card_singleton _) (Finset.card_singleton _)
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)])
    (Finset.card_singleton _)]
  simp only [Nat.cast_ofNat, map_add, map_ofNat]; norm_num

private lemma inter_hypPair_11_iff (a : ℝ) (i : Fin 3) (x : Fin 2 → ℝ) :
    x ∈ affineHyperplaneSet (hypPair ![1, 1] a) ∧ x ∈ affineHyperplaneSet (example24Arr i) ↔
      ![some ![0, a], some ![1, a - 1], some ![a, 0]] i = some x := by
  match i with
  | 0 =>
    rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    refine ⟨fun ⟨h1, h2⟩ ↦ congrArg some (by
      ext j; match j with | 0 => exact h2.symm | 1 => simp; linarith),
      fun h ↦ by rw [← Option.some.inj h]; simp⟩
  | 1 =>
    rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_one]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    refine ⟨fun ⟨h1, h2⟩ ↦ congrArg some (by
      ext j; match j with | 0 => exact h2.symm | 1 => simp; linarith),
      fun h ↦ by rw [← Option.some.inj h]; simp⟩
  | 2 =>
    rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_two]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    refine ⟨fun ⟨h1, h2⟩ ↦ congrArg some (by
      ext j; match j with | 0 => simp; linarith | 1 => exact h2.symm),
      fun h ↦ by rw [← Option.some.inj h]; simp⟩

/-- **Example 2.4, Class 5a (`X = H_{\tilde{v}_1}`, line 411)**: for `(α, a) = ((1, 1), 0)`
(`H_4 : x_1 + x_2 = 0`), `X_{(1, 1, 0)} = H_{\tilde{v}_1}` and
`w(A + H_{(1, 1), 0}; s, t) = 3 s^2 + 4 s t - 7 s + t^2 - 4 t + 4`. -/
theorem whitneyPoly_example24_class4_v1 :
    (stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 0)).set =
      example24AdjointFlatSet 3 ∧
    whitneyPoly (extendArr example24Arr ![1, 1] 0) =
      3 * MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        7 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 1 + 4 := by
  classical
  refine ⟨(congrArg AffineFlat.set (stratumFlat_example24Arr_eq_of_mask (i := 3) fun r ↦ by
    fin_cases r <;>
      simp [adjVec24_zero, adjVec24_one, adjVec24_two, adjVec24_three, adjMask24_apply,
        dotForm_apply, Fin.sum_univ_three])).trans (set_example24AdjointFlat 3), ?_⟩
  rw [whitneyPoly_example24_eval ![1, 1] 0 (fun h ↦ by simpa using congrFun h 0)
    ![some ![0, 0], some ![1, -1], some ![0, 0]]
    (fun i x ↦ by simpa [show (0 : ℝ) - 1 = -1 by norm_num] using inter_hypPair_11_iff 0 i x)
    {![0, 0], ![1, -1]} {![0, 0], ![1, 0], ![1, -1]}
    {![0, 0]} {![1, 0], ![1, -1]} {![0, 0], ![1, 0]} {![0, 0], ![1, -1]} 2 3 1 2 2 2
    (by intro p; simp [Fin.exists_fin_succ, eq_comm]; tauto) (by ext p; simp)
    (by simp [dotForm_apply])
    (by simp [or_imp, forall_and, dotForm_apply])
    (Finset.card_pair (by simp))
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)])
    (Finset.card_singleton _) (Finset.card_pair (by simp))
    (Finset.card_pair (by simp)) (Finset.card_pair (by simp))]
  simp only [Nat.cast_ofNat, map_add, map_ofNat]; norm_num

/-- **Example 2.4, Class 5b (`X = H_{\tilde{v}_2}`, line 411)**: for `(α, a) = ((1, 1), 1)`
(`H_4 : x_1 + x_2 = 1`), `X_{(1, 1, 1)} = H_{\tilde{v}_2}` and
`w(A + H_{(1, 1), 1}; s, t) = 3 s^2 + 4 s t - 7 s + t^2 - 4 t + 4`. -/
theorem whitneyPoly_example24_class4_v2 :
    (stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 1)).set =
      example24AdjointFlatSet 4 ∧
    whitneyPoly (extendArr example24Arr ![1, 1] 1) =
      3 * MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        7 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 1 + 4 := by
  classical
  refine ⟨(congrArg AffineFlat.set (stratumFlat_example24Arr_eq_of_mask (i := 4) fun r ↦ by
    fin_cases r <;>
      simp [adjVec24_zero, adjVec24_one, adjVec24_two, adjVec24_three, adjMask24_apply,
        dotForm_apply, Fin.sum_univ_three])).trans (set_example24AdjointFlat 4), ?_⟩
  rw [whitneyPoly_example24_eval ![1, 1] 1 (fun h ↦ by simpa using congrFun h 0)
    ![some ![0, 1], some ![1, 0], some ![1, 0]]
    (fun i x ↦ by simpa using inter_hypPair_11_iff 1 i x)
    {![0, 1], ![1, 0]} {![0, 0], ![1, 0], ![0, 1]}
    {![0, 0], ![0, 1]} {![1, 0]} {![0, 0], ![1, 0]} {![1, 0], ![0, 1]} 2 3 2 1 2 2
    (by intro p; simp [Fin.exists_fin_succ, eq_comm]) (by ext p; simp; tauto)
    (by simp [dotForm_apply])
    (by simp [or_imp, forall_and, dotForm_apply])
    (Finset.card_pair (by simp))
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)])
    (Finset.card_pair (by simp)) (Finset.card_singleton _)
    (Finset.card_pair (by simp)) (Finset.card_pair (by simp))]
  simp only [Nat.cast_ofNat, map_add, map_ofNat]; norm_num

/-- **Example 2.4, Class 6 (`X = ℝ^3 ∈ L_3(Ã)`, line 412)**: for `(α, a) = ((1, 1), 2)`
(`H_4 : x_1 + x_2 = 2`), `X_{(1, 1, 2)} = ℝ^3` and
`w(A + H_{(1, 1), 2}; s, t) = 5 s^2 + 4 s t - 10 s + t^2 - 4 t + 5`. -/
theorem whitneyPoly_example24_class5 :
    stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 2) = ⊥ ∧
    whitneyPoly (extendArr example24Arr ![1, 1] 2) =
      5 * MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 -
        10 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 1 + 5 := by
  classical
  have hstr : stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 2) = ⊥ :=
    (stratumFlat_example24Arr_eq_of_mask (i := 0) fun r ↦ by
      fin_cases r <;>
        simp [adjVec24_zero, adjVec24_one, adjVec24_two, adjVec24_three, adjMask24_apply,
          dotForm_apply, Fin.sum_univ_three]; norm_num).trans
      (AffineFlat.ext (by
        rw [set_example24AdjointFlat, AffineFlat.set_bot]
        ext y; simp [example24AdjointFlatSet_def, adjMask24_apply]))
  refine ⟨hstr, ?_⟩
  rw [whitneyPoly_example24_eval ![1, 1] 2 (fun h ↦ by simpa using congrFun h 0)
    ![some ![0, 2], some ![1, 1], some ![2, 0]]
    (fun i x ↦ by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using inter_hypPair_11_iff 2 i x)
    {![0, 2], ![1, 1], ![2, 0]} {![0, 0], ![1, 0], ![0, 2], ![1, 1], ![2, 0]}
    {![0, 0], ![0, 2]} {![1, 0], ![1, 1]} {![0, 0], ![1, 0], ![2, 0]} {![0, 2], ![1, 1], ![2, 0]}
    3 5 2 2 3 3
    (by intro p; simp [Fin.exists_fin_succ, eq_comm]) (by ext p; simp; tauto)
    (by simp [dotForm_apply]; norm_num)
    (by simp [or_imp, forall_and, dotForm_apply])
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)])
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)])
    (Finset.card_pair (by simp)) (Finset.card_pair (by simp))
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)])
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)])]
  simp only [Nat.cast_ofNat, map_add, map_ofNat]; norm_num

end Example24WhitneyPoly

/-! ### 4. Counterexample to unrepaired Corollary 6.1 and non-vacuity -/

section CounterexampleCorollary61

/-- Classical decidability predicate for hyperplanes not containing `x_2 = 0`. -/
noncomputable local instance instDecidablePredHyp01_0 :
    DecidablePred (fun k : Fin 4 ↦
      ¬ (hypFlatInExtendArr example24Arr ![0, 1] 0
          (fun h ↦ by simpa using congrFun h 1)).set ⊆
        affineHyperplaneSet (extendArr example24Arr ![0, 1] 0 k)) := by
  classical exact Classical.decPred _

/-- Classical decidability predicate for hyperplanes not containing `x_1 + x_2 = 2`. -/
noncomputable local instance instDecidablePredHyp11_2 :
    DecidablePred (fun k : Fin 4 ↦
      ¬ (hypFlatInExtendArr example24Arr ![1, 1] 2
          (fun h ↦ by simpa using congrFun h 0)).set ⊆
        affineHyperplaneSet (extendArr example24Arr ![1, 1] 2 k)) := by
  classical exact Classical.decPred _

/-- Classical decidability predicate for hyperplanes not containing `x_1 + 2 x_2 = 5`. -/
noncomputable local instance instDecidablePredHyp12_5 :
    DecidablePred (fun k : Fin 4 ↦
      ¬ (hypFlatInExtendArr example24Arr ![1, 2] 5
          (fun h ↦ by simpa using congrFun h 0)).set ⊆
        affineHyperplaneSet (extendArr example24Arr ![1, 2] 5 k)) := by
  classical exact Classical.decPred _

/-- **Erratum Counterexample for Corollary 6.1** (`\label{contraction}`, lines 794–802):
on `example24Arr` (`{x_1 = 0, x_1 = 1, x_2 = 0}` in `ℝ^2`), taking `H : x_2 = 0`
(`(α, a) = (0, 1, 0)`) and `H' : x_1 + x_2 = 2` (`(α', a') = (1, 1, 2)`), we have
`X_{(0, 1, 0)} ⊆ X_{(1, 1, 2)}` in `L(Ã)`, yet `#L(A / H) = 3 ≠ 4 = #L(A / H')` and
`χ(A / H, t) ≠ χ(A / H', t)`. -/
theorem erratum_corollary_6_1_counterexample :
    stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 2) ≤
      stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![0, 1] 0) ∧
    Fintype.card (AffineFlat (arrRestrictHyp example24Arr ![0, 1] 0
      (fun h ↦ by simpa using congrFun h 1))) = 3 ∧
    Fintype.card (AffineFlat (arrRestrictHyp example24Arr ![1, 1] 2
      (fun h ↦ by simpa using congrFun h 0))) = 4 ∧
    charPolyExt (arrRestrictHyp example24Arr ![0, 1] 0
      (fun h ↦ by simpa using congrFun h 1)) ≠
    charPolyExt (arrRestrictHyp example24Arr ![1, 1] 2
      (fun h ↦ by simpa using congrFun h 0)) := by
  classical
  have hα : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have hα' : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hle_str : stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 2) ≤
      stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![0, 1] 0) := by
    rw [whitneyPoly_example24_class5.1]; exact bot_le
  have hcard_BH : Fintype.card (AffineFlat (directRestrictHyp example24Arr ![0, 1] 0 hα)) = 3 := by
    have h := card_directRestrictHyp_example24Arr_of_option ![0, 1] 0 hα
      ![some ![0, 0], some ![1, 0], none]
      (fun i ↦ match i with
        | 0 => ⟨fun hsub ↦ by
            have hm := hsub (show (![1, 0] : Fin 2 → ℝ) ∈ affineHyperplaneSet (hypPair ![0, 1] 0)
              by rw [mem_affineHyperplaneSet_hypPair]; simp [Fin.sum_univ_two])
            rw [mem_affineHyperplaneSet_example24Arr_zero] at hm; norm_num at hm,
          fun _ x ↦ by
            rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_zero]
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]
            exact ⟨fun ⟨h2, h1⟩ ↦ congrArg some (by
              ext j; match j with | 0 => exact h1.symm | 1 => exact h2.symm),
              fun hx ↦ by rw [← Option.some.inj hx]; simp⟩⟩
        | 1 => ⟨fun hsub ↦ by
            have hm := hsub (show (![0, 0] : Fin 2 → ℝ) ∈ affineHyperplaneSet (hypPair ![0, 1] 0)
              by rw [mem_affineHyperplaneSet_hypPair]; simp [Fin.sum_univ_two])
            rw [mem_affineHyperplaneSet_example24Arr_one] at hm; norm_num at hm,
          fun _ x ↦ by
            rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_example24Arr_one]
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]
            exact ⟨fun ⟨h2, h1⟩ ↦ congrArg some (by
              ext j; match j with | 0 => exact h1.symm | 1 => exact h2.symm),
              fun hx ↦ by rw [← Option.some.inj hx]; simp⟩⟩
        | 2 => ⟨fun _ ↦ rfl, fun hnot ↦ False.elim (hnot fun x hx ↦ by
            rw [mem_affineHyperplaneSet_hypPair] at hx
            rw [mem_affineHyperplaneSet_example24Arr_two]
            simpa [Fin.sum_univ_two] using hx)⟩)
      {![0, 0], ![1, 0]} (by intro p; simp [Fin.exists_fin_succ, eq_comm])
    rwa [Finset.card_pair (by simp)] at h
  have hcard_BH' :
      Fintype.card (AffineFlat (directRestrictHyp example24Arr ![1, 1] 2 hα')) = 4 := by
    have hnot' : ∀ i : Fin 3,
        ¬ affineHyperplaneSet (hypPair (![1, 1] : Fin 2 → ℝ) 2) ⊆
          affineHyperplaneSet (example24Arr i) := fun i hsub ↦ by
      match i with
      | 0 =>
        have hm := hsub (show (![2, 0] : Fin 2 → ℝ) ∈ affineHyperplaneSet (hypPair ![1, 1] 2)
          by rw [mem_affineHyperplaneSet_hypPair]; simp [Fin.sum_univ_two])
        rw [mem_affineHyperplaneSet_example24Arr_zero] at hm; norm_num at hm
      | 1 =>
        have hm := hsub (show (![2, 0] : Fin 2 → ℝ) ∈ affineHyperplaneSet (hypPair ![1, 1] 2)
          by rw [mem_affineHyperplaneSet_hypPair]; simp [Fin.sum_univ_two])
        rw [mem_affineHyperplaneSet_example24Arr_one] at hm; norm_num at hm
      | 2 =>
        have hm := hsub (show (![0, 2] : Fin 2 → ℝ) ∈ affineHyperplaneSet (hypPair ![1, 1] 2)
          by rw [mem_affineHyperplaneSet_hypPair]; simp [Fin.sum_univ_two])
        rw [mem_affineHyperplaneSet_example24Arr_two] at hm; norm_num at hm
    have h := card_directRestrictHyp_example24Arr_of_option ![1, 1] 2 hα'
      ![some ![0, 2], some ![1, 1], some ![2, 0]]
      (fun i ↦ ⟨fun hsub ↦ False.elim (hnot' i hsub), fun _ x ↦ by
        simpa [show (2 : ℝ) - 1 = 1 by norm_num] using inter_hypPair_11_iff 2 i x⟩)
      {![0, 2], ![1, 1], ![2, 0]} (by intro p; simp [Fin.exists_fin_succ, eq_comm])
    rwa [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)] at h
  have hcp_one : ∀ (β : Fin 2 → ℝ) (b : ℝ) (hβ : β ≠ 0)
      [Fintype {k : Fin 4 // ¬ (hypFlatInExtendArr example24Arr β b hβ).set ⊆
        affineHyperplaneSet (extendArr example24Arr β b k)}],
      charPolyExt (arrRestrictHyp example24Arr β b hβ) =
        Polynomial.X - Polynomial.C
          (((Fintype.card (AffineFlat (directRestrictHyp example24Arr β b hβ)) : ℤ) - 1)) := by
    intro β b hβ _
    have hd1 : finrank ℝ (dirSubspace (hypFlatInExtendArr example24Arr β b hβ)) = 1 :=
      Nat.add_right_cancel (finrank_dirSubspace_hypFlatInExtendArr example24Arr β b hβ)
    have hnot_d := not_hasAmbientHyperplane_directRestrictHyp example24Arr β b hβ
    have hcp_eq :
        charPolyAffine (directRestrictHyp example24Arr β b hβ) =
          charPolyAffine (arrRestrictHyp example24Arr β b hβ) :=
      charPolyAffine_of_affineEquiv (LinearEquiv.refl ℝ _)
        (directToRestrictHypEquiv example24Arr β b hβ)
        (0 : ↥(dirSubspace (hypFlatInExtendArr example24Arr β b hβ)))
        (fun j ↦ by rw [directRestrictHyp_eq_comp example24Arr β b hβ]; simp)
    rw [charPolyExt_of_not_hasAmbientHyperplane
          (not_hasAmbientHyperplane_arrRestrictHyp example24Arr β b hβ),
        ← hcp_eq, ← charPolyExt_of_not_hasAmbientHyperplane hnot_d,
        charPolyExt_of_finrank_one hd1 hnot_d]
  refine ⟨hle_str,
    (Fintype.card_congr (affineFlatDirectToRestrictHypOrderIso
      example24Arr ![0, 1] 0 hα).toEquiv).symm.trans hcard_BH,
    (Fintype.card_congr (affineFlatDirectToRestrictHypOrderIso
      example24Arr ![1, 1] 2 hα').toEquiv).symm.trans hcard_BH', ?_⟩
  rw [hcp_one ![0, 1] 0 hα, hcp_one ![1, 1] 2 hα', hcard_BH, hcard_BH']
  intro h_eq; have hev := congrArg (Polynomial.eval 0) h_eq; simp at hev

/-- Non-vacuity witness for `corollary_6_1_repaired`: on `example24Arr`, the two distinct
non-parallel hyperplanes `H : x_1 + x_2 = 2` and `H' : x_1 + 2 x_2 = 5` both lie in the top
stratum `example24AdjointFlat 0`, and `corollary_6_1_repaired` yields both
`L(A / H) ≃o L(A / H')` and `χ(A / H, t) = χ(A / H', t)`. -/
theorem corollary_6_1_repaired_nonvacuity :
    affineHyperplaneSet (hypPair (![1, 1] : Fin 2 → ℝ) 2) ≠
      affineHyperplaneSet (hypPair (![1, 2] : Fin 2 → ℝ) 5) ∧
    stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 2) =
      stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 2] 5) ∧
    Nonempty
      (AffineFlat (arrRestrictHyp example24Arr ![1, 1] 2
        (fun h ↦ by simpa using congrFun h 0)) ≃o
      AffineFlat (arrRestrictHyp example24Arr ![1, 2] 5
        (fun h ↦ by simpa using congrFun h 0))) ∧
    charPolyExt (arrRestrictHyp example24Arr ![1, 1] 2
      (fun h ↦ by simpa using congrFun h 0)) =
    charPolyExt (arrRestrictHyp example24Arr ![1, 2] 5
      (fun h ↦ by simpa using congrFun h 0)) := by
  have hα : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hα' : (![1, 2] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hne : affineHyperplaneSet (hypPair (![1, 1] : Fin 2 → ℝ) 2) ≠
      affineHyperplaneSet (hypPair (![1, 2] : Fin 2 → ℝ) 5) := fun heq ↦ by
    have h20 := Set.ext_iff.mp heq ![2, 0]
    rw [mem_affineHyperplaneSet_hypPair, mem_affineHyperplaneSet_hypPair] at h20
    simp [Fin.sum_univ_two] at h20
  have hstr1 : stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 2) =
      example24AdjointFlat 0 :=
    stratumFlat_example24Arr_eq_of_mask fun r ↦ by
      fin_cases r <;>
        simp [adjVec24_zero, adjVec24_one, adjVec24_two, adjVec24_three, adjMask24_apply,
          dotForm_apply, Fin.sum_univ_three]; norm_num
  have hstr2 : stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 2] 5) =
      example24AdjointFlat 0 :=
    stratumFlat_example24Arr_eq_of_mask fun r ↦ by
      fin_cases r <;>
        simp [adjVec24_zero, adjVec24_one, adjVec24_two, adjVec24_three, adjMask24_apply,
          dotForm_apply, Fin.sum_univ_three]; norm_num
  have hstr : stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 1] 2) =
      stratumFlat (inducedAdjointArr example24Arr) (Fin.snoc ![1, 2] 5) :=
    hstr1.trans hstr2.symm
  obtain ⟨hiso, hcp⟩ := corollary_6_1_repaired isEssentialArr_example24Arr hα hα' hstr
  exact ⟨hne, hstr, hiso, hcp⟩

end CounterexampleCorollary61

end Papers.arxiv_2308_09885
