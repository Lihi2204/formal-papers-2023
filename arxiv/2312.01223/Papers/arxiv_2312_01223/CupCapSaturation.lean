module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01223.CupCapDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Order.Interval.Set.Infinite

/-!
# Cup–Cap Saturation Structure and Rotational Very-Generic Perturbation

This module formalizes Proposition `\label{prop:cc_satexist}` on mandatory $(k - 1)$-cups and
$(\ell - 1)$-caps in $(k, \ell)$-cup-cap-saturated configurations from Section 4 of Damásdi,
Dong, Scheucher, and Zeng, *Saturation results around the Erdős–Szekeres problem*
(`arXiv:2312.01223`, `main.tex`), sharp counterexamples at the
$k = 2$ and $\ell = 2$ boundaries, and the Section 5 rotational perturbation theorems producing
very generic (`IsVeryGeneric`) $(k, \ell)$-cup-cap-free and $(k, \ell)$-cup-cap-saturated
configurations of Ramsey cardinality, all under standard Lean axioms.

## Main declarations

- **Mandatory $(k - 1)$-cup and $(\ell - 1)$-cap subconfigurations**:
  `Papers.arxiv_2312_01223.IsCupCapSaturated.hasCup_pred`,
  `Papers.arxiv_2312_01223.IsCupCapSaturated.hasCap_pred`,
  `Papers.arxiv_2312_01223.isCupCapSaturated_four_two_singleton_counterexample`,
  `Papers.arxiv_2312_01223.isCupCapSaturated_two_four_singleton_counterexample`.
- **Rotational very-generic perturbation**:
  `Papers.arxiv_2312_01223.exists_isVeryGeneric_isCupCapFree_of_isPlanarGeneric`,
  `Papers.arxiv_2312_01223.exists_isVeryGeneric_isCupCapSaturated_card_eq_ramCupCap`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.01223`):

- `\label{prop:cc_satexist}` (lines 505–520): `IsCupCapSaturated.hasCup_pred` (`3 ≤ l`),
  `IsCupCapSaturated.hasCap_pred` (`3 ≤ k`).
- Section 5 (`main.tex:652, 658`) rotation-to-very-generic remark:
  `exists_isVeryGeneric_isCupCapFree_of_isPlanarGeneric`,
  `exists_isVeryGeneric_isCupCapSaturated_card_eq_ramCupCap`.

## Formalization Notes

- In Proposition `\label{prop:cc_satexist}` (`main.tex:505-520`), the paper assumes only
  $k, \ell \ge 2$ and claims that every $(k, \ell)$-cup-cap-saturated set contains both a
  $(k-1)$-cup and an $(\ell-1)$-cap. In fact, any singleton $P = \{(0, 0)\}$ is
  $(k, 2)$-cup-cap-saturated for every $k \ge 2$ (any new generic point $q$ has $x(q) \neq 0$,
  so $\{(0, 0), q\}$ is already a $2$-cap), yet contains no $(k-1)$-cup when $k \ge 3$ (e.g.
  $k = 4, \ell = 2$). Symmetrically, $\{(0, 0)\}$ is $(2, \ell)$-cup-cap-saturated with no
  $(\ell-1)$-cap when $\ell \ge 3$. The first bullet (`HasCup _ (k - 1)`) therefore requires
  $\ell \ge 3$ (while the $k = 2, \ell = 2$ case still holds trivially since a $1$-cup needs
  only $1$ point), and the second bullet (`HasCap _ (l - 1)`) requires $k \ge 3$ (or
  $k = 2, \ell = 2$). Both counterexamples are formally proved below.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped EuclideanSpace

/-! ### 1. Generic Point Placement Above or Below All Spanned Lines -/

section LinePlacement

theorem exists_fst_gt_finset (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ x : ℝ, ∀ p ∈ P, p 0 < x := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · exact ⟨0, by simp⟩
  · refine ⟨(P.image (fun p ↦ p 0)).max' (hP.image _) + 1, fun p hp ↦ ?_⟩
    have hle : p 0 ≤ (P.image (fun p ↦ p 0)).max' (hP.image _) :=
      Finset.le_max' (P.image (fun p ↦ p 0)) (p 0) (Finset.mem_image_of_mem _ hp)
    linarith

theorem exists_fst_notMem_and_mem_Ioo (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, ∀ p ∈ P, p 0 ≠ x := by
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨x, hxIoo, hxP⟩ := hinf.exists_notMem_finset (P.image (fun p ↦ p 0))
  refine ⟨x, hxIoo, fun p hp hpx ↦ hxP ?_⟩
  rw [← hpx]
  exact Finset.mem_image_of_mem _ hp

theorem exists_snd_above_all_lines (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))))
    {x : ℝ} (hx : ∀ p ∈ P, p 0 ≠ x) :
    ∃ q : EuclideanSpace ℝ (Fin 2),
      q 0 = x ∧ q ∉ P ∧ IsPlanarGeneric (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → StrictAboveLine p₁ p₂ q) := by
  let S : Finset ℝ :=
    ((P ×ˢ P).filter (fun uv ↦ uv.1 ≠ uv.2)).image
      (fun uv ↦ uv.1 1 + planarSlope uv.1 uv.2 * (x - uv.1 0))
  let y : ℝ := if hS : S.Nonempty then S.max' hS + 1 else 0
  let q : EuclideanSpace ℝ (Fin 2) := planarPoint x y
  have hq0 : q 0 = x := planarPoint_apply_zero x y
  have hq1 : q 1 = y := planarPoint_apply_one x y
  have hqP : q ∉ P := fun hmem ↦ hx q hmem hq0
  have habove : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → StrictAboveLine p₁ p₂ q := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hp12 : p₁ 0 ≠ p₂ 0 := hP.fst_ne hp₁ hp₂ hne
    have hmemS : p₁ 1 + planarSlope p₁ p₂ * (x - p₁ 0) ∈ S :=
      Finset.mem_image.mpr ⟨(p₁, p₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hne⟩, rfl⟩
    have hS : S.Nonempty := ⟨_, hmemS⟩
    have hle : p₁ 1 + planarSlope p₁ p₂ * (x - p₁ 0) ≤ S.max' hS :=
      Finset.le_max' S _ hmemS
    have hy_gt : p₁ 1 + planarSlope p₁ p₂ * (x - p₁ 0) < y := by
      dsimp [y]; rw [dite_eq_left hS]; linarith
    exact strictAboveLine_iff.mpr ⟨hp12, by rw [hq0, hq1]; exact hy_gt⟩
  refine ⟨q, hq0, hqP, ?_, habove⟩
  rw [isPlanarGeneric_iff, inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
  refine ⟨?_, ?_⟩
  · intro a ha b hb c hc hab hac hbc
    have harea_swap : ∀ u v : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm u v ≠ 0 ↔
          stdPlaneOrientation.areaForm v u ≠ 0 := by
      intro u v; rw [stdPlaneOrientation.areaForm_swap u v, neg_ne_zero]
    have harea_cyc : ∀ u v w : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm (v - u) (w - u) =
          stdPlaneOrientation.areaForm (w - v) (u - v) := by
      intro u v w; simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    have harea_q : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ →
        stdPlaneOrientation.areaForm (p₂ - p₁) (q - p₁) ≠ 0 := by
      intro p₁ hp₁ p₂ hp₂ h12
      rcases lt_or_gt_of_ne (hP.fst_ne hp₁ hp₂ h12) with hlt | hlt
      · exact ((strictAboveLine_iff_areaForm_pos hlt).mp (habove p₁ hp₁ p₂ hp₂ h12)).ne'
      · have hgt := (strictAboveLine_iff_areaForm_pos hlt).mp
          (habove p₂ hp₂ p₁ hp₁ h12.symm)
        have heq : stdPlaneOrientation.areaForm (p₁ - p₂) (q - p₂) =
            -stdPlaneOrientation.areaForm (p₂ - p₁) (q - p₁) := by
          simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
        linarith
    rcases Set.mem_insert_iff.mp ha with rfl | haP <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbP <;>
      rcases Set.mem_insert_iff.mp hc with rfl | hcP
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hac
    · rw [harea_cyc _ b c]; exact harea_q b hbP c hcP hbc
    · exact absurd rfl hbc
    · rw [harea_swap]; exact harea_q a haP c hcP hac
    · exact harea_q a haP b hbP hab
    · exact hP.areaForm_ne_zero haP hbP hcP hab hac hbc
  · intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | haP <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbP
    · rfl
    · exact absurd (hab.symm.trans hq0) (hx b hbP)
    · exact absurd (hab.trans hq0) (hx a haP)
    · exact hP.2 haP hbP hab

private lemma exists_snd_below_all_lines (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))))
    {x : ℝ} (hx : ∀ p ∈ P, p 0 ≠ x) :
    ∃ q : EuclideanSpace ℝ (Fin 2),
      q 0 = x ∧ q ∉ P ∧ IsPlanarGeneric (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → StrictBelowLine p₁ p₂ q) := by
  classical
  have hPref : IsPlanarGeneric
      ((P.image planarReflectY : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.coe_image, isPlanarGeneric_image_planarReflectY]; exact hP
  have hxref : ∀ p ∈ P.image planarReflectY, p 0 ≠ x := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
    simp only [planarReflectY_apply_zero]
    exact hx p' hp'
  obtain ⟨q', hq'0, hq'P, hq'gen, hq'above⟩ :=
    exists_snd_above_all_lines (P.image planarReflectY) hPref hxref
  refine ⟨planarReflectY q', by simpa using hq'0, ?_, ?_, ?_⟩
  · intro hmem
    apply hq'P
    simpa [planarReflectY_involutive] using Finset.mem_image_of_mem planarReflectY hmem
  · have himg : insert (planarReflectY q') (P : Set (EuclideanSpace ℝ (Fin 2))) =
        planarReflectY '' insert q' ((P.image planarReflectY : Finset _) : Set _) := by
      rw [Set.image_insert_eq, Finset.coe_image, Set.image_image]
      simp [planarReflectY_involutive]
    rw [himg, isPlanarGeneric_image_planarReflectY]; exact hq'gen
  · intro p₁ hp₁ p₂ hp₂ hne
    have h := hq'above (planarReflectY p₁) (Finset.mem_image_of_mem _ hp₁)
      (planarReflectY p₂) (Finset.mem_image_of_mem _ hp₂) (planarReflectY_injective.ne hne)
    simp only [strictAboveLine_iff, strictBelowLine_iff, planarReflectY_apply_zero,
      planarReflectY_apply_one, planarSlope_planarReflectY] at h ⊢
    exact ⟨h.1, by linarith⟩

end LinePlacement

/-! ### 2. Mandatory $(k - 1)$-Cup and $(\ell - 1)$-Cap Subconfigurations (`prop:cc_satexist`) -/

section SaturationExistence

private lemma isCup_triple_of_strictAboveLine_right {p₁ p₂ q : EuclideanSpace ℝ (Fin 2)}
    (h12 : p₁ 0 < p₂ 0) (h2q : p₂ 0 < q 0) (habove : StrictAboveLine p₁ p₂ q) :
    IsCup ({p₁, p₂, q} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let seq : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₁, p₂, q]
  have h1q : p₁ 0 < q 0 := h12.trans h2q
  have hmono : StrictMono (fun i : Fin 3 ↦ seq i 0) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [seq]
  have hcupseq : IsCupSeq seq := by
    refine ⟨hmono, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact (planarSlope_lt_iff_strictAboveLine_right h12 h2q).mpr habove
  have hset : ({p₁, p₂, q} : Finset (EuclideanSpace ℝ (Fin 2))) = Finset.univ.image seq := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [seq]
  rw [hset]
  exact hcupseq.isCup_image

private lemma isCap_triple_of_strictAboveLine_mid {p₁ q p₂ : EuclideanSpace ℝ (Fin 2)}
    (h1q : p₁ 0 < q 0) (hq2 : q 0 < p₂ 0) (habove : StrictAboveLine p₁ p₂ q) :
    IsCap ({p₁, q, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have hbelow : StrictBelowLine (planarReflectY p₁) (planarReflectY p₂) (planarReflectY q) := by
    simp only [strictAboveLine_iff, strictBelowLine_iff, planarReflectY_apply_zero,
      planarReflectY_apply_one, planarSlope_planarReflectY] at habove ⊢
    exact ⟨habove.1, by linarith⟩
  have h12 : p₁ 0 < p₂ 0 := h1q.trans hq2
  have hslope : planarSlope (planarReflectY p₁) (planarReflectY q) <
      planarSlope (planarReflectY q) (planarReflectY p₂) :=
    (planarSlope_lt_iff_strictBelowLine_mid (by simpa using h1q) (by simpa using hq2)).mpr hbelow
  let seq : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₁, q, p₂]
  have hmono : StrictMono (fun i : Fin 3 ↦ seq i 0) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [seq]
  have hcapseq : IsCapSeq seq := by
    refine ⟨hmono, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [planarSlope_planarReflectY, neg_lt_neg_iff] at hslope
    exact hslope
  have hset : ({p₁, q, p₂} : Finset (EuclideanSpace ℝ (Fin 2))) = Finset.univ.image seq := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [seq]
  rw [hset]
  exact hcapseq.isCap_image

/-- **First half of Proposition `prop:cc_satexist` (`main.tex:505-520`)**: for `2 ≤ k` and
`3 ≤ l`, every `(k, l)`-cup-cap-saturated point set contains a `(k - 1)`-cup. Note that `3 ≤ l`
is sharp (see `isCupCapSaturated_four_two_singleton_counterexample`). -/
theorem IsCupCapSaturated.hasCup_pred {k l : ℕ} (_hk : 2 ≤ k) (hl : 3 ≤ l)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsCupCapSaturated k l P) :
    HasCup (P : Set (EuclideanSpace ℝ (Fin 2))) (k - 1) := by
  classical
  by_contra hnoCup
  obtain ⟨x, hx⟩ := exists_fst_gt_finset P
  obtain ⟨q, hq0, hqP, hqgen, habove⟩ :=
    exists_snd_above_all_lines P hP.isPlanarGeneric (fun p hp ↦ (hx p hp).ne)
  have hfree : IsCupCapFree (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) k l := by
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hCS, hcard, hC⟩
      by_cases hqC : q ∈ C
      · let C' := C.erase q
        have hC'P : (C' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
          intro z hz
          have hzm : z ∈ (C : Set _) := Finset.mem_of_mem_erase hz
          rcases Set.mem_insert_iff.mp (hCS hzm) with hzq | hzP
          · rw [hzq] at hz
            exact absurd hz (Finset.notMem_erase q C)
          · exact hzP
        have hC'card : C'.card = k - 1 := by
          rw [Finset.card_erase_of_mem hqC, hcard]
        exact hnoCup ⟨C', hC'P, hC'card, hC.subset (Finset.erase_subset q C)⟩
      · have hCP : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
          intro z hz
          rcases Set.mem_insert_iff.mp (hCS hz) with hzq | hzP
          · exact absurd hzq (fun h ↦ hqC (h ▸ hz))
          · exact hzP
        exact hP.isCupCapFree.1 ⟨C, hCP, hcard, hC⟩
    · rintro ⟨D, hDS, hcard, hD⟩
      by_cases hqD : q ∈ D
      · have hD2 : 2 ≤ (D.erase q).card := by
          rw [Finset.card_erase_of_mem hqD, hcard]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.erase q).card)
        have haD : a ∈ D := Finset.mem_of_mem_erase ha
        have hbD : b ∈ D := Finset.mem_of_mem_erase hb
        have haP : a ∈ P := by
          rcases Set.mem_insert_iff.mp (hDS haD) with haq | haP
          · rw [haq] at ha
            exact absurd ha (Finset.notMem_erase q D)
          · exact haP
        have hbP : b ∈ P := by
          rcases Set.mem_insert_iff.mp (hDS hbD) with hbq | hbP
          · rw [hbq] at hb
            exact absurd hb (Finset.notMem_erase q D)
          · exact hbP
        have htri_sub : ({a, b, q} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ D := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have htri_cap : IsCap ({a, b, q} : Finset (EuclideanSpace ℝ (Fin 2))) :=
          hD.subset htri_sub
        have htri_cup : IsCup ({a, b, q} : Finset (EuclideanSpace ℝ (Fin 2))) := by
          rcases lt_or_gt_of_ne (hP.isPlanarGeneric.fst_ne haP hbP hab) with hlt | hlt
          · exact isCup_triple_of_strictAboveLine_right hlt (hq0 ▸ hx b hbP)
              (habove a haP b hbP hab)
          · rw [Finset.insert_comm a b]
            exact isCup_triple_of_strictAboveLine_right hlt (hq0 ▸ hx a haP)
              (habove b hbP a haP hab.symm)
        have hcard3 : ({a, b, q} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
          have haq : a ≠ q := by
            intro h; rw [h] at ha; exact absurd ha (Finset.notMem_erase q D)
          have hbq : b ≠ q := by
            intro h; rw [h] at hb; exact absurd hb (Finset.notMem_erase q D)
          rw [Finset.card_insert_of_notMem (by simp [hab, haq]), Finset.card_pair hbq]
        exact not_isCap_of_isCup_of_three_le htri_cup htri_cap (by omega)
      · have hDP : (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
          intro z hz
          rcases Set.mem_insert_iff.mp (hDS hz) with rfl | hzP
          · exact absurd hz hqD
          · exact hzP
        exact hP.isCupCapFree.2 ⟨D, hDP, hcard, hD⟩
  exact hP.not_isCupCapFree_insert hqP hqgen hfree

/-- **Second half of Proposition `prop:cc_satexist` (`main.tex:505-520`)**: for `3 ≤ k` and
`2 ≤ l`, every `(k, l)`-cup-cap-saturated point set contains an `(l - 1)`-cap. Note that `3 ≤ k`
is sharp (see `isCupCapSaturated_two_four_singleton_counterexample`). -/
theorem IsCupCapSaturated.hasCap_pred {k l : ℕ} (hk : 3 ≤ k) (hl : 2 ≤ l)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsCupCapSaturated k l P) :
    HasCap (P : Set (EuclideanSpace ℝ (Fin 2))) (l - 1) := by
  classical
  have hPref : IsCupCapSaturated l k (P.image planarReflectY) :=
    (isCupCapSaturated_image_planarReflectY_iff P).mpr hP
  have hcup := hPref.hasCup_pred hl hk
  rw [Finset.coe_image, hasCup_image_planarReflectY_iff] at hcup
  exact hcup

/-- **Counterexample to the `l = 2` boundary case of `prop:cc_satexist`**: `{planarPoint 0 0}`
is `(4, 2)`-cup-cap-saturated (adding any generic point creates a `2`-cap), yet contains no
`3`-cup. -/
theorem isCupCapSaturated_four_two_singleton_counterexample :
    IsCupCapSaturated 4 2 ({planarPoint 0 0} : Finset (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ HasCup (({planarPoint 0 0} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) 3 := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {planarPoint 0 0}
  have hgen : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.coe_singleton]; exact isPlanarGeneric_singleton _
  have hfree : IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) 4 2 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hCP, hcard, _⟩
      have hsub : C ⊆ P := Finset.coe_subset.mp hCP
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at hle
      omega
    · rintro ⟨D, hDP, hcard, _⟩
      have hsub : D ⊆ P := Finset.coe_subset.mp hDP
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at hle
      omega
  have hsat : IsCupCapSaturated 4 2 P := by
    refine isCupCapSaturated_iff.mpr ⟨hgen, hfree, fun q hqP hqgen hqfree ↦ ?_⟩
    have hne : q ≠ planarPoint 0 0 := by simpa [P] using hqP
    have h0ne : (planarPoint 0 0 : EuclideanSpace ℝ (Fin 2)) 0 ≠ q 0 :=
      hqgen.fst_ne (Set.mem_insert_of_mem _ (by simp [P])) (Set.mem_insert _ _) hne.symm
    refine hqfree.2 ⟨{planarPoint 0 0, q}, ?_, Finset.card_pair hne.symm,
      isCap_pair_of_fst_ne h0ne⟩
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Set.mem_insert_of_mem _ (by simp [P])
    · exact Set.mem_insert _ _
  have hno3 : ¬ HasCup (P : Set (EuclideanSpace ℝ (Fin 2))) 3 := by
    rintro ⟨C, hCP, hcard, _⟩
    have hle := Finset.card_le_card (Finset.coe_subset.mp hCP)
    rw [hcard, Finset.card_singleton] at hle
    omega
  exact ⟨hsat, hno3⟩

/-- **Symmetric counterexample to the `k = 2` boundary case of `prop:cc_satexist`**:
`{planarPoint 0 0}` is `(2, 4)`-cup-cap-saturated yet contains no `3`-cap. -/
theorem isCupCapSaturated_two_four_singleton_counterexample :
    IsCupCapSaturated 2 4 ({planarPoint 0 0} : Finset (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ HasCap (({planarPoint 0 0} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) 3 := by
  classical
  obtain ⟨hsat, hno3⟩ := isCupCapSaturated_four_two_singleton_counterexample
  have himg : ({planarPoint 0 0} : Finset (EuclideanSpace ℝ (Fin 2))).image planarReflectY =
      {planarPoint 0 0} := by
    ext z; simp [planarReflectY_def]
  have hsat' : IsCupCapSaturated 2 4 ({planarPoint 0 0} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [← himg, isCupCapSaturated_image_planarReflectY_iff]
    exact hsat
  have hno3' : ¬ HasCap (({planarPoint 0 0} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) 3 := by
    intro hcap
    apply hno3
    rw [← hasCap_image_planarReflectY_iff]
    rwa [← Finset.coe_image, himg]
  exact ⟨hsat', hno3'⟩

end SaturationExistence

/-! ### 3. Rotational Perturbation to Very Generic Sets (`main.tex:652, 658`) -/

section RotationVeryGeneric

private lemma exists_small_planarRotate_preserves {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2)))) (k l : ℕ)
    (hfree : IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l) :
    ∃ δ > 0, ∀ θ ∈ Set.Ioo (-δ) δ,
      IsPlanarGeneric ((P.image (planarRotate θ) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapFree ((P.image (planarRotate θ) : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))
          k l := by
  classical
  have hev_order : ∀ p ∈ P, ∀ q ∈ P, p 0 < q 0 →
      ∀ᶠ θ in nhds (0 : ℝ), planarRotate θ p 0 < planarRotate θ q 0 := by
    intro p _ q _ hpq
    have hcont : ContinuousAt (fun θ ↦ planarRotate θ q 0 - planarRotate θ p 0) 0 :=
      ((continuous_planarRotate_apply_zero q).sub
        (continuous_planarRotate_apply_zero p)).continuousAt
    have h0 : 0 < (fun θ ↦ planarRotate θ q 0 - planarRotate θ p 0) (0 : ℝ) := by
      simp only [planarRotate_zero]; linarith
    filter_upwards [hcont.eventually (Ioi_mem_nhds h0)] with θ hθ
    linarith
  have hev_all : ∀ᶠ θ in nhds (0 : ℝ),
      ∀ uv ∈ (P ×ˢ P).filter (fun uv ↦ uv.1 0 < uv.2 0),
        planarRotate θ uv.1 0 < planarRotate θ uv.2 0 := by
    rw [Filter.eventually_all_finset]
    intro uv huv
    have hm := Finset.mem_filter.mp huv
    have hp := (Finset.mem_product.mp hm.1).1
    have hq := (Finset.mem_product.mp hm.1).2
    exact hev_order uv.1 hp uv.2 hq hm.2
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev_all
  refine ⟨δ, hδpos, fun θ hθ ↦ ?_⟩
  have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hθ
  have hmono_fst : ∀ p ∈ P, ∀ q ∈ P, p 0 < q 0 → planarRotate θ p 0 < planarRotate θ q 0 :=
    fun p hp q hq hpq ↦ hδ hθ_ball (p, q) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩)
  have hgen' : IsPlanarGeneric ((P.image (planarRotate θ) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.coe_image, isPlanarGeneric_iff, inAffineGeneralPosition_image_planarRotate_iff]
    refine ⟨hP.inAffineGeneralPosition, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ heq0
    by_contra hne
    have h0ne : p 0 ≠ q 0 := hP.fst_ne hp hq (fun h ↦ hne (congrArg _ h))
    rcases lt_or_gt_of_ne h0ne with hlt | hlt
    · exact (hmono_fst p hp q hq hlt).ne heq0
    · exact (hmono_fst q hq p hp hlt).ne heq0.symm
  have harea_sign : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
      0 < stdPlaneOrientation.areaForm (b - a) (c - a) ↔
        0 < stdPlaneOrientation.areaForm (planarRotate θ b - planarRotate θ a)
          (planarRotate θ c - planarRotate θ a) := by
    intro a _ b _ c _
    rw [planarRotate_sub, planarRotate_sub, areaForm_planarRotate]
  have hcup_seq : ∀ {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)),
      Set.range s ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) →
      IsCupSeq (planarRotate θ ∘ s) → IsCupSeq s := by
    intro m s hs hcup
    have hsP : ∀ i : Fin m, s i ∈ P := fun i ↦ Finset.mem_coe.mp (hs (Set.mem_range_self i))
    have hmono : StrictMono (fun i ↦ s i 0) := by
      intro i j hij
      have hlt' : planarRotate θ (s i) 0 < planarRotate θ (s j) 0 := hcup.1 hij
      have hne : s i ≠ s j := fun heq ↦ hlt'.ne (congrArg (fun z ↦ planarRotate θ z 0) heq)
      rcases lt_or_gt_of_ne (hP.fst_ne (hsP i) (hsP j) hne) with hlt | hlt
      · exact hlt
      · exact absurd (hmono_fst (s j) (hsP j) (s i) (hsP i) hlt) hlt'.not_gt
    refine ⟨hmono, fun i hi ↦ ?_⟩
    have hi01 : (s ⟨i, by omega⟩) 0 < (s ⟨i + 1, by omega⟩) 0 := hmono (by simp [Fin.lt_def])
    have hi12 : (s ⟨i + 1, by omega⟩) 0 < (s ⟨i + 2, hi⟩) 0 := hmono (by simp [Fin.lt_def])
    have hi01' := hmono_fst _ (hsP ⟨i, by omega⟩) _ (hsP ⟨i + 1, by omega⟩) hi01
    have hi12' := hmono_fst _ (hsP ⟨i + 1, by omega⟩) _ (hsP ⟨i + 2, hi⟩) hi12
    have hpos' := (areaForm_pos_iff_planarSlope_lt hi01' hi12').mpr (hcup.2 i hi)
    exact (areaForm_pos_iff_planarSlope_lt hi01 hi12).mp
      ((harea_sign _ (hsP _) _ (hsP _) _ (hsP _)).mpr hpos')
  have hcap_seq : ∀ {m : ℕ} (s : Fin m → EuclideanSpace ℝ (Fin 2)),
      Set.range s ⊆ (P : Set (EuclideanSpace ℝ (Fin 2))) →
      IsCapSeq (planarRotate θ ∘ s) → IsCapSeq s := by
    intro m s hs hcap
    have hsP : ∀ i : Fin m, s i ∈ P := fun i ↦ Finset.mem_coe.mp (hs (Set.mem_range_self i))
    have hmono : StrictMono (fun i ↦ s i 0) := by
      intro i j hij
      have hlt' : planarRotate θ (s i) 0 < planarRotate θ (s j) 0 := hcap.1 hij
      have hne : s i ≠ s j := fun heq ↦ hlt'.ne (congrArg (fun z ↦ planarRotate θ z 0) heq)
      rcases lt_or_gt_of_ne (hP.fst_ne (hsP i) (hsP j) hne) with hlt | hlt
      · exact hlt
      · exact absurd (hmono_fst (s j) (hsP j) (s i) (hsP i) hlt) hlt'.not_gt
    refine ⟨hmono, fun i hi ↦ ?_⟩
    have hi01 : (s ⟨i, by omega⟩) 0 < (s ⟨i + 1, by omega⟩) 0 := hmono (by simp [Fin.lt_def])
    have hi12 : (s ⟨i + 1, by omega⟩) 0 < (s ⟨i + 2, hi⟩) 0 := hmono (by simp [Fin.lt_def])
    have hi01' := hmono_fst _ (hsP ⟨i, by omega⟩) _ (hsP ⟨i + 1, by omega⟩) hi01
    have hi12' := hmono_fst _ (hsP ⟨i + 1, by omega⟩) _ (hsP ⟨i + 2, hi⟩) hi12
    have hneg' := (areaForm_neg_iff_planarSlope_lt hi01' hi12').mpr (hcap.2 i hi)
    have harea_eq : stdPlaneOrientation.areaForm (s ⟨i + 1, by omega⟩ - s ⟨i, by omega⟩)
        (s ⟨i + 2, hi⟩ - s ⟨i, by omega⟩) =
        stdPlaneOrientation.areaForm
          (planarRotate θ (s ⟨i + 1, by omega⟩) - planarRotate θ (s ⟨i, by omega⟩))
          (planarRotate θ (s ⟨i + 2, hi⟩) - planarRotate θ (s ⟨i, by omega⟩)) := by
      rw [planarRotate_sub, planarRotate_sub, areaForm_planarRotate]
    rw [← harea_eq] at hneg'
    exact (areaForm_neg_iff_planarSlope_lt hi01 hi12).mp hneg'
  refine ⟨hgen', ⟨?_, ?_⟩⟩
  · intro hcup
    rw [Finset.coe_image, hasCup_iff_exists_isCupSeq] at hcup
    obtain ⟨q, hq_range, hq_cup⟩ := hcup
    have hq_mem : ∀ i, ∃ p ∈ P, planarRotate θ p = q i := fun i ↦ by
      have hi : q i ∈ planarRotate θ '' (P : Set _) := hq_range (Set.mem_range_self i)
      rcases hi with ⟨p, hp, hpeq⟩
      exact ⟨p, hp, hpeq⟩
    choose s hsP hseq using hq_mem
    have hcomp : planarRotate θ ∘ s = q := funext hseq
    rw [← hcomp] at hq_cup
    exact hfree.1 (hasCup_iff_exists_isCupSeq.mpr ⟨s, Set.range_subset_iff.mpr hsP,
      hcup_seq s (Set.range_subset_iff.mpr hsP) hq_cup⟩)
  · intro hcap
    rw [Finset.coe_image, hasCap_iff_exists_isCapSeq] at hcap
    obtain ⟨q, hq_range, hq_cap⟩ := hcap
    have hq_mem : ∀ i, ∃ p ∈ P, planarRotate θ p = q i := fun i ↦ by
      have hi : q i ∈ planarRotate θ '' (P : Set _) := hq_range (Set.mem_range_self i)
      rcases hi with ⟨p, hp, hpeq⟩
      exact ⟨p, hp, hpeq⟩
    choose s hsP hseq using hq_mem
    have hcomp : planarRotate θ ∘ s = q := funext hseq
    rw [← hcomp] at hq_cap
    exact hfree.2 (hasCap_iff_exists_isCapSeq.mpr ⟨s, Set.range_subset_iff.mpr hsP,
      hcap_seq s (Set.range_subset_iff.mpr hsP) hq_cap⟩)

/-- For distinct `u ≠ v`, at most one angle `θ ∈ (-π / 2, π / 2)` satisfies
`planarRotate θ u 0 = planarRotate θ v 0`. -/
theorem subsingleton_planarRotate_fst_eq {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    {θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) |
      planarRotate θ u 0 = planarRotate θ v 0}.Subsingleton := by
  intro θ₁ hθ₁ θ₂ hθ₂
  have hcos1 : Real.cos θ₁ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ₁.1).ne'
  have hcos2 : Real.cos θ₂ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ₂.1).ne'
  have heq1 : Real.cos θ₁ * (u 0 - v 0) = Real.sin θ₁ * (u 1 - v 1) := by
    have h := hθ₁.2
    simp only [planarRotate_apply_zero] at h
    linarith
  have heq2 : Real.cos θ₂ * (u 0 - v 0) = Real.sin θ₂ * (u 1 - v 1) := by
    have h := hθ₂.2
    simp only [planarRotate_apply_zero] at h
    linarith
  by_cases hu1 : u 1 - v 1 = 0
  · have hu0 : u 0 - v 0 = 0 := by
      have hmul : Real.cos θ₁ * (u 0 - v 0) = 0 := by rw [heq1, hu1, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hcos1
    exact absurd (ext_fin_two.mpr ⟨sub_eq_zero.mp hu0, sub_eq_zero.mp hu1⟩) huv
  · have htan : Real.tan θ₁ = Real.tan θ₂ := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      have htan1 : Real.sin θ₁ / Real.cos θ₁ = (u 0 - v 0) / (u 1 - v 1) :=
        (div_eq_div_iff hcos1 hu1).mpr (by linarith)
      have htan2 : Real.sin θ₂ / Real.cos θ₂ = (u 0 - v 0) / (u 1 - v 1) :=
        (div_eq_div_iff hcos2 hu1).mpr (by linarith)
      exact htan1.trans htan2.symm
    exact Real.strictMonoOn_tan.injOn hθ₁.1 hθ₂.1 htan

/-- Any finite planar generic `(k, l)`-cup-cap-free set can be rotated by an arbitrarily small
angle to a very generic `(k, l)`-cup-cap-free set of the same cardinality (`main.tex:658`). -/
theorem exists_isVeryGeneric_isCupCapFree_of_isPlanarGeneric {k l : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPlanarGeneric (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hfree : IsCupCapFree (P : Set (EuclideanSpace ℝ (Fin 2))) k l) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      Q.card = P.card ∧ IsVeryGeneric (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapFree (Q : Set (EuclideanSpace ℝ (Fin 2))) k l := by
  classical
  obtain ⟨δ, hδpos, hδ⟩ := exists_small_planarRotate_preserves hP k l hfree
  let δ' : ℝ := min δ 1
  have hδ'pos : 0 < δ' := lt_min hδpos zero_lt_one
  have hδ'le_δ : δ' ≤ δ := min_le_left δ 1
  have hδ'le_one : δ' ≤ 1 := min_le_right δ 1
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    (P : Set (EuclideanSpace ℝ (Fin 2))) ∪ spannedLineIntersections (P : Set _)
  have hUfin : U.Finite := P.finite_toSet.union (finite_spannedLineIntersections P.finite_toSet)
  let bad : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Set ℝ := fun uv ↦
    if uv.1 ≠ uv.2 then {θ ∈ Set.Ioo (-δ') δ' | planarRotate θ uv.1 0 = planarRotate θ uv.2 0}
    else ∅
  have hbad_fin : (⋃ uv ∈ U ×ˢ U, bad uv).Finite := by
    refine (hUfin.prod hUfin).biUnion fun uv _ ↦ ?_
    dsimp only [bad]
    split_ifs with hne
    · refine Set.Subsingleton.finite fun θ₁ h₁ θ₂ h₂ ↦
        subsingleton_planarRotate_fst_eq hne
          ⟨⟨by linarith [Real.one_le_pi_div_two, h₁.1.1],
            by linarith [Real.one_le_pi_div_two, h₁.1.2]⟩, h₁.2⟩
          ⟨⟨by linarith [Real.one_le_pi_div_two, h₂.1.1],
            by linarith [Real.one_le_pi_div_two, h₂.1.2]⟩, h₂.2⟩
    · exact Set.finite_empty
  obtain ⟨θ, hθIoo, hθnot⟩ :=
    (Set.Ioo_infinite (by linarith : -δ' < δ')).exists_notMem_finite hbad_fin
  have hθδ : θ ∈ Set.Ioo (-δ) δ := ⟨by linarith [hθIoo.1], by linarith [hθIoo.2]⟩
  obtain ⟨hgen', hfree'⟩ := hδ θ hθδ
  refine ⟨P.image (planarRotate θ), Finset.card_image_of_injective P (planarRotate_injective θ),
    ?_, hfree'⟩
  have hcoe : ((P.image (planarRotate θ) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      planarRotateAffineEquiv θ '' (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.coe_image]
    ext z
    simp [planarRotateAffineEquiv_apply]
  have hunion :
      ((P.image (planarRotate θ) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∪
        spannedLineIntersections
          ((P.image (planarRotate θ) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        planarRotate θ '' U := by
    rw [hcoe, spannedLineIntersections_image_affineEquiv, ← Set.image_union]
    ext z
    simp [U, planarRotateAffineEquiv_apply]
  refine isVeryGeneric_iff.mpr ⟨hgen'.inAffineGeneralPosition, ?_⟩
  rw [hunion]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h0
  by_contra huv
  have huv' : u ≠ v := fun h ↦ huv (congrArg (planarRotate θ) h)
  apply hθnot
  refine Set.mem_iUnion₂.mpr ⟨(u, v), ⟨hu, hv⟩, ?_⟩
  dsimp only [bad]
  split_ifs
  exact ⟨hθIoo, h0⟩

/-- Existence of a very generic `(k, l)`-cup-cap-saturated point set of cardinality
$\mathrm{ram}_{\mathsf{c}}(k, \ell)$ for all $k, \ell \ge 1$ (`main.tex:658`). -/
theorem exists_isVeryGeneric_isCupCapSaturated_card_eq_ramCupCap {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = ramCupCap k l ∧ IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapSaturated k l P := by
  obtain ⟨P₀, hcard₀, hsat₀⟩ := exists_isCupCapSaturated_card_eq_ramCupCap hk hl
  obtain ⟨P, hcard, hvery, hfree⟩ :=
    exists_isVeryGeneric_isCupCapFree_of_isPlanarGeneric hsat₀.isPlanarGeneric hsat₀.isCupCapFree
  have hPcard : P.card = ramCupCap k l := hcard.trans hcard₀
  exact ⟨P, hPcard, hvery,
    isCupCapSaturated_of_card_eq_ramCupCap hk hl hvery.isPlanarGeneric hfree hPcard⟩

end RotationVeryGeneric

end Papers.arxiv_2312_01223
