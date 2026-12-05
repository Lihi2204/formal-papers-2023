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

public import Papers.arxiv_2312_01223.CupCapSaturation

/-!
# Cup–Cap Saturation Small Values, Disjoint Shadows, and Lower Bounds

This module formalizes the small-parameter values of $\mathrm{sat}_{\mathsf{c}}(k, \ell)$,
the disjoint-shadow lemma for $(k - 1)$-cups and $(\ell - 1)$-caps, and the general linear
lower bound on $\mathrm{sat}_{\mathsf{c}}(k, \ell)$ from Section 1.2 and Section 4 of Damásdi,
Dong, Scheucher, and Zeng, *Saturation results around the Erdős–Szekeres problem*
(`arXiv:2312.01223`, `main.tex`), together with the Section 5
remark providing very generic saturated sets for all small parameter cases, all under standard
Lean axioms.

## Main declarations

- **Small values of `satCupCap`**:
  `Papers.arxiv_2312_01223.isCupCapSaturated_empty_one_left`,
  `Papers.arxiv_2312_01223.isCupCapSaturated_empty_one_right`,
  `Papers.arxiv_2312_01223.satCupCap_one_left`,
  `Papers.arxiv_2312_01223.satCupCap_one_right`,
  `Papers.arxiv_2312_01223.isCupCapSaturated_singleton_two_left`,
  `Papers.arxiv_2312_01223.isCupCapSaturated_singleton_two_right`,
  `Papers.arxiv_2312_01223.card_eq_one_of_isCupCapSaturated_two_left`,
  `Papers.arxiv_2312_01223.card_eq_one_of_isCupCapSaturated_two_right`,
  `Papers.arxiv_2312_01223.satCupCap_two_left`,
  `Papers.arxiv_2312_01223.satCupCap_two_right`,
  `Papers.arxiv_2312_01223.satCupCap_three_left`,
  `Papers.arxiv_2312_01223.satCupCap_three_right`,
  `Papers.arxiv_2312_01223.satCupCap_four_four`,
  `Papers.arxiv_2312_01223.satCupCap_eq_ramCupCap_small`,
  `Papers.arxiv_2312_01223.exists_isVeryGeneric_isCupCapSaturated_of_satCupCap_eq_ramCupCap`,
  `Papers.arxiv_2312_01223.exists_isVeryGeneric_isCupCapSaturated_small`.
- **Shadows and disjoint shadows**:
  `Papers.arxiv_2312_01223.cupCapShadow`,
  `Papers.arxiv_2312_01223.cupCapShadow_def`,
  `Papers.arxiv_2312_01223.mem_cupCapShadow_iff`,
  `Papers.arxiv_2312_01223.cupCapShadow_eq_Ioo_of_nonempty`,
  `Papers.arxiv_2312_01223.cupCapShadow_eq_Ioo_of_strictMono_fst`,
  `Papers.arxiv_2312_01223.cupCapShadow_image_of_strictMono_fst`,
  `Papers.arxiv_2312_01223.IsCupCapSaturated.exists_disjoint_shadow_cups`,
  `Papers.arxiv_2312_01223.IsCupCapSaturated.exists_disjoint_shadow_caps`.
- **General linear lower bound**:
  `Papers.arxiv_2312_01223.card_inter_le_one_of_disjoint_cupCapShadow`,
  `Papers.arxiv_2312_01223.card_inter_le_one_of_disjoint_cupCapShadow_of_isCup`,
  `Papers.arxiv_2312_01223.card_inter_le_one_of_disjoint_cupCapShadow_of_isCap`,
  `Papers.arxiv_2312_01223.IsCupCapSaturated.two_mul_add_two_mul_sub_fourteen_le_card`,
  `Papers.arxiv_2312_01223.two_mul_add_two_mul_sub_fourteen_le_satCupCap`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.01223`):

- `\label{thm:sat_csmall}` (lines 524–537): `satCupCap_one_left`, `satCupCap_one_right`,
  `satCupCap_two_left`, `satCupCap_two_right`, `satCupCap_three_left`, `satCupCap_three_right`,
  `satCupCap_four_four`, and `exists_isVeryGeneric_isCupCapSaturated_small` (`main.tex:652, 658`).
- `\label{shadow}` (lines 545–559): `cupCapShadow`,
  `IsCupCapSaturated.exists_disjoint_shadow_cups`,
  `IsCupCapSaturated.exists_disjoint_shadow_caps`.
- `\label{thm:sat_c}` lower bound (lines 103–108, 634–637):
  `card_inter_le_one_of_disjoint_cupCapShadow`,
  `two_mul_add_two_mul_sub_fourteen_le_satCupCap`.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped EuclideanSpace

/-! ### 1. Cup–Cap Subset Placement Lemmas -/

section LinePlacementHelpers

private lemma subset_of_subset_insert_erase [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {C P : Finset (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hsub : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q (P : Set _)) :
    C.erase q ⊆ P := fun _ hz ↦ Finset.mem_coe.mp (by
  rcases Set.mem_insert_iff.mp (hsub (Finset.mem_of_mem_erase hz)) with rfl | hzP
  · exact absurd hz (Finset.notMem_erase _ C)
  · exact hzP)

private lemma coe_subset_of_subset_insert_notMem
    {C P : Finset (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hsub : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q (P : Set _)) (hq : q ∉ C) :
    (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set _) := fun _ hz ↦ by
  rcases Set.mem_insert_iff.mp (hsub hz) with rfl | hzP
  · exact absurd hz hq
  · exact hzP

private lemma isCup_triple {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hsl : planarSlope a b < planarSlope b c) :
    IsCup ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let seq : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a, b, c]
  have hac : a 0 < c 0 := hab.trans hbc
  have hmono : StrictMono (fun i : Fin 3 ↦ seq i 0) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [seq]
  have hcupseq : IsCupSeq seq := by
    refine ⟨hmono, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    simp [seq, hi0, hsl]
  have hset : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) = Finset.univ.image seq := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp [seq]⟩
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
  have hslope :=
    (planarSlope_lt_iff_strictBelowLine_mid (by simpa using h1q) (by simpa using hq2)).mpr hbelow
  have hcup := isCup_triple (by simpa using h1q) (by simpa using hq2) hslope
  rw [← isCap_image_planarReflectY_iff] at hcup
  have himg : ({planarReflectY p₁, planarReflectY q, planarReflectY p₂} :
      Finset (EuclideanSpace ℝ (Fin 2))).image planarReflectY = {p₁, q, p₂} := by
    ext z; simp [planarReflectY_involutive]
  rwa [himg] at hcup

private lemma card_le_three_of_isCap_of_above_all_lines
    {P D : Finset (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (hq_x : ∀ p ∈ P, p 0 ≠ q 0)
    (habove : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → StrictAboveLine p₁ p₂ q)
    (hsub : (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q (P : Set _))
    (hcap : IsCap D) (hqD : q ∈ D) :
    D.card ≤ 3 := by
  classical
  let D' := D.erase q
  have hD'P : D' ⊆ P := subset_of_subset_insert_erase hsub
  have h_one_side : ∀ (F : Finset (EuclideanSpace ℝ (Fin 2))),
      F ⊆ D' → (∀ z ∈ F, z 0 < q 0) ∨ (∀ z ∈ F, q 0 < z 0) → F.card ≤ 1 := by
    intro F hFD' hside
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have haD' := hFD' ha; have hbD' := hFD' hb
    have h0ne := hcap.isPlanarGeneric.fst_ne
      (Finset.mem_of_mem_erase haD') (Finset.mem_of_mem_erase hbD') hab
    have htri_sub : ({a, b, q} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ D := by
      simp [Finset.insert_subset_iff, Finset.mem_of_mem_erase haD',
        Finset.mem_of_mem_erase hbD', hqD]
    have haq : a ≠ q := fun h ↦ Finset.notMem_erase a D (h ▸ haD')
    have hbq : b ≠ q := fun h ↦ Finset.notMem_erase b D (h ▸ hbD')
    have hcard3 : ({a, b, q} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, haq]), Finset.card_pair hbq]
    have htri_cup : IsCup ({a, b, q} : Finset _) := by
      rcases hside with hL | hR
      · rcases lt_or_gt_of_ne h0ne with hlt | hlt
        · exact isCup_triple hlt (hL b hb)
            ((planarSlope_lt_iff_strictAboveLine_right hlt (hL b hb)).mpr
              (habove a (hD'P haD') b (hD'P hbD') hab))
        · have hset : ({a, b, q} : Finset _) = {b, a, q} := by ext; simp; tauto
          rw [hset]
          exact isCup_triple hlt (hL a ha)
            ((planarSlope_lt_iff_strictAboveLine_right hlt (hL a ha)).mpr
              (habove b (hD'P hbD') a (hD'P haD') hab.symm))
      · rcases lt_or_gt_of_ne h0ne with hlt | hlt
        · have hset : ({a, b, q} : Finset _) = {q, a, b} := by ext; simp; tauto
          rw [hset]
          exact isCup_triple (hR a ha) hlt
            ((planarSlope_lt_iff_strictAboveLine_left (hR a ha) hlt).mpr
              (habove a (hD'P haD') b (hD'P hbD') hab))
        · have hset : ({a, b, q} : Finset _) = {q, b, a} := by ext; simp; tauto
          rw [hset]
          exact isCup_triple (hR b hb) hlt
            ((planarSlope_lt_iff_strictAboveLine_left (hR b hb) hlt).mpr
              (habove b (hD'P hbD') a (hD'P haD') hab.symm))
    exact not_isCap_of_isCup_of_three_le htri_cup (hcap.subset htri_sub) (by omega)
  let DL := D'.filter (fun z ↦ z 0 < q 0)
  let DR := D'.filter (fun z ↦ q 0 < z 0)
  have hDL : DL.card ≤ 1 :=
    h_one_side DL (Finset.filter_subset _ _) (Or.inl fun z hz ↦ (Finset.mem_filter.mp hz).2)
  have hDR : DR.card ≤ 1 :=
    h_one_side DR (Finset.filter_subset _ _) (Or.inr fun z hz ↦ (Finset.mem_filter.mp hz).2)
  have hpart : D' ⊆ DL ∪ DR := fun z hz ↦ by
    rcases lt_or_gt_of_ne (hq_x z (hD'P hz)) with hlt | hgt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hgt⟩)
  have hD'card : D'.card ≤ 2 :=
    (Finset.card_le_card hpart).trans ((Finset.card_union_le DL DR).trans (by omega))
  have hDcard : D.card = D'.card + 1 := (Finset.card_erase_add_one hqD).symm
  omega

private lemma not_exists_both_sides_of_isCup_of_above_all_lines
    {P C : Finset (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    (habove : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → StrictAboveLine p₁ p₂ q)
    (hsub : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q (P : Set _))
    (hcup : IsCup C) (hqC : q ∈ C) :
    ¬ ∃ a ∈ C.erase q, ∃ b ∈ C.erase q, a 0 < q 0 ∧ q 0 < b 0 := by
  classical
  rintro ⟨a, ha, b, hb, ha0, hb0⟩
  have hC'P := subset_of_subset_insert_erase hsub
  have hab : a ≠ b := fun h ↦ by rw [h] at ha0; linarith
  have htri_sub : ({a, q, b} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ C := by
    simp [Finset.insert_subset_iff, Finset.mem_of_mem_erase ha,
      Finset.mem_of_mem_erase hb, hqC]
  have haq : a ≠ q := fun h ↦ lt_irrefl _ (h ▸ ha0)
  have hqb : q ≠ b := fun h ↦ lt_irrefl _ (h ▸ hb0)
  have hcard3 : ({a, q, b} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [haq, hab]), Finset.card_pair hqb]
  exact not_isCap_of_isCup_of_three_le (hcup.subset htri_sub)
    (isCap_triple_of_strictAboveLine_mid ha0 hb0 (habove a (hC'P ha) b (hC'P hb) hab)) (by omega)

end LinePlacementHelpers

/-! ### 2. Small Values of $\mathrm{sat}_{\mathsf{c}}(k, \ell)$ (`thm:sat_csmall`) -/

section SmallSaturationValues

/-- For every `l ≥ 1`, the empty set is `(1, l)`-cup-cap-saturated. -/
theorem isCupCapSaturated_empty_one_left {l : ℕ} (hl : 1 ≤ l) :
    IsCupCapSaturated 1 l (∅ : Finset (EuclideanSpace ℝ (Fin 2))) := by
  rw [isCupCapSaturated_iff]
  refine ⟨by simp [isPlanarGeneric_empty], ⟨?_, ?_⟩, fun q _ _ hfree ↦ ?_⟩
  · rintro ⟨C, hC, hcard, _⟩
    have := Finset.subset_empty.mp (Finset.coe_subset.mp hC); subst this; simp at hcard
  · rintro ⟨D, hD, hcard, _⟩
    have := Finset.subset_empty.mp (Finset.coe_subset.mp hD); subst this; simp at hcard; omega
  · exact hfree.1 ⟨{q}, by simp, by simp, isCup_singleton q⟩

/-- Symmetric case: for every `k ≥ 1`, the empty set is `(k, 1)`-cup-cap-saturated. -/
theorem isCupCapSaturated_empty_one_right {k : ℕ} (hk : 1 ≤ k) :
    IsCupCapSaturated k 1 (∅ : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rw [← Finset.image_empty planarReflectY, isCupCapSaturated_image_planarReflectY_iff]
  exact isCupCapSaturated_empty_one_left hk

/-- Part 1 of `thm:sat_csmall` (`main.tex:526`): `satCupCap 1 l = 0` for `1 ≤ l`. -/
@[simp]
theorem satCupCap_one_left {l : ℕ} (hl : 1 ≤ l) : satCupCap 1 l = 0 :=
  Nat.eq_zero_of_le_zero ((isCupCapSaturated_empty_one_left hl).satCupCap_le_card)

/-- Symmetric Part 1 of `thm:sat_csmall`: `satCupCap k 1 = 0` for `1 ≤ k`. -/
@[simp]
theorem satCupCap_one_right {k : ℕ} (hk : 1 ≤ k) : satCupCap k 1 = 0 := by
  rw [satCupCap_comm, satCupCap_one_left hk]

theorem satCupCap_one_left_eq_ramCupCap {l : ℕ} (hl : 1 ≤ l) :
    satCupCap 1 l = ramCupCap 1 l := by rw [satCupCap_one_left hl, ramCupCap_one_left]

theorem satCupCap_one_right_eq_ramCupCap {k : ℕ} (hk : 1 ≤ k) :
    satCupCap k 1 = ramCupCap k 1 := by rw [satCupCap_one_right hk, ramCupCap_one_right]

/-- For every `l ≥ 2` and point `p`, `{p}` is `(2, l)`-cup-cap-saturated. -/
theorem isCupCapSaturated_singleton_two_left {l : ℕ} (hl : 2 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsCupCapSaturated 2 l ({p} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rw [isCupCapSaturated_iff]
  refine ⟨by rw [Finset.coe_singleton]; exact isPlanarGeneric_singleton p, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨C, hCP, hcard, _⟩
    have hle := Finset.card_le_card (Finset.coe_subset.mp hCP)
    rw [hcard, Finset.card_singleton] at hle; omega
  · rintro ⟨D, hDP, hcard, _⟩
    have hle := Finset.card_le_card (Finset.coe_subset.mp hDP)
    rw [hcard, Finset.card_singleton] at hle; omega
  · intro q hqP hqgen hqfree
    have hqp : q ≠ p := by simpa using hqP
    have h0ne := hqgen.fst_ne (Set.mem_insert_of_mem _ (by simp)) (Set.mem_insert _ _) hqp.symm
    refine hqfree.1 ⟨{p, q}, ?_, Finset.card_pair hqp.symm, isCup_pair_of_fst_ne h0ne⟩
    simp [Set.insert_subset_iff]

/-- Symmetric case: for every `k ≥ 2` and point `p`, `{p}` is `(k, 2)`-cup-cap-saturated. -/
theorem isCupCapSaturated_singleton_two_right {k : ℕ} (hk : 2 ≤ k)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsCupCapSaturated k 2 ({p} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have himg : ({planarReflectY p} : Finset (EuclideanSpace ℝ (Fin 2))).image planarReflectY =
      {p} := by ext z; simp [planarReflectY_involutive]
  rw [← himg, isCupCapSaturated_image_planarReflectY_iff]
  exact isCupCapSaturated_singleton_two_left hk (planarReflectY p)

/-- The empty set is not `(2, l)`-cup-cap-saturated when `2 ≤ l`. -/
theorem not_isCupCapSaturated_empty_two_left {l : ℕ} (hl : 2 ≤ l) :
    ¬ IsCupCapSaturated 2 l (∅ : Finset (EuclideanSpace ℝ (Fin 2))) := by
  intro hsat
  refine hsat.not_isCupCapFree_insert (q := planarPoint 0 0) (by simp)
    (by simp [isPlanarGeneric_singleton]) ⟨?_, ?_⟩
  · rintro ⟨C, hC, hcard, _⟩
    have hle := Finset.card_le_card (fun z hz ↦ by simpa using hC hz : C ⊆ {planarPoint 0 0})
    rw [hcard, Finset.card_singleton] at hle; omega
  · rintro ⟨D, hD, hcard, _⟩
    have hle := Finset.card_le_card (fun z hz ↦ by simpa using hD hz : D ⊆ {planarPoint 0 0})
    rw [hcard, Finset.card_singleton] at hle; omega

theorem ramCupCap_two_left {l : ℕ} (hl : 2 ≤ l) : ramCupCap 2 l = 1 := by
  rw [ramCupCap_def]; exact planarCupCapRamsey_two_left hl

theorem ramCupCap_two_right {k : ℕ} (hk : 2 ≤ k) : ramCupCap k 2 = 1 := by
  rw [ramCupCap_comm, ramCupCap_two_left hk]

/-- Part 2 of `thm:sat_csmall` (`main.tex:527`): `satCupCap 2 l = 1` for `2 ≤ l`. -/
theorem satCupCap_two_left {l : ℕ} (hl : 2 ≤ l) : satCupCap 2 l = 1 := by
  refine le_antisymm
    (((isCupCapSaturated_singleton_two_left hl (planarPoint 0 0)).satCupCap_le_card).trans
      (by simp)) ?_
  rw [satCupCap_def]
  refine le_csInf (nonempty_setOf_isCupCapSaturated (by omega) (by omega))
    fun n ⟨P, hcard, hsat⟩ ↦ ?_
  rw [← hcard]; by_contra! hlt
  have hemp : P = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hemp; exact not_isCupCapSaturated_empty_two_left hl hsat

/-- Symmetric Part 2 of `thm:sat_csmall`: `satCupCap k 2 = 1` for `2 ≤ k`. -/
theorem satCupCap_two_right {k : ℕ} (hk : 2 ≤ k) : satCupCap k 2 = 1 := by
  rw [satCupCap_comm, satCupCap_two_left hk]

/-- Every `(2, l)`-cup-cap-saturated point set (`2 ≤ l`) is a singleton. -/
theorem card_eq_one_of_isCupCapSaturated_two_left {l : ℕ} (hl : 2 ≤ l)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsCupCapSaturated 2 l P) : P.card = 1 := by
  classical
  have hle : P.card ≤ 1 := by_contra fun hgt ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    exact h.isCupCapFree.1 ⟨{a, b}, fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz; rcases hz with rfl | rfl <;> assumption,
      Finset.card_pair hab, isCup_pair_of_fst_ne (h.isPlanarGeneric.fst_ne ha hb hab)⟩
  have hge : 1 ≤ P.card := by_contra fun h0 ↦ by
    have hP : P = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hP
    exact not_isCupCapSaturated_empty_two_left hl h
  omega

/-- Symmetric case: every `(k, 2)`-cup-cap-saturated point set (`2 ≤ k`) is a singleton. -/
theorem card_eq_one_of_isCupCapSaturated_two_right {k : ℕ} (hk : 2 ≤ k)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsCupCapSaturated k 2 P) : P.card = 1 := by
  classical
  have h1 := card_eq_one_of_isCupCapSaturated_two_left hk
    ((isCupCapSaturated_image_planarReflectY_iff P).mpr h)
  rwa [Finset.card_image_of_injective P planarReflectY_injective] at h1

theorem satCupCap_two_left_eq_ramCupCap {l : ℕ} (hl : 2 ≤ l) :
    satCupCap 2 l = ramCupCap 2 l := by rw [satCupCap_two_left hl, ramCupCap_two_left hl]

theorem satCupCap_two_right_eq_ramCupCap {k : ℕ} (hk : 2 ≤ k) :
    satCupCap k 2 = ramCupCap k 2 := by rw [satCupCap_two_right hk, ramCupCap_two_right hk]

theorem ramCupCap_three_left {l : ℕ} (hl : 2 ≤ l) : ramCupCap 3 l = l - 1 := by
  rw [ramCupCap_def]; exact planarCupCapRamsey_three_left hl

theorem ramCupCap_three_right {k : ℕ} (hk : 2 ≤ k) : ramCupCap k 3 = k - 1 := by
  rw [ramCupCap_comm, ramCupCap_three_left hk]

/-- Part 3 of `thm:sat_csmall` (`main.tex:528`): `satCupCap 3 l = l - 1` for `3 ≤ l`,
proved via `IsCupCapSaturated.hasCap_pred`. -/
theorem satCupCap_three_left {l : ℕ} (hl : 3 ≤ l) : satCupCap 3 l = l - 1 := by
  refine le_antisymm
    ((satCupCap_le_ramCupCap 3 l).trans (le_of_eq (ramCupCap_three_left (by omega)))) ?_
  rw [satCupCap_def]
  refine le_csInf (nonempty_setOf_isCupCapSaturated (by omega) (by omega))
    fun n ⟨P, hcard, hsat⟩ ↦ ?_
  obtain ⟨D, hDP, hDcard, _⟩ := hsat.hasCap_pred (by omega) (by omega)
  rw [← hcard, ← hDcard]; exact Finset.card_le_card (Finset.coe_subset.mp hDP)

/-- Symmetric Part 3 of `thm:sat_csmall`: `satCupCap k 3 = k - 1` for `3 ≤ k`,
proved via `IsCupCapSaturated.hasCup_pred`. -/
theorem satCupCap_three_right {k : ℕ} (hk : 3 ≤ k) : satCupCap k 3 = k - 1 := by
  refine le_antisymm
    ((satCupCap_le_ramCupCap k 3).trans (le_of_eq (ramCupCap_three_right (by omega)))) ?_
  rw [satCupCap_def]
  refine le_csInf (nonempty_setOf_isCupCapSaturated (by omega) (by omega))
    fun n ⟨P, hcard, hsat⟩ ↦ ?_
  obtain ⟨C, hCP, hCcard, _⟩ := hsat.hasCup_pred (by omega) (by omega)
  rw [← hcard, ← hCcard]; exact Finset.card_le_card (Finset.coe_subset.mp hCP)

theorem satCupCap_three_left_eq_ramCupCap {l : ℕ} (hl : 3 ≤ l) : satCupCap 3 l = ramCupCap 3 l :=
  (satCupCap_three_left hl).trans (ramCupCap_three_left (by omega)).symm

theorem satCupCap_three_right_eq_ramCupCap {k : ℕ} (hk : 3 ≤ k) : satCupCap k 3 = ramCupCap k 3 :=
  (satCupCap_three_right hk).trans (ramCupCap_three_right (by omega)).symm

theorem ramCupCap_four_four : ramCupCap 4 4 = 6 := by
  rw [ramCupCap_def]; exact planarCupCapRamsey_four_four

private lemma image_sdiff_planarReflectY [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P L : Finset (EuclideanSpace ℝ (Fin 2))) :
    (P \ L).image planarReflectY = P.image planarReflectY \ L.image planarReflectY := by
  ext z; simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨w, ⟨hwP, hwL⟩, rfl⟩
    exact ⟨⟨w, hwP, rfl⟩, fun ⟨_, huL, huw⟩ ↦ hwL (planarReflectY_injective huw ▸ huL)⟩
  · rintro ⟨⟨w, hwP, rfl⟩, hnot⟩
    exact ⟨w, ⟨hwP, fun hwL ↦ hnot ⟨w, hwL, rfl⟩⟩, rfl⟩

private lemma isCup_sdiff_of_card_le_five
    {P L : Finset (EuclideanSpace ℝ (Fin 2))} (hsat : IsCupCapSaturated 4 4 P)
    (hLP : L ⊆ P) (hL : L.card = 2) (hP5 : P.card ≤ 5) {x_star : ℝ}
    (hx_ne : ∀ z ∈ P, z 0 ≠ x_star) (h_lt : ∀ z ∈ P, z 0 < x_star → z ∈ L)
    (h_gt : ∀ z ∈ P, x_star < z 0 → z ∈ P \ L) :
    IsCup (P \ L) ∧ (P \ L).card = 3 := by
  classical
  have hPL_card : (P \ L).card ≤ 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hLP, hL]; omega
  obtain ⟨q, hq0, hqP, hqgen, habove⟩ :=
    exists_snd_above_all_lines P hsat.isPlanarGeneric hx_ne
  rcases hsat.hasCup_or_hasCap_insert hqP hqgen with
    ⟨C, hCS, hCcard, hC⟩ | ⟨D, hDS, hDcard, hD⟩
  · have hqC : q ∈ C := by
      by_contra hnot
      exact hsat.isCupCapFree.1 ⟨C, coe_subset_of_subset_insert_notMem hCS hnot, hCcard, hC⟩
    let C' := C.erase q
    have hC'card : C'.card = 3 := by rw [Finset.card_erase_of_mem hqC, hCcard]
    have hC'P : C' ⊆ P := subset_of_subset_insert_erase hCS
    have hnoBoth := not_exists_both_sides_of_isCup_of_above_all_lines habove hCS hC hqC
    have hnotLeft : ¬ ∀ z ∈ C', z 0 < q 0 := fun hleft ↦ by
      have hle := (Finset.card_le_card fun z hz ↦ h_lt z (hC'P hz) (hq0 ▸ hleft z hz)).trans hL.le
      omega
    push Not at hnotLeft
    obtain ⟨b, hbC', hqleb⟩ := hnotLeft
    have hqb : q 0 < b 0 := lt_of_le_of_ne hqleb (hq0 ▸ (hx_ne b (hC'P hbC')).symm)
    have hsubR : C' ⊆ P \ L := fun z hz ↦ h_gt z (hC'P hz) (hq0 ▸ by
      rcases lt_or_gt_of_ne (hq0 ▸ hx_ne z (hC'P hz)) with hlt | hgt
      · exact absurd ⟨z, hz, b, hbC', hlt, hqb⟩ hnoBoth
      · exact hgt)
    have hEq : C' = P \ L := Finset.eq_of_subset_of_card_le hsubR (by omega)
    exact ⟨hEq ▸ hC.subset (Finset.erase_subset q C), hEq ▸ hC'card⟩
  · have hqD : q ∈ D := by
      by_contra hnot
      exact hsat.isCupCapFree.2 ⟨D, coe_subset_of_subset_insert_notMem hDS hnot, hDcard, hD⟩
    have hle3 := card_le_three_of_isCap_of_above_all_lines
      (fun p hp ↦ hq0 ▸ hx_ne p hp) habove hDS hD hqD
    omega

/-- Part 4 of `thm:sat_csmall` (`main.tex:529, 536`): `satCupCap 4 4 = 6`. -/
theorem satCupCap_four_four : satCupCap 4 4 = 6 := by
  classical
  refine le_antisymm ((satCupCap_le_ramCupCap 4 4).trans (le_of_eq ramCupCap_four_four)) ?_
  rw [satCupCap_def]
  refine le_csInf (nonempty_setOf_isCupCapSaturated (by omega) (by omega))
    fun n ⟨P, hcard, hsat⟩ ↦ ?_
  rw [← hcard]; by_contra! hlt
  have hm5 : P.card ≤ 5 := by omega
  by_cases hm2 : P.card ≤ 2
  · obtain ⟨x, hx⟩ := exists_fst_gt_finset P
    obtain ⟨q, _, hqP, hqgen, _⟩ :=
      exists_snd_above_all_lines P hsat.isPlanarGeneric (fun p hp ↦ (hx p hp).ne)
    refine hsat.not_isCupCapFree_insert hqP hqgen ⟨?_, ?_⟩
    · rintro ⟨C, hCS, hCcard, _⟩
      have hle := Finset.card_le_card (fun z hz ↦ by simpa using hCS hz : C ⊆ insert q P)
      rw [Finset.card_insert_of_notMem hqP, hCcard] at hle; omega
    · rintro ⟨D, hDS, hDcard, _⟩
      have hle := Finset.card_le_card (fun z hz ↦ by simpa using hDS hz : D ⊆ insert q P)
      rw [Finset.card_insert_of_notMem hqP, hDcard] at hle; omega
  · have hm3 : 3 ≤ P.card := by omega
    obtain ⟨p, hrange, hmono⟩ := exists_strictMono_fst_range_eq P hsat.isPlanarGeneric
    let i₀ : Fin P.card := ⟨0, by omega⟩
    let i₁ : Fin P.card := ⟨1, by omega⟩
    let i₂ : Fin P.card := ⟨2, by omega⟩
    have hx01 : p i₀ 0 < p i₁ 0 := hmono (by simp [i₀, i₁, Fin.lt_def])
    have hx12 : p i₁ 0 < p i₂ 0 := hmono (by simp [i₁, i₂, Fin.lt_def])
    let x_star : ℝ := (p i₁ 0 + p i₂ 0) / 2
    have hx_left : p i₁ 0 < x_star := by dsimp [x_star]; linarith
    have hx_right : x_star < p i₂ 0 := by dsimp [x_star]; linarith
    have hx_ne : ∀ z ∈ P, z 0 ≠ x_star := fun z hz hzx ↦ by
      have hz' : z ∈ (P : Set _) := hz; rw [← hrange] at hz'; rcases hz' with ⟨j, rfl⟩
      rcases (by change j.1 ≤ 1 ∨ 2 ≤ j.1; omega : j ≤ i₁ ∨ i₂ ≤ j) with hj | hj
      · have := hmono.monotone hj; linarith
      · have := hmono.monotone hj; linarith
    let L : Finset (EuclideanSpace ℝ (Fin 2)) := {p i₀, p i₁}
    have hLP : L ⊆ P := fun z hz ↦ by
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_coe.mp (hrange ▸ Set.mem_range_self _)
    have hLcard : L.card = 2 := Finset.card_pair fun h ↦ hx01.ne (congrArg (fun z ↦ z 0) h)
    have h_lt : ∀ z ∈ P, z 0 < x_star → z ∈ L := fun z hz hzx ↦ by
      have hz' : z ∈ (P : Set _) := hz; rw [← hrange] at hz'; rcases hz' with ⟨j, rfl⟩
      have hj2 : j.1 < 2 := by
        by_contra! hge
        have := hmono.monotone (Fin.le_def.mpr hge : i₂ ≤ j); linarith
      rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h0 | h1
      · rw [show j = i₀ from Fin.ext h0]; exact Finset.mem_insert_self _ _
      · rw [show j = i₁ from Fin.ext h1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h_gt : ∀ z ∈ P, x_star < z 0 → z ∈ P \ L := fun z hz hzx ↦
      Finset.mem_sdiff.mpr ⟨hz, fun hzL ↦ by
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hzL
        rcases hzL with rfl | rfl <;> linarith⟩
    obtain ⟨hCupR, hCardR⟩ := isCup_sdiff_of_card_le_five hsat hLP hLcard hm5 hx_ne h_lt h_gt
    have himg_fst : ∀ {Q : Finset _} {z}, z ∈ Q.image planarReflectY → ∃ w ∈ Q, w 0 = z 0 ∧
        planarReflectY w = z := fun hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact ⟨w, hw, by simp, rfl⟩
    have hsat' := (isCupCapSaturated_image_planarReflectY_iff P).mpr hsat
    have hL'card : (L.image planarReflectY).card = 2 := by
      rw [Finset.card_image_of_injective _ planarReflectY_injective, hLcard]
    have hP'5 : (P.image planarReflectY).card ≤ 5 := by
      rw [Finset.card_image_of_injective _ planarReflectY_injective]; exact hm5
    have hx_ne' : ∀ z ∈ P.image planarReflectY, z 0 ≠ x_star := fun z hz ↦ by
      obtain ⟨w, hw, h0, _⟩ := himg_fst hz; exact h0 ▸ hx_ne w hw
    have h_lt' : ∀ z ∈ P.image planarReflectY, z 0 < x_star → z ∈ L.image planarReflectY :=
      fun z hz hlt' ↦ by
        obtain ⟨w, hw, h0, rfl⟩ := himg_fst hz
        exact Finset.mem_image_of_mem _ (h_lt w hw (h0.symm ▸ hlt'))
    have h_gt' : ∀ z ∈ P.image planarReflectY,
        x_star < z 0 → z ∈ P.image planarReflectY \ L.image planarReflectY := fun z hz hgt' ↦ by
      obtain ⟨w, hw, h0, rfl⟩ := himg_fst hz
      rw [← image_sdiff_planarReflectY]
      exact Finset.mem_image_of_mem _ (h_gt w hw (h0.symm ▸ hgt'))
    obtain ⟨hCupR', _⟩ := isCup_sdiff_of_card_le_five hsat'
      (Finset.image_subset_image hLP) hL'card hP'5 hx_ne' h_lt' h_gt'
    rw [← image_sdiff_planarReflectY, isCup_image_planarReflectY_iff] at hCupR'
    exact not_isCap_of_isCup_of_three_le hCupR hCupR' (by omega)

theorem satCupCap_four_four_eq_ramCupCap : satCupCap 4 4 = ramCupCap 4 4 := by
  rw [satCupCap_four_four, ramCupCap_four_four]

/-- Equality `satCupCap k l = ramCupCap k l` for all small parameter pairs
(`main.tex:524-531, 652`). -/
theorem satCupCap_eq_ramCupCap_small {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsmall : k ≤ 3 ∨ l ≤ 3 ∨ (k = 4 ∧ l = 4)) :
    satCupCap k l = ramCupCap k l := by
  have hleft : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a ≤ 3 → satCupCap a b = ramCupCap a b := by
    intro a b ha hb ha3
    rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl
    · exact satCupCap_one_left_eq_ramCupCap hb
    · rcases eq_or_lt_of_le hb with rfl | hb2
      · exact satCupCap_one_right_eq_ramCupCap (by omega)
      · exact satCupCap_two_left_eq_ramCupCap (by omega)
    · rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
      · exact satCupCap_one_right_eq_ramCupCap (by omega)
      · exact satCupCap_two_right_eq_ramCupCap (by omega)
      · exact satCupCap_three_left_eq_ramCupCap hb3
  rcases hsmall with hk3 | hl3 | ⟨rfl, rfl⟩
  · exact hleft hk hl hk3
  · rw [satCupCap_comm, ramCupCap_comm]; exact hleft hl hk hl3
  · exact satCupCap_four_four_eq_ramCupCap

/-- Whenever `satCupCap k l = ramCupCap k l` with `1 ≤ k`, `1 ≤ l`, rotational perturbation
yields a very generic `(k, l)`-cup-cap-saturated set of cardinality `satCupCap k l`
(`main.tex:658`). -/
theorem exists_isVeryGeneric_isCupCapSaturated_of_satCupCap_eq_ramCupCap {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (heq : satCupCap k l = ramCupCap k l) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = satCupCap k l ∧ IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapSaturated k l P := by
  obtain ⟨P, hcard, hvery, hsat⟩ :=
    exists_isVeryGeneric_isCupCapSaturated_card_eq_ramCupCap hk hl
  exact ⟨P, hcard.trans heq.symm, hvery, hsat⟩

/-- Existence of a very generic `(k, l)`-cup-cap-saturated point set of minimum cardinality
`satCupCap k l` for every small parameter pair covered by `thm:sat_csmall` (`main.tex:652`). -/
theorem exists_isVeryGeneric_isCupCapSaturated_small {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsmall : k ≤ 3 ∨ l ≤ 3 ∨ (k = 4 ∧ l = 4)) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = satCupCap k l ∧ IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapSaturated k l P :=
  exists_isVeryGeneric_isCupCapSaturated_of_satCupCap_eq_ramCupCap hk hl
    (satCupCap_eq_ramCupCap_small hk hl hsmall)

end SmallSaturationValues

/-! ### 3. Shadows and the Disjoint Shadows Lemma (`lem:shadow`) -/

section CupCapShadows

/-- The **shadow** of a planar point set `C` (`main.tex:545`), defined as the open interval
between its minimum and maximum $x$-coordinates (empty when `C.card ≤ 1`). -/
def cupCapShadow (C : Finset (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  {x : ℝ | ∃ p ∈ C, ∃ q ∈ C, p 0 < x ∧ x < q 0}

theorem cupCapShadow_def (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    cupCapShadow C = {x : ℝ | ∃ p ∈ C, ∃ q ∈ C, p 0 < x ∧ x < q 0} := by rfl

@[simp, grind =]
theorem mem_cupCapShadow_iff {C : Finset (EuclideanSpace ℝ (Fin 2))} {x : ℝ} :
    x ∈ cupCapShadow C ↔ ∃ p ∈ C, ∃ q ∈ C, p 0 < x ∧ x < q 0 := by rfl

@[simp]
theorem cupCapShadow_empty :
    cupCapShadow (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  ext x; simp

@[simp]
theorem cupCapShadow_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    cupCapShadow ({p} : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  ext x; simp only [mem_cupCapShadow_iff, Finset.mem_singleton, Set.mem_empty_iff_false,
    iff_false, not_exists, not_and]
  rintro a rfl b rfl h1 h2; linarith

theorem cupCapShadow_mono {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2))} (h : C₁ ⊆ C₂) :
    cupCapShadow C₁ ⊆ cupCapShadow C₂ := fun _ ⟨p, hp, q, hq, hpx, hxq⟩ ↦
  ⟨p, h hp, q, h hq, hpx, hxq⟩

theorem cupCapShadow_eq_Ioo_of_nonempty {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hC : C.Nonempty) :
    cupCapShadow C =
      Set.Ioo ((C.image (fun p ↦ p 0)).min' (hC.image _))
        ((C.image (fun p ↦ p 0)).max' (hC.image _)) := by
  ext x; simp only [mem_cupCapShadow_iff, Set.mem_Ioo]; constructor
  · rintro ⟨p, hp, q, hq, hpx, hxq⟩
    have hmin := Finset.min'_le (C.image (fun p ↦ p 0)) (p 0) (Finset.mem_image_of_mem _ hp)
    have hmax := Finset.le_max' (C.image (fun p ↦ p 0)) (q 0) (Finset.mem_image_of_mem _ hq)
    exact ⟨lt_of_le_of_lt hmin hpx, lt_of_lt_of_le hxq hmax⟩
  · rintro ⟨hmin, hmax⟩
    obtain ⟨p, hp, hp0⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hC.image fun p ↦ p 0))
    obtain ⟨q, hq, hq0⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hC.image fun p ↦ p 0))
    exact ⟨p, hp, q, hq, hp0.symm ▸ hmin, hq0.symm ▸ hmax⟩

theorem cupCapShadow_eq_Ioo_of_strictMono_fst {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hmono : StrictMono (fun i ↦ p i 0))
    {C : Finset (EuclideanSpace ℝ (Fin 2))} (hrange : Set.range p = (C : Set _)) :
    cupCapShadow C = Set.Ioo (p ⟨0, by omega⟩ 0) (p ⟨k - 1, by omega⟩ 0) := by
  have hmem : ∀ i : Fin k, p i ∈ C := fun i ↦ Finset.mem_coe.mp (hrange ▸ Set.mem_range_self i)
  have hC : C.Nonempty := ⟨p ⟨0, by omega⟩, hmem ⟨0, by omega⟩⟩
  rw [cupCapShadow_eq_Ioo_of_nonempty hC]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  have hmin : (C.image f).min' (hC.image f) = p ⟨0, by omega⟩ 0 := by
    refine le_antisymm (Finset.min'_le (C.image f) (p ⟨0, by omega⟩ 0)
      (Finset.mem_image_of_mem f (hmem ⟨0, by omega⟩))) ?_
    refine Finset.le_min' (C.image f) (hC.image f) (p ⟨0, by omega⟩ 0) fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    have hz' : z ∈ (C : Set _) := hz; rw [← hrange] at hz'; rcases hz' with ⟨j, rfl⟩
    exact hmono.monotone (by change 0 ≤ j.1; omega)
  have hmax : (C.image f).max' (hC.image f) = p ⟨k - 1, by omega⟩ 0 := by
    refine le_antisymm ?_ (Finset.le_max' (C.image f) (p ⟨k - 1, by omega⟩ 0)
      (Finset.mem_image_of_mem f (hmem ⟨k - 1, by omega⟩)))
    refine Finset.max'_le (C.image f) (hC.image f) (p ⟨k - 1, by omega⟩ 0) fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    have hz' : z ∈ (C : Set _) := hz; rw [← hrange] at hz'; rcases hz' with ⟨j, rfl⟩
    exact hmono.monotone (by change j.1 ≤ k - 1; omega)
  exact congrArg₂ Set.Ioo hmin hmax

theorem cupCapShadow_image_of_strictMono_fst {n : ℕ}
    {p : Fin (n + 2) → EuclideanSpace ℝ (Fin 2)} (hmono : StrictMono (fun i ↦ p i 0)) :
    cupCapShadow (Finset.univ.image p) = Set.Ioo (p 0 0) (p (Fin.last (n + 1)) 0) := by
  have hrange : Set.range p = ((Finset.univ.image p : Finset _) : Set _) := by ext z; simp
  exact cupCapShadow_eq_Ioo_of_strictMono_fst (by omega : 2 ≤ n + 2) hmono hrange

theorem cupCapShadow_eq_Ioo_of_isCup {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsCup C)
    (hcard : 2 ≤ C.card) :
    ∃ p : Fin C.card → EuclideanSpace ℝ (Fin 2), Set.range p = (C : Set _) ∧ IsCupSeq p ∧
      cupCapShadow C = Set.Ioo (p ⟨0, by omega⟩ 0) (p ⟨C.card - 1, by omega⟩ 0) := by
  rcases hC with ⟨p, hrange, hp⟩
  exact ⟨p, hrange, hp, cupCapShadow_eq_Ioo_of_strictMono_fst hcard hp.1 hrange⟩

theorem cupCapShadow_eq_Ioo_of_isCap {C : Finset (EuclideanSpace ℝ (Fin 2))} (hC : IsCap C)
    (hcard : 2 ≤ C.card) :
    ∃ p : Fin C.card → EuclideanSpace ℝ (Fin 2), Set.range p = (C : Set _) ∧ IsCapSeq p ∧
      cupCapShadow C = Set.Ioo (p ⟨0, by omega⟩ 0) (p ⟨C.card - 1, by omega⟩ 0) := by
  rcases hC with ⟨p, hrange, hp⟩
  exact ⟨p, hrange, hp, cupCapShadow_eq_Ioo_of_strictMono_fst hcard hp.1 hrange⟩

theorem nonempty_cupCapShadow_of_two_le {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn (fun p ↦ p 0) (C : Set (EuclideanSpace ℝ (Fin 2))))
    (hcard : 2 ≤ C.card) :
    (cupCapShadow C).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  rcases lt_or_gt_of_ne (fun h ↦ hab (hinj ha hb h)) with hlt | hlt
  · exact ⟨(a 0 + b 0) / 2, a, ha, b, hb, by linarith, by linarith⟩
  · exact ⟨(b 0 + a 0) / 2, b, hb, a, ha, by linarith, by linarith⟩

@[simp]
theorem cupCapShadow_image_planarReflectY [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    cupCapShadow (C.image planarReflectY) = cupCapShadow C := by
  ext x; simp only [mem_cupCapShadow_iff, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, h1, h2⟩ ↦
      ⟨p, hp, q, hq, by simpa using h1, by simpa using h2⟩,
    fun ⟨p, hp, q, hq, h1, h2⟩ ↦ ⟨planarReflectY p, ⟨p, hp, rfl⟩,
      planarReflectY q, ⟨q, hq, rfl⟩, by simpa using h1, by simpa using h2⟩⟩

/-- **Disjoint shadows lemma for cups (`\label{shadow}`, `main.tex:547-559`)**:
for `4 ≤ k` and `4 ≤ l`, every `(k, l)`-cup-cap-saturated set `P` contains two `(k - 1)`-cups
whose shadows are disjoint. -/
theorem IsCupCapSaturated.exists_disjoint_shadow_cups {k l : ℕ} (hk : 4 ≤ k) (hl : 4 ≤ l)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsCupCapSaturated k l P) :
    ∃ C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2)),
      C₁ ⊆ P ∧ C₂ ⊆ P ∧ C₁.card = k - 1 ∧ C₂.card = k - 1 ∧
        IsCup C₁ ∧ IsCup C₂ ∧ Disjoint (cupCapShadow C₁) (cupCapShadow C₂) := by
  classical
  by_contra hnoDisj
  let ℱ := P.powerset.filter (fun C ↦ C.card = k - 1 ∧ IsCup C)
  have hℱ_mem : ∀ {C}, C ∈ ℱ ↔ C ⊆ P ∧ C.card = k - 1 ∧ IsCup C := fun {C} ↦ by simp [ℱ]
  obtain ⟨C₀, hC₀P, hC₀card, hC₀cup⟩ := hP.hasCup_pred (by omega) (by omega)
  have hℱ_ne : ℱ.Nonempty := ⟨C₀, hℱ_mem.mpr ⟨Finset.coe_subset.mp hC₀P, hC₀card, hC₀cup⟩⟩
  let minX : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ := fun C ↦
    if h : C.Nonempty then (C.image (fun p ↦ p 0)).min' (h.image _) else 0
  let maxX : Finset (EuclideanSpace ℝ (Fin 2)) → ℝ := fun C ↦
    if h : C.Nonempty then (C.image (fun p ↦ p 0)).max' (h.image _) else 0
  have hℱ_shadow : ∀ C ∈ ℱ, cupCapShadow C = Set.Ioo (minX C) (maxX C) := fun C hC ↦ by
    obtain ⟨_, hCcard, _⟩ := hℱ_mem.mp hC
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    rw [cupCapShadow_eq_Ioo_of_nonempty hne]; simp only [minX, maxX, dite_eq_left hne]
  let A : ℝ := (ℱ.image minX).max' (hℱ_ne.image _)
  let B : ℝ := (ℱ.image maxX).min' (hℱ_ne.image _)
  obtain ⟨C₁, hC₁ℱ, hC₁A⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hℱ_ne.image minX))
  obtain ⟨C₂, hC₂ℱ, hC₂B⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hℱ_ne.image maxX))
  have hnotDisj12 : ¬ Disjoint (cupCapShadow C₁) (cupCapShadow C₂) := fun hdisj ↦ by
    obtain ⟨hC₁P, hC₁card, hC₁cup⟩ := hℱ_mem.mp hC₁ℱ
    obtain ⟨hC₂P, hC₂card, hC₂cup⟩ := hℱ_mem.mp hC₂ℱ
    exact hnoDisj ⟨C₁, C₂, hC₁P, hC₂P, hC₁card, hC₂card, hC₁cup, hC₂cup, hdisj⟩
  obtain ⟨y, hy1, hy2⟩ := Set.not_disjoint_iff.mp hnotDisj12
  rw [hℱ_shadow C₁ hC₁ℱ, Set.mem_Ioo] at hy1
  rw [hℱ_shadow C₂ hC₂ℱ, Set.mem_Ioo] at hy2
  obtain ⟨x_star, hx_Ioo, hx_ne⟩ := exists_fst_notMem_and_mem_Ioo P (by linarith : A < B)
  have hx_shadows : ∀ C ∈ ℱ, x_star ∈ cupCapShadow C := fun C hC ↦ by
    rw [hℱ_shadow C hC, Set.mem_Ioo]
    exact ⟨lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hC)) hx_Ioo.1,
      lt_of_lt_of_le hx_Ioo.2 (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hC))⟩
  obtain ⟨q, hq0, hqP, hqgen, habove⟩ :=
    exists_snd_above_all_lines P hP.isPlanarGeneric hx_ne
  refine hP.not_isCupCapFree_insert hqP hqgen ⟨?_, ?_⟩
  · rintro ⟨C, hCS, hcard, hC⟩
    by_cases hqC : q ∈ C
    · have hC'card : (C.erase q).card = k - 1 := by rw [Finset.card_erase_of_mem hqC, hcard]
      have hxC' : q 0 ∈ cupCapShadow (C.erase q) := hq0 ▸ hx_shadows (C.erase q)
        (hℱ_mem.mpr ⟨subset_of_subset_insert_erase hCS, hC'card,
          hC.subset (Finset.erase_subset q C)⟩)
      obtain ⟨a, ha, b, hb, ha0, hb0⟩ := mem_cupCapShadow_iff.mp hxC'
      exact not_exists_both_sides_of_isCup_of_above_all_lines habove hCS hC hqC
        ⟨a, ha, b, hb, ha0, hb0⟩
    · exact hP.isCupCapFree.1 ⟨C, coe_subset_of_subset_insert_notMem hCS hqC, hcard, hC⟩
  · rintro ⟨D, hDS, hcard, hD⟩
    by_cases hqD : q ∈ D
    · have := card_le_three_of_isCap_of_above_all_lines
        (fun p hp ↦ hq0 ▸ hx_ne p hp) habove hDS hD hqD; omega
    · exact hP.isCupCapFree.2 ⟨D, coe_subset_of_subset_insert_notMem hDS hqD, hcard, hD⟩

/-- **Disjoint shadows lemma for caps (`\label{shadow}`, `main.tex:547-559`)**:
for `4 ≤ k` and `4 ≤ l`, every `(k, l)`-cup-cap-saturated set `P` contains two `(l - 1)`-caps
whose shadows are disjoint. -/
theorem IsCupCapSaturated.exists_disjoint_shadow_caps {k l : ℕ} (hk : 4 ≤ k) (hl : 4 ≤ l)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsCupCapSaturated k l P) :
    ∃ D₁ D₂ : Finset (EuclideanSpace ℝ (Fin 2)),
      D₁ ⊆ P ∧ D₂ ⊆ P ∧ D₁.card = l - 1 ∧ D₂.card = l - 1 ∧
        IsCap D₁ ∧ IsCap D₂ ∧ Disjoint (cupCapShadow D₁) (cupCapShadow D₂) := by
  classical
  have hPref := (isCupCapSaturated_image_planarReflectY_iff P).mpr hP
  obtain ⟨C₁, C₂, hC₁P, hC₂P, hC₁card, hC₂card, hC₁cup, hC₂cup, hdisj⟩ :=
    hPref.exists_disjoint_shadow_cups hl hk
  have hback : ∀ {C : Finset (EuclideanSpace ℝ (Fin 2))},
      C ⊆ P.image planarReflectY → C.image planarReflectY ⊆ P := fun hCP z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp (hCP hw) with ⟨p, hpP, hp⟩
    rwa [← hp, planarReflectY_involutive]
  exact ⟨C₁.image planarReflectY, C₂.image planarReflectY, hback hC₁P, hback hC₂P,
    by rwa [Finset.card_image_of_injective _ planarReflectY_injective],
    by rwa [Finset.card_image_of_injective _ planarReflectY_injective],
    (isCap_image_planarReflectY_iff C₁).mpr hC₁cup,
    (isCap_image_planarReflectY_iff C₂).mpr hC₂cup,
    by simpa only [cupCapShadow_image_planarReflectY] using hdisj⟩

end CupCapShadows

/-! ### 4. General Linear Lower Bound on $\mathrm{sat}_{\mathsf{c}}(k, \ell)$ (`thm:sat_c`) -/

section CupCapGeneralLowerBound

/-- Any two point sets whose intersection has pairwise distinct $x$-coordinates and whose shadows
are disjoint share at most one point (`main.tex:634`). -/
theorem card_inter_le_one_of_disjoint_cupCapShadow
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (hinj : Set.InjOn (fun p ↦ p 0) ((A ∩ B : Finset _) : Set (EuclideanSpace ℝ (Fin 2))))
    (hdisj : Disjoint (cupCapShadow A) (cupCapShadow B)) :
    (A ∩ B).card ≤ 1 := by
  by_contra! hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  have hmid : ∀ {u v : EuclideanSpace ℝ (Fin 2)},
      u ∈ A ∩ B → v ∈ A ∩ B → u 0 < v 0 → False := fun {u v} hu hv huv ↦ by
    rcases Finset.mem_inter.mp hu with ⟨huA, huB⟩
    rcases Finset.mem_inter.mp hv with ⟨hvA, hvB⟩
    have hmA : (u 0 + v 0) / 2 ∈ cupCapShadow A :=
      mem_cupCapShadow_iff.mpr ⟨u, huA, v, hvA, by linarith, by linarith⟩
    have hmB : (u 0 + v 0) / 2 ∈ cupCapShadow B :=
      mem_cupCapShadow_iff.mpr ⟨u, huB, v, hvB, by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj hmA hmB
  rcases lt_or_gt_of_ne (fun h ↦ hxy (hinj hx hy h)) with hlt | hlt
  · exact hmid hx hy (by dsimp only at hlt; exact hlt)
  · exact hmid hy hx (by dsimp only at hlt; exact hlt)

/-- A cup and any planar finset with disjoint shadows share at most one point (`main.tex:634`). -/
theorem card_inter_le_one_of_disjoint_cupCapShadow_of_isCup
    {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2))} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (h₁ : IsCup C₁) (hdisj : Disjoint (cupCapShadow C₁) (cupCapShadow C₂)) :
    (C₁ ∩ C₂).card ≤ 1 :=
  card_inter_le_one_of_disjoint_cupCapShadow (h₁.isPlanarGeneric.2.mono (by simp)) hdisj

/-- A cap and any planar finset with disjoint shadows share at most one point (`main.tex:634`). -/
theorem card_inter_le_one_of_disjoint_cupCapShadow_of_isCap
    {D₁ D₂ : Finset (EuclideanSpace ℝ (Fin 2))} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (h₁ : IsCap D₁) (hdisj : Disjoint (cupCapShadow D₁) (cupCapShadow D₂)) :
    (D₁ ∩ D₂).card ≤ 1 :=
  card_inter_le_one_of_disjoint_cupCapShadow (h₁.isPlanarGeneric.2.mono (by simp)) hdisj

/-- Every `(k, l)`-cup-cap-saturated point set with `4 ≤ k` and `4 ≤ l` has cardinality at least
`2 * k + 2 * l - 14` (`main.tex:634-637`). -/
theorem IsCupCapSaturated.two_mul_add_two_mul_sub_fourteen_le_card {k l : ℕ}
    (hk : 4 ≤ k) (hl : 4 ≤ l) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsCupCapSaturated k l P) : 2 * k + 2 * l - 14 ≤ P.card := by
  classical
  obtain ⟨C₁, C₂, hC₁P, hC₂P, hC₁card, hC₂card, hC₁cup, hC₂cup, hCdisj⟩ :=
    hP.exists_disjoint_shadow_cups hk hl
  obtain ⟨D₁, D₂, hD₁P, hD₂P, hD₁card, hD₂card, hD₁cap, hD₂cap, hDdisj⟩ :=
    hP.exists_disjoint_shadow_caps hk hl
  have hCC := card_inter_le_one_of_disjoint_cupCapShadow_of_isCup hC₁cup hCdisj
  have hDD := card_inter_le_one_of_disjoint_cupCapShadow_of_isCap hD₁cap hDdisj
  have hC12 := Finset.card_union_add_card_inter C₁ C₂
  have hD12 := Finset.card_union_add_card_inter D₁ D₂
  have hCD11 := card_inter_le_two_of_isCup_of_isCap hC₁cup hD₁cap
  have hCD12 := card_inter_le_two_of_isCup_of_isCap hC₁cup hD₂cap
  have hCD21 := card_inter_le_two_of_isCup_of_isCap hC₂cup hD₁cap
  have hCD22 := card_inter_le_two_of_isCup_of_isCap hC₂cup hD₂cap
  have hinter_le : ((C₁ ∪ C₂) ∩ (D₁ ∪ D₂)).card ≤ 8 := by
    rw [Finset.union_inter_distrib_right, Finset.inter_union_distrib_left,
      Finset.inter_union_distrib_left]
    have h1 := Finset.card_union_le (C₁ ∩ D₁ ∪ C₁ ∩ D₂) (C₂ ∩ D₁ ∪ C₂ ∩ D₂)
    have h2 := Finset.card_union_le (C₁ ∩ D₁) (C₁ ∩ D₂)
    have h3 := Finset.card_union_le (C₂ ∩ D₁) (C₂ ∩ D₂)
    omega
  have hall_eq := Finset.card_union_add_card_inter (C₁ ∪ C₂) (D₁ ∪ D₂)
  have hleP := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset hC₁P hC₂P) (Finset.union_subset hD₁P hD₂P))
  omega

/-- **Lower bound of Theorem `\label{thm:sat_c}` (`main.tex:103-108, 634-637`)**:
for all integers `k ≥ 4` and `l ≥ 4`, `2 * k + 2 * l - 14 ≤ satCupCap k l`. -/
theorem two_mul_add_two_mul_sub_fourteen_le_satCupCap {k l : ℕ} (hk : 4 ≤ k) (hl : 4 ≤ l) :
    2 * k + 2 * l - 14 ≤ satCupCap k l := by
  rw [satCupCap_def]
  refine le_csInf (nonempty_setOf_isCupCapSaturated (by omega) (by omega))
    fun n ⟨P, hcard, hsat⟩ ↦ hcard ▸ hsat.two_mul_add_two_mul_sub_fourteen_le_card hk hl

end CupCapGeneralLowerBound

end Papers.arxiv_2312_01223
