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

public import Papers.arxiv_2312_01223.CupCapLowerBounds
public import Papers.arxiv_2312_01223.EightPoints
public import Papers.arxiv_2312_01223.AngleSaturation

/-!
# Exact Saturation at $(4, 5)$ and Recursive Upper Bounds for Cup–Cap Saturation

Formalizes the remainder of Section 4 of Damásdi, Dong, Scheucher, and Zeng, *Saturation results
around the Erdős–Szekeres problem* (`arXiv:2312.01223`, `main.tex`),
under standard Lean axioms:

- **Theorem `\label{thm:sat45}` (`main.tex:561-606`)**: `satCupCap_four_five` (`satCupCap 4 5 = 8`)
  and `satCupCap_five_four` (`satCupCap 5 4 = 8`), together with `veryGenericEightPointSet`.
- **Lemma `\label{lem:cupcombine}` (`main.tex:610-625`)**: `satCupCap_combine_le`, plus the
  very generic preservation theorem `exists_isVeryGeneric_isCupCapSaturated_combine` using the
  flattening lemma (`AngleSaturation`) and rotational perturbation (`main.tex:652, 658`).
- **Upper bound of Theorem `\label{thm:sat_c}` (`main.tex:103-110, 627-633`)**:
  `satCupCap_le_binom_sub` and `exists_isVeryGeneric_isCupCapSaturated_le_binom_sub` for all
  `4 ≤ k`, `4 ≤ l` with `9 ≤ k + l`, plus the explicit `(4, 4)` counterexample
  `thm_sat_c_four_four_counterexample` documenting why the closed-form subtraction formula fails
  at `(4, 4)` under the paper's convention $\binom{0}{0} = 1$.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set

/-! ### 1. Exact Value $\mathrm{sat}_{\mathsf{c}}(4, 5) = 8$ (`thm:sat45`) -/

section SatFourFive

private lemma endpoint_partition_of_card_inter_eq_one
    {D₁ D₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hD₁gen : Set.InjOn (fun p ↦ p 0) (D₁ : Set (EuclideanSpace ℝ (Fin 2))))
    (hD₂gen : Set.InjOn (fun p ↦ p 0) (D₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hD₁ : 2 ≤ D₁.card) (hD₂ : 2 ≤ D₂.card)
    (hdisj : Disjoint (cupCapShadow D₁) (cupCapShadow D₂))
    {p : EuclideanSpace ℝ (Fin 2)} (hinter : D₁ ∩ D₂ = {p}) :
    ((∀ x ∈ D₁, x 0 ≤ p 0) ∧ (∀ y ∈ D₂, p 0 ≤ y 0)) ∨
      ((∀ y ∈ D₂, y 0 ≤ p 0) ∧ (∀ x ∈ D₁, p 0 ≤ x 0)) := by
  have hp1 : p ∈ D₁ := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self p)).1
  have hp2 : p ∈ D₂ := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self p)).2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  let m₁ := (D₁.image f).min' (Finset.Nonempty.image ⟨p, hp1⟩ f)
  let M₁ := (D₁.image f).max' (Finset.Nonempty.image ⟨p, hp1⟩ f)
  let m₂ := (D₂.image f).min' (Finset.Nonempty.image ⟨p, hp2⟩ f)
  let M₂ := (D₂.image f).max' (Finset.Nonempty.image ⟨p, hp2⟩ f)
  have hsh₁ : cupCapShadow D₁ = Set.Ioo m₁ M₁ := cupCapShadow_eq_Ioo_of_nonempty ⟨p, hp1⟩
  have hsh₂ : cupCapShadow D₂ = Set.Ioo m₂ M₂ := cupCapShadow_eq_Ioo_of_nonempty ⟨p, hp2⟩
  have hmM₁ : m₁ < M₁ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < D₁.card)
    have hma := Finset.min'_le (D₁.image f) (a 0) (Finset.mem_image_of_mem f ha)
    have hmb := Finset.min'_le (D₁.image f) (b 0) (Finset.mem_image_of_mem f hb)
    have hMa := Finset.le_max' (D₁.image f) (a 0) (Finset.mem_image_of_mem f ha)
    have hMb := Finset.le_max' (D₁.image f) (b 0) (Finset.mem_image_of_mem f hb)
    rcases lt_or_gt_of_ne (fun h ↦ hab (hD₁gen ha hb h)) with hlt | hlt <;> linarith
  have hmM₂ : m₂ < M₂ := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < D₂.card)
    have hma := Finset.min'_le (D₂.image f) (a 0) (Finset.mem_image_of_mem f ha)
    have hmb := Finset.min'_le (D₂.image f) (b 0) (Finset.mem_image_of_mem f hb)
    have hMa := Finset.le_max' (D₂.image f) (a 0) (Finset.mem_image_of_mem f ha)
    have hMb := Finset.le_max' (D₂.image f) (b 0) (Finset.mem_image_of_mem f hb)
    rcases lt_or_gt_of_ne (fun h ↦ hab (hD₂gen ha hb h)) with hlt | hlt <;> linarith
  let x₀ : ℝ := p 0
  have hp_le₁ : m₁ ≤ x₀ ∧ x₀ ≤ M₁ :=
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem f hp1),
     Finset.le_max' _ _ (Finset.mem_image_of_mem f hp1)⟩
  have hp_le₂ : m₂ ≤ x₀ ∧ x₀ ≤ M₂ :=
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem f hp2),
     Finset.le_max' _ _ (Finset.mem_image_of_mem f hp2)⟩
  have hIoo_disj : Disjoint (Set.Ioo m₁ M₁) (Set.Ioo m₂ M₂) := by rwa [← hsh₁, ← hsh₂]
  have hp_bd₁ : x₀ = m₁ ∨ x₀ = M₁ := by
    by_contra hnot; push Not at hnot
    have h1 : m₁ < x₀ := lt_of_le_of_ne hp_le₁.1 (Ne.symm hnot.1)
    have h2 : x₀ < M₁ := lt_of_le_of_ne hp_le₁.2 hnot.2
    rcases eq_or_lt_of_le hp_le₂.1 with hm2 | hm2
    · let z : ℝ := (x₀ + min M₁ M₂) / 2
      have hmin : x₀ < min M₁ M₂ := lt_min h2 (hm2 ▸ hmM₂)
      have hz1 : z ∈ Set.Ioo m₁ M₁ :=
        ⟨by dsimp [z]; linarith only [h1, hmin],
         by dsimp [z]; linarith only [hmin, min_le_left M₁ M₂]⟩
      have hz2 : z ∈ Set.Ioo m₂ M₂ :=
        ⟨by dsimp [z]; linarith only [hm2, hmin],
         by dsimp [z]; linarith only [hmin, min_le_right M₁ M₂]⟩
      exact Set.disjoint_left.mp hIoo_disj hz1 hz2
    · rcases eq_or_lt_of_le hp_le₂.2 with hM2 | hM2
      · let z : ℝ := (max m₁ m₂ + x₀) / 2
        have hmax : max m₁ m₂ < x₀ := max_lt h1 hm2
        have hz1 : z ∈ Set.Ioo m₁ M₁ :=
          ⟨by dsimp [z]; linarith only [le_max_left m₁ m₂, hmax],
           by dsimp [z]; linarith only [h2, hmax]⟩
        have hz2 : z ∈ Set.Ioo m₂ M₂ :=
          ⟨by dsimp [z]; linarith only [le_max_right m₁ m₂, hmax],
           by dsimp [z]; linarith only [hM2, hmax]⟩
        exact Set.disjoint_left.mp hIoo_disj hz1 hz2
      · exact Set.disjoint_left.mp hIoo_disj ⟨h1, h2⟩ ⟨hm2, hM2⟩
  have hp_bd₂ : x₀ = m₂ ∨ x₀ = M₂ := by
    by_contra hnot; push Not at hnot
    have h1 : m₂ < x₀ := lt_of_le_of_ne hp_le₂.1 (Ne.symm hnot.1)
    have h2 : x₀ < M₂ := lt_of_le_of_ne hp_le₂.2 hnot.2
    rcases hp_bd₁ with h1' | h1'
    · let z : ℝ := (x₀ + min M₁ M₂) / 2
      have hmin : x₀ < min M₁ M₂ := lt_min (h1' ▸ hmM₁) h2
      have hz1 : z ∈ Set.Ioo m₁ M₁ :=
        ⟨by dsimp [z]; linarith only [h1', hmin],
         by dsimp [z]; linarith only [hmin, min_le_left M₁ M₂]⟩
      have hz2 : z ∈ Set.Ioo m₂ M₂ :=
        ⟨by dsimp [z]; linarith only [h1, hmin],
         by dsimp [z]; linarith only [hmin, min_le_right M₁ M₂]⟩
      exact Set.disjoint_left.mp hIoo_disj hz1 hz2
    · let z : ℝ := (max m₁ m₂ + x₀) / 2
      have hmax : max m₁ m₂ < x₀ := max_lt (h1' ▸ hmM₁) h1
      have hz1 : z ∈ Set.Ioo m₁ M₁ :=
        ⟨by dsimp [z]; linarith only [le_max_left m₁ m₂, hmax],
         by dsimp [z]; linarith only [h1', hmax]⟩
      have hz2 : z ∈ Set.Ioo m₂ M₂ :=
        ⟨by dsimp [z]; linarith only [le_max_right m₁ m₂, hmax],
         by dsimp [z]; linarith only [h2, hmax]⟩
      exact Set.disjoint_left.mp hIoo_disj hz1 hz2
  rcases hp_bd₁ with h1 | h1 <;> rcases hp_bd₂ with h2 | h2
  · exfalso
    let z : ℝ := (x₀ + min M₁ M₂) / 2
    have hmin : x₀ < min M₁ M₂ := lt_min (h1 ▸ hmM₁) (h2 ▸ hmM₂)
    have hz1 : z ∈ Set.Ioo m₁ M₁ :=
      ⟨by dsimp [z]; linarith only [h1, hmin],
       by dsimp [z]; linarith only [hmin, min_le_left M₁ M₂]⟩
    have hz2 : z ∈ Set.Ioo m₂ M₂ :=
      ⟨by dsimp [z]; linarith only [h2, hmin],
       by dsimp [z]; linarith only [hmin, min_le_right M₁ M₂]⟩
    exact Set.disjoint_left.mp hIoo_disj hz1 hz2
  · right; exact ⟨fun y hy ↦ (Finset.le_max' _ _ (Finset.mem_image_of_mem f hy)).trans h2.symm.le,
      fun x hx ↦ h1.le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem f hx))⟩
  · left; exact ⟨fun x hx ↦ (Finset.le_max' _ _ (Finset.mem_image_of_mem f hx)).trans h1.symm.le,
      fun y hy ↦ h2.le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem f hy))⟩
  · exfalso
    let z : ℝ := (max m₁ m₂ + x₀) / 2
    have hmax : max m₁ m₂ < x₀ := max_lt (h1 ▸ hmM₁) (h2 ▸ hmM₂)
    have hz1 : z ∈ Set.Ioo m₁ M₁ :=
      ⟨by dsimp [z]; linarith only [le_max_left m₁ m₂, hmax],
       by dsimp [z]; linarith only [h1, hmax]⟩
    have hz2 : z ∈ Set.Ioo m₂ M₂ :=
      ⟨by dsimp [z]; linarith only [le_max_right m₁ m₂, hmax],
       by dsimp [z]; linarith only [h2, hmax]⟩
    exact Set.disjoint_left.mp hIoo_disj hz1 hz2

private lemma fst_mem_shadow_of_isCup_subset_union
    {D₁ D₂ C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hD₁cap : IsCap D₁) (hD₂cap : IsCap D₂) (hCcup : IsCup C) (hCcard : C.card = 3)
    (hCD : C ⊆ D₁ ∪ D₂)
    (hD₁gen : Set.InjOn (fun z ↦ z 0) (D₁ : Set (EuclideanSpace ℝ (Fin 2))))
    (hD₂gen : Set.InjOn (fun z ↦ z 0) (D₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {p : EuclideanSpace ℝ (Fin 2)} (hinter : D₁ ∩ D₂ = {p})
    (hleft : ∀ x ∈ D₁, x 0 ≤ p 0) (hright : ∀ y ∈ D₂, p 0 ≤ y 0) :
    p 0 ∈ cupCapShadow C := by
  have hc1 := card_inter_le_two_of_isCup_of_isCap hCcup hD₁cap
  have hc2 := card_inter_le_two_of_isCup_of_isCap hCcup hD₂cap
  have hex₁ : ∃ a ∈ C, a ∈ D₁ ∧ a ∉ D₂ := by
    by_contra hnot; push Not at hnot
    have hsub : C ⊆ C ∩ D₂ := fun x hx ↦ Finset.mem_inter.mpr ⟨hx, by
      rcases Finset.mem_union.mp (hCD hx) with h1 | h2
      · exact hnot x hx h1
      · exact h2⟩
    have := Finset.card_le_card hsub; omega
  have hex₂ : ∃ b ∈ C, b ∈ D₂ ∧ b ∉ D₁ := by
    by_contra hnot; push Not at hnot
    have hsub : C ⊆ C ∩ D₁ := fun x hx ↦ Finset.mem_inter.mpr ⟨hx, by
      rcases Finset.mem_union.mp (hCD hx) with h1 | h2
      · exact h1
      · exact hnot x hx h2⟩
    have := Finset.card_le_card hsub; omega
  rcases hex₁ with ⟨a, haC, ha1, ha2⟩
  rcases hex₂ with ⟨b, hbC, hb2, hb1⟩
  have hp1 : p ∈ D₁ := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self p)).1
  have hp2 : p ∈ D₂ := (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self p)).2
  have hap : a ≠ p := fun h ↦ ha2 (h ▸ hp2)
  have hbp : b ≠ p := fun h ↦ hb1 (h ▸ hp1)
  have ha0 : a 0 < p 0 := lt_of_le_of_ne (hleft a ha1) (fun h ↦ hap (hD₁gen ha1 hp1 h))
  have hb0 : p 0 < b 0 := lt_of_le_of_ne (hright b hb2) (fun h ↦ hbp (hD₂gen hb2 hp2 h.symm))
  exact mem_cupCapShadow_iff.mpr ⟨a, haC, b, hbC, ha0, hb0⟩

/-- **Exact Saturation Value at $(4, 5)$ (`\label{thm:sat45}`, `main.tex:561-606`)**:
$\mathrm{sat}_{\mathsf{c}}(4, 5) = 8$. -/
theorem satCupCap_four_five : satCupCap 4 5 = 8 := by
  classical
  refine le_antisymm ?_ ?_
  · exact eightPointSet_card ▸ isCupCapSaturated_eightPointSet.satCupCap_le_card
  · rw [satCupCap_def]
    refine le_csInf (nonempty_setOf_isCupCapSaturated (by omega) (by omega)) ?_
    rintro m ⟨P, rfl, hPsat⟩
    obtain ⟨D₁, D₂, hD₁P, hD₂P, hD₁card, hD₂card, hD₁cap, hD₂cap, hDdisj⟩ :=
      hPsat.exists_disjoint_shadow_caps (by omega : 4 ≤ 4) (by omega : 4 ≤ 5)
    have hinter_le := card_inter_le_one_of_disjoint_cupCapShadow_of_isCap hD₁cap hDdisj
    have hcard_u := Finset.card_union_add_card_inter D₁ D₂
    have hsub_u : D₁ ∪ D₂ ⊆ P := Finset.union_subset hD₁P hD₂P
    have hle_P := Finset.card_le_card hsub_u
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinter_le with hinter0 | hinter1
    · omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hinter1
      have hD₁2 : 2 ≤ D₁.card := by omega
      have hD₂2 : 2 ≤ D₂.card := by omega
      have hpart := endpoint_partition_of_card_inter_eq_one
        (hD₁cap.isPlanarGeneric.2) (hD₂cap.isPlanarGeneric.2) hD₁2 hD₂2 hDdisj hp
      obtain ⟨C₁, C₂, hC₁P, hC₂P, hC₁card, hC₂card, hC₁cup, hC₂cup, hCdisj⟩ :=
        hPsat.exists_disjoint_shadow_cups (by omega : 4 ≤ 4) (by omega : 4 ≤ 5)
      have hsh_sub : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
          IsCup C → C.card = 3 → C ⊆ D₁ ∪ D₂ → p 0 ∈ cupCapShadow C := by
        intro C hCcup hCcard hCD
        rcases hpart with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · exact fst_mem_shadow_of_isCup_subset_union hD₁cap hD₂cap hCcup hCcard hCD
            hD₁cap.isPlanarGeneric.2 hD₂cap.isPlanarGeneric.2 hp hl hr
        · rw [Finset.inter_comm] at hp
          rw [Finset.union_comm] at hCD
          exact fst_mem_shadow_of_isCup_subset_union hD₂cap hD₁cap hCcup hCcard hCD
            hD₂cap.isPlanarGeneric.2 hD₁cap.isPlanarGeneric.2 hp hl hr
      have hnot_both : ¬ (C₁ ⊆ D₁ ∪ D₂ ∧ C₂ ⊆ D₁ ∪ D₂) := fun ⟨h1, h2⟩ ↦
        Set.disjoint_left.mp hCdisj (hsh_sub C₁ hC₁cup (by omega) h1)
          (hsh_sub C₂ hC₂cup (by omega) h2)
      have hex_extra : ∃ q ∈ P, q ∉ D₁ ∪ D₂ := by
        rcases not_and_or.mp hnot_both with hnot1 | hnot2
        · obtain ⟨q, hqC, hqnot⟩ := Finset.not_subset.mp hnot1
          exact ⟨q, hC₁P hqC, hqnot⟩
        · obtain ⟨q, hqC, hqnot⟩ := Finset.not_subset.mp hnot2
          exact ⟨q, hC₂P hqC, hqnot⟩
      rcases hex_extra with ⟨q, hqP, hqnot⟩
      have hins : insert q (D₁ ∪ D₂) ⊆ P := Finset.insert_subset_iff.mpr ⟨hqP, hsub_u⟩
      have hcard_ins := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hqnot] at hcard_ins
      omega

/-- Symmetry corollary: $\mathrm{sat}_{\mathsf{c}}(5, 4) = 8$. -/
theorem satCupCap_five_four : satCupCap 5 4 = 8 := by
  rw [satCupCap_comm, satCupCap_four_five]

end SatFourFive

/-! ### 2. Combination Lemma (`lem:cupcombine`) and Very-Generic Gluing -/

section CupCapCombination

private lemma isPlanarGeneric_image_neg_iff (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarGeneric ((fun p : EuclideanSpace ℝ (Fin 2) ↦ -p) '' S) ↔ IsPlanarGeneric S := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ -p) = planarAnisoScale (-1) (-1) := by
    ext p i; fin_cases i <;> simp [planarAnisoScale_def]
  rw [heq]
  have h1 : (-1 : ℝ) ≠ 0 := by norm_num
  rw [isPlanarGeneric_iff, isPlanarGeneric_iff]
  constructor
  · rintro ⟨hgen, hinj⟩
    refine ⟨?_, fun p hp q hq h0 ↦ ?_⟩
    · rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero] at hgen ⊢
      intro p hp q hq r hr hpq hpr hqr
      have hne := hgen _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩
        (fun h ↦ hpq (planarAnisoScale_injective h1 h1 h))
        (fun h ↦ hpr (planarAnisoScale_injective h1 h1 h))
        (fun h ↦ hqr (planarAnisoScale_injective h1 h1 h))
      have ha : stdPlaneOrientation.areaForm
          (planarAnisoScale (-1) (-1) q - planarAnisoScale (-1) (-1) p)
          (planarAnisoScale (-1) (-1) r - planarAnisoScale (-1) (-1) p) =
          stdPlaneOrientation.areaForm (q - p) (r - p) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
          planarAnisoScale_apply_zero, planarAnisoScale_apply_one]; ring
      rwa [ha] at hne
    · have hpq := hinj ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ (by
        simp only [planarAnisoScale_apply_zero, h0])
      exact planarAnisoScale_injective h1 h1 hpq
  · rintro ⟨hgen, hinj⟩
    refine ⟨?_, ?_⟩
    · rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero] at hgen ⊢
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hpr hqr
      have ha : stdPlaneOrientation.areaForm
          (planarAnisoScale (-1) (-1) q - planarAnisoScale (-1) (-1) p)
          (planarAnisoScale (-1) (-1) r - planarAnisoScale (-1) (-1) p) =
          stdPlaneOrientation.areaForm (q - p) (r - p) := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
          planarAnisoScale_apply_zero, planarAnisoScale_apply_one]; ring
      rw [ha]
      exact hgen p hp q hq r hr (fun h ↦ hpq (congrArg _ h))
        (fun h ↦ hpr (congrArg _ h)) (fun h ↦ hqr (congrArg _ h))
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h0
      simp only [planarAnisoScale_apply_zero] at h0
      rw [hinj hp hq (by linarith)]

private lemma isCupSeq_neg_rev_iff {k : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsCupSeq (fun i : Fin k ↦ -p ⟨k - 1 - i.1, by omega⟩) ↔ IsCapSeq p := by
  have hslp : ∀ u v : EuclideanSpace ℝ (Fin 2), planarSlope (-u) (-v) = planarSlope u v :=
    fun u v ↦ by
      rw [planarSlope_def, planarSlope_def]; simp only [PiLp.neg_apply]
      rw [show -v 1 - -u 1 = -(v 1 - u 1) by ring,
        show -v 0 - -u 0 = -(v 0 - u 0) by ring, neg_div_neg_eq]
  constructor
  · rintro ⟨hmono, hslp'⟩
    refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
    · have hij' : (⟨k - 1 - j.1, by omega⟩ : Fin k) < ⟨k - 1 - i.1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have h := hmono hij'
      simp only [PiLp.neg_apply, neg_lt_neg_iff] at h
      have hi_eq : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      have hj_eq : (⟨k - 1 - (k - 1 - j.1), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      rwa [hi_eq, hj_eq] at h
    · let j : ℕ := k - 3 - i
      have hj_lt : j + 2 < k := by omega
      have h := hslp' j hj_lt
      rw [hslp, hslp, planarSlope_comm (p _), planarSlope_comm (p _)] at h
      have e0 : (⟨k - 1 - j, by omega⟩ : Fin k) = ⟨i + 2, hi⟩ := Fin.ext (by dsimp [j]; omega)
      have e1 : (⟨k - 1 - (j + 1), by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have e2 : (⟨k - 1 - (j + 2), by omega⟩ : Fin k) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [e0, e1, e2] at h
      rw [planarSlope_comm (p ⟨i + 1, _⟩) (p ⟨i + 2, hi⟩),
        planarSlope_comm (p ⟨i, _⟩) (p ⟨i + 1, _⟩)]
      exact h
  · rintro ⟨hmono, hslp'⟩
    refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
    · have hij' : (⟨k - 1 - j.1, by omega⟩ : Fin k) < ⟨k - 1 - i.1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      simp only [PiLp.neg_apply, neg_lt_neg_iff]
      exact hmono hij'
    · let j : ℕ := k - 3 - i
      have hj_lt : j + 2 < k := by omega
      have h := hslp' j hj_lt
      rw [hslp, hslp]
      have e0 : (⟨k - 1 - i, by omega⟩ : Fin k) = ⟨j + 2, hj_lt⟩ := Fin.ext (by dsimp [j]; omega)
      have e1 : (⟨k - 1 - (i + 1), by omega⟩ : Fin k) = ⟨j + 1, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have e2 : (⟨k - 1 - (i + 2), by omega⟩ : Fin k) = ⟨j, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [e0, e1, e2, planarSlope_comm (p ⟨j + 1, _⟩) (p ⟨j, _⟩),
        planarSlope_comm (p ⟨j + 2, _⟩) (p ⟨j + 1, _⟩)]
      exact h

private lemma isCup_image_neg_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCup (C.image (fun p ↦ -p)) ↔ IsCap C := by
  have hcard : (C.image (fun p ↦ -p)).card = C.card :=
    Finset.card_image_of_injective C neg_injective
  constructor
  · rintro ⟨q, hrange, hq⟩
    refine ⟨fun i ↦ -q ⟨C.card - 1 - i.1, by rw [hcard]; omega⟩, ?_, ?_⟩
    · ext z; simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        have hq_mem : q ⟨C.card - 1 - i.1, by rw [hcard]; omega⟩ ∈
            (C.image (fun p ↦ -p) : Set _) := hrange ▸ Set.mem_range_self _
        rcases Finset.mem_image.mp hq_mem with ⟨y, hyC, hy⟩
        rwa [← hy, neg_neg]
      · intro hzC
        have hz_mem : -z ∈ (C.image (fun p ↦ -p) : Set _) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hzC)
        rw [← hrange] at hz_mem; rcases hz_mem with ⟨j, hj⟩
        have hj_lt : j.1 < C.card := by rw [← hcard]; exact j.isLt
        refine ⟨⟨C.card - 1 - j.1, by omega⟩, ?_⟩
        have hj_eq : q ⟨C.card - 1 - (C.card - 1 - j.1),
            Nat.lt_of_lt_of_eq (by omega) hcard.symm⟩ = q j :=
          congrArg q (Fin.ext (by dsimp; omega))
        rw [hj_eq, hj, neg_neg]
    · have hq' := (isCupSeq_neg_rev_iff (fun i : Fin C.card ↦
          -q ⟨C.card - 1 - i.1, by rw [hcard]; omega⟩)).mp
      have heq : (fun i : Fin C.card ↦
            -(-q ⟨C.card - 1 - (C.card - 1 - i.1), by rw [hcard]; omega⟩)) =
          q ∘ Fin.cast hcard.symm := by
        funext i; simp only [neg_neg, Function.comp_apply]
        exact congrArg q (Fin.ext (by dsimp; omega))
      rw [heq] at hq'
      exact hq' (hq.comp_orderEmbedding (Fin.castOrderIso hcard.symm).toOrderEmbedding)
  · rintro ⟨p, hrange, hp⟩
    refine ⟨fun i ↦ -p ⟨C.card - 1 - i.1, by rw [← hcard]; omega⟩, ?_, ?_⟩
    · ext z; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨p ⟨C.card - 1 - i.1, by rw [← hcard]; omega⟩,
          Finset.mem_coe.mp (hrange ▸ Set.mem_range_self _), rfl⟩
      · rintro ⟨y, hyC, rfl⟩
        have hy' : y ∈ (C : Set _) := hyC; rw [← hrange] at hy'; rcases hy' with ⟨j, rfl⟩
        have hj_lt : j.1 < (C.image (fun p ↦ -p)).card := by rw [hcard]; exact j.isLt
        refine ⟨⟨(C.image (fun p ↦ -p)).card - 1 - j.1, by omega⟩, ?_⟩
        exact congrArg (fun idx ↦ -p idx) (Fin.ext (by dsimp; rw [hcard]; omega))
    · have hrev := (isCupSeq_neg_rev_iff p).mpr hp
      exact hrev.comp_orderEmbedding (Fin.castOrderIso hcard).toOrderEmbedding

private lemma isCap_image_neg_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCap (C.image (fun p ↦ -p)) ↔ IsCup C := by
  have himg : (C.image (fun p ↦ -p)).image (fun p ↦ -p) = C := by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ by simpa [← h] using hz,
      fun hx ↦ ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩⟩
  have h := isCup_image_neg_iff (C.image (fun p ↦ -p))
  rw [himg] at h; exact h.symm

private lemma isCupCapSaturated_image_neg_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {k l : ℕ} (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCupCapSaturated k l (P.image (fun p ↦ -p)) ↔ IsCupCapSaturated l k P := by
  have hfree : ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      IsCupCapFree ((Q.image (fun p ↦ -p) : Finset _) : Set _) k l ↔
        IsCupCapFree (Q : Set _) l k := fun Q ↦ by
    simp only [isCupCapFree_iff, hasCup_iff, hasCap_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
    · rintro ⟨C, hCQ, hCc, hC⟩
      exact h2 ⟨C.image (fun p ↦ -p), by
        intro z hz; rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨w, hw, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hCQ hw)),
        (Finset.card_image_of_injective _ neg_injective).trans hCc,
        (isCap_image_neg_iff C).mpr hC⟩
    · rintro ⟨D, hDQ, hDc, hD⟩
      exact h1 ⟨D.image (fun p ↦ -p), by
        intro z hz; rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨w, hw, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hDQ hw)),
        (Finset.card_image_of_injective _ neg_injective).trans hDc,
        (isCup_image_neg_iff D).mpr hD⟩
    · rintro ⟨C, hCQ, hCc, hC⟩
      have hback : C.image (fun p ↦ -p) ⊆ Q := fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        rcases Finset.mem_image.mp (Finset.coe_subset.mp hCQ hw) with ⟨u, hu, huw⟩
        rwa [← huw, neg_neg]
      exact h2 ⟨C.image (fun p ↦ -p), Finset.coe_subset.mpr hback,
        (Finset.card_image_of_injective _ neg_injective).trans hCc,
        (isCap_image_neg_iff C).mpr hC⟩
    · rintro ⟨D, hDQ, hDc, hD⟩
      have hback : D.image (fun p ↦ -p) ⊆ Q := fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        rcases Finset.mem_image.mp (Finset.coe_subset.mp hDQ hw) with ⟨u, hu, huw⟩
        rwa [← huw, neg_neg]
      exact h1 ⟨D.image (fun p ↦ -p), Finset.coe_subset.mpr hback,
        (Finset.card_image_of_injective _ neg_injective).trans hDc,
        (isCup_image_neg_iff D).mpr hD⟩
  have hfree_img : ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      IsCupCapFree ((fun x ↦ -x) '' (Q : Set _)) k l ↔ IsCupCapFree (Q : Set _) l k := fun Q ↦ by
    simpa only [Finset.coe_image] using hfree Q
  rw [isCupCapSaturated_iff, isCupCapSaturated_iff, Finset.coe_image,
    isPlanarGeneric_image_neg_iff, hfree_img P]
  refine ⟨fun ⟨hgen, hfp, hsat⟩ ↦ ⟨hgen, hfp, fun q hqP hqgen hqf ↦ ?_⟩,
    fun ⟨hgen, hfp, hsat⟩ ↦ ⟨hgen, hfp, fun q hqP hqgen hqf ↦ ?_⟩⟩
  · have hnot : -q ∉ P.image (fun p ↦ -p) := fun h ↦ hqP (by
      rcases Finset.mem_image.mp h with ⟨w, hw, hwq⟩
      have : w = q := neg_injective hwq
      rwa [← this])
    have hgen' : IsPlanarGeneric (insert (-q) ((fun p ↦ -p) '' (P : Set _))) := by
      rw [← Set.image_insert_eq, isPlanarGeneric_image_neg_iff]; exact hqgen
    have hfree' : IsCupCapFree (insert (-q) ((fun p ↦ -p) '' (P : Set _))) k l := by
      rw [← Set.image_insert_eq, ← Finset.coe_insert, hfree_img (insert q P), Finset.coe_insert]
      exact hqf
    exact hsat (-q) hnot hgen' hfree'
  · have hnot : -q ∉ P := fun h ↦ hqP (Finset.mem_image.mpr ⟨-q, h, neg_neg q⟩)
    have hgen' : IsPlanarGeneric (insert (-q) (P : Set _)) := by
      have : insert q ((fun p ↦ -p) '' (P : Set _)) =
          (fun p ↦ -p) '' insert (-q) (P : Set _) := by
        rw [Set.image_insert_eq, neg_neg]
      rw [this, isPlanarGeneric_image_neg_iff] at hqgen; exact hqgen
    have hfree' : IsCupCapFree (insert (-q) (P : Set _)) l k := by
      rw [← Finset.coe_insert, ← hfree_img (insert (-q) P), Finset.coe_insert,
        Set.image_insert_eq, neg_neg]
      exact hqf
    exact hsat (-q) hnot hgen' hfree'

private lemma strictAboveLine_neg_iff (a b c : EuclideanSpace ℝ (Fin 2)) :
    StrictAboveLine (-a) (-b) (-c) ↔ StrictBelowLine a b c := by
  have hslp : planarSlope (-a) (-b) = planarSlope a b := by
    rw [planarSlope_def, planarSlope_def]; simp only [PiLp.neg_apply]
    rw [show -b 1 - -a 1 = -(b 1 - a 1) by ring,
      show -b 0 - -a 0 = -(b 0 - a 0) by ring, neg_div_neg_eq]
  simp only [strictAboveLine_iff, strictBelowLine_iff, PiLp.neg_apply, hslp]
  constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨fun heq ↦ hne (by linarith only [heq]),
    by linarith only [h]⟩

private lemma strictBelowLine_neg_iff (a b c : EuclideanSpace ℝ (Fin 2)) :
    StrictBelowLine (-a) (-b) (-c) ↔ StrictAboveLine a b c := by
  simpa only [neg_neg] using (strictAboveLine_neg_iff (-a) (-b) (-c)).symm

private lemma isCupCapSaturated_union_left_case [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAsat : IsCupCapSaturated (k - 1) l A)
    (hBsat : IsCupCapSaturated k (l - 1) B)
    (hsepX : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∉ A ∪ B)
    (hqgen : IsPlanarGeneric (insert q ((A ∪ B : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))))
    (hqfree : IsCupCapFree (insert q ((A ∪ B : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) k l)
    (hq_left : ∀ b ∈ B, q 0 < b 0) : False := by
  have hsubA : insert q (A : Set _) ⊆ insert q ((A ∪ B : Finset _) : Set _) :=
    Set.insert_subset_insert (by simp)
  have hqA_free : ¬ IsCupCapFree (insert q (A : Set _)) (k - 1) l :=
    hAsat.not_isCupCapFree_insert (fun h ↦ hq (Finset.mem_union_left B h)) (hqgen.subset hsubA)
  have hcupA : HasCup (insert q (A : Set _)) (k - 1) := by
    rw [isCupCapFree_iff, not_and_or, not_not, not_not] at hqA_free
    rcases hqA_free with hcup | hcap
    · exact hcup
    · exact absurd (hcap.mono hsubA) hqfree.2
  obtain ⟨C₁, hC₁sub, hC₁card, hC₁cup⟩ := hasCup_iff.mp hcupA
  obtain ⟨p₁, hp₁r, hp₁⟩ := isCup_iff.mp hC₁cup
  have hC₁2 : 2 ≤ C₁.card := by omega
  let c : EuclideanSpace ℝ (Fin 2) := p₁ ⟨C₁.card - 1, by omega⟩
  have hcC₁ : c ∈ C₁ := Finset.mem_coe.mp (hp₁r ▸ Set.mem_range_self _)
  have hcqA : c ∈ insert q (A : Set _) := hC₁sub hcC₁
  have hcB_lt : ∀ b ∈ B, c 0 < b 0 := by
    intro b hb
    rcases Set.mem_insert_iff.mp hcqA with hcq | hcA
    · rw [hcq]; exact hq_left b hb
    · exact hsepX c hcA b hb
  have hcB : c ∉ B := fun h ↦ (hcB_lt c h).ne rfl
  have hsubB : insert c (B : Set _) ⊆ insert q ((A ∪ B : Finset _) : Set _) := by
    refine Set.insert_subset ?_ (Set.Subset.trans (by simp) (Set.subset_insert _ _))
    rcases Set.mem_insert_iff.mp hcqA with hcq | hcA
    · rw [hcq]; exact Set.mem_insert q _
    · exact Set.mem_insert_of_mem q (Finset.mem_coe.mpr (Finset.mem_union_left B hcA))
  have hcB_free : ¬ IsCupCapFree (insert c (B : Set _)) k (l - 1) :=
    hBsat.not_isCupCapFree_insert hcB (hqgen.subset hsubB)
  have hcapB : HasCap (insert c (B : Set _)) (l - 1) := by
    rw [isCupCapFree_iff, not_and_or, not_not, not_not] at hcB_free
    rcases hcB_free with hcup | hcap
    · exact absurd (hcup.mono hsubB) hqfree.1
    · exact hcap
  obtain ⟨D₂, hD₂sub, hD₂card, hD₂cap⟩ := hasCap_iff.mp hcapB
  obtain ⟨q₂, hq₂r, hq₂⟩ := isCap_iff.mp hD₂cap
  have hcD₂ : c ∈ D₂ := by_contra fun hcnot ↦ hBsat.isCupCapFree.2
    ⟨D₂, fun z hz ↦ (Set.mem_insert_iff.mp (hD₂sub hz)).resolve_left fun h ↦ hcnot (h ▸ hz),
     hD₂card, hD₂cap⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, q₂ j₀ = c := by
    have : c ∈ Set.range q₂ := hq₂r.symm ▸ Finset.mem_coe.mpr hcD₂
    exact this
  have hD₂2 : 2 ≤ D₂.card := by omega
  have hj₀0 : j₀ = ⟨0, by omega⟩ := by
    by_contra hne
    have hlt : (⟨0, by omega⟩ : Fin D₂.card) < j₀ :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h))
    have hq20_mem : q₂ ⟨0, by omega⟩ ∈ D₂ := Finset.mem_coe.mp (hq₂r ▸ Set.mem_range_self _)
    have hq20_ne : q₂ ⟨0, by omega⟩ ≠ c := hj₀ ▸ hq₂.injective.ne hlt.ne
    have hq20_B : q₂ ⟨0, by omega⟩ ∈ B :=
      (Set.mem_insert_iff.mp (hD₂sub hq20_mem)).resolve_left hq20_ne
    have hlt_x := hq₂.1 hlt
    dsimp only at hlt_x
    rw [hj₀] at hlt_x
    exact hlt_x.not_gt (hcB_lt _ hq20_B)
  have heq : p₁ ⟨C₁.card - 1, by omega⟩ = q₂ ⟨0, by omega⟩ := by
    rw [← hj₀0, hj₀]
  have hmem_all : ∀ x, x ∈ Set.range p₁ ∪ Set.range q₂ →
      x ∈ insert q ((A ∪ B : Finset _) : Set _) := by
    intro x hx
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hsubA (hC₁sub (Finset.mem_coe.mp (hp₁r ▸ Set.mem_range_self i)))
    · exact hsubB (hD₂sub (Finset.mem_coe.mp (hq₂r ▸ Set.mem_range_self j)))
  have hp_prev_mem : p₁ ⟨C₁.card - 2, by omega⟩ ∈ insert q ((A ∪ B : Finset _) : Set _) :=
    hmem_all _ (Or.inl ⟨_, rfl⟩)
  have hq0_mem : q₂ ⟨0, by omega⟩ ∈ insert q ((A ∪ B : Finset _) : Set _) :=
    hmem_all _ (Or.inr ⟨_, rfl⟩)
  have hq1_mem : q₂ ⟨1, by omega⟩ ∈ insert q ((A ∪ B : Finset _) : Set _) :=
    hmem_all _ (Or.inr ⟨_, rfl⟩)
  have hne_prev_0 : p₁ ⟨C₁.card - 2, by omega⟩ ≠ q₂ ⟨0, by omega⟩ := by
    rw [← heq]; exact hp₁.injective.ne (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega)))
  have hne_0_1 : q₂ ⟨0, by omega⟩ ≠ q₂ ⟨1, by omega⟩ :=
    hq₂.injective.ne (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega)))
  have hne_prev_1 : p₁ ⟨C₁.card - 2, by omega⟩ ≠ q₂ ⟨1, by omega⟩ := by
    have hlt1 : (p₁ ⟨C₁.card - 2, by omega⟩) 0 < (q₂ ⟨0, by omega⟩) 0 := by
      rw [← heq]; exact hp₁.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt2 : (q₂ ⟨0, by omega⟩) 0 < (q₂ ⟨1, by omega⟩) 0 := hq₂.1 (Fin.mk_lt_mk.mpr (by omega))
    exact fun h ↦ (hlt1.trans hlt2).ne (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
  have harea := hqgen.areaForm_ne_zero hp_prev_mem hq0_mem hq1_mem hne_prev_0 hne_prev_1 hne_0_1
  rcases exists_isCupSeq_or_isCapSeq_of_last_eq_first (by omega : 2 ≤ C₁.card)
      (by omega : 2 ≤ D₂.card) hp₁ hq₂ heq harea with
      ⟨p', hp'r, hp'⟩ | ⟨q', hq'r, hq'⟩
  · have himg : Finset.univ.image p' ⊆
        (insert q ((A ∪ B : Finset _) : Set _)).toFinset := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      refine Set.mem_toFinset.mpr (hmem_all _ ?_)
      have : p' i ∈ Set.range p₁ ∪ {q₂ ⟨1, by omega⟩} := hp'r ▸ Set.mem_range_self i
      rcases this with h | h
      · exact Or.inl h
      · rw [Set.mem_singleton_iff.mp h]; exact Or.inr ⟨_, rfl⟩
    refine hqfree.1 (hasCup_iff.mpr ⟨Finset.univ.image p', ?_,
      by rw [Finset.card_image_of_injective _ hp'.injective, Finset.card_fin]; omega,
      by convert hp'.isCup_image⟩)
    intro z hz; exact Set.mem_toFinset.mp (himg hz)
  · have himg : Finset.univ.image q' ⊆
        (insert q ((A ∪ B : Finset _) : Set _)).toFinset := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      refine Set.mem_toFinset.mpr (hmem_all _ ?_)
      have : q' j ∈ {p₁ ⟨C₁.card - 2, by omega⟩} ∪ Set.range q₂ := hq'r ▸ Set.mem_range_self j
      rcases this with h | h
      · rw [Set.mem_singleton_iff.mp h]; exact Or.inl ⟨_, rfl⟩
      · exact Or.inr h
    refine hqfree.2 (hasCap_iff.mpr ⟨Finset.univ.image q', ?_,
      by rw [Finset.card_image_of_injective _ hq'.injective, Finset.card_fin]; omega,
      by convert hq'.isCap_image⟩)
    intro z hz; exact Set.mem_toFinset.mp (himg hz)

/-- Separated gluing preserves **saturation** (`\label{lem:cupcombine}`, `main.tex:615-625`):
if `A` is `(k - 1, l)`-saturated and `B` is `(k, l - 1)`-saturated (`k, l ≥ 3`) with `A` left
of `B`, `B` above lines of `A`, and `A` below lines of `B`, then `A ∪ B` is `(k, l)`-saturated of
card `A.card + B.card`. -/
theorem isCupCapSaturated_union_of_separated [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAsat : IsCupCapSaturated (k - 1) l A)
    (hBsat : IsCupCapSaturated k (l - 1) B)
    (hsepX : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0)
    (hB_above : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ∀ b ∈ B, StrictAboveLine a₁ a₂ b)
    (hA_below : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∀ a ∈ A, StrictBelowLine b₁ b₂ a) :
    (A ∪ B).card = A.card + B.card ∧ IsCupCapSaturated k l (A ∪ B) := by
  obtain ⟨hgen, hcard, hfree⟩ := isPlanarGeneric_and_isCupCapFree_union_of_separated hk hl
    hAsat.isPlanarGeneric hBsat.isPlanarGeneric hAsat.isCupCapFree hBsat.isCupCapFree
    hsepX hB_above hA_below
  refine ⟨hcard, isCupCapSaturated_iff.mpr ⟨hgen, hfree, fun q hqAB hqgen hqfree ↦ ?_⟩⟩
  by_cases hleft : ∀ b ∈ B, q 0 < b 0
  · exact isCupCapSaturated_union_left_case hk hl hAsat hBsat hsepX hqAB hqgen hqfree hleft
  · push Not at hleft
    rcases hleft with ⟨b₀, hb₀B, hb₀_le⟩
    have hq_right : ∀ a ∈ A, a 0 < q 0 := fun a haA ↦ lt_of_lt_of_le (hsepX a haA b₀ hb₀B) hb₀_le
    let A' := B.image (fun p : EuclideanSpace ℝ (Fin 2) ↦ -p)
    let B' := A.image (fun p : EuclideanSpace ℝ (Fin 2) ↦ -p)
    have hA'sat : IsCupCapSaturated (l - 1) k A' :=
      (isCupCapSaturated_image_neg_iff B).mpr hBsat
    have hB'sat : IsCupCapSaturated l (k - 1) B' :=
      (isCupCapSaturated_image_neg_iff A).mpr hAsat
    have hsepX' : ∀ a ∈ A', ∀ b ∈ B', a 0 < b 0 := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨b₀, hb₀, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨a₀, ha₀, rfl⟩
      simp only [PiLp.neg_apply, neg_lt_neg_iff]; exact hsepX a₀ ha₀ b₀ hb₀
    have himgU : A' ∪ B' = (A ∪ B).image (fun p : EuclideanSpace ℝ (Fin 2) ↦ -p) := by
      dsimp only [A', B']; rw [Finset.image_union, Finset.union_comm]
    have hq'_not : -q ∉ A' ∪ B' := by
      rw [himgU]; rintro h; rcases Finset.mem_image.mp h with ⟨w, hw, hwq⟩
      exact hqAB (by rwa [show q = w from neg_injective hwq.symm])
    have hq'_gen : IsPlanarGeneric (insert (-q) ((A' ∪ B' : Finset _) : Set _)) := by
      rw [himgU, Finset.coe_image, ← Set.image_insert_eq, isPlanarGeneric_image_neg_iff]
      exact hqgen
    have hq'_free : IsCupCapFree (insert (-q) ((A' ∪ B' : Finset _) : Set _)) l k := by
      rw [himgU, ← Finset.coe_insert, ← Finset.image_insert]
      simp only [isCupCapFree_iff, hasCup_iff, hasCap_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨C, hCs, hCc, hC⟩
        have hCs' : C.image (fun p ↦ -p) ⊆ insert q (A ∪ B) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
          rcases Finset.mem_image.mp (Finset.coe_subset.mp hCs hw) with ⟨u, hu, huw⟩
          rw [← huw, neg_neg]; exact hu
        exact hqfree.2 ⟨C.image (fun p ↦ -p),
          by simpa only [Finset.coe_insert] using Finset.coe_subset.mpr hCs',
          (Finset.card_image_of_injective _ neg_injective).trans hCc,
          (isCap_image_neg_iff C).mpr hC⟩
      · rintro ⟨D, hDs, hDc, hD⟩
        have hDs' : D.image (fun p ↦ -p) ⊆ insert q (A ∪ B) := by
          intro z hz; rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
          rcases Finset.mem_image.mp (Finset.coe_subset.mp hDs hw) with ⟨u, hu, huw⟩
          rw [← huw, neg_neg]; exact hu
        exact hqfree.1 ⟨D.image (fun p ↦ -p),
          by simpa only [Finset.coe_insert] using Finset.coe_subset.mpr hDs',
          (Finset.card_image_of_injective _ neg_injective).trans hDc,
          (isCup_image_neg_iff D).mpr hD⟩
    have hq'_left : ∀ b ∈ B', (-q) 0 < b 0 := by
      intro b hb; rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      simp only [PiLp.neg_apply, neg_lt_neg_iff]; exact hq_right a ha
    exact isCupCapSaturated_union_left_case hl hk hA'sat hB'sat hsepX' hq'_not hq'_gen
      hq'_free hq'_left

/-- **Combination Lemma (`\label{lem:cupcombine}`, `main.tex:610-625`)**:
for any $k, \ell \ge 3$, $\mathrm{sat}_{\mathsf{c}}(k, \ell) \le
\mathrm{sat}_{\mathsf{c}}(k - 1, \ell) + \mathrm{sat}_{\mathsf{c}}(k, \ell - 1)$. -/
theorem satCupCap_combine_le {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) :
    satCupCap k l ≤ satCupCap (k - 1) l + satCupCap k (l - 1) := by
  classical
  obtain ⟨A, hAcard, hAsat⟩ := exists_isCupCapSaturated_card_eq_satCupCap
    (by omega : 1 ≤ k - 1) (by omega : 1 ≤ l)
  obtain ⟨B₀, hBcard, hBsat₀⟩ := exists_isCupCapSaturated_card_eq_satCupCap
    (by omega : 1 ≤ k) (by omega : 1 ≤ l - 1)
  obtain ⟨v, hsepX, hB_above', hA_below'⟩ := exists_vadd_separated_of_isPlanarGeneric A B₀
  let B := B₀.image (· + v)
  have hBsat : IsCupCapSaturated k (l - 1) B :=
    (isCupCapSaturated_image_add_right_iff B₀ v).mpr hBsat₀
  obtain ⟨hcard, hsat⟩ := isCupCapSaturated_union_of_separated hk hl hAsat hBsat hsepX
    (fun a₁ ha₁ a₂ ha₂ hne b hb ↦
      hB_above' a₁ ha₁ a₂ ha₂ (hAsat.isPlanarGeneric.fst_ne ha₁ ha₂ hne) b hb)
    (fun b₁ hb₁ b₂ hb₂ hne a ha ↦
      hA_below' b₁ hb₁ b₂ hb₂ (hBsat.isPlanarGeneric.fst_ne hb₁ hb₂ hne) a ha)
  have hBcard' : B.card = B₀.card := Finset.card_image_of_injective B₀ (add_left_injective v)
  have hle := hsat.satCupCap_le_card
  omega

/-- **Very-generic gluing lemma (`main.tex:652, 658`)**: given very generic
`(k - 1, l)`- and `(k, l - 1)`-cup-cap-saturated sets `A₀` and `B₀` (`3 ≤ k`, `3 ≤ l`),
flattening both (`AngleSaturation.exists_flatten_isAngleCupCapSaturated`), separating vertically,
and rotating by a tiny angle yields a very generic `(k, l)`-cup-cap-saturated set of size
`A₀.card + B₀.card`. -/
theorem exists_isVeryGeneric_isCupCapSaturated_combine {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    {A₀ B₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAvery : IsVeryGeneric (A₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hAsat : IsCupCapSaturated (k - 1) l A₀)
    (hBvery : IsVeryGeneric (B₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hBsat : IsCupCapSaturated k (l - 1) B₀) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = A₀.card + B₀.card ∧
      IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapSaturated k l P := by
  classical
  have hpi6_pos : (0 : ℝ) < Real.pi / 6 := by positivity
  have hpi6_lt : Real.pi / 6 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨δA, hδA_pos, hflatA⟩ :=
    exists_flatten_isAngleCupCapSaturated hAvery hAsat hpi6_pos hpi6_lt
  obtain ⟨δB, hδB_pos, hflatB⟩ :=
    exists_flatten_isAngleCupCapSaturated hBvery hBsat hpi6_pos hpi6_lt
  obtain ⟨hA₁card, _, hA₁ang⟩ := hflatA (δA / 2) ⟨half_pos hδA_pos, half_lt_self hδA_pos⟩
  obtain ⟨hB₁card, _, hB₁ang⟩ := hflatB (δB / 2) ⟨half_pos hδB_pos, half_lt_self hδB_pos⟩
  let A₁ := A₀.image (planarAnisoScale 1 (δA / 2))
  let B₁ := B₀.image (planarAnisoScale 1 (δB / 2))
  have hA₁sat : IsCupCapSaturated (k - 1) l A₁ := hA₁ang.isCupCapSaturated hpi6_pos
  have hB₁sat : IsCupCapSaturated k (l - 1) B₁ := hB₁ang.isCupCapSaturated hpi6_pos
  obtain ⟨v, hsepX, hB_above', hA_below'⟩ := exists_vadd_separated_of_isPlanarGeneric A₁ B₁
  let B₂ := B₁.image (· + v)
  have hB₂ang : IsAngleCupCapSaturated k (l - 1) (Real.pi / 6) B₂ :=
    (isAngleCupCapSaturated_image_add_right_iff B₁ v).mpr hB₁ang
  have hB₂sat : IsCupCapSaturated k (l - 1) B₂ := hB₂ang.isCupCapSaturated hpi6_pos
  have hB₂card : B₂.card = B₀.card :=
    (Finset.card_image_of_injective B₁ (add_left_injective v)).trans hB₁card
  have hB_above : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, a₁ ≠ a₂ → ∀ b ∈ B₂, StrictAboveLine a₁ a₂ b :=
    fun a₁ ha₁ a₂ ha₂ hne b hb ↦
      hB_above' a₁ ha₁ a₂ ha₂ (hA₁sat.isPlanarGeneric.fst_ne ha₁ ha₂ hne) b hb
  have hA_below : ∀ b₁ ∈ B₂, ∀ b₂ ∈ B₂, b₁ ≠ b₂ → ∀ a ∈ A₁, StrictBelowLine b₁ b₂ a :=
    fun b₁ hb₁ b₂ hb₂ hne a ha ↦
      hA_below' b₁ hb₁ b₂ hb₂ (hB₂sat.isPlanarGeneric.fst_ne hb₁ hb₂ hne) a ha
  have hU₀ := isPlanarGeneric_and_isCupCapFree_union_of_separated hk hl hA₁sat.isPlanarGeneric
    hB₂sat.isPlanarGeneric hA₁sat.isCupCapFree hB₂sat.isCupCapFree hsepX hB_above hA_below
  let P₁₂ := A₁ ∪ B₂
  have hev_all : ∀ᶠ θ in nhds (0 : ℝ),
      ∀ uv ∈ (P₁₂ ×ˢ P₁₂).filter (fun uv ↦ uv.1 0 < uv.2 0),
        planarRotate θ uv.1 0 < planarRotate θ uv.2 0 := by
    rw [Filter.eventually_all_finset]
    intro uv huv
    have hlt := (Finset.mem_filter.mp huv).2
    have hcont : ContinuousAt (fun θ ↦ planarRotate θ uv.2 0 - planarRotate θ uv.1 0) 0 :=
      ((continuous_planarRotate_apply_zero uv.2).sub
        (continuous_planarRotate_apply_zero uv.1)).continuousAt
    have h0 : 0 < (fun θ ↦ planarRotate θ uv.2 0 - planarRotate θ uv.1 0) (0 : ℝ) := by
      simp only [planarRotate_zero]; linarith
    filter_upwards [hcont.eventually (Ioi_mem_nhds h0)] with θ hθ
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev_all
  let δ' : ℝ := min δ (min (Real.pi / 6) 1)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min hpi6_pos zero_lt_one)
  have hδ'_le1 : δ' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    (P₁₂ : Set (EuclideanSpace ℝ (Fin 2))) ∪
      spannedLineIntersections (P₁₂ : Set (EuclideanSpace ℝ (Fin 2)))
  have hUfin : U.Finite :=
    P₁₂.finite_toSet.union (finite_spannedLineIntersections P₁₂.finite_toSet)
  let bad : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Set ℝ := fun uv ↦
    if uv.1 ≠ uv.2 then {θ ∈ Set.Ioo (-δ') δ' | planarRotate θ uv.1 0 = planarRotate θ uv.2 0}
    else ∅
  have hbad_fin : (⋃ uv ∈ U ×ˢ U, bad uv).Finite := by
    refine (hUfin.prod hUfin).biUnion fun uv _ ↦ ?_
    dsimp only [bad]; split_ifs with hne
    · refine Set.Subsingleton.finite fun θ₁ h₁ θ₂ h₂ ↦
        subsingleton_planarRotate_fst_eq hne
          ⟨⟨by linarith [Real.one_le_pi_div_two, h₁.1.1],
            by linarith [Real.one_le_pi_div_two, h₁.1.2]⟩, h₁.2⟩
          ⟨⟨by linarith [Real.one_le_pi_div_two, h₂.1.1],
            by linarith [Real.one_le_pi_div_two, h₂.1.2]⟩, h₂.2⟩
    · exact Set.finite_empty
  obtain ⟨θ, hθIoo, hθnot⟩ :=
    (Set.Ioo_infinite (by linarith : -δ' < δ')).exists_notMem_finite hbad_fin
  have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hle : δ' ≤ δ := min_le_left _ _
    exact ⟨by linarith [hθIoo.1], by linarith [hθIoo.2]⟩
  have hθ_pi6 : θ ∈ Set.Ioo (-(Real.pi / 6)) (Real.pi / 6) := by
    have hle : δ' ≤ Real.pi / 6 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hθIoo.1], by linarith [hθIoo.2]⟩
  have hmono_P : ∀ u ∈ P₁₂, ∀ v ∈ P₁₂, u 0 < v 0 →
      planarRotate θ u 0 < planarRotate θ v 0 := fun u hu v hv huv ↦
    hδ hθ_ball (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩)
  let A_θ := A₁.image (planarRotate θ)
  let B_θ := B₂.image (planarRotate θ)
  have hA_θsat : IsCupCapSaturated (k - 1) l A_θ := hA₁ang.isCupCapSaturated_planarRotate hθ_pi6
  have hB_θsat : IsCupCapSaturated k (l - 1) B_θ := hB₂ang.isCupCapSaturated_planarRotate hθ_pi6
  have hsepX_θ : ∀ a ∈ A_θ, ∀ b ∈ B_θ, a 0 < b 0 := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
    exact hmono_P a₀ (Finset.mem_union_left B₂ ha₀) b₀ (Finset.mem_union_right A₁ hb₀)
      (hsepX a₀ ha₀ b₀ hb₀)
  have hB_above_θ : ∀ a₁ ∈ A_θ, ∀ a₂ ∈ A_θ, a₁ ≠ a₂ → ∀ b ∈ B_θ, StrictAboveLine a₁ a₂ b := by
    intro x₁ hx₁ x₂ hx₂ hne y hy
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have ha₁₂ : a₁ ≠ a₂ := fun h ↦ hne (congrArg (planarRotate θ) h)
    rcases lt_or_gt_of_ne (hA₁sat.isPlanarGeneric.fst_ne ha₁ ha₂ ha₁₂) with hlt | hlt
    · have hlt' := hmono_P a₁ (Finset.mem_union_left _ ha₁) a₂ (Finset.mem_union_left _ ha₂) hlt
      rw [strictAboveLine_iff_areaForm_pos hlt', planarRotate_sub, planarRotate_sub,
        areaForm_planarRotate, ← strictAboveLine_iff_areaForm_pos hlt]
      exact hB_above a₁ ha₁ a₂ ha₂ ha₁₂ b hb
    · have hlt' := hmono_P a₂ (Finset.mem_union_left _ ha₂) a₁ (Finset.mem_union_left _ ha₁) hlt
      rw [strictAboveLine_comm, strictAboveLine_iff_areaForm_pos hlt', planarRotate_sub,
        planarRotate_sub, areaForm_planarRotate, ← strictAboveLine_iff_areaForm_pos hlt,
        strictAboveLine_comm]
      exact hB_above a₁ ha₁ a₂ ha₂ ha₁₂ b hb
  have hA_below_θ : ∀ b₁ ∈ B_θ, ∀ b₂ ∈ B_θ, b₁ ≠ b₂ → ∀ a ∈ A_θ, StrictBelowLine b₁ b₂ a := by
    intro y₁ hy₁ y₂ hy₂ hne x hx
    rcases Finset.mem_image.mp hy₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨b₂, hb₂, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have hb₁₂ : b₁ ≠ b₂ := fun h ↦ hne (congrArg (planarRotate θ) h)
    rcases lt_or_gt_of_ne (hB₂sat.isPlanarGeneric.fst_ne hb₁ hb₂ hb₁₂) with hlt | hlt
    · have hlt' := hmono_P b₁ (Finset.mem_union_right _ hb₁) b₂ (Finset.mem_union_right _ hb₂) hlt
      rw [strictBelowLine_iff_areaForm_neg hlt', planarRotate_sub, planarRotate_sub,
        areaForm_planarRotate, ← strictBelowLine_iff_areaForm_neg hlt]
      exact hA_below b₁ hb₁ b₂ hb₂ hb₁₂ a ha
    · have hlt' := hmono_P b₂ (Finset.mem_union_right _ hb₂) b₁ (Finset.mem_union_right _ hb₁) hlt
      rw [strictBelowLine_comm, strictBelowLine_iff_areaForm_neg hlt', planarRotate_sub,
        planarRotate_sub, areaForm_planarRotate, ← strictBelowLine_iff_areaForm_neg hlt,
        strictBelowLine_comm]
      exact hA_below b₁ hb₁ b₂ hb₂ hb₁₂ a ha
  obtain ⟨hcard_θ, hsat_θ⟩ := isCupCapSaturated_union_of_separated hk hl hA_θsat hB_θsat
    hsepX_θ hB_above_θ hA_below_θ
  have hP_eq : A_θ ∪ B_θ = P₁₂.image (planarRotate θ) := by
    dsimp only [A_θ, B_θ, P₁₂]; exact (Finset.image_union A₁ B₂).symm
  have hAθcard : A_θ.card = A₀.card :=
    (Finset.card_image_of_injective A₁ (planarRotate_injective θ)).trans hA₁card
  have hBθcard : B_θ.card = B₀.card :=
    (Finset.card_image_of_injective B₂ (planarRotate_injective θ)).trans hB₂card
  refine ⟨A_θ ∪ B_θ, by omega, ?_, hsat_θ⟩
  have hcoe : ((A_θ ∪ B_θ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      planarRotateAffineEquiv θ '' (P₁₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hP_eq, Finset.coe_image]; ext z; simp [planarRotateAffineEquiv_apply]
  have hunion :
      ((A_θ ∪ B_θ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∪
        spannedLineIntersections ((A_θ ∪ B_θ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        planarRotate θ '' U := by
    rw [hcoe, spannedLineIntersections_image_affineEquiv, ← Set.image_union]
    ext z; simp [U, planarRotateAffineEquiv_apply]
  refine isVeryGeneric_iff.mpr ⟨?_, ?_⟩
  · rw [hP_eq, Finset.coe_image, inAffineGeneralPosition_image_planarRotate_iff]
    exact hU₀.1.inAffineGeneralPosition
  · rw [hunion]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h0
    by_contra huv
    have huv' : u ≠ v := fun h ↦ huv (congrArg (planarRotate θ) h)
    apply hθnot
    refine Set.mem_iUnion₂.mpr ⟨(u, v), ⟨hu, hv⟩, ?_⟩
    dsimp only [bad]; split_ifs
    exact ⟨hθIoo, h0⟩

end CupCapCombination

/-! ### 3. General Recursive Upper Bound of Theorem `\label{thm:sat_c}`
(`main.tex:103-110, 627-633`) -/

section CupCapGeneralUpperBound

private lemma choose_le_choose_add_two_add_one (m j : ℕ) :
    m.choose j ≤ (m + 2).choose (j + 1) := by
  have h1 : m.choose j ≤ (m + 1).choose (j + 1) := by
    rw [Nat.choose_succ_succ]; omega
  exact h1.trans (Nat.choose_le_choose (j + 1) (by omega : m + 1 ≤ m + 2))

private lemma two_mul_choose_le_choose_add_four_add_two (m j : ℕ) :
    2 * m.choose j ≤ (m + 4).choose (j + 2) := by
  have h1 : (m + 4).choose (j + 2) =
      (m + 2).choose j + 2 * (m + 2).choose (j + 1) + (m + 2).choose (j + 2) := by
    rw [show m + 4 = (m + 3) + 1 by omega, show j + 2 = (j + 1) + 1 by omega,
      Nat.choose_succ_succ (m + 3) (j + 1)]
    have ha : (m + 3).choose (j + 1) = (m + 2).choose j + (m + 2).choose (j + 1) :=
      Nat.choose_succ_succ (m + 2) j
    have hb : (m + 3).choose (j + 2) = (m + 2).choose (j + 1) + (m + 2).choose (j + 2) :=
      Nat.choose_succ_succ (m + 2) (j + 1)
    rw [show (j + 1).succ = j + 2 from rfl, show j + 1 + 1 = j + 2 from rfl]
    omega
  have h2 := choose_le_choose_add_two_add_one m j
  omega

private lemma isVeryGeneric_and_isCupCapSaturated_five_four :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = 8 ∧ IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapSaturated 5 4 P := by
  classical
  let P := veryGenericEightPointSet.image planarReflectY
  have hcard : P.card = 8 :=
    (Finset.card_image_of_injective _ planarReflectY_injective).trans veryGenericEightPointSet_card
  have heq : (planarReflectY : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      planarAnisoScale 1 (-1) := by
    ext p i; fin_cases i <;> simp [planarReflectY_def, planarAnisoScale_def]
  have hvery : IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [show (P : Set _) = planarAnisoScale 1 (-1) '' (veryGenericEightPointSet : Set _) by
      simp [P, Finset.coe_image, heq]]
    rw [isVeryGeneric_image_planarAnisoScale_iff one_ne_zero (by norm_num)]
    exact isVeryGeneric_veryGenericEightPointSet
  have hsat : IsCupCapSaturated 5 4 P :=
    (isCupCapSaturated_image_planarReflectY_iff _).mpr isCupCapSaturated_veryGenericEightPointSet
  exact ⟨P, hcard, hvery, hsat⟩

/-- **Existence of very generic small saturated sets for Theorem `\label{thm:sat_c}`
(`main.tex:103-110, 627-633, 652`)**: for every `4 ≤ k`, `4 ≤ l` with `9 ≤ k + l`, there exists a
very generic `(k, l)`-cup-cap-saturated point set of size at most
$\binom{k+\ell-4}{k-2} - 2 \binom{k+\ell-8}{k-4}$. -/
theorem exists_isVeryGeneric_isCupCapSaturated_le_binom_sub :
    ∀ (s k l : ℕ), 4 ≤ k → 4 ≤ l → 9 ≤ s → k + l = s →
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card ≤ (k + l - 4).choose (k - 2) - 2 * (k + l - 8).choose (k - 4) ∧
        IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapSaturated k l P := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro k l hk hl hs hkl
    rcases eq_or_lt_of_le hk with rfl | hk5
    · rcases eq_or_lt_of_le hl with rfl | hl5
      · omega
      · rcases eq_or_lt_of_le (by omega : 5 ≤ l) with rfl | hl6
        · refine ⟨veryGenericEightPointSet, ?_, isVeryGeneric_veryGenericEightPointSet,
            isCupCapSaturated_veryGenericEightPointSet⟩
          rw [veryGenericEightPointSet_card]
          decide
        · obtain ⟨A₀, hAcard, hAvery, hAsat⟩ :=
            exists_isVeryGeneric_isCupCapSaturated_small (k := 3) (l := l) (by omega) (by omega)
              (Or.inl (by omega))
          obtain ⟨B₀, hBcard, hBvery, hBsat⟩ :=
            ih (s - 1) (by omega) 4 (l - 1) (by omega) (by omega) (by omega) (by omega)
          obtain ⟨P, hPcard, hPvery, hPsat⟩ :=
            exists_isVeryGeneric_isCupCapSaturated_combine (k := 4) (l := l)
              (by omega) (by omega) hAvery hAsat hBvery hBsat
          refine ⟨P, ?_, hPvery, hPsat⟩
          have hram : ramCupCap 3 l = l - 1 := by
            rw [ramCupCap_eq (by omega) (by omega), show 3 + l - 4 = l - 1 by omega,
              show 3 - 2 = 1 by omega, Nat.choose_one_right]
          have hAeq : A₀.card = l - 1 := by
            rw [hAcard, satCupCap_eq_ramCupCap_small (by omega) (by omega) (Or.inl (by omega)),
              hram]
          have hchoose_l : (l - 1).choose 1 + (l - 1).choose 2 = l.choose 2 := by
            have hl1 : l = (l - 1) + 1 := by omega
            nth_rw 3 [hl1]; exact Nat.choose_succ_succ (l - 1) 1
          have h10 : 10 ≤ (l - 1).choose 2 := by
            have hle := Nat.choose_le_choose 2 (by omega : 5 ≤ l - 1)
            have h52 : Nat.choose 5 2 = 10 := by decide
            omega
          have hB0c : (4 + (l - 1) - 8).choose 0 = 1 := Nat.choose_zero_right _
          have hP0c : (4 + l - 8).choose 0 = 1 := Nat.choose_zero_right _
          have hP2c : (4 + l - 4).choose (4 - 2) = l.choose 2 := by
            congr 1; omega
          have hB2c : (4 + (l - 1) - 4).choose (4 - 2) = (l - 1).choose 2 := by
            congr 1; omega
          rw [hP2c, show 4 - 4 = 0 by omega, hP0c]
          rw [hB2c, show 4 - 4 = 0 by omega, hB0c] at hBcard
          have hA1 : (l - 1).choose 1 = l - 1 := Nat.choose_one_right _
          omega
    · rcases eq_or_lt_of_le hl with rfl | hl5
      · rcases eq_or_lt_of_le (by omega : 5 ≤ k) with rfl | hk6
        · obtain ⟨P, hPcard, hPvery, hPsat⟩ := isVeryGeneric_and_isCupCapSaturated_five_four
          refine ⟨P, ?_, hPvery, hPsat⟩
          rw [hPcard]; decide
        · obtain ⟨A₀, hAcard, hAvery, hAsat⟩ :=
            ih (s - 1) (by omega) (k - 1) 4 (by omega) (by omega) (by omega) (by omega)
          obtain ⟨B₀, hBcard, hBvery, hBsat⟩ :=
            exists_isVeryGeneric_isCupCapSaturated_small (k := k) (l := 3) (by omega) (by omega)
              (Or.inr (Or.inl (by omega)))
          obtain ⟨P, hPcard, hPvery, hPsat⟩ :=
            exists_isVeryGeneric_isCupCapSaturated_combine (k := k) (l := 4)
              (by omega) (by omega) hAvery hAsat hBvery hBsat
          refine ⟨P, ?_, hPvery, hPsat⟩
          have hram : ramCupCap k 3 = k - 1 := by
            rw [ramCupCap_comm, ramCupCap_eq (by omega) (by omega),
              show 3 + k - 4 = k - 1 by omega, show 3 - 2 = 1 by omega, Nat.choose_one_right]
          have hBeq : B₀.card = k - 1 := by
            rw [hBcard, satCupCap_eq_ramCupCap_small (by omega) (by omega)
              (Or.inr (Or.inl (by omega))), hram]
          have hpas : (k - 1).choose (k - 3) + (k - 1).choose (k - 2) = k.choose (k - 2) := by
            have hk' := Nat.choose_succ_succ (k - 1) (k - 3)
            rw [show (k - 1).succ = k by omega, show (k - 3).succ = k - 2 by omega] at hk'
            exact hk'.symm
          have hsym_b : (k - 1).choose (k - 2) = k - 1 := by
            have hs := Nat.choose_symm (by omega : k - 2 ≤ k - 1)
            rw [show k - 1 - (k - 2) = 1 by omega, Nat.choose_one_right] at hs
            exact hs.symm
          have h10 : 10 ≤ (k - 1).choose (k - 3) := by
            have hs := Nat.choose_symm (by omega : k - 3 ≤ k - 1)
            rw [show k - 1 - (k - 3) = 2 by omega] at hs
            have hle := Nat.choose_le_choose 2 (by omega : 5 ≤ k - 1)
            have h52 : Nat.choose 5 2 = 10 := by decide
            omega
          have hA_self : ((k - 1) + 4 - 8).choose ((k - 1) - 4) = 1 := by
            rw [show (k - 1) + 4 - 8 = k - 5 by omega, show (k - 1) - 4 = k - 5 by omega,
              Nat.choose_self]
          have hP_self : (k + 4 - 8).choose (k - 4) = 1 := by
            rw [show k + 4 - 8 = k - 4 by omega, Nat.choose_self]
          have hP2c : (k + 4 - 4).choose (k - 2) = k.choose (k - 2) := by congr 1
          have hA2c : ((k - 1) + 4 - 4).choose ((k - 1) - 2) = (k - 1).choose (k - 3) := by
            congr 1
          rw [hP2c, hP_self]
          rw [hA2c, hA_self] at hAcard
          omega
      · obtain ⟨A₀, hAcard, hAvery, hAsat⟩ :=
          ih (s - 1) (by omega) (k - 1) l (by omega) (by omega) (by omega) (by omega)
        obtain ⟨B₀, hBcard, hBvery, hBsat⟩ :=
          ih (s - 1) (by omega) k (l - 1) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨P, hPcard, hPvery, hPsat⟩ :=
          exists_isVeryGeneric_isCupCapSaturated_combine (k := k) (l := l)
            (by omega) (by omega) hAvery hAsat hBvery hBsat
        refine ⟨P, ?_, hPvery, hPsat⟩
        have hpas1 : (k + l - 4).choose (k - 2) =
            ((k - 1) + l - 4).choose ((k - 1) - 2) + (k + (l - 1) - 4).choose (k - 2) := by
          rw [show k + l - 4 = (k + l - 5) + 1 by omega, show k - 2 = (k - 3) + 1 by omega,
            show (k - 1) + l - 4 = k + l - 5 by omega, show (k - 1) - 2 = k - 3 by omega,
            show k + (l - 1) - 4 = k + l - 5 by omega]
          exact Nat.choose_succ_succ (k + l - 5) (k - 3)
        have hpas2 : (k + l - 8).choose (k - 4) =
            ((k - 1) + l - 8).choose ((k - 1) - 4) + (k + (l - 1) - 8).choose (k - 4) := by
          rw [show k + l - 8 = (k + l - 9) + 1 by omega, show k - 4 = (k - 5) + 1 by omega,
            show (k - 1) + l - 8 = k + l - 9 by omega, show (k - 1) - 4 = k - 5 by omega,
            show k + (l - 1) - 8 = k + l - 9 by omega]
          exact Nat.choose_succ_succ (k + l - 9) (k - 5)
        have hboundA : 2 * ((k - 1) + l - 8).choose ((k - 1) - 4) ≤
            ((k - 1) + l - 4).choose ((k - 1) - 2) := by
          rw [show (k - 1) + l - 4 = ((k - 1) + l - 8) + 4 by omega,
            show (k - 1) - 2 = ((k - 1) - 4) + 2 by omega]
          exact two_mul_choose_le_choose_add_four_add_two _ _
        have hboundB : 2 * (k + (l - 1) - 8).choose (k - 4) ≤
            (k + (l - 1) - 4).choose (k - 2) := by
          rw [show k + (l - 1) - 4 = (k + (l - 1) - 8) + 4 by omega,
            show k - 2 = (k - 4) + 2 by omega]
          exact two_mul_choose_le_choose_add_four_add_two _ _
        omega

/-- **Upper bound of Theorem `\label{thm:sat_c}` (`main.tex:103-110, 627-633`)**:
for all integers `k ≥ 4`, `l ≥ 4` with `9 ≤ k + l`,
$\mathrm{sat}_{\mathsf{c}}(k, \ell) \le \binom{k+\ell-4}{k-2} - 2 \binom{k+\ell-8}{k-4}$. -/
theorem satCupCap_le_binom_sub {k l : ℕ} (hk : 4 ≤ k) (hl : 4 ≤ l) (hkl : 9 ≤ k + l) :
    satCupCap k l ≤ (k + l - 4).choose (k - 2) - 2 * (k + l - 8).choose (k - 4) := by
  obtain ⟨P, hPcard, _, hPsat⟩ :=
    exists_isVeryGeneric_isCupCapSaturated_le_binom_sub (k + l) k l hk hl hkl rfl
  exact hPsat.satCupCap_le_card.trans hPcard

/-- **Counterexample at $(4, 4)$ to the unqualified formula of Theorem `\label{thm:sat_c}`
(`main.tex:103-110`)**: under $\binom{0}{0} = 1$, the stated right-hand side evaluates to
$6 - 2 \cdot 1 = 4 < 6 = \mathrm{sat}_{\mathsf{c}}(4, 4)$ (both in `ℕ` and in `ℤ`). -/
theorem thm_sat_c_four_four_counterexample :
    (4 + 4 - 4).choose (4 - 2) - 2 * (4 + 4 - 8).choose (4 - 4) < satCupCap 4 4 ∧
      ((4 + 4 - 4).choose (4 - 2) : ℤ) - 2 * ((4 + 4 - 8).choose (4 - 4) : ℤ) <
        (satCupCap 4 4 : ℤ) := by
  rw [satCupCap_four_four]
  constructor <;> decide

end CupCapGeneralUpperBound

end Papers.arxiv_2312_01223
