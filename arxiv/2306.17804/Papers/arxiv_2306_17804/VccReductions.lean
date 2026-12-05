module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Hevia, Benjamin Kallus, Summer
   McClintic, Samantha Reisner, Darren Strash, Johnathan Wilson, "Solving Edge Clique Cover
   Exactly via Synergistic Data Reduction", arXiv:2306.17804, https://arxiv.org/abs/2306.17804.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17804.Transformation

import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
# VCC Reduction Rules and Lifting to ECC Reductions (Section 5.2)

This module formalizes Section 5.2 of Hevia–Kallus–McClintic–Reisner–Strash–Wilson, *Solving Edge
Clique Cover Exactly via Synergistic Data Reduction* (`arXiv:2306.17804`).

## Main results

- `isCliqueRemovalReduction_iff_vccNum_eq`: exact characterization of sound clique-removal-based
  VCC reductions in terms of `vccNum`.
- `thm_lift_clique_removal_vcc_reduction` (Theorem 3, `main.tex:361-362`): any sound
  clique-removal-based VCC reduction on `G'_{VCC}` lifts to a sound ECC reduction on `(G, E')`.
- `vcc_reduction_simplicial` (VCC Reduction 1, `vcc:simplicial`, `main.tex:387-390`): for a
  simplicial vertex `v`, `C = N[v]` lies in some minimum VCC and removing `N[v]` drops `θ` by `1`.
- `ecc_reduction_gramm_2_implies_simplicial`, `ecc_reduction_lifted_simplicial` (ECC Reduction 5,
  `ecc:simplicial`, `main.tex:401-404`), and `ecc_reduction_lifted_simplicial_strictly_stronger`
  (`main.tex:392`, Figure 4b): the lifted simplicial ECC reduction, derived directly from
  Theorem 3 and VCC Reduction 1, strictly subsumes ECC Reduction 2.
- `IsHeadCrown.card_le`, `IsHeadCrown.straight_or_flared`, `vcc_reduction_crown` (VCC Reduction 2,
  `red:crown`, `main.tex:438-445`), and `ecc_reduction_lifted_crown` (`main.tex:450`): crown
  removal soundness for VCC and its lifted ECC form via Theorem 3.
- `clique_foldGraph_subset_neighbor`, `unfoldDegTwoCover`, and `vcc_reduction_degree2_folding`
  (VCC Reduction 3, `vcc:degree2`, `main.tex:475-485`): degree-2 folding preserves exact optimality
  (`θ(G) = θ(G^f) + 1`) and reconstructs a minimum VCC of `G` from any minimum VCC of `G^f`.
-/

public section

namespace Papers.arxiv_2306_17804

open SimpleGraph

/-! ### 1. Theorem 3 (`main.tex:361-362`): Lifting Clique-Removal-Based VCC Reductions -/

section CliqueRemovalAndLifting

variable {V W : Type*}

/-- Restrict a family of cliques `𝒞` in `H` to the complement `Uᶜ` of a vertex subset `U ⊆ W`. -/
noncomputable def restrictCoverCompl (U : Set W) (𝒞 : Finset (Finset W)) :
    Finset (Finset (Uᶜ : Set W)) := by
  classical
  exact 𝒞.image fun C ↦
    (C.filter fun w ↦ w ∉ U).attach.map
      ⟨fun (x : {a : W // a ∈ C.filter fun w ↦ w ∉ U}) ↦
          (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : (Uᶜ : Set W)),
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg (Subtype.val : (Uᶜ : Set W) → W) h)⟩

/-- Lift a family of cliques `𝒟` in `H.induce Uᶜ` back into `W`. -/
noncomputable def liftCoverCompl (U : Set W) (𝒟 : Finset (Finset (Uᶜ : Set W))) :
    Finset (Finset W) := by
  classical
  exact 𝒟.image fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Exact characterization of clique-removal-based VCC reductions: a finite family `ℛ` of cliques
in a finite graph `H` is contained in some minimum VCC of `H` if and only if removing
`U = ⋃ C ∈ ℛ, C` reduces `θ(H)` by exactly `|ℛ|`. -/
theorem isCliqueRemovalReduction_iff_vccNum_eq [Finite W] {H : SimpleGraph W}
    {ℛ : Finset (Finset W)} (hℛcl : ∀ C ∈ ℛ, H.IsClique (C : Set W)) :
    let U : Set W := ⋃ C ∈ ℛ, (C : Set W)
    IsCliqueRemovalReduction H ℛ ↔ vccNum H = (ℛ.card : ℕ∞) + vccNum (H.induce Uᶜ) := by
  classical
  let U : Set W := ⋃ C ∈ ℛ, (C : Set W)
  have hlift_vcc : ∀ 𝒟 : Finset (Finset (Uᶜ : Set W)), IsVCC (H.induce Uᶜ) 𝒟 →
      IsVCC H (ℛ ∪ liftCoverCompl U 𝒟) ∧ (ℛ ∪ liftCoverCompl U 𝒟).card ≤ ℛ.card + 𝒟.card := by
    intro 𝒟 h𝒟
    have h𝒟' := isVCC_iff.mp h𝒟
    have hcard : (ℛ ∪ liftCoverCompl U 𝒟).card ≤ ℛ.card + 𝒟.card := by
      calc (ℛ ∪ liftCoverCompl U 𝒟).card
          ≤ ℛ.card + (liftCoverCompl U 𝒟).card := Finset.card_union_le _ _
        _ ≤ ℛ.card + 𝒟.card := Nat.add_le_add_left Finset.card_image_le ℛ.card
    refine ⟨isVCC_iff.mpr ⟨fun C hC ↦ ?_, fun w ↦ ?_⟩, hcard⟩
    · rcases Finset.mem_union.mp hC with hR | hL
      · exact hℛcl C hR
      · simp only [liftCoverCompl, Finset.mem_image] at hL
        obtain ⟨D, hDmem, rfl⟩ := hL
        rintro _ ha _ hb hne
        obtain ⟨a, haD, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
        obtain ⟨b, hbD, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
        exact h𝒟'.1 D hDmem haD hbD fun h ↦ hne (congrArg Subtype.val h)
    · by_cases hw : w ∈ U
      · obtain ⟨C, hCmem, hwC⟩ : ∃ C ∈ ℛ, w ∈ C := by simpa [U] using hw
        exact ⟨C, Finset.mem_union_left _ hCmem, hwC⟩
      · obtain ⟨D, hDmem, hwD⟩ := h𝒟'.2 ⟨w, hw⟩
        refine ⟨D.map ⟨Subtype.val, Subtype.val_injective⟩,
          Finset.mem_union_right _ (by
            simp only [liftCoverCompl, Finset.mem_image]
            exact ⟨D, hDmem, rfl⟩),
          Finset.mem_map.mpr ⟨⟨w, hw⟩, hwD, rfl⟩⟩
  have hle_dir : vccNum H ≤ (ℛ.card : ℕ∞) + vccNum (H.induce Uᶜ) := by
    obtain ⟨𝒟, h𝒟⟩ := exists_isMinVCC (H.induce Uᶜ)
    obtain ⟨hV, hcard⟩ := hlift_vcc 𝒟 h𝒟.isVCC
    calc vccNum H
        ≤ ((ℛ ∪ liftCoverCompl U 𝒟).card : ℕ∞) := hV.vccNum_le
      _ ≤ ((ℛ.card + 𝒟.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard
      _ = (ℛ.card : ℕ∞) + (𝒟.card : ℕ∞) := by simp
      _ = (ℛ.card : ℕ∞) + vccNum (H.induce Uᶜ) := by rw [h𝒟.card_eq_vccNum]
  constructor
  · intro hred
    obtain ⟨𝒞, h𝒞min, hℛsub⟩ := isCliqueRemovalReduction_iff.mp hred
    have h𝒞 := isVCC_iff.mp h𝒞min.isVCC
    let 𝒟 : Finset (Finset (Uᶜ : Set W)) := restrictCoverCompl U (𝒞 \ ℛ)
    have h𝒟_vcc : IsVCC (H.induce Uᶜ) 𝒟 := by
      refine isVCC_iff.mpr ⟨fun D hD ↦ ?_, fun x ↦ ?_⟩
      · simp only [𝒟, restrictCoverCompl, Finset.mem_image] at hD
        obtain ⟨C, hCmem, rfl⟩ := hD
        intro a ha b hb hne
        obtain ⟨⟨a', ha'⟩, _, haeq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
        obtain ⟨⟨b', hb'⟩, _, hbeq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
        have haC : a.1 ∈ C := by
          have : a.1 = a' := congrArg (Subtype.val : (Uᶜ : Set W) → W) haeq.symm
          exact this ▸ (Finset.mem_filter.mp ha').1
        have hbC : b.1 ∈ C := by
          have : b.1 = b' := congrArg (Subtype.val : (Uᶜ : Set W) → W) hbeq.symm
          exact this ▸ (Finset.mem_filter.mp hb').1
        exact h𝒞.1 C (Finset.mem_sdiff.mp hCmem).1 haC hbC fun h ↦ hne (Subtype.ext h)
      · obtain ⟨C, hCmem, hxC⟩ := h𝒞.2 x.1
        have hCnotR : C ∉ ℛ := fun hCR ↦ x.2 (Set.mem_biUnion hCR hxC)
        refine ⟨_, by
          simp only [𝒟, restrictCoverCompl, Finset.mem_image]
          exact ⟨C, Finset.mem_sdiff.mpr ⟨hCmem, hCnotR⟩, rfl⟩,
          Finset.mem_map.mpr ⟨⟨x.1, Finset.mem_filter.mpr ⟨hxC, x.2⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
    have h𝒟_card : 𝒟.card ≤ (𝒞 \ ℛ).card := Finset.card_image_le
    have hsub_card : ℛ.card + (𝒞 \ ℛ).card = 𝒞.card := by
      rw [Finset.card_sdiff_of_subset hℛsub]
      have := Finset.card_le_card hℛsub
      omega
    refine le_antisymm hle_dir ?_
    calc (ℛ.card : ℕ∞) + vccNum (H.induce Uᶜ)
        ≤ (ℛ.card : ℕ∞) + (𝒟.card : ℕ∞) := add_le_add_right h𝒟_vcc.vccNum_le _
      _ ≤ (ℛ.card : ℕ∞) + ((𝒞 \ ℛ).card : ℕ∞) := add_le_add_right (Nat.cast_le.mpr h𝒟_card) _
      _ = ((ℛ.card + (𝒞 \ ℛ).card : ℕ) : ℕ∞) := by simp
      _ = (𝒞.card : ℕ∞) := by rw [hsub_card]
      _ = vccNum H := h𝒞min.card_eq_vccNum
  · intro heq
    obtain ⟨𝒟, h𝒟⟩ := exists_isMinVCC (H.induce Uᶜ)
    obtain ⟨hV, hcard⟩ := hlift_vcc 𝒟 h𝒟.isVCC
    refine isCliqueRemovalReduction_iff.mpr ⟨ℛ ∪ liftCoverCompl U 𝒟, ?_, Finset.subset_union_left⟩
    refine isMinVCC_iff_card_eq_vccNum.mpr ⟨hV, le_antisymm ?_ hV.vccNum_le⟩
    calc ((ℛ ∪ liftCoverCompl U 𝒟).card : ℕ∞)
        ≤ ((ℛ.card + 𝒟.card : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard
      _ = (ℛ.card : ℕ∞) + (𝒟.card : ℕ∞) := by simp
      _ = (ℛ.card : ℕ∞) + vccNum (H.induce Uᶜ) := by rw [h𝒟.card_eq_vccNum]
      _ = vccNum H := heq.symm

/-- **Theorem 3 (`main.tex:361-362`)**: Any sound clique-removal-based VCC reduction `ℛ'` on
`G'_{VCC}` lifts to a sound ECC reduction `ℛ = liftCover ℛ'` on `(G, E')`:
1. `|ℛ| = |ℛ'|`,
2. `ℛ` is contained in some minimum partial ECC of `(G, E')`,
3. `partialECCNum G E' = |ℛ| + partialECCNum G (E' \ coveredEdgesByFamily ℛ)` and
   `partialECCNum G E' = |ℛ| + partialECCNum G (E' \ U')` where `U' = ⋃ C' ∈ ℛ', C'`,
4. Extending any minimum partial ECC `𝒟` of `(G, E' \ coveredEdgesByFamily ℛ)` (or of
   `(G, E' \ U')`) by `ℛ` yields a minimum partial ECC of `(G, E')`. -/
theorem thm_lift_clique_removal_vcc_reduction [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {ℛ' : Finset (Finset E')}
    (hred : IsCliqueRemovalReduction (partialVccGraph G E') ℛ') :
    let ℛ := liftCover ℛ'
    let Ecov := coveredEdgesByFamily ℛ
    let U' : Set (Sym2 V) := ⋃ C' ∈ ℛ', (Subtype.val '' (C' : Set E'))
    ℛ.card = ℛ'.card ∧
      (∃ 𝒞 : Finset (Finset V), IsMinPartialECC G E' 𝒞 ∧ ℛ ⊆ 𝒞) ∧
      partialECCNum G E' = (ℛ.card : ℕ∞) + partialECCNum G (E' \ Ecov) ∧
      partialECCNum G E' = (ℛ.card : ℕ∞) + partialECCNum G (E' \ U') ∧
      (∀ 𝒟 : Finset (Finset V), IsMinPartialECC G (E' \ Ecov) 𝒟 →
        IsMinPartialECC G E' (by classical exact ℛ ∪ 𝒟)) ∧
      (∀ 𝒟 : Finset (Finset V), IsMinPartialECC G (E' \ U') 𝒟 →
        IsMinPartialECC G E' (by classical exact ℛ ∪ 𝒟)) := by
  classical
  obtain ⟨𝒞', h𝒞'min, hℛ'sub⟩ := isCliqueRemovalReduction_iff.mp hred
  obtain ⟨h𝒞min, hcard_eq⟩ := thm_equivalent_min hE' h𝒞'min
  let ℛ := liftCover ℛ'
  let 𝒞 := liftCover 𝒞'
  let Ecov := coveredEdgesByFamily ℛ
  let U' : Set (Sym2 V) := ⋃ C' ∈ ℛ', (Subtype.val '' (C' : Set E'))
  have hlift_eq : ∀ S : Finset (Finset E'), liftCover S = S.image liftClique := fun S ↦ by
    ext D
    simp [mem_liftCover]
  have hℛsub𝒞 : ℛ ⊆ 𝒞 := by
    rw [show ℛ = ℛ'.image liftClique from hlift_eq ℛ',
      show 𝒞 = 𝒞'.image liftClique from hlift_eq 𝒞']
    exact Finset.image_subset_image hℛ'sub
  -- `liftClique` is injective on `𝒞'`, hence on `ℛ'`, so `|ℛ| = |ℛ'|`.
  have hinj_𝒞' : Set.InjOn liftClique (𝒞' : Set (Finset E')) := by
    rw [hlift_eq] at hcard_eq
    exact Finset.injOn_of_card_image_eq hcard_eq
  have hℛcard : ℛ.card = ℛ'.card := by
    rw [show ℛ = ℛ'.image liftClique from hlift_eq ℛ']
    exact Finset.card_image_of_injOn (hinj_𝒞'.mono (Finset.coe_subset.mpr hℛ'sub))
  have hℛcl : ∀ C ∈ ℛ, G.IsClique (C : Set V) := fun C hC ↦
    (isPartialECC_iff.mp h𝒞min.isPartialECC).1 C (hℛsub𝒞 hC)
  have hU'_sub_Ecov : U' ⊆ Ecov := by
    intro e he
    simp only [U', Set.mem_iUnion, Set.mem_image] at he
    obtain ⟨C', hC'R, e', he'C', rfl⟩ := he
    refine mem_coveredEdgesByFamily.mpr ⟨liftClique C', mem_liftCover.mpr ⟨C', hC'R, rfl⟩, ?_⟩
    have hC'cl := (isVCC_iff.mp h𝒞'min.isVCC).1 C' (hℛ'sub hC'R)
    exact (obs_same hE' hC'cl).2.1 e' (Finset.mem_coe.mp he'C')
  -- `𝒞 \ ℛ` covers `E' \ Ecov` AND `liftCover (𝒞' \ ℛ')` covers `E' \ U'`.
  have hrem_Ecov : IsPartialECC G (E' \ Ecov) (𝒞 \ ℛ) := by
    have h𝒞p := isPartialECC_iff.mp h𝒞min.isPartialECC
    refine isPartialECC_iff.mpr ⟨fun C hC ↦ h𝒞p.1 C (Finset.mem_sdiff.mp hC).1,
      fun e ⟨he', henot⟩ ↦ ?_⟩
    obtain ⟨C, hCm, hCc⟩ := h𝒞p.2 e he'
    have hCnotR : C ∉ ℛ := fun hCR ↦ henot (mem_coveredEdgesByFamily.mpr ⟨C, hCR, hCc⟩)
    exact ⟨C, Finset.mem_sdiff.mpr ⟨hCm, hCnotR⟩, hCc⟩
  have hrem_U' : IsPartialECC G (E' \ U') (liftCover (𝒞' \ ℛ')) := by
    have h𝒞'p := isVCC_iff.mp h𝒞'min.isVCC
    refine isPartialECC_iff.mpr ⟨fun C hC ↦ ?_, fun e ⟨he', henot⟩ ↦ ?_⟩
    · obtain ⟨C', hC'm, rfl⟩ := mem_liftCover.mp hC
      exact (obs_same hE' (h𝒞'p.1 C' (Finset.mem_sdiff.mp hC'm).1)).1
    · obtain ⟨C', hC'm, heC'⟩ := h𝒞'p.2 ⟨e, he'⟩
      have hC'notR : C' ∉ ℛ' := fun hC'R ↦ henot <| by
        simp only [U', Set.mem_iUnion, Set.mem_image]
        exact ⟨C', hC'R, ⟨e, he'⟩, Finset.mem_coe.mpr heC', rfl⟩
      refine ⟨liftClique C', mem_liftCover.mpr ⟨C', Finset.mem_sdiff.mpr ⟨hC'm, hC'notR⟩, rfl⟩, ?_⟩
      exact (obs_same hE' (h𝒞'p.1 C' hC'm)).2.1 ⟨e, he'⟩ heC'
  have hge_U' : (ℛ.card : ℕ∞) + partialECCNum G (E' \ U') ≤ partialECCNum G E' := by
    have hcard_diff : ℛ'.card + (𝒞' \ ℛ').card = 𝒞'.card := by
      rw [Finset.card_sdiff_of_subset hℛ'sub]
      have := Finset.card_le_card hℛ'sub
      omega
    calc (ℛ.card : ℕ∞) + partialECCNum G (E' \ U')
        ≤ (ℛ.card : ℕ∞) + ((liftCover (𝒞' \ ℛ')).card : ℕ∞) :=
            add_le_add_right hrem_U'.partialECCNum_le _
      _ ≤ (ℛ.card : ℕ∞) + ((𝒞' \ ℛ').card : ℕ∞) :=
            add_le_add_right (Nat.cast_le.mpr (card_liftCover_le _)) _
      _ = ((ℛ'.card + (𝒞' \ ℛ').card : ℕ) : ℕ∞) := by rw [hℛcard]; simp
      _ = (𝒞'.card : ℕ∞) := by rw [hcard_diff]
      _ = (𝒞.card : ℕ∞) := by rw [hcard_eq]
      _ = partialECCNum G E' := h𝒞min.card_eq_partialECCNum
  have hunion_ecc : ∀ (S : Set (Sym2 V)), S ⊆ Ecov → ∀ 𝒟 : Finset (Finset V),
      IsPartialECC G (E' \ S) 𝒟 → IsPartialECC G E' (ℛ ∪ 𝒟) := by
    intro S hS 𝒟 h𝒟
    have h𝒟p := isPartialECC_iff.mp h𝒟
    refine isPartialECC_iff.mpr ⟨fun C hC ↦ ?_, fun e he' ↦ ?_⟩
    · rcases Finset.mem_union.mp hC with hR | hD
      · exact hℛcl C hR
      · exact h𝒟p.1 C hD
    · by_cases heS : e ∈ S
      · obtain ⟨C, hCR, hCc⟩ := mem_coveredEdgesByFamily.mp (hS heS)
        exact ⟨C, Finset.mem_union_left _ hCR, hCc⟩
      · obtain ⟨C, hCD, hCc⟩ := h𝒟p.2 e ⟨he', heS⟩
        exact ⟨C, Finset.mem_union_right _ hCD, hCc⟩
  have hle_Ecov : partialECCNum G E' ≤ (ℛ.card : ℕ∞) + partialECCNum G (E' \ Ecov) := by
    obtain ⟨𝒟, h𝒟⟩ := exists_isMinPartialECC (Set.sdiff_subset.trans hE' : E' \ Ecov ⊆ G.edgeSet)
    have hU := hunion_ecc Ecov Set.Subset.rfl 𝒟 h𝒟.isPartialECC
    calc partialECCNum G E'
        ≤ ((ℛ ∪ 𝒟).card : ℕ∞) := hU.partialECCNum_le
      _ ≤ ((ℛ.card + 𝒟.card : ℕ) : ℕ∞) := Nat.cast_le.mpr (Finset.card_union_le ℛ 𝒟)
      _ = (ℛ.card : ℕ∞) + (𝒟.card : ℕ∞) := by simp
      _ = (ℛ.card : ℕ∞) + partialECCNum G (E' \ Ecov) := by rw [h𝒟.card_eq_partialECCNum]
  have hmono : partialECCNum G (E' \ Ecov) ≤ partialECCNum G (E' \ U') :=
    partialECCNum_mono (Set.sdiff_subset_sdiff_right hU'_sub_Ecov)
  have hEq_Ecov : partialECCNum G E' = (ℛ.card : ℕ∞) + partialECCNum G (E' \ Ecov) :=
    le_antisymm hle_Ecov ((add_le_add_right hmono _).trans hge_U')
  have hEq_U' : partialECCNum G E' = (ℛ.card : ℕ∞) + partialECCNum G (E' \ U') :=
    le_antisymm (hle_Ecov.trans (add_le_add_right hmono _)) hge_U'
  refine ⟨hℛcard, ⟨𝒞, h𝒞min, hℛsub𝒞⟩, hEq_Ecov, hEq_U', ?_, ?_⟩
  · intro 𝒟 h𝒟
    have hU := hunion_ecc Ecov Set.Subset.rfl 𝒟 h𝒟.isPartialECC
    refine isMinPartialECC_iff_card_eq_partialECCNum.mpr ⟨hU, le_antisymm ?_ hU.partialECCNum_le⟩
    calc ((ℛ ∪ 𝒟).card : ℕ∞)
        ≤ ((ℛ.card + 𝒟.card : ℕ) : ℕ∞) := Nat.cast_le.mpr (Finset.card_union_le ℛ 𝒟)
      _ = (ℛ.card : ℕ∞) + (𝒟.card : ℕ∞) := by simp
      _ = (ℛ.card : ℕ∞) + partialECCNum G (E' \ Ecov) := by rw [h𝒟.card_eq_partialECCNum]
      _ = partialECCNum G E' := hEq_Ecov.symm
  · intro 𝒟 h𝒟
    have hU := hunion_ecc U' hU'_sub_Ecov 𝒟 h𝒟.isPartialECC
    refine isMinPartialECC_iff_card_eq_partialECCNum.mpr ⟨hU, le_antisymm ?_ hU.partialECCNum_le⟩
    calc ((ℛ ∪ 𝒟).card : ℕ∞)
        ≤ ((ℛ.card + 𝒟.card : ℕ) : ℕ∞) := Nat.cast_le.mpr (Finset.card_union_le ℛ 𝒟)
      _ = (ℛ.card : ℕ∞) + (𝒟.card : ℕ∞) := by simp
      _ = (ℛ.card : ℕ∞) + partialECCNum G (E' \ U') := by rw [h𝒟.card_eq_partialECCNum]
      _ = partialECCNum G E' := hEq_U'.symm

end CliqueRemovalAndLifting

/-! ### 2. VCC Reduction 1 (`vcc:simplicial`) & Lifted Simplicial ECC (`ecc:simplicial`) -/

section SimplicialReduction

variable {V : Type*}

/-- The closed neighborhood `N[v]` as a finite vertex set. -/
noncomputable def closedNeighborFinset [Finite V] (G : SimpleGraph V) (v : V) : Finset V :=
  (Set.toFinite (closedNeighborSet G v)).toFinset

/-- Membership in `closedNeighborFinset`. -/
theorem mem_closedNeighborFinset [Finite V] {G : SimpleGraph V} {v u : V} :
    u ∈ closedNeighborFinset G v ↔ u = v ∨ G.Adj v u := by
  simp [closedNeighborFinset, mem_closedNeighborSet]

/-- **VCC Reduction 1 (Simplicial Vertex Reduction, `vcc:simplicial`, `main.tex:387-390`)**:
Let `v ∈ V` be a simplicial vertex (`G.IsSimplicial v` from `PaperLib`). Then `C = N[v]` is a
clique in some minimum VCC of `G` (a sound clique-removal-based VCC reduction), and removing `C`
from `G` satisfies `θ(G) = 1 + θ(G[V \ N[v]])`. -/
theorem vcc_reduction_simplicial [Finite V] {G : SimpleGraph V} {v : V}
    (hv : G.IsSimplicial v) :
    let C := closedNeighborFinset G v
    G.IsClique (C : Set V) ∧
      IsCliqueRemovalReduction G {C} ∧
      vccNum G = 1 + vccNum (G.induce (closedNeighborSet G v)ᶜ) := by
  classical
  let C := closedNeighborFinset G v
  have hCcoe : (C : Set V) = closedNeighborSet G v := Set.Finite.coe_toFinset _
  have hCcl : G.IsClique (C : Set V) := by
    rw [hCcoe]; exact isClique_closedNeighborSet_iff_isSimplicial.mpr hv
  obtain ⟨𝒞₀, h𝒞₀min⟩ := exists_isMinVCC G
  have h𝒞₀ := isVCC_iff.mp h𝒞₀min.isVCC
  obtain ⟨K, hKmem, hvK⟩ := h𝒞₀.2 v
  have hKC : (K : Set V) ⊆ (C : Set V) := by
    intro u huK
    rw [hCcoe, mem_closedNeighborSet]
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (h𝒞₀.1 K hKmem hvK huK (Ne.symm huv))
  let 𝒞₁ : Finset (Finset V) := insert C (𝒞₀.erase K)
  have h𝒞₁_vcc : IsVCC G 𝒞₁ := by
    refine isVCC_iff.mpr ⟨fun D hD ↦ ?_, fun u ↦ ?_⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD'
      · exact hCcl
      · exact h𝒞₀.1 D (Finset.mem_of_mem_erase hD')
    · obtain ⟨D, hDmem, huD⟩ := h𝒞₀.2 u
      by_cases hDK : D = K
      · subst hDK
        exact ⟨C, Finset.mem_insert_self C _, Finset.mem_coe.mp (hKC huD)⟩
      · exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hDK, hDmem⟩), huD⟩
  have h𝒞₁_card : 𝒞₁.card ≤ 𝒞₀.card := by
    calc 𝒞₁.card ≤ (𝒞₀.erase K).card + 1 := Finset.card_insert_le _ _
      _ = 𝒞₀.card := by
            rw [Finset.card_erase_of_mem hKmem]
            have hpos : 0 < 𝒞₀.card := Finset.card_pos.mpr ⟨K, hKmem⟩
            omega
  have h𝒞₁_min : IsMinVCC G 𝒞₁ :=
    isMinVCC_iff.mpr ⟨h𝒞₁_vcc, fun 𝒞' h𝒞' ↦ h𝒞₁_card.trans (h𝒞₀min.card_le h𝒞')⟩
  have hred : IsCliqueRemovalReduction G {C} :=
    isCliqueRemovalReduction_iff.mpr
      ⟨𝒞₁, h𝒞₁_min, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self C _)⟩
  have hnum := (isCliqueRemovalReduction_iff_vccNum_eq (ℛ := {C})
    (fun D hD ↦ by rw [Finset.mem_singleton.mp hD]; exact hCcl)).mp hred
  have hUeq : (⋃ D ∈ ({C} : Finset (Finset V)), (D : Set V)) = closedNeighborSet G v := by
    simp [hCcoe]
  rw [hUeq, Finset.card_singleton, Nat.cast_one] at hnum
  exact ⟨hCcl, hred, hnum⟩

/-- **Subsumption direction (`main.tex:392`)**: If `{u, w} ∈ E'` satisfies ECC Reduction 2's
condition (`N_{u,w}` is a clique in `G`), then `v_{uw}` is simplicial in `G'_{VCC}`. -/
theorem ecc_reduction_gramm_2_implies_simplicial {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {u w : V} (he : s(u, w) ∈ E')
    (hcl : G.IsClique (G.commonNeighbors u w)) :
    (partialVccGraph G E').IsSimplicial ⟨s(u, w), he⟩ := by
  have huw : G.Adj u w := hE' he
  let C : Set V := insert u (insert w (G.commonNeighbors u w))
  have hCcl : G.IsClique C := by
    intro a ha b hb hne
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact (hne rfl).elim
    · exact huw
    · exact hb.1
    · exact huw.symm
    · exact (hne rfl).elim
    · exact hb.2
    · exact ha.1.symm
    · exact ha.2.symm
    · exact hcl ha hb hne
  have hsubC : ∀ e' : E', (partialVccGraph G E').Adj ⟨s(u, w), he⟩ e' →
      CoversEdge C e'.1 := by
    intro e' hadj
    refine coversEdge_iff.mpr fun x hx ↦ ?_
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxw : x = w
      · exact Or.inr (Or.inl hxw)
      · have hu_in : u ∈ {z : V | z ∈ s(u, w) ∨ z ∈ e'.1} := Or.inl (Sym2.mem_iff.mpr (Or.inl rfl))
        have hw_in : w ∈ {z : V | z ∈ s(u, w) ∨ z ∈ e'.1} := Or.inl (Sym2.mem_iff.mpr (Or.inr rfl))
        have hx_in : x ∈ {z : V | z ∈ s(u, w) ∨ z ∈ e'.1} := Or.inr hx
        exact Or.inr (Or.inr ⟨hadj.2 hu_in hx_in (Ne.symm hxu), hadj.2 hw_in hx_in (Ne.symm hxw)⟩)
  refine isSimplicial_iff.mpr fun e₁ he₁ e₂ he₂ hne ↦ ?_
  exact partialVccGraph_adj_iff_exists_clique.mpr
    ⟨hne, C, hCcl, hsubC e₁ he₁, hsubC e₂ he₂⟩

/-- The candidate clique `C = {x, y ∈ V | {x, y} ∈ E' and {u, w} ∪ {x, y} is a clique in G}` for
the Lifted Simplicial Vertex Reduction (`ecc:simplicial`, `main.tex:401-404`), obtained by lifting
the closed neighborhood `N_{G'_{VCC}}[e]` of `e = {u, w}` in `G'_{VCC}`. -/
noncomputable def liftedSimplicialClique [Finite V] (G : SimpleGraph V) (E' : Set (Sym2 V))
    (e : E') : Finset V :=
  liftClique (closedNeighborFinset (partialVccGraph G E') e)

/-- Exact set-builder characterization of `liftedSimplicialClique` matching `main.tex:403`. -/
theorem mem_liftedSimplicialClique [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {e : E'} {v : V} :
    v ∈ liftedSimplicialClique G E' e ↔
      ∃ e' : Sym2 V, e' ∈ E' ∧ v ∈ e' ∧ G.IsClique {z : V | z ∈ e.1 ∨ z ∈ e'} := by
  simp only [liftedSimplicialClique, mem_liftClique, mem_closedNeighborFinset]
  constructor
  · rintro ⟨e', heq | hadj, hv⟩
    · subst heq
      refine ⟨e'.1, e'.2, hv, ?_⟩
      have hedge : e'.1 ∈ G.edgeSet := hE' e'.2
      obtain ⟨u, w, huw⟩ : ∃ u w, e'.1 = s(u, w) := Sym2.exists.mp ⟨e'.1, rfl⟩
      rw [huw] at hedge ⊢
      intro a ha b hb hne
      simp only [Set.mem_ofPred_eq, or_self, Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact hedge
      · exact hedge.symm
      · exact (hne rfl).elim
    · exact ⟨e'.1, e'.2, hv, hadj.2⟩
  · rintro ⟨e', he', hv, hcl⟩
    by_cases heq : (⟨e', he'⟩ : E') = e
    · exact ⟨e, Or.inl rfl, heq ▸ hv⟩
    · exact ⟨⟨e', he'⟩, Or.inr ⟨Ne.symm heq, hcl⟩, hv⟩

/-- `liftedSimplicialClique G E' e` is a clique in `G` if and only if `e` is simplicial in
`G'_{VCC}`. -/
theorem isClique_liftedSimplicialClique_iff_isSimplicial [Finite V] {G : SimpleGraph V}
    {E' : Set (Sym2 V)} (hE' : E' ⊆ G.edgeSet) {e : E'} :
    G.IsClique (liftedSimplicialClique G E' e : Set V) ↔ (partialVccGraph G E').IsSimplicial e := by
  rw [liftedSimplicialClique, ← isClique_partialVccGraph_iff hE',
    show (closedNeighborFinset (partialVccGraph G E') e : Set E') =
      closedNeighborSet (partialVccGraph G E') e from Set.Finite.coe_toFinset _,
    isClique_closedNeighborSet_iff_isSimplicial]

/-- **ECC Reduction 5 (Lifted Simplicial Vertex Reduction, `ecc:simplicial`, `main.tex:401-404`)**:
Let `e = {u, w} ∈ E'` and `C = liftedSimplicialClique G E' e`. If `C` is a clique in `G`, then
(via Theorem 3 applied to VCC Reduction 1) `C` belongs to some minimum partial ECC of `(G, E')`,
covering all edges of `C` reduces `partialECCNum` by `1`, and extending any minimum partial ECC
of `(G, E' \ coveredEdgesByClique C)` by `C` gives a minimum partial ECC of `(G, E')`. -/
theorem ecc_reduction_lifted_simplicial [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {e : E'}
    (hCcl : G.IsClique (liftedSimplicialClique G E' e : Set V)) :
    let C := liftedSimplicialClique G E' e
    (∃ 𝒞 : Finset (Finset V), IsMinPartialECC G E' 𝒞 ∧ C ∈ 𝒞) ∧
      partialECCNum G E' = 1 + partialECCNum G (E' \ coveredEdgesByClique (C : Set V)) ∧
      ∀ 𝒟 : Finset (Finset V),
        IsMinPartialECC G (E' \ coveredEdgesByClique (C : Set V)) 𝒟 →
        IsMinPartialECC G E' (by classical exact insert C 𝒟) := by
  classical
  have hsimp : (partialVccGraph G E').IsSimplicial e :=
    (isClique_liftedSimplicialClique_iff_isSimplicial hE').mp hCcl
  have hred := (vcc_reduction_simplicial hsimp).2.1
  have hlifted := thm_lift_clique_removal_vcc_reduction hE' hred
  let C := liftedSimplicialClique G E' e
  have hlift_sing :
      liftCover ({closedNeighborFinset (partialVccGraph G E') e} : Finset (Finset E')) = {C} := by
    ext D
    simp only [mem_liftCover, Finset.mem_singleton]
    exact ⟨fun ⟨_, h, hD⟩ ↦ hD.symm.trans (congrArg liftClique h),
      fun h ↦ ⟨_, rfl, h.symm⟩⟩
  have hEcov_eq : coveredEdgesByFamily ({C} : Finset (Finset V)) =
      coveredEdgesByClique (C : Set V) := by
    ext x
    simp [mem_coveredEdgesByFamily, mem_coveredEdgesByClique]
  obtain ⟨_, ⟨𝒞, h𝒞min, hsub⟩, hnum, _, hmin_ext, _⟩ := hlifted
  rw [hlift_sing] at hsub hnum hmin_ext
  rw [hEcov_eq] at hnum hmin_ext
  rw [Finset.card_singleton, Nat.cast_one] at hnum
  refine ⟨⟨𝒞, h𝒞min, Finset.singleton_subset_iff.mp hsub⟩, hnum, fun 𝒟 h𝒟 ↦ ?_⟩
  have h := hmin_ext 𝒟 h𝒟
  simpa only [Finset.singleton_union] using h

/-- **Strict subsumption witness (`main.tex:392`, Figure 4b)**: On the 4-vertex diamond graph
with edges `{0, 3}, {1, 3}` already covered and `E' = {{0, 1}, {0, 2}, {1, 2}}`, edge `{0, 1}` is
simplicial in `G'_{VCC}` (so Lifted Simplicial ECC Reduction 5 applies), while its common
neighborhood `{2, 3}` is not a clique in `G` (so Gramm ECC Reduction 2 does not apply). -/
theorem ecc_reduction_lifted_simplicial_strictly_stronger :
    ∃ (G : SimpleGraph (Fin 4)) (E' : Set (Sym2 (Fin 4))) (_ : E' ⊆ G.edgeSet)
      (he : s((0 : Fin 4), 1) ∈ E'),
      (partialVccGraph G E').IsSimplicial ⟨s(0, 1), he⟩ ∧
      G.IsClique (liftedSimplicialClique G E' ⟨s(0, 1), he⟩ : Set (Fin 4)) ∧
      ¬ G.IsClique (G.commonNeighbors 0 1) := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ a ≠ b ∧ ¬ (a = 2 ∧ b = 3) ∧ ¬ (a = 3 ∧ b = 2)
      symm := ⟨fun a b ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, fun ⟨hb, ha⟩ ↦ h2 ⟨ha, hb⟩,
        fun ⟨hb, ha⟩ ↦ h1 ⟨ha, hb⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let E' : Set (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(1, 2)}
  have hE' : E' ⊆ G.edgeSet := by
    intro e he
    rcases he with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have he01 : s((0 : Fin 4), 1) ∈ E' := Or.inl rfl
  have hsimp : (partialVccGraph G E').IsSimplicial ⟨s(0, 1), he01⟩ := by
    refine isSimplicial_iff.mpr fun e₁ _ e₂ _ hne ↦ ⟨hne, fun a ha b hb hab ↦ ?_⟩
    have hlt3 : ∀ e : E', ∀ v ∈ e.1, v ≠ 3 := by
      rintro ⟨ex, hex⟩ v hv
      rcases hex with rfl | rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> decide
    have ha3 : a ≠ 3 := ha.elim (hlt3 e₁ a) (hlt3 e₂ a)
    have hb3 : b ≠ 3 := hb.elim (hlt3 e₁ b) (hlt3 e₂ b)
    exact ⟨hab, fun ⟨_, h⟩ ↦ hb3 h, fun ⟨h, _⟩ ↦ ha3 h⟩
  have hnotcl : ¬ G.IsClique (G.commonNeighbors 0 1) := fun hcl ↦ by
    have h2 : (2 : Fin 4) ∈ G.commonNeighbors 0 1 :=
      ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩
    have h3 : (3 : Fin 4) ∈ G.commonNeighbors 0 1 :=
      ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩
    exact (hcl h2 h3 (by decide)).2.1 ⟨rfl, rfl⟩
  exact ⟨G, E', hE', he01, hsimp,
    (isClique_liftedSimplicialClique_iff_isSimplicial hE').mpr hsimp, hnotcl⟩

end SimplicialReduction

/-! ### 3. VCC Reduction 2: Crown Removal Reduction (`red:crown`, `main.tex:438-451`) -/

section CrownReduction

variable {V : Type*}

/-- Every vertex `h ∈ H` of a matching `M` saturating `H` into `I` has a unique matched partner
`f h ∈ I` with `M.Adj h (f h)`. -/
private lemma exists_unique_partner_of_isMatchingBetween {G : SimpleGraph V} {H I : Set V}
    {M : G.Subgraph} (hdisj : Disjoint H I) (hM : IsMatchingBetween G H I M) {h : V} (hh : h ∈ H) :
    ∃! i : V, i ∈ I ∧ M.Adj h i := by
  obtain ⟨hmatch, hHsub, _, hbip⟩ := isMatchingBetween_iff.mp hM
  obtain ⟨i, hi_adj, hi_uniq⟩ := hmatch (hHsub hh)
  have hiI : i ∈ I := by
    rcases hbip h i hi_adj with ⟨_, hi⟩ | ⟨hhI, _⟩
    · exact hi
    · exact (Set.disjoint_left.mp hdisj hh hhI).elim
  exact ⟨i, ⟨hiI, hi_adj⟩, fun j ⟨_, hj⟩ ↦ hi_uniq j hj⟩

/-- In any head and crown `(H, I)` on a finite graph, `|H| ≤ |I|` (`main.tex:438`). -/
theorem IsHeadCrown.card_le [Finite V] {G : SimpleGraph V} {H I : Set V}
    (hcrown : IsHeadCrown G H I) : H.ncard ≤ I.ncard := by
  classical
  obtain ⟨_, hNH, M, hM⟩ := isHeadCrown_iff.mp hcrown
  have hdisj : Disjoint H I := hNH ▸ disjoint_setOpenNeighborSet G I
  let f : V → V := fun h ↦
    if hh : h ∈ H then (exists_unique_partner_of_isMatchingBetween hdisj hM hh).choose else h
  have hmaps : Set.MapsTo f H I := fun h hh ↦ by
    simp only [f, hh, ↓reduceDIte]
    exact (exists_unique_partner_of_isMatchingBetween hdisj hM hh).choose_spec.1.1
  have hinj : Set.InjOn f H := fun h₁ hh₁ h₂ hh₂ heq ↦ by
    simp only [f, hh₁, hh₂, ↓reduceDIte] at heq
    have hadj1 : M.Adj h₁ (exists_unique_partner_of_isMatchingBetween hdisj hM hh₁).choose :=
      (exists_unique_partner_of_isMatchingBetween hdisj hM hh₁).choose_spec.1.2
    have hadj2 : M.Adj h₂ (exists_unique_partner_of_isMatchingBetween hdisj hM hh₁).choose :=
      heq ▸ (exists_unique_partner_of_isMatchingBetween hdisj hM hh₂).choose_spec.1.2
    exact (isMatchingBetween_iff.mp hM).1.eq_of_adj_right hadj1 hadj2
  calc H.ncard
      = (f '' H).ncard := hinj.ncard_image.symm
    _ ≤ I.ncard := Set.ncard_le_ncard hmaps.image_subset (Set.toFinite I)

/-- Every head and crown on a finite graph is either straight (`|I| = |H|`) or flared
(`|I| > |H|`) (`main.tex:438`). -/
theorem IsHeadCrown.straight_or_flared [Finite V] {G : SimpleGraph V} {H I : Set V}
    (hcrown : IsHeadCrown G H I) : IsStraightCrown G H I ∨ IsFlaredCrown G H I := by
  have hle := hcrown.card_le
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact Or.inl (isStraightCrown_iff.mpr ⟨hcrown, heq.symm⟩)
  · exact Or.inr (isFlaredCrown_iff.mpr ⟨hcrown, hlt⟩)

/-- The family of cliques added by the Crown Removal Reduction (`red:crown`, `main.tex:442-445`):
one 2-clique `{h, i}` for each matching edge in `M`, plus one 1-clique `{x}` for each unmatched
vertex `x ∈ I \ M.verts`. -/
noncomputable def crownCliques [Finite V] {G : SimpleGraph V} (I : Set V) (M : G.Subgraph) :
    Finset (Finset V) := by
  classical
  exact ((Set.toFinite M.edgeSet).toFinset.image Sym2.toFinset) ∪
    ((Set.toFinite (I \ M.verts)).toFinset.image fun x ↦ ({x} : Finset V))

/-- **VCC Reduction 2 (Crown Removal Reduction, `red:crown`, `main.tex:442-445`)**: Let `(H, I)`
be a head and crown with matching `M` (`IsMatchingBetween G H I M`). Then:
1. Every member of `crownCliques I M` is a clique in `G`,
2. `crownCliques I M` covers exactly `N[I] = H ∪ I`,
3. `|crownCliques I M| = |I|`,
4. `IsCliqueRemovalReduction G (crownCliques I M)` (the cliques of `M` and `I \ M.verts` belong
   to some minimum VCC of `G`), and
5. `θ(G) = |I| + θ(G[V \ N[I]])`. -/
theorem vcc_reduction_crown [Finite V] {G : SimpleGraph V} {H I : Set V}
    (hI_indep : G.IsIndepSet I) (hNH : setOpenNeighborSet G I = H)
    {M : G.Subgraph} (hM : IsMatchingBetween G H I M) :
    let ℛ := crownCliques I M
    (∀ C ∈ ℛ, G.IsClique (C : Set V)) ∧
      (⋃ C ∈ ℛ, (C : Set V)) = setClosedNeighborSet G I ∧
      ℛ.card = I.ncard ∧
      IsCliqueRemovalReduction G ℛ ∧
      vccNum G = (I.ncard : ℕ∞) + vccNum (G.induce (setClosedNeighborSet G I)ᶜ) := by
  classical
  have hdisj : Disjoint H I := hNH ▸ disjoint_setOpenNeighborSet G I
  obtain ⟨hmatch, hHsub, hMsub, hbip⟩ := isMatchingBetween_iff.mp hM
  let RM : Finset (Finset V) := (Set.toFinite M.edgeSet).toFinset.image Sym2.toFinset
  let RI : Finset (Finset V) :=
    (Set.toFinite (I \ M.verts)).toFinset.image fun x ↦ ({x} : Finset V)
  let ℛ := crownCliques I M
  have hℛeq : ℛ = RM ∪ RI := rfl
  -- Part 1: Every clique in ℛ is a clique in G.
  have hℛcl : ∀ C ∈ ℛ, G.IsClique (C : Set V) := by
    intro C hC
    rw [hℛeq] at hC
    rcases Finset.mem_union.mp hC with hCM | hCI
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hCM
      have heM : e ∈ M.edgeSet := (Set.Finite.mem_toFinset _).mp he
      induction e with
      | h a b =>
        rw [Sym2.toFinset_mk_eq]
        intro x hx y hy hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hne rfl).elim
        · exact M.adj_sub heM
        · exact (M.adj_sub heM).symm
        · exact (hne rfl).elim
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCI
      simp
  -- Part 2: ⋃ C ∈ ℛ, C = N[I] = H ∪ I.
  have hUeq : (⋃ C ∈ ℛ, (C : Set V)) = setClosedNeighborSet G I := by
    rw [setClosedNeighborSet_eq_union, hNH]
    ext v
    simp only [Set.mem_iUnion, Set.mem_union, hℛeq, Finset.mem_union, RM, RI, Finset.mem_image,
      Set.Finite.mem_toFinset, Finset.mem_coe]
    constructor
    · rintro ⟨C, (⟨e, he, rfl⟩ | ⟨x, hx, rfl⟩), hvC⟩
      · have hve : v ∈ e := Sym2.mem_toFinset.mp hvC
        have hvM : v ∈ M.verts := by
          induction e with
          | h a b =>
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact M.edge_vert he
            · exact M.edge_vert he.symm
        exact (hMsub hvM).symm
      · rw [Finset.mem_singleton.mp hvC]
        exact Or.inl hx.1
    · rintro (hvI | hvH)
      · by_cases hvM : v ∈ M.verts
        · obtain ⟨u, huv, _⟩ := hmatch hvM
          exact ⟨s(v, u).toFinset, Or.inl ⟨s(v, u), huv, rfl⟩,
            Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))⟩
        · exact ⟨{v}, Or.inr ⟨v, ⟨hvI, hvM⟩, rfl⟩, Finset.mem_singleton_self v⟩
      · obtain ⟨u, huv, _⟩ := hmatch (hHsub hvH)
        exact ⟨s(v, u).toFinset, Or.inl ⟨s(v, u), huv, rfl⟩,
          Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))⟩
  -- Part 3: |ℛ| = |I|.
  have hRM_card : RM.card = (I ∩ M.verts).ncard := by
    -- Biject `RM` with `I ∩ M.verts` via matching partners.
    have hinj_toFinset :
        Set.InjOn Sym2.toFinset ((Set.toFinite M.edgeSet).toFinset : Set (Sym2 V)) := by
      intro e₁ _ e₂ _ heq
      induction e₁ with
      | h x y =>
        induction e₂ with
        | h w z =>
          simp only [Sym2.toFinset_mk_eq] at heq
          have hx : x ∈ ({w, z} : Finset V) := heq ▸ Finset.mem_insert_self x {y}
          have hy : y ∈ ({w, z} : Finset V) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          have hw : w ∈ ({x, y} : Finset V) := heq.symm ▸ Finset.mem_insert_self w {z}
          have hz : z ∈ ({x, y} : Finset V) :=
            heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hw hz
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rcases hz with rfl | rfl <;> rfl
          · rfl
          · exact Sym2.eq_swap
          · rcases hw with rfl | rfl <;> rfl
    have hcard_eq_edges : RM.card = M.edgeSet.ncard := by
      rw [Finset.card_image_of_injOn hinj_toFinset, ← Set.ncard_coe_finset,
        Set.Finite.coe_toFinset]
    rw [hcard_eq_edges]
    let toEdgeI : V → Sym2 V := fun x ↦
      if hx : x ∈ M.verts then (hmatch.toEdge ⟨x, hx⟩ : Sym2 V) else s(x, x)
    have himg : toEdgeI '' (I ∩ M.verts) = M.edgeSet := by
      ext e
      simp only [Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨x, ⟨_, hxM⟩, rfl⟩
        simp only [toEdgeI, hxM, ↓reduceDIte]
        exact (hmatch.toEdge ⟨x, hxM⟩).2
      · intro heM
        induction e with
        | h a b =>
          rcases hbip a b heM with ⟨_, hbI⟩ | ⟨haI, _⟩
          · refine ⟨b, ⟨hbI, heM.snd_mem⟩, ?_⟩
            simp only [toEdgeI, heM.snd_mem, ↓reduceDIte]
            have h1 := congrArg Subtype.val (hmatch.toEdge_eq_of_adj heM.symm)
            simpa [Sym2.eq_swap] using h1
          · refine ⟨a, ⟨haI, heM.fst_mem⟩, ?_⟩
            simp only [toEdgeI, heM.fst_mem, ↓reduceDIte]
            exact congrArg Subtype.val (hmatch.toEdge_eq_of_adj heM)
    have hinj_I : Set.InjOn toEdgeI (I ∩ M.verts) := by
      intro x hx y hy heq
      simp only [Set.mem_inter_iff] at hx hy
      simp only [toEdgeI, hx.2, hy.2, ↓reduceDIte] at heq
      obtain ⟨u, hxu, _⟩ := hmatch hx.2
      have hx_edge : (hmatch.toEdge ⟨x, hx.2⟩ : Sym2 V) = s(x, u) :=
        congrArg Subtype.val (hmatch.toEdge_eq_of_adj hxu)
      have hy_in : y ∈ (hmatch.toEdge ⟨y, hy.2⟩ : Sym2 V) := hmatch.mem_coe_toEdge hy.2
      rw [← heq, hx_edge] at hy_in
      rcases Sym2.mem_iff.mp hy_in with rfl | rfl
      · rfl
      · exfalso
        rcases hbip x y hxu with ⟨hxH, _⟩ | ⟨_, hyH⟩
        · exact Set.disjoint_left.mp hdisj hxH hx.1
        · exact Set.disjoint_left.mp hdisj hyH hy.1
    rw [← himg, hinj_I.ncard_image]
  have hRI_card : RI.card = (I \ M.verts).ncard := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset]
  have hdisj_R : Disjoint RM RI := by
    refine Finset.disjoint_left.mpr fun C hCM hCI ↦ ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hCM
    obtain ⟨x, _, hxeq⟩ := Finset.mem_image.mp hCI
    have heM : e ∈ M.edgeSet := (Set.Finite.mem_toFinset _).mp he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset heM)
    have hc2 : e.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e hnd
    have hc1 : e.toFinset.card = 1 := by rw [← hxeq]; simp
    omega
  have hℛcard : ℛ.card = I.ncard := by
    rw [hℛeq, Finset.card_union_of_disjoint hdisj_R, hRM_card, hRI_card]
    have hsplit : (I ∩ M.verts) ∪ (I \ M.verts) = I := Set.inter_union_sdiff I M.verts
    have hdisj_I : Disjoint (I ∩ M.verts) (I \ M.verts) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [← Set.ncard_union_eq hdisj_I (Set.toFinite _) (Set.toFinite _), hsplit]
  -- Part 4: Show `ℛ` belongs to some minimum VCC of `G`.
  obtain ⟨𝒞₀, h𝒞₀min⟩ := exists_isMinVCC G
  have h𝒞₀ := isVCC_iff.mp h𝒞₀min.isVCC
  -- For each x ∈ I, pick a clique K_x ∈ 𝒞₀ covering x.
  let chooseK : V → Finset V := fun x ↦ (h𝒞₀.2 x).choose
  have hchooseK_mem : ∀ x, chooseK x ∈ 𝒞₀ := fun x ↦ (h𝒞₀.2 x).choose_spec.1
  have hchooseK_in : ∀ x, x ∈ chooseK x := fun x ↦ (h𝒞₀.2 x).choose_spec.2
  have hinj_K : Set.InjOn chooseK I := by
    intro x hx y hy heq
    by_contra hne
    have hy_in_Kx : y ∈ chooseK x := heq ▸ hchooseK_in y
    exact hI_indep hx hy hne (h𝒞₀.1 (chooseK x) (hchooseK_mem x) (hchooseK_in x) hy_in_Kx hne)
  have hK_sub_NI : ∀ x ∈ I, (chooseK x : Set V) ⊆ setClosedNeighborSet G I := by
    intro x hx u hu
    rw [mem_setClosedNeighborSet]
    by_cases hux : u = x
    · exact Or.inl (hux ▸ hx)
    · exact Or.inr ⟨x, hx, h𝒞₀.1 (chooseK x) (hchooseK_mem x) (hchooseK_in x) hu (Ne.symm hux)⟩
  let 𝒞I : Finset (Finset V) := (Set.toFinite I).toFinset.image chooseK
  have h𝒞I_sub : 𝒞I ⊆ 𝒞₀ := fun K hK ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK
    exact hchooseK_mem x
  have h𝒞I_card : 𝒞I.card = I.ncard := by
    rw [Finset.card_image_of_injOn (by simpa using hinj_K), ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset]
  let 𝒞₁ : Finset (Finset V) := (𝒞₀ \ 𝒞I) ∪ ℛ
  have h𝒞₁_vcc : IsVCC G 𝒞₁ := by
    refine isVCC_iff.mpr ⟨fun C hC ↦ ?_, fun v ↦ ?_⟩
    · rcases Finset.mem_union.mp hC with h1 | h2
      · exact h𝒞₀.1 C (Finset.mem_sdiff.mp h1).1
      · exact hℛcl C h2
    · by_cases hvNI : v ∈ setClosedNeighborSet G I
      · rw [← hUeq, Set.mem_iUnion] at hvNI
        obtain ⟨C, hC⟩ := hvNI
        rw [Set.mem_iUnion] at hC
        obtain ⟨hCR, hvC⟩ := hC
        exact ⟨C, Finset.mem_union_right _ hCR, hvC⟩
      · obtain ⟨K, hKmem, hvK⟩ := h𝒞₀.2 v
        have hKnotI : K ∉ 𝒞I := fun hKI ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hKI
          exact hvNI (hK_sub_NI x ((Set.Finite.mem_toFinset _).mp hx) hvK)
        exact ⟨K, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hKmem, hKnotI⟩), hvK⟩
  have h𝒞₁_card : 𝒞₁.card ≤ 𝒞₀.card := by
    calc 𝒞₁.card ≤ (𝒞₀ \ 𝒞I).card + ℛ.card := Finset.card_union_le _ _
      _ = 𝒞₀.card - 𝒞I.card + I.ncard := by
            rw [Finset.card_sdiff_of_subset h𝒞I_sub, hℛcard]
      _ = 𝒞₀.card := by
            have hle := Finset.card_le_card h𝒞I_sub
            rw [h𝒞I_card] at hle ⊢
            omega
  have h𝒞₁_min : IsMinVCC G 𝒞₁ :=
    isMinVCC_iff.mpr ⟨h𝒞₁_vcc, fun 𝒞' h𝒞' ↦ h𝒞₁_card.trans (h𝒞₀min.card_le h𝒞')⟩
  have hred : IsCliqueRemovalReduction G ℛ :=
    isCliqueRemovalReduction_iff.mpr ⟨𝒞₁, h𝒞₁_min, Finset.subset_union_right⟩
  have hnum := (isCliqueRemovalReduction_iff_vccNum_eq hℛcl).mp hred
  rw [hUeq, hℛcard] at hnum
  exact ⟨hℛcl, hUeq, hℛcard, hred, hnum⟩

/-- **Lifted Crown ECC Reduction (`main.tex:450`)**: Any head and crown `(H, I)` with matching
`M` in `G'_{VCC}` lifts via Theorem 3 to a sound ECC reduction on `(G, E')` removing `|I|`
cliques from `partialECCNum G E'`. -/
theorem ecc_reduction_lifted_crown [Finite V] {G : SimpleGraph V} {E' : Set (Sym2 V)}
    (hE' : E' ⊆ G.edgeSet) {H I : Set E'}
    (hI_indep : (partialVccGraph G E').IsIndepSet I)
    (hNH : setOpenNeighborSet (partialVccGraph G E') I = H)
    {M : (partialVccGraph G E').Subgraph} (hM : IsMatchingBetween (partialVccGraph G E') H I M) :
    let ℛ := liftCover (crownCliques I M)
    ℛ.card = I.ncard ∧
      (∃ 𝒞 : Finset (Finset V), IsMinPartialECC G E' 𝒞 ∧ ℛ ⊆ 𝒞) ∧
      partialECCNum G E' = (I.ncard : ℕ∞) + partialECCNum G (E' \ coveredEdgesByFamily ℛ) := by
  have hcrown := vcc_reduction_crown hI_indep hNH hM
  have hlifted := thm_lift_clique_removal_vcc_reduction hE' hcrown.2.2.2.1
  refine ⟨hlifted.1.trans hcrown.2.2.1, hlifted.2.1, ?_⟩
  rw [hlifted.2.2.1, hlifted.1, hcrown.2.2.1]

end CrownReduction

/-! ### 4. VCC Reduction 3: Degree-2 Folding Reduction (`vcc:degree2`, `main.tex:475-485`) -/

section DegreeTwoFolding

variable {V : Type*}

/-- Project a subset of vertices of the folded graph `foldGraph G S` back to `V` by discarding
the contracted vertex `none` (`v'`). -/
noncomputable def stripContractedVert {S : Set V} (K : Finset (FoldVert S)) : Finset V := by
  classical
  exact K.biUnion fun a ↦ match a with
    | none => ∅
    | some y => {y.1}

/-- Membership in `stripContractedVert K`. -/
theorem mem_stripContractedVert {S : Set V} {K : Finset (FoldVert S)} {x : V} :
    x ∈ stripContractedVert K ↔ ∃ hx : x ∉ S, some ⟨x, hx⟩ ∈ K := by
  classical
  simp only [stripContractedVert, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, haK, hxa⟩
    cases a with
    | none => simp at hxa
    | some y =>
      have heq : x = y.1 := Finset.mem_singleton.mp hxa
      exact ⟨heq ▸ y.2, by convert haK using 1; exact congrArg some (Subtype.ext heq)⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨some ⟨x, hx⟩, hmem, Finset.mem_singleton_self x⟩

/-- Key crossing-independence lemma (`main.tex:475`): in the graph `G^f` obtained by folding
`{v, u, w}` for a foldable degree-2 vertex `v`, every clique `Cv'` containing `v'` satisfies
`C = Cv' \ {v'} ⊆ N(u)` or `C ⊆ N(w)`. -/
theorem clique_foldGraph_subset_neighbor {G : SimpleGraph V} {v u w : V}
    (hfold : IsFoldableDegTwo G v u w) {Cv' : Finset (FoldVert ({v, u, w} : Set V))}
    (hcl : (foldGraph G {v, u, w}).IsClique (Cv' : Set (FoldVert ({v, u, w} : Set V))))
    (hv' : none ∈ Cv') :
    let C := stripContractedVert Cv'
    G.IsClique (C : Set V) ∧ ((C : Set V) ⊆ G.neighborSet u ∨ (C : Set V) ⊆ G.neighborSet w) := by
  obtain ⟨_, _, hNv, hcross⟩ := isFoldableDegTwo_iff.mp hfold
  have hcross' := areCrossingIndependent_iff.mp hcross
  let S : Set V := {v, u, w}
  have hCcl : G.IsClique (stripContractedVert Cv' : Set V) := by
    intro x hx y hy hne
    obtain ⟨hxS, hxK⟩ := mem_stripContractedVert.mp (Finset.mem_coe.mp hx)
    obtain ⟨hyS, hyK⟩ := mem_stripContractedVert.mp (Finset.mem_coe.mp hy)
    have hne' : (some ⟨x, hxS⟩ : FoldVert S) ≠ some ⟨y, hyS⟩ :=
      fun h ↦ hne (congrArg Subtype.val (Option.some.inj h))
    exact hcl hxK hyK hne'
  have hCsub_union : (stripContractedVert Cv' : Set V) ⊆ G.neighborSet u ∪ G.neighborSet w := by
    intro x hx
    obtain ⟨hxS, hxK⟩ := mem_stripContractedVert.mp (Finset.mem_coe.mp hx)
    have hadj : (foldGraph G S).Adj none (some ⟨x, hxS⟩) := hcl hv' hxK (by simp)
    obtain ⟨s, hsS, hsx⟩ := hadj
    rcases hsS with h | h | h
    · exfalso
      have hxNv : x ∈ G.neighborSet v := h ▸ hsx
      rw [hNv] at hxNv
      rcases hxNv with hxu | hxw
      · exact hxS (Or.inr (Or.inl hxu))
      · exact hxS (Or.inr (Or.inr hxw))
    · exact Or.inl (h ▸ hsx)
    · exact Or.inr (h ▸ hsx)
  refine ⟨hCcl, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hnotU, hnotW⟩ := hnot
  rw [Set.not_subset] at hnotU hnotW
  obtain ⟨x, hxC, hxnotU⟩ := hnotU
  obtain ⟨y, hyC, hynotW⟩ := hnotW
  have hxW : x ∈ G.neighborSet w := (hCsub_union hxC).resolve_left hxnotU
  have hyU : y ∈ G.neighborSet u := (hCsub_union hyC).resolve_right hynotW
  have hxy_ne : x ≠ y := fun h ↦ hxnotU (h ▸ hyU)
  have hxy_adj : G.Adj x y := hCcl hxC hyC hxy_ne
  rcases hcross' hxy_adj (hCsub_union hxC) (hCsub_union hyC) with ⟨hxU, _⟩ | ⟨_, hyW⟩
  · exact hxnotU hxU
  · exact hynotW hyW

/-- Unfolding map for VCC Reduction 3 (`vcc:degree2`, `main.tex:480-483`): given a VCC `𝒞f` of
`foldGraph G {v, u, w}` and a clique `Cv' ∈ 𝒞f` covering `v'`, let `C = Cv' \ {v'}` and replace
`Cv'` by `{C ∪ {u}, {v, w}}` if `C ⊆ N(u)` and `{C ∪ {w}, {v, u}}` otherwise (stripping `v'` from
any remaining clique in `𝒞f \ {Cv'}`). -/
noncomputable def unfoldDegTwoCover (G : SimpleGraph V) (v u w : V)
    (𝒞f : Finset (Finset (FoldVert ({v, u, w} : Set V))))
    (Cv' : Finset (FoldVert ({v, u, w} : Set V))) : Finset (Finset V) := by
  classical
  let C := stripContractedVert Cv'
  let rest := (𝒞f.erase Cv').image stripContractedVert
  exact if (C : Set V) ⊆ G.neighborSet u then
    insert (insert u C) (insert {v, w} rest)
  else
    insert (insert w C) (insert {v, u} rest)

/-- **VCC Reduction 3 (Degree-2 Folding Reduction, `vcc:degree2`, `main.tex:477-485`)**: Let `v`
be a foldable degree-2 vertex with non-adjacent neighbors `N(v) = {u, w}`, and let
`G^f = foldGraph G {v, u, w}`. Then:
1. `θ(G) = θ(G^f) + 1`, and
2. For any minimum VCC `𝒞f` of `G^f` and any clique `Cv' ∈ 𝒞f` covering `v'`, the unfolded
   clique cover `unfoldDegTwoCover G v u w 𝒞f Cv'` is a minimum VCC of `G`. -/
theorem vcc_reduction_degree2_folding [Finite V] {G : SimpleGraph V} {v u w : V}
    (hfold : IsFoldableDegTwo G v u w) :
    vccNum G = vccNum (foldGraph G {v, u, w}) + 1 ∧
      ∀ (𝒞f : Finset (Finset (FoldVert ({v, u, w} : Set V))))
        (Cv' : Finset (FoldVert ({v, u, w} : Set V))),
        IsMinVCC (foldGraph G {v, u, w}) 𝒞f → Cv' ∈ 𝒞f → none ∈ Cv' →
        IsMinVCC G (unfoldDegTwoCover G v u w 𝒞f Cv') := by
  classical
  obtain ⟨huw_ne, huw_nadj, hNv, _⟩ := isFoldableDegTwo_iff.mp hfold
  have hvu : G.Adj v u := by
    have : u ∈ G.neighborSet v := hNv.symm ▸ Set.mem_insert u {w}
    exact this
  have hvw : G.Adj v w := by
    have : w ∈ G.neighborSet v := hNv.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton w)
    exact this
  let S : Set V := {v, u, w}
  -- Step 1: Any VCC `𝒞f` of `G^f` with `Cv' ∈ 𝒞f` (`none ∈ Cv'`) unfolds to a VCC of `G` of size
  -- at most `|𝒞f| + 1`.
  have hunfold_ok : ∀ (𝒞f : Finset (Finset (FoldVert S))) (Cv' : Finset (FoldVert S)),
      IsVCC (foldGraph G S) 𝒞f → Cv' ∈ 𝒞f → none ∈ Cv' →
      IsVCC G (unfoldDegTwoCover G v u w 𝒞f Cv') ∧
        (unfoldDegTwoCover G v u w 𝒞f Cv').card ≤ 𝒞f.card + 1 := by
    intro 𝒞f Cv' h𝒞f hCv'm hv'
    have h𝒞f' := isVCC_iff.mp h𝒞f
    obtain ⟨hCcl, hCsub⟩ := clique_foldGraph_subset_neighbor hfold (h𝒞f'.1 Cv' hCv'm) hv'
    let C := stripContractedVert Cv'
    let rest := (𝒞f.erase Cv').image stripContractedVert
    have hrest_cl : ∀ D ∈ rest, G.IsClique (D : Set V) := by
      intro D hD
      obtain ⟨K, hKm, rfl⟩ := Finset.mem_image.mp hD
      have hKcl := h𝒞f'.1 K (Finset.mem_of_mem_erase hKm)
      intro x hx y hy hne
      obtain ⟨hxS, hxK⟩ := mem_stripContractedVert.mp (Finset.mem_coe.mp hx)
      obtain ⟨hyS, hyK⟩ := mem_stripContractedVert.mp (Finset.mem_coe.mp hy)
      exact hKcl hxK hyK fun h ↦ hne (congrArg Subtype.val (Option.some.inj h))
    have hpair_cl : ∀ a : V, G.Adj v a → G.IsClique (({v, a} : Finset V) : Set V) := by
      intro a hva x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact hva
      · exact hva.symm
      · exact (hne rfl).elim
    have hins_cl : ∀ a : V, (C : Set V) ⊆ G.neighborSet a →
        G.IsClique ((insert a C : Finset V) : Set V) := by
      intro a haSub x hx y hy hne
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hne rfl).elim
      · exact haSub hy
      · exact (haSub hx).symm
      · exact hCcl hx hy hne
    have hcov_outside : ∀ x : V, x ∉ S →
        x ∈ C ∨ ∃ D ∈ rest, x ∈ D := by
      intro x hxS
      obtain ⟨K, hKm, hxK⟩ := h𝒞f'.2 (some ⟨x, hxS⟩)
      by_cases hKC : K = Cv'
      · subst hKC
        exact Or.inl (mem_stripContractedVert.mpr ⟨hxS, hxK⟩)
      · exact Or.inr ⟨stripContractedVert K,
          Finset.mem_image.mpr ⟨K, Finset.mem_erase.mpr ⟨hKC, hKm⟩, rfl⟩,
          mem_stripContractedVert.mpr ⟨hxS, hxK⟩⟩
    have hpos : 0 < 𝒞f.card := Finset.card_pos.mpr ⟨Cv', hCv'm⟩
    have hrest_card : rest.card ≤ 𝒞f.card - 1 := by
      calc rest.card ≤ (𝒞f.erase Cv').card := Finset.card_image_le
        _ = 𝒞f.card - 1 := Finset.card_erase_of_mem hCv'm
    have hcard_le : (unfoldDegTwoCover G v u w 𝒞f Cv').card ≤ 𝒞f.card + 1 := by
      simp only [unfoldDegTwoCover]
      split_ifs
      · change (insert (insert u C) (insert {v, w} rest)).card ≤ 𝒞f.card + 1
        have h1 := Finset.card_insert_le (insert u C) (insert {v, w} rest)
        have h2 := Finset.card_insert_le ({v, w} : Finset V) rest
        omega
      · change (insert (insert w C) (insert {v, u} rest)).card ≤ 𝒞f.card + 1
        have h1 := Finset.card_insert_le (insert w C) (insert {v, u} rest)
        have h2 := Finset.card_insert_le ({v, u} : Finset V) rest
        omega
    refine ⟨isVCC_iff.mpr ⟨?_, ?_⟩, hcard_le⟩
    · intro D hD
      simp only [unfoldDegTwoCover] at hD
      split_ifs at hD with hCU
      · rcases Finset.mem_insert.mp hD with rfl | hD1
        · exact hins_cl u hCU
        · rcases Finset.mem_insert.mp hD1 with rfl | hD2
          · exact hpair_cl w hvw
          · exact hrest_cl D hD2
      · have hCW : (C : Set V) ⊆ G.neighborSet w := hCsub.resolve_left hCU
        rcases Finset.mem_insert.mp hD with rfl | hD1
        · exact hins_cl w hCW
        · rcases Finset.mem_insert.mp hD1 with rfl | hD2
          · exact hpair_cl u hvu
          · exact hrest_cl D hD2
    · intro x
      simp only [unfoldDegTwoCover]
      split_ifs with hCU
      · by_cases hxS : x ∈ S
        · rcases hxS with hx | hx | hx
          · exact ⟨{v, w}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [hx]⟩
          · exact ⟨insert u C, Finset.mem_insert_self _ _, by simp [hx]⟩
          · exact ⟨{v, w}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              by simp [Set.mem_singleton_iff.mp hx]⟩
        · rcases hcov_outside x hxS with hxC | ⟨D, hDm, hxD⟩
          · exact ⟨insert u C, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hxC⟩
          · exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hDm), hxD⟩
      · by_cases hxS : x ∈ S
        · rcases hxS with hx | hx | hx
          · exact ⟨{v, u}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [hx]⟩
          · exact ⟨{v, u}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [hx]⟩
          · exact ⟨insert w C, Finset.mem_insert_self _ _,
              by simp [Set.mem_singleton_iff.mp hx]⟩
        · rcases hcov_outside x hxS with hxC | ⟨D, hDm, hxD⟩
          · exact ⟨insert w C, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hxC⟩
          · exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hDm), hxD⟩
  -- Step 2: `vccNum G ≤ vccNum (foldGraph G S) + 1`.
  have hle : vccNum G ≤ vccNum (foldGraph G S) + 1 := by
    obtain ⟨𝒞f, h𝒞fmin⟩ := exists_isMinVCC (foldGraph G S)
    obtain ⟨Cv', hCv'm, hv'⟩ := (isVCC_iff.mp h𝒞fmin.isVCC).2 none
    obtain ⟨hV, hcard⟩ := hunfold_ok 𝒞f Cv' h𝒞fmin.isVCC hCv'm hv'
    calc vccNum G
        ≤ ((unfoldDegTwoCover G v u w 𝒞f Cv').card : ℕ∞) := hV.vccNum_le
      _ ≤ ((𝒞f.card + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard
      _ = (𝒞f.card : ℕ∞) + 1 := by simp
      _ = vccNum (foldGraph G S) + 1 := by rw [h𝒞fmin.card_eq_vccNum]
  -- Step 3: `vccNum (foldGraph G S) + 1 ≤ vccNum G` by folding any minimum VCC `𝒞` of `G`.
  have hge : vccNum (foldGraph G S) + 1 ≤ vccNum G := by
    obtain ⟨𝒞, h𝒞min⟩ := exists_isMinVCC G
    have h𝒞 := isVCC_iff.mp h𝒞min.isVCC
    obtain ⟨Kv, hKvm, hvKv⟩ := h𝒞.2 v
    -- Any clique `Kv` containing `v` is contained in `{v, u}` or `{v, w}` (since `¬ G.Adj u w`).
    have hKv_sub : (Kv : Set V) ⊆ {v, u} ∨ (Kv : Set V) ⊆ {v, w} := by
      have hKv_S : (Kv : Set V) ⊆ S := by
        intro x hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · have hxNv : x ∈ G.neighborSet v := h𝒞.1 Kv hKvm hvKv hx (Ne.symm hxv)
          rw [hNv] at hxNv
          rcases hxNv with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      by_cases huKv : u ∈ Kv
      · left
        intro x hx
        rcases hKv_S hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (huw_nadj (h𝒞.1 Kv hKvm huKv hx huw_ne)).elim
      · right
        intro x hx
        rcases hKv_S hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (huKv hx).elim
        · exact Or.inr rfl
    -- Project any clique `K` of `G` into `FoldVert S` by restricting to `V \ S`.
    let projK : Finset V → Finset (FoldVert S) := fun K ↦
      (K.filter fun x ↦ x ∉ S).attach.map
        ⟨fun (x : {a : V // a ∈ K.filter fun y ↦ y ∉ S}) ↦
            some (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : {y : V // y ∉ S}),
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
            injection h with h'
            exact Subtype.ext (congrArg (Subtype.val : {y : V // y ∉ S} → V) h')⟩
    have hproj_cl : ∀ K ∈ 𝒞, (foldGraph G S).IsClique (projK K : Set (FoldVert S)) := by
      intro K hKm a ha b hb hne
      obtain ⟨⟨a', ha'⟩, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨⟨b', hb'⟩, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact h𝒞.1 K hKm (Finset.mem_filter.mp ha').1 (Finset.mem_filter.mp hb').1
        fun h ↦ hne (by simp [h])
    have hmem_proj : ∀ {K : Finset V} {x : {y : V // y ∉ S}},
        some x ∈ projK K ↔ x.1 ∈ K := fun {K} {x} ↦ by
      constructor
      · intro h
        obtain ⟨⟨a, ha⟩, _, haeq⟩ := Finset.mem_map.mp h
        change some (⟨a, (Finset.mem_filter.mp ha).2⟩ : {y : V // y ∉ S}) = some x at haeq
        injection haeq with h'
        have : a = x.1 := congrArg (Subtype.val : {y : V // y ∉ S} → V) h'
        exact this ▸ (Finset.mem_filter.mp ha).1
      · intro hxK
        exact Finset.mem_map.mpr
          ⟨⟨x.1, Finset.mem_filter.mpr ⟨hxK, x.2⟩⟩, Finset.mem_attach _ _,
            congrArg some (Subtype.ext rfl)⟩
    -- Helper: given `a ∈ {u, w}` with `a ∉ Kv` and `Ka ∈ 𝒞` covering `a`, drop `Kv` and add
    -- `none` to `projK Ka`, obtaining a VCC of `G^f` of size at most `𝒞.card - 1`.
    have hbuild : ∀ (a : V), a ∈ S → a ∉ Kv → (∀ x ∈ Kv, x ∈ S) →
        vccNum (foldGraph G S) + 1 ≤ (𝒞.card : ℕ∞) := by
      intro a haS haNotKv hKvS
      obtain ⟨Ka, hKam, haKa⟩ := h𝒞.2 a
      have hKa_ne_Kv : Ka ≠ Kv := fun h ↦ haNotKv (h ▸ haKa)
      let 𝒞f : Finset (Finset (FoldVert S)) :=
        insert (insert none (projK Ka)) (((𝒞.erase Kv).erase Ka).image projK)
      have hKa_cl : (foldGraph G S).IsClique ((insert none (projK Ka) : Finset _) : Set _) := by
        intro x hx y hy hne
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hne rfl).elim
        · cases y with
          | none => exact (hne rfl).elim
          | some y' =>
            have hyKa : y'.1 ∈ Ka := hmem_proj.mp (Finset.mem_coe.mp hy)
            exact ⟨a, haS, h𝒞.1 Ka hKam haKa hyKa (fun h ↦ y'.2 (h ▸ haS))⟩
        · cases x with
          | none => exact (hne rfl).elim
          | some x' =>
            have hxKa : x'.1 ∈ Ka := hmem_proj.mp (Finset.mem_coe.mp hx)
            exact ⟨a, haS, h𝒞.1 Ka hKam haKa hxKa (fun h ↦ x'.2 (h ▸ haS))⟩
        · exact hproj_cl Ka hKam hx hy hne
      have h𝒞f_vcc : IsVCC (foldGraph G S) 𝒞f := by
        refine isVCC_iff.mpr ⟨fun D hD ↦ ?_, fun z ↦ ?_⟩
        · rcases Finset.mem_insert.mp hD with rfl | hD'
          · exact hKa_cl
          · obtain ⟨K, hKm, rfl⟩ := Finset.mem_image.mp hD'
            exact hproj_cl K (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hKm))
        · cases z with
          | none => exact ⟨insert none (projK Ka), Finset.mem_insert_self _ _,
              Finset.mem_insert_self _ _⟩
          | some x =>
            obtain ⟨K, hKm, hxK⟩ := h𝒞.2 x.1
            have hKneKv : K ≠ Kv := fun h ↦ x.2 (hKvS x.1 (h ▸ hxK))
            by_cases hKeqKa : K = Ka
            · subst hKeqKa
              exact ⟨insert none (projK K), Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (hmem_proj.mpr hxK)⟩
            · exact ⟨projK K, Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨K, Finset.mem_erase.mpr ⟨hKeqKa, Finset.mem_erase.mpr ⟨hKneKv, hKm⟩⟩, rfl⟩),
                hmem_proj.mpr hxK⟩
      have hKa_in_erase : Ka ∈ 𝒞.erase Kv := Finset.mem_erase.mpr ⟨hKa_ne_Kv, hKam⟩
      have h𝒞_ge2 : 2 ≤ 𝒞.card := by
        have hpair : ({Kv, Ka} : Finset (Finset V)) ⊆ 𝒞 := by
          intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
          rcases hK with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hpair
        rw [Finset.card_pair hKa_ne_Kv.symm] at hc
        exact hc
      have h𝒞f_card : 𝒞f.card + 1 ≤ 𝒞.card := by
        have h1 : 𝒞f.card ≤ (((𝒞.erase Kv).erase Ka).image projK).card + 1 :=
          Finset.card_insert_le _ _
        have h2 : (((𝒞.erase Kv).erase Ka).image projK).card ≤ ((𝒞.erase Kv).erase Ka).card :=
          Finset.card_image_le
        rw [Finset.card_erase_of_mem hKa_in_erase, Finset.card_erase_of_mem hKvm] at h2
        omega
      calc vccNum (foldGraph G S) + 1
          ≤ (𝒞f.card : ℕ∞) + 1 := add_le_add_left h𝒞f_vcc.vccNum_le 1
        _ = ((𝒞f.card + 1 : ℕ) : ℕ∞) := by simp
        _ ≤ (𝒞.card : ℕ∞) := Nat.cast_le.mpr h𝒞f_card
    rw [← h𝒞min.card_eq_vccNum]
    rcases hKv_sub with hKv_u | hKv_w
    · refine hbuild w (Or.inr (Or.inr rfl)) (fun hwKv ↦ ?_) (fun x hx ↦ ?_)
      · rcases hKv_u hwKv with hwv | hwu
        · exact hvw.ne hwv.symm
        · exact huw_ne hwu.symm
      · rcases hKv_u hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · refine hbuild u (Or.inr (Or.inl rfl)) (fun huKv ↦ ?_) (fun x hx ↦ ?_)
      · rcases hKv_w huKv with huv | huw
        · exact hvu.ne huv.symm
        · exact huw_ne huw
      · rcases hKv_w hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
  have hnum : vccNum G = vccNum (foldGraph G S) + 1 := le_antisymm hle hge
  refine ⟨hnum, fun 𝒞f Cv' h𝒞fmin hCv'm hv' ↦ ?_⟩
  obtain ⟨hV, hcard⟩ := hunfold_ok 𝒞f Cv' h𝒞fmin.isVCC hCv'm hv'
  refine isMinVCC_iff_card_eq_vccNum.mpr ⟨hV, le_antisymm ?_ hV.vccNum_le⟩
  calc ((unfoldDegTwoCover G v u w 𝒞f Cv').card : ℕ∞)
      ≤ ((𝒞f.card + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard
    _ = (𝒞f.card : ℕ∞) + 1 := by simp
    _ = vccNum (foldGraph G S) + 1 := by rw [h𝒞fmin.card_eq_vccNum]
    _ = vccNum G := hnum.symm

end DegreeTwoFolding

end Papers.arxiv_2306_17804
