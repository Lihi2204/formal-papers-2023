module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Bao, Giulio Cerbai, Yunseo
   Choi, Katelyn Gan, Owen Zhang, "On a conjecture on pattern-avoiding machines",
   arXiv:2308.09344 (v1), https://arxiv.org/abs/2308.09344. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09344.WestSignatures123
public import PaperLib.Combinatorics.PermutationPattern.MeshPattern
public import PaperLib.Combinatorics.PermutationPattern.WestBijection

/-!
# West Signature Characterization of `Av_n(132, 123*)` and Bijection Restriction

Formalizes the active-site and West signature characterization of `123*` containment among
`132`-avoiding permutations and the restriction of West's bijection between `Av_n(123, 132*)` and
`Av_n(132, 123*)` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.09344».deleteMax_avoids_perm132_perm123Star` and
  `Papers.«arxiv-2308.09344».activeSites_perm132_formula`: deletion of the maximum and inductive
  active-site formula for `132`-avoiding permutations.
- `Papers.«arxiv-2308.09344».not_avoids_perm123Star_of_activeSitesAt_plateau`,
  `Papers.«arxiv-2308.09344».exists_activeSitesAt_plateau_of_not_avoids_perm123Star`,
  `Papers.«arxiv-2308.09344».exists_activeSitesAt_plateau_iff_not_avoids_perm123Star`, and
  `Papers.«arxiv-2308.09344».exists_fullWestSignature_plateau_iff_not_avoids_perm123Star`:
  weak-plateau characterization of `123*` containment among `132`-avoiding permutations.
- `Papers.«arxiv-2308.09344».westBijection_avoidsMeshPattern_perm123Star_iff`,
  `Papers.«arxiv-2308.09344».westBijectionRestrict132Star`, and
  `Papers.«arxiv-2308.09344».card_avoids_perm123_perm132Star_eq_card_avoids_perm132_perm123Star`:
  restriction of West's bijection to an explicit equivalence between `Av_n(123, 132*)` and
  `Av_n(132, 123*)` and equality of cardinalities.

## Source correspondence

Corresponds to Christopher Bao, Giulio Cerbai, Yunseo Choi, Katelyn Gan, and Owen Zhang,
*On a conjecture on pattern-avoiding machines*, `arXiv:2308.09344v1`
(`paper_single_file.tex`):
- Lemma 3.13 (`\label{induct2}`): `deleteMax_avoids_perm132_perm123Star`.
- Lemma 3.14 (`\label{formula}`): `activeSites_perm132_formula`.
- Proposition 3.15 (`\label{necessary2}`): `not_avoids_perm123Star_of_activeSitesAt_plateau` and
  `not_avoids_perm123Star_of_signature_plateau`.
- Proposition 3.16 (`\label{sufficient3}`):
  `exists_activeSitesAt_plateau_of_not_avoids_perm123Star`.
- Theorem 3.17 (`\label{thm2}`): `exists_activeSitesAt_plateau_iff_not_avoids_perm123Star`,
  `exists_fullWestSignature_plateau_iff_not_avoids_perm123Star`, and `not_avoids_perm123Star_iff`.
- Theorem 3.18 (`\label{bijection}`): `westBijection_avoidsMeshPattern_perm123Star_iff`,
  `westBijectionRestrict132Star`, and
  `card_avoids_perm123_perm132Star_eq_card_avoids_perm132_perm123Star`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09344

open Equiv (Perm)
open Equiv.Perm PatternPerm


private lemma symm_castSucc_eq_succAbove_deleteMax {n : ℕ} (u : Perm (Fin (n + 1))) (v : Fin n) :
    u.symm v.castSucc = (u.symm (Fin.last n)).succAbove ((deleteMax u).symm v) := by
  conv_lhs => rw [← insertMax_deleteMax u]
  rw [insertMax_symm_castSucc]

private lemma val_succAbove_succ_eq_add_one {n : ℕ} (m : Fin (n + 1)) (j : Fin n)
    (hj : j.val + 1 < n) (hne : m.val ≠ j.val + 1) :
    (m.succAbove ⟨j.val + 1, hj⟩).val = (m.succAbove j).val + 1 := by
  by_cases h1 : j.val + 1 < m.val
  · have h2 : j.castSucc < m := Fin.lt_def.mpr (by dsimp; omega)
    have h3 : (⟨j.val + 1, hj⟩ : Fin n).castSucc < m := Fin.lt_def.mpr (by dsimp; omega)
    rw [Fin.succAbove_of_castSucc_lt m j h2, Fin.succAbove_of_castSucc_lt m _ h3]
    simp
  · have h2 : m ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    have h3 : m ≤ (⟨j.val + 1, hj⟩ : Fin n).castSucc := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    rw [Fin.succAbove_of_le_castSucc m j h2, Fin.succAbove_of_le_castSucc m _ h3]
    simp

private lemma val_succAbove_eq {n : ℕ} (p : Fin (n + 1)) (k : Fin n) :
    (p.succAbove k).val = if k.val < p.val then k.val else k.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt p k (Fin.lt_def.mpr h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc p k (Fin.le_iff_val_le_val.mpr (by simp; omega))]; rfl

private lemma exists_eq_symm_last_of_adj_triple {m : ℕ} (ω : Perm (Fin (m + 2)))
    (a b : Fin (m + 2)) (hb : b.val + 1 < m + 2) (hab : a < b)
    (hnot_del : ∀ (a' b' : Fin (m + 1)) (hb' : b'.val + 1 < m + 1), a' < b' →
      ¬ ((deleteMax ω a').val = (ω a).val ∧
         (deleteMax ω b').val = (ω b).val ∧
         (deleteMax ω ⟨b'.val + 1, hb'⟩).val = (ω ⟨b.val + 1, hb⟩).val)) :
    a = ω.symm (Fin.last (m + 1)) ∨ b = ω.symm (Fin.last (m + 1)) ∨
      (⟨b.val + 1, hb⟩ : Fin (m + 2)) = ω.symm (Fin.last (m + 1)) := by
  let p := ω.symm (Fin.last (m + 1))
  by_cases hap : a = p
  · exact Or.inl hap
  · by_cases hbp : b = p
    · exact Or.inr (Or.inl hbp)
    · by_cases hcp : (⟨b.val + 1, hb⟩ : Fin (m + 2)) = p
      · exact Or.inr (Or.inr hcp)
      · exfalso
        obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hap
        obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbp
        obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq hcp
        have hlt_bc : b' < c' := Fin.succAbove_lt_succAbove_iff.mp
          (hb'.trans_lt (hc' ▸ Fin.lt_def.mpr (by dsimp; omega)))
        have hb'_lt : b'.val + 1 < m + 1 := by have := hlt_bc; have := c'.isLt; omega
        have hc'_eq : (⟨b'.val + 1, hb'_lt⟩ : Fin (m + 1)) = c' := by
          apply Fin.ext
          have hlt_bc_v : b'.val < c'.val := hlt_bc
          change b'.val + 1 = c'.val
          by_cases hcp' : c'.val < p.val
          · have h2' : c'.val = b.val + 1 := by
              simpa [val_succAbove_eq, hcp'] using congrArg Fin.val hc'
            have hbp' : b'.val < p.val := lt_trans hlt_bc hcp'
            have h1' : b'.val = b.val := by
              simpa [val_succAbove_eq, hbp'] using congrArg Fin.val hb'
            omega
          · have h2' : c'.val + 1 = b.val + 1 := by
              simpa [val_succAbove_eq, hcp'] using congrArg Fin.val hc'
            by_cases hbp' : b'.val < p.val
            · have h1' : b'.val = b.val := by
                simpa [val_succAbove_eq, hbp'] using congrArg Fin.val hb'
              omega
            · have h1' : b'.val + 1 = b.val := by
                simpa [val_succAbove_eq, hbp'] using congrArg Fin.val hb'
              have hne_p : p.val ≠ b'.val + 1 := fun heq ↦
                hbp (Fin.ext (heq.trans h1').symm)
              omega
        refine hnot_del a' b' hb'_lt
          (Fin.succAbove_lt_succAbove_iff.mp (ha'.trans_lt (hb' ▸ hab))) ⟨?_, ?_, ?_⟩
        · rw [← ha']; exact congrArg Fin.val (castSucc_deleteMax ω a')
        · rw [← hb']; exact congrArg Fin.val (castSucc_deleteMax ω b')
        · rw [hc'_eq, ← hc']; exact congrArg Fin.val (castSucc_deleteMax ω c')

private lemma getElem_westSignature_succ (π : PatternPerm) {n : ℕ} (ω : Perm (Fin (n + 2)))
    (i : ℕ) (hi : i < (westSignature π (deleteMax ω)).length) :
    (westSignature π ω)[i + 1]'(by simp only [length_westSignature] at hi ⊢; omega) =
      (westSignature π (deleteMax ω))[i]'hi := by
  simp [westSignature_succ]

private lemma westSignature_deleteMax_plateau {π : PatternPerm} {n : ℕ} (ω : Perm (Fin (n + 2)))
    (h : HasSignaturePlateau π (deleteMax ω)) : HasSignaturePlateau π ω := by
  rcases h with ⟨i', hi', h1, h2⟩
  refine ⟨i' + 1, by simp only [length_westSignature] at hi' ⊢; omega, ?_, ?_⟩
  · rw [getElem_westSignature_succ, getElem_westSignature_succ]; exact h1
  · rw [getElem_westSignature_succ, getElem_westSignature_succ]; exact h2

private lemma hasSignaturePlateau_congr {π₁ π₂ : PatternPerm} {n : ℕ}
    {ω₁ ω₂ : Perm (Fin n)} (h : westSignature π₁ ω₁ = westSignature π₂ ω₂) :
    HasSignaturePlateau π₁ ω₁ ↔ HasSignaturePlateau π₂ ω₂ := by
  rw [hasSignaturePlateau_def, hasSignaturePlateau_def]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, h ▸ hi, ?_, ?_⟩
    · simp only [← h]; exact h1
    · simp only [← h]; exact h2
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, h.symm ▸ hi, ?_, ?_⟩
    · simp only [h]; exact h1
    · simp only [h]; exact h2

private lemma westSignature_restrictSmallest_four (π : PatternPerm) :
    ∀ {n : ℕ} (h4 : 4 ≤ n) (ω : Perm (Fin n)),
      westSignature π (restrictSmallest 4 h4 ω) = (westSignature π ω).drop (n - 4)
  | 0, h4, _ => by omega
  | 1, h4, _ => by omega
  | 2, h4, _ => by omega
  | 3, h4, _ => by omega
  | 4, _, ω => by simp [restrictSmallest_self]
  | m + 5, _, ω => by
    rw [← restrictSmallest_deleteMax (by omega : 4 ≤ m + 4),
      westSignature_restrictSmallest_four π (by omega : 4 ≤ m + 4) (deleteMax ω)]
    conv_rhs => rw [westSignature_succ]
    simp

private lemma apply_zero_lt_of_ne_last_of_ne_secondMax {m : ℕ} (ω : Perm (Fin (m + 4)))
    (y : Fin (m + 4)) (hy : ω y = ⟨m + 2, by omega⟩) (h0y : (0 : Fin (m + 4)) ≠ y)
    (h0last : ω 0 ≠ Fin.last (m + 3)) : ω 0 < ω y := by
  rw [hy]
  have hne : (ω 0).val ≠ m + 2 := fun h ↦
    h0y (ω.injective ((Fin.ext h : ω 0 = ⟨m + 2, by omega⟩).trans hy.symm))
  have := (ω 0).isLt; have := Fin.val_ne_of_ne h0last; simp at this
  exact Fin.lt_def.mpr (by dsimp; omega)

private lemma activeSiteCountFor_perm123_p132Fin3 :
    activeSiteCountFor PatternPerm.perm123 p132Fin3 = 2 := by
  have h132 : p132Fin3.AvoidsPattern PatternPerm.perm123 :=
    (avoidsPattern_perm123_iff _).mpr (by decide)
  rw [activeSiteCountFor_perm123_of_apply_zero_ne_last h132 (by decide)]
  decide

private lemma westSignature_perm123_insertMax_p132Fin3_zero :
    westSignature PatternPerm.perm123 (insertMax p132Fin3 0) = [3, 2, 2] := by
  have h132 : p132Fin3.AvoidsPattern PatternPerm.perm123 :=
    (avoidsPattern_perm123_iff _).mpr (by decide)
  have h0_av : (insertMax p132Fin3 0).AvoidsPattern PatternPerm.perm123 := by
    rw [← isActiveSite_def, ← mem_activeSites, mem_activeSites_perm123_iff_strictAntiOn h132]
    intro _ _ _ hb0; exact absurd hb0 (by simp)
  rw [westSignature_succ, deleteMax_insertMax, westSignature_succ,
    activeSiteCountFor_perm123_of_apply_zero_eq_last h0_av (insertMax_apply_self p132Fin3 0),
    deleteMax_insertMax, activeSiteCountFor_perm123_p132Fin3]
  have htail : westSignature PatternPerm.perm123 (deleteMax p132Fin3) = [2] := by
    rw [westSignature_succ, westSignature_one]
    decide
  rw [htail]


section Perm132And123Star

/-- Deleting the maximum preserves avoidance of `132` and `123*`. -/
theorem deleteMax_avoids_perm132_perm123Star {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132 ∧ ω.AvoidsMeshPattern MeshPattern.perm123Star) :
    (deleteMax ω).AvoidsPattern PatternPerm.perm132 ∧
      (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star := by
  refine ⟨hω.1.deleteMax, ?_⟩
  rw [avoidsMeshPattern_perm123Star_iff]
  intro i j hj hij hlt hadj
  let m := ω.symm (Fin.last n)
  by_cases hmj : m.val = j.val + 1
  · have hj_lt_m : j.castSucc < m := Fin.lt_def.mpr (by dsimp; omega)
    have hjm : m.succAbove j < m := by
      rw [Fin.succAbove_of_castSucc_lt m j hj_lt_m]; exact hj_lt_m
    have hmk : m < m.succAbove ⟨j.val + 1, hj⟩ := by
      have hle : m ≤ (⟨j.val + 1, hj⟩ : Fin n).castSucc :=
        Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      rw [Fin.succAbove_of_le_castSucc m _ hle]
      exact Fin.lt_def.mpr (by dsimp; omega)
    have hij' : m.succAbove i < m := (Fin.succAbove_lt_succAbove_iff.mpr hij).trans hjm
    have hval_ik : ω (m.succAbove i) < ω (m.succAbove ⟨j.val + 1, hj⟩) := by
      change ω ((ω.symm (Fin.last n)).succAbove i) <
        ω ((ω.symm (Fin.last n)).succAbove ⟨j.val + 1, hj⟩)
      rw [← castSucc_deleteMax, ← castSucc_deleteMax, Fin.castSucc_lt_castSucc_iff]
      exact hlt.trans (Fin.lt_def.mpr (by omega))
    have hval_km : ω (m.succAbove ⟨j.val + 1, hj⟩) < ω m := by
      change ω ((ω.symm (Fin.last n)).succAbove ⟨j.val + 1, hj⟩) < ω m
      rw [← castSucc_deleteMax, Equiv.apply_symm_apply]
      exact Fin.castSucc_lt_last _
    exact (avoidsPattern_perm132_iff ω).mp hω.1 (m.succAbove i) m (m.succAbove ⟨j.val + 1, hj⟩)
      hij' hmk ⟨hval_ik, hval_km⟩
  · have hadj_pos := val_succAbove_succ_eq_add_one m j hj hmj
    have hjp1 : (m.succAbove j).val + 1 < n + 1 := hadj_pos ▸ (m.succAbove ⟨j.val + 1, hj⟩).isLt
    have heq_idx : (⟨(m.succAbove j).val + 1, hjp1⟩ : Fin (n + 1)) =
        m.succAbove ⟨j.val + 1, hj⟩ := Fin.ext hadj_pos.symm
    have hval_ij : ω (m.succAbove i) < ω (m.succAbove j) := by
      change ω ((ω.symm (Fin.last n)).succAbove i) < ω ((ω.symm (Fin.last n)).succAbove j)
      rw [← castSucc_deleteMax, ← castSucc_deleteMax, Fin.castSucc_lt_castSucc_iff]
      exact hlt
    have hval_jk : (ω ⟨(m.succAbove j).val + 1, hjp1⟩).val = (ω (m.succAbove j)).val + 1 := by
      rw [heq_idx]
      have h1 : (ω (m.succAbove j)).val = (deleteMax ω j).val :=
        congrArg Fin.val (castSucc_deleteMax ω j).symm
      have h2 : (ω (m.succAbove ⟨j.val + 1, hj⟩)).val = (deleteMax ω ⟨j.val + 1, hj⟩).val :=
        congrArg Fin.val (castSucc_deleteMax ω ⟨j.val + 1, hj⟩).symm
      omega
    exact (avoidsMeshPattern_perm123Star_iff ω).mp hω.2 (m.succAbove i) (m.succAbove j) hjp1
      (Fin.succAbove_lt_succAbove_iff.mpr hij) hval_ij hval_jk

/-- Inductive formula for the active insertion sites of a `132`-avoiding permutation
`ω : Perm (Fin (n + 1))` in terms of `deleteMax ω`. -/
theorem activeSites_perm132_formula {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    activeSites PatternPerm.perm132 ω =
      insert 0 (((activeSites PatternPerm.perm132 (deleteMax ω)).filter
        (fun j' : Fin (n + 1) ↦ (ω.symm (Fin.last n)).val ≤ j'.val)).map
        ⟨Fin.succ, Fin.succ_injective _⟩) := by
  ext j
  rw [mem_activeSites_perm132_succ_iff hω]
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
  exact ⟨fun h ↦ h.imp id fun ⟨j', hj', hle, heq⟩ ↦ ⟨j', ⟨hj', hle⟩, heq.symm⟩,
    fun h ↦ h.imp id fun ⟨j', ⟨hj', hle⟩, heq⟩ ↦ ⟨j', hj', hle, heq.symm⟩⟩

private lemma zero_mem_activeSites_perm132 {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (0 : Fin (n + 1)) ∈ activeSites PatternPerm.perm132 ω := by
  rw [mem_activeSites_perm132_iff hω]
  intro _ hi
  exact absurd hi (by simp)

private lemma succ_symm_last_mem_activeSites_perm132 {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (ω.symm (Fin.last n)).succ ∈ activeSites PatternPerm.perm132 ω := by
  obtain ⟨q, hq⟩ : ∃ q, ω.symm (Fin.last n) = q := ⟨_, rfl⟩
  rw [hq, mem_activeSites_perm132_iff hω]
  intro a ha
  rcases eq_or_ne a q with rfl | haq
  · have : (ω a).val = n := by rw [← hq, Equiv.apply_symm_apply]; simp
    omega
  · by_contra! hlt
    have ha_lt_q : a.val < q.val := by
      have h1 : a.val < q.val + 1 := ha
      have h2 : a.val ≠ q.val := Fin.val_ne_of_ne haq
      omega
    have haq_lt : a < q := Fin.lt_def.mpr ha_lt_q
    let R : Finset (Fin (n + 1)) := Finset.univ.filter fun b : Fin (n + 1) ↦ q.val < b.val
    let V : Finset ℕ := Finset.range (ω a).val
    have hR_card : R.card = n - q.val := by
      refine (Finset.card_bij (fun b hb ↦ (⟨b.val - (q.val + 1), by
            have := (Finset.mem_filter.mp hb).2; have := b.isLt; omega⟩ : Fin (n - q.val)))
          (fun _ _ ↦ Finset.mem_univ _) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_) (fun k _ ↦ ?_)).trans
        (Finset.card_fin _)
      · have h1 := (Finset.mem_filter.mp hb₁).2; have h2 := (Finset.mem_filter.mp hb₂).2
        have hv : b₁.val - (q.val + 1) = b₂.val - (q.val + 1) := by simpa [Fin.ext_iff] using h
        exact Fin.ext (by omega)
      · exact ⟨⟨q.val + 1 + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
    have hV_card : V.card = (ω a).val := Finset.card_range _
    have hV_lt_R : V.card < R.card := by
      rw [hV_card, hR_card]
      have h1 : (ω a).val < n + 1 - (q.val + 1) := hlt
      omega
    have hnot_sub : ¬ R.image (fun b ↦ (ω b).val) ⊆ V := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective R (fun b₁ b₂ h ↦ ω.injective (Fin.ext h)), hR_card] at hle
      omega
    rcases Finset.not_subset.mp hnot_sub with ⟨v, hv_img, hv_not_V⟩
    rcases Finset.mem_image.mp hv_img with ⟨b, hbR, rfl⟩
    have hqb : q < b := Fin.lt_def.mpr (Finset.mem_filter.mp hbR).2
    have hwb_lt_n : (ω b).val < n := by
      have hne : ω b ≠ Fin.last n :=
        fun h ↦ hqb.ne' (ω.injective (h.trans (by rw [← hq, Equiv.apply_symm_apply])))
      have h1 : (ω b).val < n + 1 := (ω b).isLt
      have h2 : (ω b).val ≠ n := fun h ↦ hne (Fin.ext h)
      omega
    have hwa_lt_wb : ω a < ω b := by
      simp only [V, Finset.mem_range, not_lt] at hv_not_V
      have hne_val : (ω a).val ≠ (ω b).val :=
        fun h ↦ (haq_lt.trans hqb).ne (ω.injective (Fin.ext h))
      exact Fin.lt_def.mpr (by omega)
    have hwb_lt_wq : ω b < ω q := by
      rw [← hq, Equiv.apply_symm_apply]; exact Fin.lt_def.mpr hwb_lt_n
    exact (avoidsPattern_perm132_iff ω).mp hω a q b haq_lt hqb ⟨hwa_lt_wb, hwb_lt_wq⟩

/-- If a `132`-avoiding permutation `ω` has a signature plateau `s[i] = s[i + 1] ≤ s[i + 2]`, then
`ω` contains `123*`. -/
theorem not_avoids_perm123Star_of_signature_plateau {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132)
    (hplat : HasSignaturePlateau PatternPerm.perm132 ω) :
    ¬ ω.AvoidsMeshPattern MeshPattern.perm123Star := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn4 : n < 4
    · rcases hplat with ⟨i, hi_len, _⟩
      simp only [length_westSignature] at hi_len; omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      intro hav
      rcases hplat with ⟨i, hi_len, heq01, hle12⟩
      cases i with
      | succ i' =>
        have hi_len' : i' + 2 < (westSignature PatternPerm.perm132 (deleteMax ω)).length := by
          simp only [length_westSignature] at hi_len ⊢; omega
        rw [getElem_westSignature_succ PatternPerm.perm132 ω i' (by omega),
          getElem_westSignature_succ PatternPerm.perm132 ω (i' + 1) (by omega)] at heq01
        rw [getElem_westSignature_succ PatternPerm.perm132 ω (i' + 1) (by omega),
          getElem_westSignature_succ PatternPerm.perm132 ω (i' + 2) hi_len'] at hle12
        have hdel := deleteMax_avoids_perm132_perm123Star ⟨hω, hav⟩
        exact ih (m + 3) (by omega) hdel.1 ⟨i', hi_len', heq01, hle12⟩ hdel.2
      | zero =>
        have hsig1 := westSignature_succ PatternPerm.perm132 ω
        have hsig2 := westSignature_succ PatternPerm.perm132 (deleteMax ω)
        have ha01 : activeSiteCountFor PatternPerm.perm132 ω =
            activeSiteCountFor PatternPerm.perm132 (deleteMax ω) := by
          simpa [hsig1, hsig2] using heq01
        have hsig3 := westSignature_succ PatternPerm.perm132 (deleteMax (deleteMax ω))
        have ha12 : activeSiteCountFor PatternPerm.perm132 (deleteMax ω) ≤
            activeSiteCountFor PatternPerm.perm132 (deleteMax (deleteMax ω)) := by
          have h := hle12
          simp only [hsig1, List.getElem_cons_succ] at h
          simp only [hsig2, List.getElem_cons_succ] at h
          simp only [hsig3, List.getElem_cons_zero] at h
          exact h
        obtain ⟨w, hw⟩ : ∃ w, deleteMax ω = w := ⟨_, rfl⟩
        obtain ⟨p, hp⟩ : ∃ p, ω.symm (Fin.last (m + 3)) = p := ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q, w.symm (Fin.last (m + 2)) = q := ⟨_, rfl⟩
        have hw_av : w.AvoidsPattern PatternPerm.perm132 := hw ▸ hω.deleteMax
        rw [hw] at ha01 ha12
        have hcount0 : activeSiteCountFor PatternPerm.perm132 ω =
            1 + ((activeSites PatternPerm.perm132 w).filter
              fun j' : Fin (m + 4) ↦ p.val ≤ j'.val).card := by
          rw [activeSiteCountFor_def, activeSites_perm132_formula hω, hw, hp,
            Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
        have hp_pos : 1 ≤ p.val := by
          by_contra hp0
          have hfilt_all : ((activeSites PatternPerm.perm132 w).filter
              fun j' : Fin (m + 4) ↦ p.val ≤ j'.val) =
              activeSites PatternPerm.perm132 w := by
            ext j'; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; omega
          rw [hfilt_all, ← activeSiteCountFor_def] at hcount0
          omega
        have h0_mem_w : (0 : Fin (m + 4)) ∈ activeSites PatternPerm.perm132 w :=
          zero_mem_activeSites_perm132 hw_av
        have hsub_erase : ((activeSites PatternPerm.perm132 w).filter
            fun j' : Fin (m + 4) ↦ p.val ≤ j'.val) ⊆
            (activeSites PatternPerm.perm132 w).erase 0 := by
          intro j' hj'
          rcases Finset.mem_filter.mp hj' with ⟨hj'_mem, hp_le⟩
          refine Finset.mem_erase.mpr ⟨fun hj'0 ↦ ?_, hj'_mem⟩
          subst hj'0; simp only [Fin.val_zero] at hp_le; omega
        have heq_erase : ((activeSites PatternPerm.perm132 w).filter
            fun j' : Fin (m + 4) ↦ p.val ≤ j'.val) =
            (activeSites PatternPerm.perm132 w).erase 0 := by
          refine Finset.eq_of_subset_of_card_le hsub_erase ?_
          rw [Finset.card_erase_of_mem h0_mem_w, ← activeSiteCountFor_def]
          omega
        have hqsucc_in_filt : q.succ ∈ (activeSites PatternPerm.perm132 w).filter
            fun j' : Fin (m + 4) ↦ p.val ≤ j'.val := by
          rw [heq_erase]
          refine Finset.mem_erase.mpr ⟨Fin.succ_ne_zero q, ?_⟩
          rw [← hq]
          exact succ_symm_last_mem_activeSites_perm132 hw_av
        have hp_le_qsucc : p.val ≤ q.val + 1 := by
          simpa using (Finset.mem_filter.mp hqsucc_in_filt).2
        have hnot_p_le_q : ¬ (p.val ≤ q.val) := by
          intro hp_le_q
          have hsec_pos : p.succAbove q = q.succ :=
            Fin.succAbove_of_le_castSucc p q (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          have hsec_val : ω q.succ = ⟨m + 2, by omega⟩ := by
            have hc := castSucc_deleteMax ω q
            rw [hw, hp, hsec_pos,
              show w q = Fin.last (m + 2) from by rw [← hq, Equiv.apply_symm_apply]] at hc
            exact Fin.ext (by simpa using congrArg Fin.val hc.symm)
          have h0_lt_p : (0 : Fin (m + 4)) < p := Fin.lt_def.mpr (by change 0 < p.val; omega)
          have hp_lt_qsucc : p < q.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le hp_le_q)
          have hω0_ne_last : ω 0 ≠ Fin.last (m + 3) :=
            fun h ↦ h0_lt_p.ne (ω.injective (h.trans (by rw [← hp, Equiv.apply_symm_apply])))
          have hqsucc_lt : ω q.succ < ω p := by
            rw [hsec_val, ← hp, Equiv.apply_symm_apply]; exact Fin.lt_def.mpr (by simp)
          exact (avoidsPattern_perm132_iff ω).mp hω 0 p q.succ h0_lt_p hp_lt_qsucc
            ⟨apply_zero_lt_of_ne_last_of_ne_secondMax ω q.succ hsec_val
              (Fin.succ_ne_zero q).symm hω0_ne_last, hqsucc_lt⟩
        have hp_eq_qsucc : p.val = q.val + 1 := by omega
        have hq_pos : 1 ≤ q.val := by
          by_contra hq0
          have hfilt_all : ((activeSites PatternPerm.perm132 (deleteMax w)).filter
              fun j'' : Fin (m + 3) ↦ q.val ≤ j''.val) =
              activeSites PatternPerm.perm132 (deleteMax w) := by
            ext j''; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; omega
          have hcount1 : activeSiteCountFor PatternPerm.perm132 w =
              1 + activeSiteCountFor PatternPerm.perm132 (deleteMax w) := by
            rw [activeSiteCountFor_def, activeSites_perm132_formula hw_av, hq, hfilt_all,
              Finset.card_insert_of_notMem (by simp), Finset.card_map, ← activeSiteCountFor_def,
              add_comm]
          omega
        have hq_lt_p' : q.castSucc < p := Fin.lt_def.mpr (by dsimp; omega)
        have hsec_pos : p.succAbove q = q.castSucc := Fin.succAbove_of_castSucc_lt p q hq_lt_p'
        have hsec_val : ω q.castSucc = ⟨m + 2, by omega⟩ := by
          have hc := castSucc_deleteMax ω q
          rw [hw, hp, hsec_pos,
            show w q = Fin.last (m + 2) from by rw [← hq, Equiv.apply_symm_apply]] at hc
          exact Fin.ext (by simpa using congrArg Fin.val hc.symm)
        have h0_lt_q : (0 : Fin (m + 4)) < q.castSucc :=
          Fin.lt_def.mpr (by change 0 < q.val; omega)
        have hq1_lt : q.castSucc.val + 1 < m + 4 := by
          have := p.isLt; rw [Fin.val_castSucc]; omega
        have hp_eq_q1 : p = ⟨q.castSucc.val + 1, hq1_lt⟩ :=
          Fin.ext (by change p.val = q.val + 1; omega)
        have hω0_ne_last : ω 0 ≠ Fin.last (m + 3) :=
          fun h ↦ (h0_lt_q.trans hq_lt_p').ne
            (ω.injective (h.trans (by rw [← hp, Equiv.apply_symm_apply])))
        refine (avoidsMeshPattern_perm123Star_iff ω).mp hav 0 q.castSucc hq1_lt h0_lt_q
          (apply_zero_lt_of_ne_last_of_ne_secondMax ω q.castSucc hsec_val h0_lt_q.ne hω0_ne_last) ?_
        rw [← hp_eq_q1, hsec_val]
        have : (ω p).val = m + 3 := by rw [← hp, Equiv.apply_symm_apply]; simp
        dsimp
        omega

private lemma fin3_perm132_avoids_perm123Star_iff (w : Perm (Fin 3))
    (hw : w.AvoidsPattern PatternPerm.perm132) :
    ¬ w.AvoidsMeshPattern MeshPattern.perm123Star ↔ w = (1 : Perm (Fin 3)) := by
  rw [avoidsPattern_perm132_iff] at hw
  rw [avoidsMeshPattern_perm123Star_iff, Equiv.ext_iff]
  revert w
  decide

private lemma activeSiteCountFor_perm132_one_succ (m : ℕ) :
    activeSiteCountFor PatternPerm.perm132 (1 : Perm (Fin (m + 2))) = 2 := by
  have h1 : (1 : Perm (Fin (m + 2))).AvoidsPattern PatternPerm.perm132 :=
    (avoidsPattern_perm132_iff _).mpr fun a b c _ hbc ⟨_, hcb⟩ ↦ by
      simp only [Perm.one_apply] at hcb; exact not_lt_of_gt hbc hcb
  rw [activeSiteCountFor_def, activeSites_perm132_formula h1,
    Finset.card_insert_of_notMem (by simp), Finset.card_map]
  have hsymm1 : (1 : Perm (Fin (m + 2))).symm (Fin.last (m + 1)) = Fin.last (m + 1) := rfl
  have hfilt : ((activeSites PatternPerm.perm132 (deleteMax (1 : Perm (Fin (m + 2))))).filter
      fun j' : Fin (m + 2) ↦ ((1 : Perm (Fin (m + 2))).symm (Fin.last (m + 1))).val ≤ j'.val) =
      {Fin.last (m + 1)} := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_singleton, hsymm1]
    refine ⟨fun ⟨_, hle⟩ ↦ Fin.ext (by
      have := j'.isLt; simp only [Fin.val_last] at hle ⊢; omega), fun h ↦ ?_⟩
    subst h
    refine ⟨?_, le_rfl⟩
    rw [mem_activeSites_perm132_iff h1.deleteMax]
    intro a _
    have hval : (deleteMax (1 : Perm (Fin (m + 2))) a).val = a.val := by
      have hc := castSucc_deleteMax (1 : Perm (Fin (m + 2))) a
      rw [hsymm1] at hc
      have hlt : a.castSucc < Fin.last (m + 1) := Fin.castSucc_lt_last a
      rw [Fin.succAbove_of_castSucc_lt _ a hlt] at hc
      have h1' := congrArg Fin.val hc
      simp only [Fin.val_castSucc] at h1'
      exact h1'
    simp only [Fin.val_last]; omega
  rw [hfilt, Finset.card_singleton]

private lemma westSignature_perm132_insertMax_one_zero :
    westSignature PatternPerm.perm132 (insertMax (1 : Perm (Fin 3)) 0) = [3, 2, 2] := by
  have h1 : (1 : Perm (Fin 3)).AvoidsPattern PatternPerm.perm132 :=
    (avoidsPattern_perm132_iff _).mpr (by decide)
  have h0_av : (insertMax (1 : Perm (Fin 3)) 0).AvoidsPattern PatternPerm.perm132 :=
    (mem_activeSites _ _ _).mp (zero_mem_activeSites_perm132 h1)
  rw [westSignature_succ, deleteMax_insertMax, westSignature_succ]
  have hcount0 : activeSiteCountFor PatternPerm.perm132 (insertMax (1 : Perm (Fin 3)) 0) = 3 := by
    rw [activeSiteCountFor_def, activeSites_perm132_formula h0_av,
      Finset.card_insert_of_notMem (by simp), Finset.card_map,
      insertMax_symm_last, deleteMax_insertMax]
    have hfilt : ((activeSites PatternPerm.perm132 (1 : Perm (Fin 3))).filter
        fun j' : Fin 4 ↦ (0 : Fin 4).val ≤ j'.val) =
        activeSites PatternPerm.perm132 (1 : Perm (Fin 3)) := by
      ext j'; simp
    rw [hfilt, ← activeSiteCountFor_def, activeSiteCountFor_perm132_one_succ 1]
  have hdel1 : deleteMax (1 : Perm (Fin 3)) = (1 : Perm (Fin 2)) := by
    ext x; fin_cases x <;> decide
  rw [hcount0, activeSiteCountFor_perm132_one_succ 1, hdel1]
  have htail : westSignature PatternPerm.perm132 (1 : Perm (Fin 2)) = [2] := by
    rw [westSignature_succ, westSignature_one, activeSiteCountFor_perm132_one_succ 0]
  rw [htail]

private lemma fin4_perm132_deleteMax_eq_one {ω : Perm (Fin 4)}
    (hω : ω.AvoidsPattern PatternPerm.perm132)
    (hw : deleteMax ω = (1 : Perm (Fin 3))) :
    HasSignaturePlateau PatternPerm.perm132 ω ∨ ω = insertMax (1 : Perm (Fin 3)) 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ω.symm (Fin.last 3) = j := ⟨_, rfl⟩
  have hω_eq : ω = insertMax (1 : Perm (Fin 3)) j := by rw [← hw, ← hj, insertMax_deleteMax]
  have hj_av : (insertMax (1 : Perm (Fin 3)) j).AvoidsPattern PatternPerm.perm132 := hω_eq ▸ hω
  rw [avoidsPattern_perm132_iff] at hj_av
  fin_cases j
  · exact Or.inr hω_eq
  · exfalso; exact hj_av 0 1 2 (by decide) (by decide) (by decide)
  · exfalso; exact hj_av 0 2 3 (by decide) (by decide) (by decide)
  · have hω1 : ω = (1 : Perm (Fin 4)) := by
      ext x; rw [hω_eq]; fin_cases x <;> decide
    have hdel4 : deleteMax (1 : Perm (Fin 4)) = (1 : Perm (Fin 3)) := by
      ext x; fin_cases x <;> decide
    refine Or.inl ⟨0, by simp [length_westSignature], ?_, ?_⟩
    · simp only [westSignature_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [hω1, hdel4, activeSiteCountFor_perm132_one_succ 2, activeSiteCountFor_perm132_one_succ 1]
    · simp only [westSignature_succ, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hw, activeSiteCountFor_perm132_one_succ 1]
      exact two_le_activeSiteCountFor_perm132 ((avoidsPattern_perm132_iff _).mpr (by decide))

private lemma symm_last_eq_of_contains_perm123Star_of_deleteMax_avoids {m : ℕ}
    {ω : Perm (Fin (m + 2))} (hnot : ¬ ω.AvoidsMeshPattern MeshPattern.perm123Star)
    (hw_av : (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star) :
    let p := ω.symm (Fin.last (m + 1))
    2 ≤ p.val ∧ ω ⟨p.val - 1, by omega⟩ = ⟨m, by omega⟩ ∧
      (deleteMax ω).symm (Fin.last m) = ⟨p.val - 1, by omega⟩ := by
  let p := ω.symm (Fin.last (m + 1))
  rcases (containsMeshPattern_perm123Star_iff ω).mp (not_not.mp hnot) with
    ⟨a, b, hb, hab, hωab, hadj⟩
  have hor := exists_eq_symm_last_of_adj_triple ω a b hb hab
    fun a' b' hb' hab' ⟨ha', hb_eq, hc'⟩ ↦
      (avoidsMeshPattern_perm123Star_iff (deleteMax ω)).mp hw_av a' b' hb' hab'
        (Fin.lt_def.mpr (by rw [ha', hb_eq]; exact hωab)) (by omega)
  have hcp : (⟨b.val + 1, hb⟩ : Fin (m + 2)) = p := by
    rcases hor with ha_eq | hb_eq | hcp
    · have h1 : (ω p).val = m + 1 := by simp [p]
      have h2 := (ω b).isLt
      have h3 : (ω p).val < (ω b).val := by
        change (ω (ω.symm (Fin.last (m + 1)))).val < (ω b).val
        rw [← ha_eq]; exact hωab
      omega
    · have h1 : (ω p).val = m + 1 := by simp [p]
      have h2 := (ω ⟨b.val + 1, hb⟩).isLt
      have h3 : (ω ⟨b.val + 1, hb⟩).val = (ω p).val + 1 := by
        change (ω ⟨b.val + 1, hb⟩).val = (ω (ω.symm (Fin.last (m + 1)))).val + 1
        rw [← hb_eq]; exact hadj
      omega
    · exact hcp
  have hp_ge2 : 2 ≤ p.val := by
    have : a.val < b.val := hab
    have : b.val + 1 = p.val := congrArg Fin.val hcp
    omega
  have hsec_val : ω ⟨p.val - 1, by omega⟩ = ⟨m, by omega⟩ := by
    have hb_eq : b = ⟨p.val - 1, by omega⟩ := Fin.ext (by
      have : b.val + 1 = p.val := congrArg Fin.val hcp; dsimp; omega)
    have h1 : (ω ⟨b.val + 1, hb⟩).val = m + 1 := by rw [hcp]; simp [p]
    have h2 : (ω ⟨b.val + 1, hb⟩).val = (ω b).val + 1 := hadj
    rw [← hb_eq]
    apply Fin.ext
    dsimp; omega
  refine ⟨hp_ge2, hsec_val, ?_⟩
  apply (deleteMax ω).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.castSucc_injective
  rw [castSucc_deleteMax]
  have hlt : (⟨p.val - 1, by omega⟩ : Fin (m + 1)).castSucc < p := Fin.lt_def.mpr (by dsimp; omega)
  rw [Fin.succAbove_of_castSucc_lt p _ hlt]
  change (Fin.last m).castSucc = ω ⟨p.val - 1, by omega⟩
  rw [hsec_val]; rfl

/-- Complete characterization of `123*` containment among `132`-avoiding permutations:
`ω ∈ Av_n(132)` contains `123*` iff its `132`-signature has a weak plateau `s[i] = s[i+1] ≤ s[i+2]`
or `ω` restricts on its smallest `3` (resp. `4`) elements to `123` (resp. `4123`). -/
theorem not_avoids_perm123Star_iff {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (HasSignaturePlateau PatternPerm.perm132 ω ∨
      (∃ h3 : n = 3, ω = h3 ▸ (1 : Perm (Fin 3))) ∨
      (∃ h4 : 4 ≤ n,
        restrictSmallest 4 h4 ω = insertMax (1 : Perm (Fin 3)) 0)) ↔
    ¬ ω.AvoidsMeshPattern MeshPattern.perm123Star := by
  constructor
  · rintro (hplat | ⟨rfl, rfl⟩ | ⟨h4, htail⟩)
    · exact not_avoids_perm123Star_of_signature_plateau hω hplat
    · exact (fin3_perm132_avoids_perm123Star_iff _ hω).mpr rfl
    · induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk3 : k = 3
        · subst hk3
          rw [restrictSmallest_self] at htail
          subst htail
          intro hav
          have hdel := (deleteMax_avoids_perm132_perm123Star ⟨hω, hav⟩).2
          rw [deleteMax_insertMax] at hdel
          exact (fin3_perm132_avoids_perm123Star_iff _ hω.deleteMax).mpr
            (deleteMax_insertMax _ 0) hdel
        · intro hav
          have hdel := deleteMax_avoids_perm132_perm123Star ⟨hω, hav⟩
          rw [← restrictSmallest_deleteMax (by omega : 4 ≤ k)] at htail
          exact ih hdel.1 (by omega) htail hdel.2
  · intro hnot
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn3 : n < 3
      · have hlt3 : n < MeshPattern.perm123Star.size := by
          rw [MeshPattern.size_perm123Star]; omega
        exact absurd (avoidsMeshPattern_of_lt ω hlt3) hnot
      · by_cases heq3 : n = 3
        · subst heq3
          exact Or.inr (Or.inl ⟨rfl, (fin3_perm132_avoids_perm123Star_iff ω hω).mp hnot⟩)
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
          by_cases hm_base : ∃ hm : m = 0, deleteMax ω = hm ▸ (1 : Perm (Fin 3))
          · obtain ⟨rfl, hw123⟩ := hm_base
            rcases fin4_perm132_deleteMax_eq_one hω hw123 with hplat | h40
            · exact Or.inl hplat
            · exact Or.inr (Or.inr ⟨le_rfl, by simpa [restrictSmallest_self] using h40⟩)
          · by_cases htail : restrictSmallest 4 (by omega) ω = insertMax (1 : Perm (Fin 3)) 0
            · exact Or.inr (Or.inr ⟨by omega, htail⟩)
            · refine Or.inl ?_
              by_contra hno
              have hw_mesh : (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star := by
                by_cases hm0 : m = 0
                · subst hm0
                  by_contra hw_not
                  exact hm_base
                    ⟨rfl, (fin3_perm132_avoids_perm123Star_iff _ hω.deleteMax).mp hw_not⟩
                · by_contra hw_not
                  rcases ih (m + 3) (by omega) hω.deleteMax hw_not with
                    hplat' | ⟨h3', _⟩ | ⟨_, htail'⟩
                  · exact hno (westSignature_deleteMax_plateau ω hplat')
                  · omega
                  · rw [restrictSmallest_deleteMax (by omega)] at htail'
                    exact htail htail'
              obtain ⟨w, hw⟩ : ∃ w, deleteMax ω = w := ⟨_, rfl⟩
              obtain ⟨p, hp⟩ : ∃ p, ω.symm (Fin.last (m + 3)) = p := ⟨_, rfl⟩
              obtain ⟨q, hq⟩ : ∃ q, w.symm (Fin.last (m + 2)) = q := ⟨_, rfl⟩
              have hw_av : w.AvoidsPattern PatternPerm.perm132 := hw ▸ hω.deleteMax
              obtain ⟨hp_ge2, _, hw_max⟩ :=
                symm_last_eq_of_contains_perm123Star_of_deleteMax_avoids hnot hw_mesh
              have hp_ge2' : 2 ≤ p.val := by rw [← hp]; exact hp_ge2
              have hq_val : q.val = p.val - 1 := by
                have h1 := congrArg Fin.val hw_max
                change ((deleteMax ω).symm (Fin.last (m + 2))).val =
                  (ω.symm (Fin.last (m + 2 + 1))).val - 1 at h1
                rw [hw, hq] at h1
                have h2 : (ω.symm (Fin.last (m + 2 + 1))).val = p.val := congrArg Fin.val hp
                omega
              have hcount0 : activeSiteCountFor PatternPerm.perm132 ω =
                  1 + ((activeSites PatternPerm.perm132 w).filter
                    fun j' : Fin (m + 4) ↦ p.val ≤ j'.val).card := by
                rw [activeSiteCountFor_def, activeSites_perm132_formula hω, hw, hp,
                  Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
              have heq_filt : ((activeSites PatternPerm.perm132 w).filter
                  fun j' : Fin (m + 4) ↦ p.val ≤ j'.val) =
                  (activeSites PatternPerm.perm132 w).erase 0 := by
                ext j'
                simp only [Finset.mem_filter, Finset.mem_erase]
                refine ⟨fun ⟨hj', hp_le⟩ ↦ ⟨Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega), hj'⟩,
                  fun ⟨hj'0, hj'⟩ ↦ ⟨hj', ?_⟩⟩
                rw [activeSites_perm132_formula hw_av, hq, Finset.mem_insert,
                  Finset.mem_map] at hj'
                rcases hj' with rfl | ⟨j'', hj'', rfl⟩
                · exact absurd rfl hj'0
                · have hq_le := (Finset.mem_filter.mp hj'').2
                  simp; omega
              rw [heq_filt, Finset.card_erase_of_mem (zero_mem_activeSites_perm132 hw_av),
                ← activeSiteCountFor_def] at hcount0
              have ha1_ge2 := two_le_activeSiteCountFor_perm132 hw_av
              have hcount1 : activeSiteCountFor PatternPerm.perm132 w =
                  1 + ((activeSites PatternPerm.perm132 (deleteMax w)).filter
                    fun j'' : Fin (m + 3) ↦ q.val ≤ j''.val).card := by
                rw [activeSiteCountFor_def, activeSites_perm132_formula hw_av, hq,
                  Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
              have hsub_erase1 : ((activeSites PatternPerm.perm132 (deleteMax w)).filter
                  fun j'' : Fin (m + 3) ↦ q.val ≤ j''.val) ⊆
                  (activeSites PatternPerm.perm132 (deleteMax w)).erase 0 := by
                intro j'' hj''
                rcases Finset.mem_filter.mp hj'' with ⟨hj''_mem, hq_le⟩
                refine Finset.mem_erase.mpr ⟨fun hj''0 ↦ ?_, hj''_mem⟩
                subst hj''0; simp only [Fin.val_zero] at hq_le; omega
              have hle_card1 : ((activeSites PatternPerm.perm132 (deleteMax w)).filter
                  fun j'' : Fin (m + 3) ↦ q.val ≤ j''.val).card ≤
                  activeSiteCountFor PatternPerm.perm132 (deleteMax w) - 1 := by
                have := Finset.card_le_card hsub_erase1
                rw [Finset.card_erase_of_mem (zero_mem_activeSites_perm132 hw_av.deleteMax),
                  ← activeSiteCountFor_def] at this
                exact this
              have ha2_ge2 := two_le_activeSiteCountFor_perm132 hw_av.deleteMax
              refine hno ⟨0, by simp [length_westSignature], ?_, ?_⟩
              · simp [westSignature_succ, hw]; omega
              · simp [westSignature_succ, hw]; omega

private lemma restrictSmallest_avoids_perm132_perm123Star {n k : ℕ} (hk : k ≤ n)
    {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132 ∧ ω.AvoidsMeshPattern MeshPattern.perm123Star) :
    (restrictSmallest k hk ω).AvoidsPattern PatternPerm.perm132 ∧
      (restrictSmallest k hk ω).AvoidsMeshPattern MeshPattern.perm123Star := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa only [restrictSmallest_self] using hω
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; simpa only [restrictSmallest_self] using hω
    · rw [← restrictSmallest_deleteMax (by omega)]
      exact ih (by omega) (deleteMax_avoids_perm132_perm123Star hω)

private lemma eq_one_of_activeSiteCountFor_perm132_eq_two {w : Perm (Fin 3)}
    (hw : w.AvoidsPattern PatternPerm.perm132)
    (hc3 : activeSiteCountFor PatternPerm.perm132 w = 2)
    (hc2 : activeSiteCountFor PatternPerm.perm132 (deleteMax w) = 2) :
    w = (1 : Perm (Fin 3)) := by
  rw [avoidsPattern_perm132_iff] at hw
  rw [Equiv.ext_iff]
  revert w hc3 hc2
  decide

/-- If `ω : Perm (Fin n)` avoids `132` and satisfies
`|Ac_{i+1}(ω; 132)| = |Ac_{i+2}(ω; 132)| ≤ |Ac_{i+3}(ω; 132)|` for some `i + 2 < n`, then `ω`
does not avoid `123*`. -/
theorem not_avoids_perm123Star_of_activeSitesAt_plateau {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132)
    (hplat : ∃ (i : ℕ) (hi : i + 2 < n),
      (activeSitesAt PatternPerm.perm132 ω ⟨i, by omega⟩).card =
        (activeSitesAt PatternPerm.perm132 ω ⟨i + 1, by omega⟩).card ∧
      (activeSitesAt PatternPerm.perm132 ω ⟨i + 1, by omega⟩).card ≤
        (activeSitesAt PatternPerm.perm132 ω ⟨i + 2, hi⟩).card) :
    ¬ ω.AvoidsMeshPattern MeshPattern.perm123Star := by
  rcases hplat with ⟨i, hi, heq, hle⟩
  by_cases hlt : i + 2 < n - 1
  · refine not_avoids_perm123Star_of_signature_plateau hω
      ⟨i, by simp only [length_westSignature]; exact hlt, ?_, ?_⟩
    · rw [getElem_westSignature, getElem_westSignature]; exact heq
    · rw [getElem_westSignature, getElem_westSignature]; exact hle
  · have h3 : 3 ≤ n := by omega
    obtain rfl : i = n - 3 := by omega
    obtain ⟨ht0, ht1, ht2⟩ :=
      card_activeSitesAt_tail_three (π := PatternPerm.perm132) (by decide) h3 ω
    rw [ht0, ht1] at heq
    rw [ht1, ht2] at hle
    set w3 := restrictSmallest 3 h3 ω
    have hw3_av : w3.AvoidsPattern PatternPerm.perm132 := hω.restrictSmallest h3
    have hge2 : 2 ≤ activeSiteCountFor PatternPerm.perm132 (deleteMax w3) :=
      two_le_activeSiteCountFor_perm132 hw3_av.deleteMax
    have hw3_eq : w3 = (1 : Perm (Fin 3)) :=
      eq_one_of_activeSiteCountFor_perm132_eq_two hw3_av (by omega) (by omega)
    intro hav
    have hw3_mesh := (restrictSmallest_avoids_perm132_perm123Star h3 ⟨hω, hav⟩).2
    exact (fin3_perm132_avoids_perm123Star_iff w3 hw3_av).mpr hw3_eq hw3_mesh

/-- If `ω : Perm (Fin n)` avoids `132` and does not avoid `123*`, then there exists `i` with
`i + 2 < n` such that `|Ac_{i+1}(ω; 132)| = |Ac_{i+2}(ω; 132)| ≤ |Ac_{i+3}(ω; 132)|`. -/
theorem exists_activeSitesAt_plateau_of_not_avoids_perm123Star {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132)
    (hnot : ¬ ω.AvoidsMeshPattern MeshPattern.perm123Star) :
    ∃ (i : ℕ) (hi : i + 2 < n),
      (activeSitesAt PatternPerm.perm132 ω ⟨i, by omega⟩).card =
        (activeSitesAt PatternPerm.perm132 ω ⟨i + 1, by omega⟩).card ∧
      (activeSitesAt PatternPerm.perm132 ω ⟨i + 1, by omega⟩).card ≤
        (activeSitesAt PatternPerm.perm132 ω ⟨i + 2, hi⟩).card := by
  have h_suff : ∀ h3 : 3 ≤ n, restrictSmallest 3 h3 ω = (1 : Perm (Fin 3)) →
      ∃ (i : ℕ) (hi : i + 2 < n),
        (activeSitesAt PatternPerm.perm132 ω ⟨i, by omega⟩).card =
          (activeSitesAt PatternPerm.perm132 ω ⟨i + 1, by omega⟩).card ∧
        (activeSitesAt PatternPerm.perm132 ω ⟨i + 1, by omega⟩).card ≤
          (activeSitesAt PatternPerm.perm132 ω ⟨i + 2, hi⟩).card := by
    intro h3 hw3
    obtain ⟨ht0, ht1, ht2⟩ :=
      card_activeSitesAt_tail_three (π := PatternPerm.perm132) (by decide) h3 ω
    have hc2 : activeSiteCountFor PatternPerm.perm132 (deleteMax (1 : Perm (Fin 3))) = 2 := by
      decide
    refine ⟨n - 3, by omega, ?_, ?_⟩
    · rw [ht0, ht1, hw3, activeSiteCountFor_perm132_one_succ 1, hc2]
    · rw [ht1, ht2, hw3, hc2]
  rcases (not_avoids_perm123Star_iff hω).mpr hnot with hplat | ⟨rfl, rfl⟩ | ⟨h4, htail⟩
  · rcases hplat with ⟨i, hi, heq, hle⟩
    have hi_lt : i + 2 < n := by simp only [length_westSignature] at hi; omega
    refine ⟨i, hi_lt, ?_, ?_⟩
    · rwa [getElem_westSignature, getElem_westSignature] at heq
    · rwa [getElem_westSignature, getElem_westSignature] at hle
  · exact h_suff le_rfl (restrictSmallest_self (1 : Perm (Fin 3)))
  · refine h_suff (by omega) ?_
    rw [restrictSmallest_pred_eq_deleteMax_restrictSmallest h4 ω, htail, deleteMax_insertMax]

/-- A `132`-avoiding permutation `ω : Perm (Fin n)` has a weak plateau
`|Ac_{i+1}(ω; 132)| = |Ac_{i+2}(ω; 132)| ≤ |Ac_{i+3}(ω; 132)|` (`i + 2 < n`) if and only if `ω`
does not avoid `123*`. -/
theorem exists_activeSitesAt_plateau_iff_not_avoids_perm123Star {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (∃ (i : ℕ) (hi : i + 2 < n),
      (activeSitesAt PatternPerm.perm132 ω ⟨i, by omega⟩).card =
        (activeSitesAt PatternPerm.perm132 ω ⟨i + 1, by omega⟩).card ∧
      (activeSitesAt PatternPerm.perm132 ω ⟨i + 1, by omega⟩).card ≤
        (activeSitesAt PatternPerm.perm132 ω ⟨i + 2, hi⟩).card) ↔
    ¬ ω.AvoidsMeshPattern MeshPattern.perm123Star :=
  ⟨not_avoids_perm123Star_of_activeSitesAt_plateau hω,
    exists_activeSitesAt_plateau_of_not_avoids_perm123Star hω⟩

/-- A `132`-avoiding permutation `ω : Perm (Fin n)` has a weak plateau
`s[i] = s[i + 1] ≤ s[i + 2]` in its length-`n` signature `s = fullWestSignature perm132 ω` if
and only if `ω` does not avoid `123*`. -/
theorem exists_fullWestSignature_plateau_iff_not_avoids_perm123Star {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm132) :
    (∃ (i : ℕ) (hi : i + 2 < (fullWestSignature PatternPerm.perm132 ω).length),
      (fullWestSignature PatternPerm.perm132 ω)[i] =
        (fullWestSignature PatternPerm.perm132 ω)[i + 1] ∧
      (fullWestSignature PatternPerm.perm132 ω)[i + 1] ≤
        (fullWestSignature PatternPerm.perm132 ω)[i + 2]) ↔
    ¬ ω.AvoidsMeshPattern MeshPattern.perm123Star := by
  rw [← exists_activeSitesAt_plateau_iff_not_avoids_perm123Star hω]
  constructor
  · rintro ⟨i, hi, heq, hle⟩
    have hi' : i + 2 < n := by simpa only [length_fullWestSignature] using hi
    refine ⟨i, hi', ?_, ?_⟩
    · simpa only [getElem_fullWestSignature] using heq
    · simpa only [getElem_fullWestSignature] using hle
  · rintro ⟨i, hi, heq, hle⟩
    refine ⟨i, by simpa only [length_fullWestSignature] using hi, ?_, ?_⟩
    · simpa only [getElem_fullWestSignature] using heq
    · simpa only [getElem_fullWestSignature] using hle

end Perm132And123Star

section WestBijectionRestriction

/-- Under `westBijection n`, a `123`-avoiding permutation avoids `132*` if and only if its image
avoids `123*`. -/
theorem westBijection_avoidsMeshPattern_perm123Star_iff (n : ℕ)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm123}) :
    (westBijection n x).1.AvoidsMeshPattern MeshPattern.perm123Star ↔
      x.1.AvoidsMeshPattern MeshPattern.perm132Star := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine not_iff_not.mp ?_
    have hsig : fullWestSignature PatternPerm.perm132 (westBijection n x).1 =
        fullWestSignature PatternPerm.perm123 x.1 := by
      rw [fullWestSignature_eq_westSignature_append_two (by decide) hn,
        fullWestSignature_eq_westSignature_append_two (by decide) hn,
        westSignature_westBijection]
    rw [← exists_fullWestSignature_plateau_iff_not_avoids_perm123Star (westBijection n x).2,
      ← exists_fullWestSignature_plateau_iff_not_avoids_perm132Star x.2]
    simp only [hsig]

/-- Restriction of West's bijection to an explicit equivalence between `Av_n(123, 132*)` and
`Av_n(132, 123*)`. -/
def westBijectionRestrict132Star (n : ℕ) :
    {ω : Perm (Fin n) //
      ω.AvoidsPattern PatternPerm.perm123 ∧ ω.AvoidsMeshPattern MeshPattern.perm132Star} ≃
    {ω : Perm (Fin n) //
      ω.AvoidsPattern PatternPerm.perm132 ∧ ω.AvoidsMeshPattern MeshPattern.perm123Star} where
  toFun x :=
    ⟨(westBijection n ⟨x.1, x.2.1⟩).1,
      (westBijection n ⟨x.1, x.2.1⟩).2,
      (westBijection_avoidsMeshPattern_perm123Star_iff n ⟨x.1, x.2.1⟩).mpr x.2.2⟩
  invFun y :=
    ⟨((westBijection n).symm ⟨y.1, y.2.1⟩).1,
      ((westBijection n).symm ⟨y.1, y.2.1⟩).2,
      by
        have h := (westBijection_avoidsMeshPattern_perm123Star_iff n
          ((westBijection n).symm ⟨y.1, y.2.1⟩)).mp
        rw [(westBijection n).apply_symm_apply] at h
        exact h y.2.2⟩
  left_inv x := by
    have h := congrArg Subtype.val ((westBijection n).symm_apply_apply ⟨x.1, x.2.1⟩)
    exact Subtype.ext h
  right_inv y := by
    have h := congrArg Subtype.val ((westBijection n).apply_symm_apply ⟨y.1, y.2.1⟩)
    exact Subtype.ext h

/-- Equal cardinality of `Av_n(123, 132*)` and `Av_n(132, 123*)` for every `n : ℕ`. -/
theorem card_avoids_perm123_perm132Star_eq_card_avoids_perm132_perm123Star (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm123 ∧ ω.AvoidsMeshPattern MeshPattern.perm132Star).card =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm132 ∧
          ω.AvoidsMeshPattern MeshPattern.perm123Star).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (westBijectionRestrict132Star n)

end WestBijectionRestriction

end Papers.arxiv_2308_09344
