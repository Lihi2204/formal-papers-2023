module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Bao, Giulio Cerbai, Yunseo
   Choi, Katelyn Gan, Owen Zhang, "On a conjecture on pattern-avoiding machines",
   arXiv:2308.09344 (v2), https://arxiv.org/abs/2308.09344. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.MeshPattern
public import PaperLib.Combinatorics.PermutationPattern.WestBijection
import Mathlib.Data.Fin.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# West Signature Characterization of `Av_n(123, 132*)`

Formalizes the active-site and West signature characterization of `132*` containment among
`123`-avoiding permutations under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.09344».activeSitesAt` and `Papers.«arxiv-2308.09344».fullWestSignature`:
  the active-site sets `Ac_{j+1}(ω; π)` on `restrictSmallest (n - j) _ ω` and the length-`n`
  signature word `(|Ac_1(ω; π)|, ..., |Ac_n(ω; π)|)`.
- `Papers.«arxiv-2308.09344».fullWestSignature_eq_westSignature_append_two`: appends the terminal
  active-site count `2` on `Fin 1` to `westSignature π ω`.
- `Papers.«arxiv-2308.09344».deleteMax_avoids_perm123_perm132Star`: deleting the maximum preserves
  avoidance of `123` and `132*`.
- `Papers.«arxiv-2308.09344».signature_char_perm123`: characterization of the entry preceding the
  first inactive site of a non-decreasing `123`-avoiding permutation.
- `Papers.«arxiv-2308.09344».not_avoids_perm132Star_of_activeSitesAt_plateau`,
  `Papers.«arxiv-2308.09344».exists_activeSitesAt_plateau_of_not_avoids_perm132Star`,
  `Papers.«arxiv-2308.09344».exists_activeSitesAt_plateau_iff_not_avoids_perm132Star`, and
  `Papers.«arxiv-2308.09344».exists_fullWestSignature_plateau_iff_not_avoids_perm132Star`:
  weak-plateau characterization of `132*` containment among `123`-avoiding permutations.

## Source correspondence

Corresponds to Christopher Bao, Giulio Cerbai, Yunseo Choi, Katelyn Gan, and Owen Zhang,
*On a conjecture on pattern-avoiding machines*, `arXiv:2308.09344v2`
(`paper_single_file.tex`):
- Subsection 2.1 (`\label{west_bij}`): `activeSitesAt`, `fullWestSignature`, and
  `fullWestSignature_eq_westSignature_append_two` (note that `paper_single_file.tex:376` prints
  `n - 1` as the final index in the display formula while lines 378, 507, 511, 519, 543, 554, 558,
  and 567 use length `n` down to `\mathrm{small}_1(x)`).
- Lemma 3.8 (`\label{induct}`): `deleteMax_avoids_perm123_perm132Star`.
- Lemma 3.9 (`\label{signature_char}`): `signature_char_perm123`.
- Proposition 3.10 (`\label{necessary}`): `not_avoids_perm132Star_of_activeSitesAt_plateau` and
  `not_avoids_perm132Star_of_signature_plateau`.
- Proposition 3.11 (`\label{sufficient2}`):
  `exists_activeSitesAt_plateau_of_not_avoids_perm132Star`.
- Theorem 3.12 (`\label{thm1}`): `exists_activeSitesAt_plateau_iff_not_avoids_perm132Star`,
  `exists_fullWestSignature_plateau_iff_not_avoids_perm132Star`, and `not_avoids_perm132Star_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09344

open Equiv (Perm)
open Equiv.Perm PatternPerm

section Helpers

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

private lemma eq_revPerm_of_strictAnti {n : ℕ} {ω : Perm (Fin n)} (hanti : StrictAnti ω) :
    ω = Fin.revPerm := by
  have hmono : StrictMono (fun x : Fin n ↦ ω (Fin.revPerm x)) := fun a b hab ↦
    hanti (Fin.rev_lt_rev.mpr hab)
  ext x
  have hx : ω (Fin.revPerm (Fin.revPerm x)) = Fin.revPerm x :=
    congrFun hmono.eq_id (Fin.revPerm x)
  exact congrArg Fin.val (by simpa only [Fin.revPerm_apply, Fin.rev_rev] using hx)

/-- If `ω : Perm (Fin (n + 1))` avoids `123` and `ω ≠ Fin.revPerm`, then its active-site count
with respect to `123` is at most `n + 1`. -/
theorem activeSiteCountFor_perm123_le_of_ne_revPerm {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) (hne : ω ≠ Fin.revPerm) :
    activeSiteCountFor PatternPerm.perm123 ω ≤ n + 1 := by
  by_contra! hgt
  have hle := activeSiteCountFor_le PatternPerm.perm123 ω
  have heq : activeSiteCountFor PatternPerm.perm123 ω = n + 2 := by omega
  have hsites : activeSites PatternPerm.perm123 ω = Finset.univ := by
    rw [activeSites_perm123_eq_filter_lt hω, heq]
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact iff_true_intro j.isLt
  refine hne (eq_revPerm_of_strictAnti fun a b hab ↦ ?_)
  have hb_mem : Fin.last (n + 1) ∈ activeSites PatternPerm.perm123 ω := by
    rw [hsites]; exact Finset.mem_univ _
  exact (mem_activeSites_perm123_iff_strictAntiOn hω (Fin.last (n + 1))).mp hb_mem a b hab b.isLt

/-- When `ω : Perm (Fin (n + 1))` avoids `123` and `ω 0 ≠ Fin.last n`, the entry immediately
preceding the first inactive site for `123` is `Fin.last n`. -/
theorem apply_activeSiteCountFor_perm123_sub_one_of_apply_zero_ne_last {n : ℕ}
    {ω : Perm (Fin (n + 1))} (hω : ω.AvoidsPattern PatternPerm.perm123) (h0 : ω 0 ≠ Fin.last n) :
    let k := activeSiteCountFor PatternPerm.perm123 ω
    ∃ hk : k - 1 < n + 1, ω ⟨k - 1, hk⟩ = Fin.last n := by
  have hk_eq := activeSiteCountFor_perm123_of_apply_zero_ne_last hω h0
  refine ⟨by omega, ?_⟩
  have hidx : (⟨activeSiteCountFor PatternPerm.perm123 ω - 1, by omega⟩ : Fin (n + 1)) =
      ω.symm (Fin.last n) := Fin.ext (by dsimp; omega)
  rw [hidx, Equiv.apply_symm_apply]

end Helpers

section Perm123And132Star

/-- Deleting the maximum preserves avoidance of `123` and `132*`. -/
theorem deleteMax_avoids_perm123_perm132Star {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123 ∧ ω.AvoidsMeshPattern MeshPattern.perm132Star) :
    (deleteMax ω).AvoidsPattern PatternPerm.perm123 ∧
      (deleteMax ω).AvoidsMeshPattern MeshPattern.perm132Star := by
  refine ⟨hω.1.deleteMax, ?_⟩
  rw [avoidsMeshPattern_perm132Star_iff]
  intro i j hj hij hlt hadj
  let m := ω.symm (Fin.last n)
  by_cases hmj : m.val = j.val + 1
  · have hj_lt_m : j.castSucc < m := Fin.lt_def.mpr (by dsimp; omega)
    have hjm : m.succAbove j < m := by
      rw [Fin.succAbove_of_castSucc_lt m j hj_lt_m]; exact hj_lt_m
    have hij' : m.succAbove i < m.succAbove j := Fin.succAbove_lt_succAbove_iff.mpr hij
    have hval_ij : ω (m.succAbove i) < ω (m.succAbove j) := by
      change ω ((ω.symm (Fin.last n)).succAbove i) < ω ((ω.symm (Fin.last n)).succAbove j)
      rw [← castSucc_deleteMax, ← castSucc_deleteMax, Fin.castSucc_lt_castSucc_iff]
      exact hlt.trans (Fin.lt_def.mpr (by omega))
    have hval_jm : ω (m.succAbove j) < ω m := by
      change ω ((ω.symm (Fin.last n)).succAbove j) < ω m
      rw [← castSucc_deleteMax, Equiv.apply_symm_apply]
      exact Fin.castSucc_lt_last _
    exact (avoidsPattern_perm123_iff ω).mp hω.1 (m.succAbove i) (m.succAbove j) m hij' hjm
      ⟨hval_ij, hval_jm⟩
  · have hadj_pos := val_succAbove_succ_eq_add_one m j hj hmj
    have hjp1 : (m.succAbove j).val + 1 < n + 1 := hadj_pos ▸ (m.succAbove ⟨j.val + 1, hj⟩).isLt
    have heq_idx : (⟨(m.succAbove j).val + 1, hjp1⟩ : Fin (n + 1)) =
        m.succAbove ⟨j.val + 1, hj⟩ := Fin.ext hadj_pos.symm
    have hval_ik : ω (m.succAbove i) < ω ⟨(m.succAbove j).val + 1, hjp1⟩ := by
      rw [heq_idx]
      change ω ((ω.symm (Fin.last n)).succAbove i) <
        ω ((ω.symm (Fin.last n)).succAbove ⟨j.val + 1, hj⟩)
      rw [← castSucc_deleteMax, ← castSucc_deleteMax, Fin.castSucc_lt_castSucc_iff]
      exact hlt
    have hval_jk : (ω (m.succAbove j)).val = (ω ⟨(m.succAbove j).val + 1, hjp1⟩).val + 1 := by
      rw [heq_idx]
      have h1 : (ω (m.succAbove j)).val = (deleteMax ω j).val :=
        congrArg Fin.val (castSucc_deleteMax ω j).symm
      have h2 : (ω (m.succAbove ⟨j.val + 1, hj⟩)).val = (deleteMax ω ⟨j.val + 1, hj⟩).val :=
        congrArg Fin.val (castSucc_deleteMax ω ⟨j.val + 1, hj⟩).symm
      omega
    exact (avoidsMeshPattern_perm132Star_iff ω).mp hω.2 (m.succAbove i) (m.succAbove j) hjp1
      (Fin.succAbove_lt_succAbove_iff.mpr hij) hval_ik hval_jk

/-- Characterization of the entry preceding the first inactive site of a non-decreasing
`123`-avoiding permutation `ω : Perm (Fin (n + 1))`. -/
theorem signature_char_perm123 {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm123) (hne : ω ≠ Fin.revPerm) :
    let k := activeSiteCountFor PatternPerm.perm123 ω
    ∃ (hk1 : 1 ≤ k) (hkn : k ≤ n + 1)
      (hset : ((Finset.univ.filter fun i : Fin (n + 1) ↦ (ω i).val + i.val ≠ n).image
        fun i ↦ (ω i).val).Nonempty),
      (ω ⟨k - 1, by omega⟩).val =
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ (ω i).val + i.val ≠ n).image
          fun i ↦ (ω i).val).max' hset := by
  induction n with
  | zero =>
    exact absurd (Equiv.ext fun x ↦ Fin.ext (by
      have := x.isLt; have := (Fin.revPerm x).isLt; omega)) hne
  | succ m ih =>
    have hk2 := two_le_activeSiteCountFor_perm123 hω
    have hkn := activeSiteCountFor_perm123_le_of_ne_revPerm hω hne
    by_cases h0 : ω 0 = Fin.last (m + 1)
    · have hp0 : ω.symm (Fin.last (m + 1)) = 0 := (Equiv.symm_apply_eq ω).mpr h0.symm
      have hw_ne : deleteMax ω ≠ Fin.revPerm := by
        intro hw_eq
        refine hne ?_
        calc ω = insertMax (deleteMax ω) (ω.symm (Fin.last (m + 1))) :=
              (insertMax_deleteMax ω).symm
          _ = insertMax (Fin.revPerm (n := m + 1)) 0 := by rw [hw_eq, hp0]
          _ = Fin.revPerm := by
              ext x; refine Fin.cases ?_ (fun i ↦ ?_) x
              · simp
              · rw [← Fin.succAbove_zero, insertMax_apply_succAbove]
                simp [Fin.rev]
      obtain ⟨hk1', hkn', hset', hmax'⟩ := ih hω.deleteMax hw_ne
      have hk_eq := activeSiteCountFor_perm123_of_apply_zero_eq_last hω h0
      let k' := activeSiteCountFor PatternPerm.perm123 (deleteMax ω)
      have himg_eq :
          ((Finset.univ.filter fun i : Fin (m + 2) ↦ (ω i).val + i.val ≠ m + 1).image
            fun i ↦ (ω i).val) =
          ((Finset.univ.filter fun i : Fin (m + 1) ↦ (deleteMax ω i).val + i.val ≠ m).image
            fun i ↦ (deleteMax ω i).val) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hne_sum, rfl⟩
          cases i using Fin.cases with
          | zero => rw [h0] at hne_sum; simp at hne_sum
          | succ a =>
            have hval : (ω a.succ).val = (deleteMax ω a).val := by
              have hc := castSucc_deleteMax ω a
              rw [hp0, Fin.succAbove_zero] at hc
              exact congrArg Fin.val hc.symm
            refine ⟨a, ?_, hval.symm⟩
            rw [hval, Fin.val_succ] at hne_sum
            omega
        · rintro ⟨a, hne_sum, rfl⟩
          have hval : (ω a.succ).val = (deleteMax ω a).val := by
            have hc := castSucc_deleteMax ω a
            rw [hp0, Fin.succAbove_zero] at hc
            exact congrArg Fin.val hc.symm
          refine ⟨a.succ, ?_, hval⟩
          rw [hval, Fin.val_succ]
          omega
      have hset :
          ((Finset.univ.filter fun i : Fin (m + 2) ↦ (ω i).val + i.val ≠ m + 1).image
            fun i ↦ (ω i).val).Nonempty := himg_eq ▸ hset'
      refine ⟨by omega, hkn, hset, ?_⟩
      have hidx : (⟨activeSiteCountFor PatternPerm.perm123 ω - 1, by omega⟩ : Fin (m + 2)) =
          (⟨k' - 1, by omega⟩ : Fin (m + 1)).succ := Fin.ext (by dsimp [k']; omega)
      have hval : (ω ⟨activeSiteCountFor PatternPerm.perm123 ω - 1, by omega⟩).val =
          (deleteMax ω ⟨k' - 1, by omega⟩).val := by
        rw [hidx]
        have hc := castSucc_deleteMax ω ⟨k' - 1, by omega⟩
        rw [hp0, Fin.succAbove_zero] at hc
        exact congrArg Fin.val hc.symm
      rw [hval, hmax']
      congr 1
      exact himg_eq.symm
    · obtain ⟨hk_lt, hlast⟩ := apply_activeSiteCountFor_perm123_sub_one_of_apply_zero_ne_last hω h0
      let p := ω.symm (Fin.last (m + 1))
      have hp_ne : p ≠ 0 := fun hp ↦ h0 (by rw [← hp]; simp [p])
      have hp_pos : 0 < p.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hp_ne)
      have hmem_last : m + 1 ∈
          (Finset.univ.filter fun i : Fin (m + 2) ↦ (ω i).val + i.val ≠ m + 1).image
            fun i ↦ (ω i).val := by
        refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : (ω p).val = m + 1 := by simp [p]
          omega
        · simp [p]
      refine ⟨by omega, hkn, ⟨m + 1, hmem_last⟩, ?_⟩
      have hval_lhs : (ω ⟨activeSiteCountFor PatternPerm.perm123 ω - 1, by omega⟩).val = m + 1 := by
        rw [hlast]; simp
      rw [hval_lhs]
      refine le_antisymm (Finset.le_max' _ _ hmem_last) ?_
      refine Finset.max'_le _ _ _ fun v hv ↦ ?_
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have := (ω i).isLt
      omega

/-- The set `Ac_{j + 1}(ω; π)` of active insertion sites of `restrictSmallest (n - j) _ ω`
with respect to pattern `π` (`j : Fin n`). -/
def activeSitesAt (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) (j : Fin n) :
    Finset (Fin (n - j.val + 1)) :=
  activeSites π (restrictSmallest (n - j.val) (by omega) ω)

/-- Unfolded definition of `activeSitesAt`. -/
theorem activeSitesAt_def (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) (j : Fin n) :
    activeSitesAt π ω j = activeSites π (restrictSmallest (n - j.val) (by omega) ω) := rfl

/-- The cardinality of `activeSitesAt π ω j` equals `activeSiteCountFor` on
`restrictSmallest (n - j.val) _ ω`. -/
theorem card_activeSitesAt (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) (j : Fin n) :
    (activeSitesAt π ω j).card =
      activeSiteCountFor π (restrictSmallest (n - j.val) (by omega) ω) := rfl

/-- The length-`n` West generating-tree signature word `(|Ac_1(ω; π)|, ..., |Ac_n(ω; π)|)` of
`ω : Perm (Fin n)` with respect to pattern `π`. -/
def fullWestSignature (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : List ℕ :=
  List.ofFn fun j : Fin n ↦ (activeSitesAt π ω j).card

/-- Unfolded definition of `fullWestSignature`. -/
theorem fullWestSignature_def (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    fullWestSignature π ω = List.ofFn fun j : Fin n ↦ (activeSitesAt π ω j).card := rfl

/-- The length of `fullWestSignature π ω` for `ω : Perm (Fin n)` is `n`. -/
@[simp, grind =] theorem length_fullWestSignature (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    (fullWestSignature π ω).length = n := List.length_ofFn

/-- Indexing into `fullWestSignature π ω` yields `(activeSitesAt π ω ⟨i, _⟩).card`. -/
@[simp, grind =] theorem getElem_fullWestSignature (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n))
    (i : ℕ) (hi : i < (fullWestSignature π ω).length) :
    (fullWestSignature π ω)[i]'hi =
      (activeSitesAt π ω ⟨i, by simpa only [length_fullWestSignature] using hi⟩).card := by
  simp [fullWestSignature]

private lemma activeSiteCountFor_restrictSmallest_congr (π : PatternPerm) {n k₁ k₂ : ℕ}
    (hk : k₁ = k₂) (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n) (ω : Perm (Fin n)) :
    activeSiteCountFor π (restrictSmallest k₁ h₁ ω) =
      activeSiteCountFor π (restrictSmallest k₂ h₂ ω) := by
  subst hk; rfl

/-- Restricting `ω : Perm (Fin n)` to its `k` smallest elements agrees with deleting the maximum
of `restrictSmallest (k + 1) hk ω`. -/
theorem restrictSmallest_pred_eq_deleteMax_restrictSmallest {n k : ℕ} (hk : k + 1 ≤ n)
    (ω : Perm (Fin n)) :
    restrictSmallest k (by omega) ω = deleteMax (restrictSmallest (k + 1) hk ω) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k + 1 = m + 1
    · obtain rfl : k = m := by omega
      rw [restrictSmallest_self, restrictSmallest_succ_self]
    · rw [← restrictSmallest_deleteMax (by omega : k ≤ m),
        ← restrictSmallest_deleteMax (by omega : k + 1 ≤ m)]
      exact ih (by omega) (deleteMax ω)

/-- On the last three indices `n - 3, n - 2, n - 1` (`3 ≤ n`), the `activeSitesAt` cardinalities
equal the active-site counts of `restrictSmallest 3 h3 ω`, `deleteMax (restrictSmallest 3 h3 ω)`,
and `2` (for any pattern `π` with `2 < π.size`). -/
theorem card_activeSitesAt_tail_three {π : PatternPerm} (hπ : 2 < π.size) {n : ℕ} (h3 : 3 ≤ n)
    (ω : Perm (Fin n)) :
    (activeSitesAt π ω ⟨n - 3, by omega⟩).card =
        activeSiteCountFor π (restrictSmallest 3 h3 ω) ∧
      (activeSitesAt π ω ⟨n - 3 + 1, by omega⟩).card =
        activeSiteCountFor π (deleteMax (restrictSmallest 3 h3 ω)) ∧
      (activeSitesAt π ω ⟨n - 3 + 2, by omega⟩).card = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_activeSitesAt]
    exact activeSiteCountFor_restrictSmallest_congr π (by dsimp; omega) _ h3 ω
  · rw [card_activeSitesAt,
      activeSiteCountFor_restrictSmallest_congr π (by dsimp; omega) _ (by omega : 2 ≤ n) ω,
      restrictSmallest_pred_eq_deleteMax_restrictSmallest h3 ω]
  · rw [card_activeSitesAt,
      activeSiteCountFor_restrictSmallest_congr π (by dsimp; omega) _ (by omega : 1 ≤ n) ω]
    exact activeSiteCountFor_fin1 π _ hπ

/-- Indexing into `westSignature π ω` at `i < n - 1` yields `(activeSitesAt π ω ⟨i, _⟩).card`. -/
theorem getElem_westSignature (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n))
    (i : ℕ) (hi : i < (westSignature π ω).length) :
    (westSignature π ω)[i]'hi =
      (activeSitesAt π ω ⟨i, by simp only [length_westSignature] at hi; omega⟩).card := by
  induction n generalizing i with
  | zero => simp only [length_westSignature] at hi; omega
  | succ m ih =>
    cases m with
    | zero => simp only [length_westSignature] at hi; omega
    | succ k =>
      cases i with
      | zero =>
        simp only [westSignature_succ, List.getElem_cons_zero, card_activeSitesAt,
          Nat.sub_zero, restrictSmallest_self]
      | succ i' =>
        have hi' : i' < (westSignature π (deleteMax ω)).length := by
          simp only [length_westSignature] at hi ⊢; omega
        calc (westSignature π ω)[i' + 1]'hi
            = (westSignature π (deleteMax ω))[i']'hi' := by
              simp only [westSignature_succ, List.getElem_cons_succ]
          _ = (activeSitesAt π (deleteMax ω)
                ⟨i', by simp only [length_westSignature] at hi'; omega⟩).card :=
              ih (deleteMax ω) i' hi'
          _ = (activeSitesAt π ω
                ⟨i' + 1, by simp only [length_westSignature] at hi; omega⟩).card := by
              simp only [card_activeSitesAt]
              rw [restrictSmallest_deleteMax (by omega : k + 1 - i' ≤ k + 1)]
              exact activeSiteCountFor_restrictSmallest_congr π (by omega) _ _ ω

/-- For any pattern `π` of length at least `3` and nonempty `n`, `fullWestSignature π ω` equals
`westSignature π ω` followed by the final active-site count `2` on `Fin 1`. -/
theorem fullWestSignature_eq_westSignature_append_two {π : PatternPerm} (hπ : 2 < π.size)
    {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n)) :
    fullWestSignature π ω = westSignature π ω ++ [2] := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_fullWestSignature]
  have hi_lt : i < n := by simpa only [length_fullWestSignature] using hi₁
  by_cases hlt : i < (westSignature π ω).length
  · rw [List.getElem_append_left hlt, getElem_westSignature]
  · have hi_eq : i = n - 1 := by simp only [length_westSignature] at hlt; omega
    have hlen : (westSignature π ω).length = n - 1 := length_westSignature π ω
    rw [List.getElem_append_right (by omega)]
    have hidx : i - (westSignature π ω).length = 0 := by omega
    simp only [hidx, List.getElem_cons_zero, card_activeSitesAt]
    rw [activeSiteCountFor_restrictSmallest_congr π (show n - i = 1 by omega) _ (by omega) ω]
    exact activeSiteCountFor_fin1 π _ hπ

/-- `ω` has a weak plateau `s[i] = s[i + 1] ≤ s[i + 2]` in its West generating-tree signature
for pattern `π`. -/
def HasSignaturePlateau (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) : Prop :=
  ∃ (i : ℕ) (hi : i + 2 < (westSignature π ω).length),
    (westSignature π ω)[i] = (westSignature π ω)[i + 1] ∧
    (westSignature π ω)[i + 1] ≤ (westSignature π ω)[i + 2]

/-- Unfolded characterization of `HasSignaturePlateau`. -/
theorem hasSignaturePlateau_def (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    HasSignaturePlateau π ω ↔
      ∃ (i : ℕ) (hi : i + 2 < (westSignature π ω).length),
        (westSignature π ω)[i] = (westSignature π ω)[i + 1] ∧
        (westSignature π ω)[i + 1] ≤ (westSignature π ω)[i + 2] := Iff.rfl

/-- Equivalence characterization of `HasSignaturePlateau`. -/
@[simp, grind =] theorem hasSignaturePlateau_iff (π : PatternPerm) {n : ℕ} (ω : Perm (Fin n)) :
    HasSignaturePlateau π ω ↔
      ∃ (i : ℕ) (hi : i + 2 < (westSignature π ω).length),
        (westSignature π ω)[i] = (westSignature π ω)[i + 1] ∧
        (westSignature π ω)[i + 1] ≤ (westSignature π ω)[i + 2] := Iff.rfl

private lemma getElem_westSignature_succ (π : PatternPerm) {n : ℕ} (ω : Perm (Fin (n + 2)))
    (i : ℕ) (hi : i < (westSignature π (deleteMax ω)).length) :
    (westSignature π ω)[i + 1]'(by simp only [length_westSignature] at hi ⊢; omega) =
      (westSignature π (deleteMax ω))[i]'hi := by
  simp only [westSignature_succ, List.getElem_cons_succ]

private lemma westSignature_deleteMax_plateau {π : PatternPerm} {n : ℕ} (ω : Perm (Fin (n + 2)))
    (h : HasSignaturePlateau π (deleteMax ω)) : HasSignaturePlateau π ω := by
  rcases h with ⟨i', hi', h1, h2⟩
  refine ⟨i' + 1, by simp only [length_westSignature] at hi' ⊢; omega, ?_, ?_⟩
  · rw [getElem_westSignature_succ, getElem_westSignature_succ]; exact h1
  · rw [getElem_westSignature_succ, getElem_westSignature_succ]; exact h2

private lemma hasSignaturePlateau_congr {π₁ π₂ : PatternPerm} {n : ℕ}
    {ω₁ ω₂ : Perm (Fin n)} (h : westSignature π₁ ω₁ = westSignature π₂ ω₂) :
    HasSignaturePlateau π₁ ω₁ ↔ HasSignaturePlateau π₂ ω₂ := by
  dsimp [HasSignaturePlateau]
  exact ⟨fun ⟨i, hi, h1, h2⟩ ↦ ⟨i, h ▸ hi, by simp only [← h]; exact h1,
      by simp only [← h]; exact h2⟩,
    fun ⟨i, hi, h1, h2⟩ ↦ ⟨i, h.symm ▸ hi, by simp only [h]; exact h1,
      by simp only [h]; exact h2⟩⟩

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

/-- If a `123`-avoiding permutation `ω` has a signature plateau `s[i] = s[i + 1] ≤ s[i + 2]`, then
`ω` contains `132*`. -/
theorem not_avoids_perm132Star_of_signature_plateau {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm123)
    (hplat : HasSignaturePlateau PatternPerm.perm123 ω) :
    ¬ ω.AvoidsMeshPattern MeshPattern.perm132Star := by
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
        have hi_len' : i' + 2 < (westSignature PatternPerm.perm123 (deleteMax ω)).length := by
          simp only [length_westSignature] at hi_len ⊢; omega
        rw [getElem_westSignature_succ _ ω i' (by omega),
          getElem_westSignature_succ _ ω (i' + 1) (by omega)] at heq01
        rw [getElem_westSignature_succ _ ω (i' + 1) (by omega),
          getElem_westSignature_succ _ ω (i' + 2) (by omega)] at hle12
        have hdel := deleteMax_avoids_perm123_perm132Star ⟨hω, hav⟩
        exact ih (m + 3) (by omega) hdel.1 ⟨i', hi_len', heq01, hle12⟩ hdel.2
      | zero =>
        have hsig1 := westSignature_succ PatternPerm.perm123 ω
        have hsig2 := westSignature_succ PatternPerm.perm123 (deleteMax ω)
        have ha01 : activeSiteCountFor PatternPerm.perm123 ω =
            activeSiteCountFor PatternPerm.perm123 (deleteMax ω) := by
          simpa [hsig1, hsig2] using heq01
        have h0_ne : ω 0 ≠ Fin.last (m + 3) := fun h0 ↦ by
          have h1 := activeSiteCountFor_perm123_of_apply_zero_eq_last hω h0
          have h2 := activeSiteCountFor_le PatternPerm.perm123 (deleteMax ω); omega
        have hsig3 := westSignature_succ PatternPerm.perm123 (deleteMax (deleteMax ω))
        have ha12 : activeSiteCountFor PatternPerm.perm123 (deleteMax ω) ≤
            activeSiteCountFor PatternPerm.perm123 (deleteMax (deleteMax ω)) := by
          simpa [hsig1, hsig2, hsig3] using hle12
        let w := deleteMax ω
        let p := ω.symm (Fin.last (m + 3))
        have hp_eq := activeSiteCountFor_perm123_of_apply_zero_ne_last hω h0_ne
        have hw0_ne : w 0 ≠ Fin.last (m + 2) := fun hw0 ↦ by
          have h1 : activeSiteCountFor PatternPerm.perm123 (deleteMax ω) =
              activeSiteCountFor PatternPerm.perm123 (deleteMax (deleteMax ω)) + 1 :=
            activeSiteCountFor_perm123_of_apply_zero_eq_last hω.deleteMax hw0
          omega
        let q := w.symm (Fin.last (m + 2))
        have hq_eq := activeSiteCountFor_perm123_of_apply_zero_ne_last hω.deleteMax hw0_ne
        have hpq_val : p.val = q.val := by
          dsimp [p, q, w] at *; omega
        have hp_pos : 0 < p.val := Nat.pos_of_ne_zero fun hp0 ↦
          h0_ne (by have : p = 0 := Fin.ext hp0; rw [← this]; simp [p])
        have hsec_pos : p.succAbove q = q.succ :=
          Fin.succAbove_of_le_castSucc p q (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        have hsec_val : ω q.succ = ⟨m + 2, by omega⟩ := by
          have hc := castSucc_deleteMax ω q
          change (w q).castSucc = ω (p.succAbove q) at hc
          rw [hsec_pos, show w q = Fin.last (m + 2) from Equiv.apply_symm_apply w _] at hc
          exact Fin.ext (by simpa using congrArg Fin.val hc.symm)
        have h0_lt_p : (0 : Fin (m + 4)) < p := Fin.lt_def.mpr hp_pos
        have hp1_lt : p.val + 1 < m + 4 := by have := q.isLt; omega
        have hp1_eq : (⟨p.val + 1, hp1_lt⟩ : Fin (m + 4)) = q.succ := Fin.ext (by dsimp; omega)
        have h0_ne_qsucc : (0 : Fin (m + 4)) ≠ q.succ := (Fin.succ_ne_zero q).symm
        refine (avoidsMeshPattern_perm132Star_iff ω).mp hav 0 p hp1_lt h0_lt_p ?_ ?_
        · rw [hp1_eq]
          exact apply_zero_lt_of_ne_last_of_ne_secondMax ω q.succ hsec_val h0_ne_qsucc h0_ne
        · rw [hp1_eq, hsec_val]
          have : (ω p).val = m + 3 := by simp [p]
          dsimp; omega

/-- The permutation `132` on `Fin 3`. -/
abbrev p132Fin3 : Perm (Fin 3) := PatternPerm.perm132.perm

private lemma fin3_perm123_avoids_perm132Star_iff (w : Perm (Fin 3))
    (hw : w.AvoidsPattern PatternPerm.perm123) :
    ¬ w.AvoidsMeshPattern MeshPattern.perm132Star ↔
      w = p132Fin3 := by
  rw [avoidsPattern_perm123_iff] at hw
  rw [avoidsMeshPattern_perm132Star_iff, Equiv.ext_iff]
  revert w
  decide

private lemma activeSiteCountFor_perm123_perm132 :
    activeSiteCountFor PatternPerm.perm123 p132Fin3 = 2 := by
  have h132 : p132Fin3.AvoidsPattern PatternPerm.perm123 :=
    (avoidsPattern_perm123_iff _).mpr (by decide)
  rw [activeSiteCountFor_perm123_of_apply_zero_ne_last h132 (by decide)]
  decide

private lemma westSignature_perm123_insertMax_perm132_zero :
    westSignature PatternPerm.perm123
      (insertMax p132Fin3 0) = [3, 2, 2] := by
  let p132 : Perm (Fin 3) := p132Fin3
  have h132 : p132.AvoidsPattern PatternPerm.perm123 :=
    (avoidsPattern_perm123_iff _).mpr (by decide)
  have h0_av : (insertMax p132 0).AvoidsPattern PatternPerm.perm123 := by
    rw [← isActiveSite_def, ← mem_activeSites, mem_activeSites_perm123_iff_strictAntiOn h132]
    intro a b hab hb0; simp at hb0
  dsimp only [p132] at h0_av
  have h1 : activeSiteCountFor PatternPerm.perm123 (insertMax p132Fin3 0) = 3 := by
    rw [activeSiteCountFor_perm123_of_apply_zero_eq_last h0_av (insertMax_apply_self _ 0),
      deleteMax_insertMax, activeSiteCountFor_perm123_perm132]
  rw [westSignature_succ, deleteMax_insertMax, westSignature_succ, h1,
    activeSiteCountFor_perm123_perm132]
  have htail : westSignature PatternPerm.perm123 (deleteMax p132) = [2] := by
    rw [westSignature_succ, westSignature_one]
    decide
  rw [htail]

private lemma fin4_perm123_deleteMax_eq_perm132 {ω : Perm (Fin 4)}
    (hω : ω.AvoidsPattern PatternPerm.perm123)
    (hw : deleteMax ω = p132Fin3) :
    HasSignaturePlateau PatternPerm.perm123 ω ∨
      ω = insertMax p132Fin3 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ω.symm (Fin.last 3) = j := ⟨_, rfl⟩
  have hω_eq : ω = insertMax p132Fin3 j := by
    calc ω = insertMax (deleteMax ω) (ω.symm (Fin.last 3)) := (insertMax_deleteMax ω).symm
      _ = insertMax p132Fin3 j := by rw [hw, hj]
  have hj_av : (insertMax p132Fin3 j).AvoidsPattern PatternPerm.perm123 := hω_eq ▸ hω
  rw [avoidsPattern_perm123_iff] at hj_av
  fin_cases j
  · exact Or.inr hω_eq
  · refine Or.inl ⟨0, by simp [length_westSignature], ?_, ?_⟩
    · have h0_ne : ω 0 ≠ Fin.last 3 := by rw [hω_eq]; decide
      have hc0 := activeSiteCountFor_perm123_of_apply_zero_ne_last hω h0_ne
      rw [hj] at hc0
      simp only [westSignature_succ, List.getElem_cons_zero, List.getElem_cons_succ, hw,
        activeSiteCountFor_perm123_perm132, hc0]
    · simp only [westSignature_succ, List.getElem_cons_succ, List.getElem_cons_zero, hw,
        activeSiteCountFor_perm123_perm132]
      exact two_le_activeSiteCountFor_perm123 (hw ▸ hω.deleteMax).deleteMax
  · exfalso; exact hj_av 0 1 2 (by decide) (by decide) (by decide)
  · exfalso; exact hj_av 0 1 3 (by decide) (by decide) (by decide)

private lemma symm_last_eq_of_contains_perm132Star_of_deleteMax_avoids {m : ℕ}
    {ω : Perm (Fin (m + 4))} (hnot : ¬ ω.AvoidsMeshPattern MeshPattern.perm132Star)
    (hw_av : (deleteMax ω).AvoidsMeshPattern MeshPattern.perm132Star) :
    let p := ω.symm (Fin.last (m + 3))
    1 ≤ p.val ∧ ∃ hp1 : p.val + 1 < m + 4,
      ω ⟨p.val + 1, hp1⟩ = ⟨m + 2, by omega⟩ ∧
      (deleteMax ω).symm (Fin.last (m + 2)) = ⟨p.val, by omega⟩ := by
  let p := ω.symm (Fin.last (m + 3))
  rcases (containsMeshPattern_perm132Star_iff ω).mp (not_not.mp hnot) with
    ⟨a, b, hb, hab, hωab, hadj⟩
  have hor := exists_eq_symm_last_of_adj_triple ω a b hb hab
    fun a' b' hb' hab' ⟨ha', hb_eq, hc'⟩ ↦
      (avoidsMeshPattern_perm132Star_iff (deleteMax ω)).mp hw_av a' b' hb' hab'
        (Fin.lt_def.mpr (by rw [ha', hc']; exact hωab)) (by omega)
  have hbp : b = p := by
    rcases hor with h_a | h_b | h_c
    · have ha_eq : a = p := h_a
      have h1 : (ω p).val = m + 3 := by simp [p]
      have h2 := (ω ⟨b.val + 1, hb⟩).isLt; rw [ha_eq] at hωab; omega
    · exact h_b
    · have hc_eq : (⟨b.val + 1, hb⟩ : Fin (m + 4)) = p := h_c
      have h1 : (ω ⟨b.val + 1, hb⟩).val = m + 3 := by rw [hc_eq]; simp [p]
      have h2 := (ω b).isLt; omega
  have hp_pos : 1 ≤ p.val := by
    have : a.val < b.val := hab; rw [hbp] at this; omega
  have hp1_lt : p.val + 1 < m + 4 := by rw [← hbp]; exact hb
  have hsec_val : ω ⟨p.val + 1, hp1_lt⟩ = ⟨m + 2, by omega⟩ := by
    have h1 : (ω b).val = m + 3 := by rw [hbp]; simp [p]
    have h2 : (ω ⟨b.val + 1, hb⟩).val = m + 2 := by omega
    have hidx : (⟨p.val + 1, hp1_lt⟩ : Fin (m + 4)) = ⟨b.val + 1, hb⟩ :=
      Fin.ext (by dsimp; rw [hbp])
    rw [hidx]; exact Fin.ext h2
  refine ⟨hp_pos, hp1_lt, hsec_val, ?_⟩
  apply (deleteMax ω).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.castSucc_injective
  rw [castSucc_deleteMax, Fin.succAbove_of_le_castSucc p _ le_rfl]
  have heq : (⟨p.val, by omega⟩ : Fin (m + 3)).succ = ⟨p.val + 1, hp1_lt⟩ := Fin.ext rfl
  rw [heq, hsec_val]; rfl

/-- Complete characterization of `132*` containment among `123`-avoiding permutations:
`ω ∈ Av_n(123)` contains `132*` iff its `123`-signature has a weak plateau `s[i] = s[i+1] ≤ s[i+2]`
or `ω` restricts on its smallest `3` (resp. `4`) elements to `132` (resp. `4132`). -/
theorem not_avoids_perm132Star_iff {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    (HasSignaturePlateau PatternPerm.perm123 ω ∨
      (∃ h3 : n = 3, ω = h3 ▸ p132Fin3) ∨
      (∃ h4 : 4 ≤ n,
        restrictSmallest 4 h4 ω = insertMax p132Fin3 0)) ↔
    ¬ ω.AvoidsMeshPattern MeshPattern.perm132Star := by
  constructor
  · rintro (hplat | ⟨rfl, rfl⟩ | ⟨h4, htail⟩)
    · exact not_avoids_perm132Star_of_signature_plateau hω hplat
    · exact (fin3_perm123_avoids_perm132Star_iff _ hω).mpr rfl
    · induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk3 : k = 3
        · subst hk3
          rw [restrictSmallest_self] at htail
          subst htail
          intro hav
          have hdel := (deleteMax_avoids_perm123_perm132Star ⟨hω, hav⟩).2
          rw [deleteMax_insertMax] at hdel
          exact (fin3_perm123_avoids_perm132Star_iff _ hω.deleteMax).mpr
            (deleteMax_insertMax _ 0) hdel
        · intro hav
          have hdel := deleteMax_avoids_perm123_perm132Star ⟨hω, hav⟩
          rw [← restrictSmallest_deleteMax (by omega : 4 ≤ k)] at htail
          exact ih hdel.1 (by omega) htail hdel.2
  · intro hnot
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn3 : n < 3
      · exact absurd (avoidsMeshPattern_of_lt ω (by rw [MeshPattern.size_perm132Star]; omega)) hnot
      · by_cases heq3 : n = 3
        · subst heq3
          exact Or.inr (Or.inl ⟨rfl, (fin3_perm123_avoids_perm132Star_iff ω hω).mp hnot⟩)
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
          by_cases hm_base : ∃ hm : m = 0, deleteMax ω = hm ▸ p132Fin3
          · obtain ⟨rfl, hw132⟩ := hm_base
            rcases fin4_perm123_deleteMax_eq_perm132 hω hw132 with hplat | h40
            · exact Or.inl hplat
            · exact Or.inr (Or.inr ⟨le_rfl, by simpa [restrictSmallest_self] using h40⟩)
          · by_cases htail : restrictSmallest 4 (by omega) ω =
                insertMax p132Fin3 0
            · exact Or.inr (Or.inr ⟨by omega, htail⟩)
            · refine Or.inl ?_
              by_contra hno
              have hw_av : (deleteMax ω).AvoidsMeshPattern MeshPattern.perm132Star := by
                by_cases hm0 : m = 0
                · subst hm0
                  by_contra hw_not
                  exact hm_base
                    ⟨rfl, (fin3_perm123_avoids_perm132Star_iff _ hω.deleteMax).mp hw_not⟩
                · by_contra hw_not
                  rcases ih (m + 3) (by omega) hω.deleteMax hw_not with
                    hplat' | ⟨h3', _⟩ | ⟨_, htail'⟩
                  · exact hno (westSignature_deleteMax_plateau ω hplat')
                  · omega
                  · rw [restrictSmallest_deleteMax (by omega)] at htail'
                    exact htail htail'
              let p := ω.symm (Fin.last (m + 3))
              obtain ⟨hp_pos, hp1_lt, hsec_val, hw_max⟩ :=
                symm_last_eq_of_contains_perm132Star_of_deleteMax_avoids hnot hw_av
              let w := deleteMax ω
              have h0_ne : ω 0 ≠ Fin.last (m + 3) := fun h ↦ by
                have hp0 : p = 0 := (Equiv.symm_apply_eq ω).mpr h.symm
                have hval0 : p.val = 0 := congrArg Fin.val hp0
                omega
              have hw0_ne : w 0 ≠ Fin.last (m + 2) := fun h ↦ by
                have : w.symm (Fin.last (m + 2)) = 0 := (Equiv.symm_apply_eq w).mpr h.symm
                rw [hw_max] at this
                have := congrArg Fin.val this; dsimp at this; omega
              have ha0 := activeSiteCountFor_perm123_of_apply_zero_ne_last hω h0_ne
              have ha1 : activeSiteCountFor PatternPerm.perm123 w = p.val + 1 := by
                rw [activeSiteCountFor_perm123_of_apply_zero_ne_last hω.deleteMax hw0_ne, hw_max]
              let u := deleteMax w
              have ha12 : p.val + 1 ≤ activeSiteCountFor PatternPerm.perm123 u := by
                by_cases hu_rev : u = Fin.revPerm
                · rw [hu_rev, activeSiteCountFor_perm123_revPerm]; omega
                · obtain ⟨hk1, _, hset, hmax⟩ :=
                    signature_char_perm123 hω.deleteMax.deleteMax hu_rev
                  by_contra! hlt
                  let j₀ : Fin (m + 2) := ⟨activeSiteCountFor PatternPerm.perm123 u - 1, by omega⟩
                  have hj₀_lt_p : j₀.val < p.val := by dsimp [j₀]; omega
                  have h_prefix_eq : ∀ r : Fin (m + 2), r.val < p.val →
                      (u r).val = (ω ⟨r.val, by omega⟩).val := by
                    intro r hr
                    have hr1 : (u r).val = (w ⟨r.val, by omega⟩).val := by
                      have hc := castSucc_deleteMax w r
                      rw [hw_max, Fin.succAbove_of_castSucc_lt _ r
                        (Fin.lt_def.mpr (by dsimp; omega))] at hc
                      exact congrArg Fin.val hc
                    have hr2 : (w ⟨r.val, by omega⟩).val = (ω ⟨r.val, by omega⟩).val := by
                      have hc := castSucc_deleteMax ω ⟨r.val, by omega⟩
                      rw [Fin.succAbove_of_castSucc_lt p _
                        (Fin.lt_def.mpr (by dsimp; omega))] at hc
                      exact congrArg Fin.val hc
                    omega
                  have h_prefix_anti : ∀ a' b' : Fin (m + 2),
                      a' < b' → b'.val < p.val → (u b').val < (u a').val := by
                    intro a' b' hab' hb'
                    rw [h_prefix_eq a' (Nat.lt_trans hab' hb'), h_prefix_eq b' hb']
                    refine lt_of_le_of_ne (not_lt.mp fun hlt' ↦ ?_) fun hEq ↦
                      hab'.ne' (Fin.ext (by
                        have := congrArg Fin.val (ω.injective (Fin.ext hEq)); dsimp at this; omega))
                    refine (avoidsPattern_perm123_iff ω).mp hω
                      ⟨a'.val, by omega⟩ ⟨b'.val, by omega⟩ p
                      (Fin.lt_def.mpr (by dsimp; exact hab')) (Fin.lt_def.mpr (by dsimp; exact hb'))
                      ⟨Fin.lt_def.mpr hlt', ?_⟩
                    rw [Equiv.apply_symm_apply]
                    exact lt_of_le_of_ne (Fin.le_last _) fun h ↦ by
                      have hp_eq : (⟨b'.val, by omega⟩ : Fin (m + 4)) = p :=
                        ω.injective (h.trans (by simp [p]))
                      have hv_eq := congrArg Fin.val hp_eq
                      dsimp at hv_eq; omega
                  have h_prefix_bound : ∀ r : Fin (m + 2), r.val < p.val →
                      (u r).val + r.val ≤ m + 1 := by
                    intro r hr
                    have h_ind : ∀ d : ℕ, d ≤ r.val →
                        (u r).val + d ≤ (u ⟨r.val - d, by omega⟩).val := by
                      intro d; induction d with
                      | zero => intro _; simp
                      | succ d ihd =>
                        intro hd
                        have hstep := h_prefix_anti ⟨r.val - (d + 1), by omega⟩
                          ⟨r.val - d, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
                          (by dsimp; omega)
                        have := ihd (by omega)
                        omega
                    have h0_bound := h_ind r.val le_rfl
                    have hu0_le : (u ⟨0, by omega⟩).val ≤ m + 1 :=
                      Nat.le_of_lt_succ (u ⟨0, by omega⟩).isLt
                    omega
                  have hj₀_bound : (u j₀).val + j₀.val ≤ m := by
                    have hle_m1 := h_prefix_bound j₀ hj₀_lt_p
                    have hne_m1 : (u j₀).val + j₀.val ≠ m + 1 := by
                      have hmax_mem : (u j₀).val ∈
                          (Finset.univ.filter fun i : Fin (m + 2) ↦ (u i).val + i.val ≠ m + 1).image
                            fun i ↦ (u i).val := by
                        change (u ⟨activeSiteCountFor PatternPerm.perm123 u - 1, _⟩).val ∈ _
                        rw [hmax]; exact Finset.max'_mem _ hset
                      rcases Finset.mem_image.mp hmax_mem with ⟨r, hr_filt, hr_val⟩
                      have heq_r : r = j₀ := u.injective (Fin.ext hr_val)
                      subst heq_r
                      exact (Finset.mem_filter.mp hr_filt).2
                    omega
                  let v : Fin (m + 2) := ⟨m + 1 - j₀.val, by omega⟩
                  let r := u.symm v
                  have hur : (u r).val = m + 1 - j₀.val := by simp [r, v]
                  have hr_ne : r ≠ j₀ := fun h ↦ by
                    have : (u r).val = (u j₀).val := congrArg (fun z ↦ (u z).val) h
                    omega
                  have hr_filt : r ∈ Finset.univ.filter fun i : Fin (m + 2) ↦
                      (u i).val + i.val ≠ m + 1 := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    have : r.val ≠ j₀.val := Fin.val_ne_of_ne hr_ne
                    omega
                  have hv_le : (u r).val ≤ (u j₀).val := by
                    have hle' : (u r).val ≤
                        ((Finset.univ.filter fun i : Fin (m + 2) ↦ (u i).val + i.val ≠ m + 1).image
                          fun i ↦ (u i).val).max' hset :=
                      Finset.le_max' ((Finset.univ.filter fun i : Fin (m + 2) ↦
                        (u i).val + i.val ≠ m + 1).image fun i ↦ (u i).val) (u r).val
                        (Finset.mem_image.mpr ⟨r, hr_filt, rfl⟩)
                    have hj₀_eq : (u j₀).val =
                        ((Finset.univ.filter fun i : Fin (m + 2) ↦ (u i).val + i.val ≠ m + 1).image
                          fun i ↦ (u i).val).max' hset := hmax
                    omega
                  omega
              refine hno ⟨0, by simp [length_westSignature], ?_, ?_⟩
              · simp only [westSignature_succ, List.getElem_cons_zero, List.getElem_cons_succ]
                change activeSiteCountFor PatternPerm.perm123 ω =
                  activeSiteCountFor PatternPerm.perm123 w
                rw [ha0, ha1]
              · simp only [westSignature_succ, List.getElem_cons_succ, List.getElem_cons_zero]
                change activeSiteCountFor PatternPerm.perm123 w ≤
                  activeSiteCountFor PatternPerm.perm123 u
                rw [ha1]; exact ha12

private lemma restrictSmallest_avoids_perm123_perm132Star {n k : ℕ} (hk : k ≤ n)
    {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm123 ∧ ω.AvoidsMeshPattern MeshPattern.perm132Star) :
    (restrictSmallest k hk ω).AvoidsPattern PatternPerm.perm123 ∧
      (restrictSmallest k hk ω).AvoidsMeshPattern MeshPattern.perm132Star := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa only [restrictSmallest_self] using hω
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; simpa only [restrictSmallest_self] using hω
    · rw [← restrictSmallest_deleteMax (by omega)]
      exact ih (by omega) (deleteMax_avoids_perm123_perm132Star hω)

private lemma eq_p132Fin3_of_activeSiteCountFor_eq_two {w : Perm (Fin 3)}
    (hw : w.AvoidsPattern PatternPerm.perm123)
    (hc3 : activeSiteCountFor PatternPerm.perm123 w = 2)
    (hc2 : activeSiteCountFor PatternPerm.perm123 (deleteMax w) = 2) :
    w = p132Fin3 := by
  rw [avoidsPattern_perm123_iff] at hw
  rw [Equiv.ext_iff]
  revert w hc3 hc2
  decide

/-- If `ω : Perm (Fin n)` avoids `123` and satisfies
`|Ac_{i+1}(ω; 123)| = |Ac_{i+2}(ω; 123)| ≤ |Ac_{i+3}(ω; 123)|` for some `i + 2 < n`, then `ω`
does not avoid `132*`. -/
theorem not_avoids_perm132Star_of_activeSitesAt_plateau {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm123)
    (hplat : ∃ (i : ℕ) (hi : i + 2 < n),
      (activeSitesAt PatternPerm.perm123 ω ⟨i, by omega⟩).card =
        (activeSitesAt PatternPerm.perm123 ω ⟨i + 1, by omega⟩).card ∧
      (activeSitesAt PatternPerm.perm123 ω ⟨i + 1, by omega⟩).card ≤
        (activeSitesAt PatternPerm.perm123 ω ⟨i + 2, hi⟩).card) :
    ¬ ω.AvoidsMeshPattern MeshPattern.perm132Star := by
  rcases hplat with ⟨i, hi, heq, hle⟩
  by_cases hlt : i + 2 < n - 1
  · refine not_avoids_perm132Star_of_signature_plateau hω
      ⟨i, by simp only [length_westSignature]; exact hlt, ?_, ?_⟩
    · rw [getElem_westSignature, getElem_westSignature]; exact heq
    · rw [getElem_westSignature, getElem_westSignature]; exact hle
  · have h3 : 3 ≤ n := by omega
    obtain rfl : i = n - 3 := by omega
    obtain ⟨ht0, ht1, ht2⟩ :=
      card_activeSitesAt_tail_three (π := PatternPerm.perm123) (by decide) h3 ω
    rw [ht0, ht1] at heq
    rw [ht1, ht2] at hle
    set w3 := restrictSmallest 3 h3 ω
    have hw3_av : w3.AvoidsPattern PatternPerm.perm123 := hω.restrictSmallest h3
    have hge2 : 2 ≤ activeSiteCountFor PatternPerm.perm123 (deleteMax w3) :=
      two_le_activeSiteCountFor_perm123 hw3_av.deleteMax
    have hw3_eq : w3 = p132Fin3 :=
      eq_p132Fin3_of_activeSiteCountFor_eq_two hw3_av (by omega) (by omega)
    intro hav
    have hw3_mesh := (restrictSmallest_avoids_perm123_perm132Star h3 ⟨hω, hav⟩).2
    exact (fin3_perm123_avoids_perm132Star_iff w3 hw3_av).mpr hw3_eq hw3_mesh

/-- If `ω : Perm (Fin n)` avoids `123` and does not avoid `132*`, then there exists `i` with
`i + 2 < n` such that `|Ac_{i+1}(ω; 123)| = |Ac_{i+2}(ω; 123)| ≤ |Ac_{i+3}(ω; 123)|`. -/
theorem exists_activeSitesAt_plateau_of_not_avoids_perm132Star {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm123)
    (hnot : ¬ ω.AvoidsMeshPattern MeshPattern.perm132Star) :
    ∃ (i : ℕ) (hi : i + 2 < n),
      (activeSitesAt PatternPerm.perm123 ω ⟨i, by omega⟩).card =
        (activeSitesAt PatternPerm.perm123 ω ⟨i + 1, by omega⟩).card ∧
      (activeSitesAt PatternPerm.perm123 ω ⟨i + 1, by omega⟩).card ≤
        (activeSitesAt PatternPerm.perm123 ω ⟨i + 2, hi⟩).card := by
  have h_suff : ∀ h3 : 3 ≤ n, restrictSmallest 3 h3 ω = p132Fin3 →
      ∃ (i : ℕ) (hi : i + 2 < n),
        (activeSitesAt PatternPerm.perm123 ω ⟨i, by omega⟩).card =
          (activeSitesAt PatternPerm.perm123 ω ⟨i + 1, by omega⟩).card ∧
        (activeSitesAt PatternPerm.perm123 ω ⟨i + 1, by omega⟩).card ≤
          (activeSitesAt PatternPerm.perm123 ω ⟨i + 2, hi⟩).card := by
    intro h3 hw3
    obtain ⟨ht0, ht1, ht2⟩ :=
      card_activeSitesAt_tail_three (π := PatternPerm.perm123) (by decide) h3 ω
    have hc2 : activeSiteCountFor PatternPerm.perm123 (deleteMax p132Fin3) = 2 := by decide
    refine ⟨n - 3, by omega, ?_, ?_⟩
    · rw [ht0, ht1, hw3, activeSiteCountFor_perm123_perm132, hc2]
    · rw [ht1, ht2, hw3, hc2]
  rcases (not_avoids_perm132Star_iff hω).mpr hnot with hplat | ⟨rfl, rfl⟩ | ⟨h4, htail⟩
  · rcases hplat with ⟨i, hi, heq, hle⟩
    have hi_lt : i + 2 < n := by simp only [length_westSignature] at hi; omega
    refine ⟨i, hi_lt, ?_, ?_⟩
    · rwa [getElem_westSignature, getElem_westSignature] at heq
    · rwa [getElem_westSignature, getElem_westSignature] at hle
  · exact h_suff le_rfl (restrictSmallest_self p132Fin3)
  · refine h_suff (by omega) ?_
    rw [restrictSmallest_pred_eq_deleteMax_restrictSmallest h4 ω, htail, deleteMax_insertMax]

/-- A `123`-avoiding permutation `ω : Perm (Fin n)` has a weak plateau
`|Ac_{i+1}(ω; 123)| = |Ac_{i+2}(ω; 123)| ≤ |Ac_{i+3}(ω; 123)|` (`i + 2 < n`) if and only if `ω`
does not avoid `132*`. -/
theorem exists_activeSitesAt_plateau_iff_not_avoids_perm132Star {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    (∃ (i : ℕ) (hi : i + 2 < n),
      (activeSitesAt PatternPerm.perm123 ω ⟨i, by omega⟩).card =
        (activeSitesAt PatternPerm.perm123 ω ⟨i + 1, by omega⟩).card ∧
      (activeSitesAt PatternPerm.perm123 ω ⟨i + 1, by omega⟩).card ≤
        (activeSitesAt PatternPerm.perm123 ω ⟨i + 2, hi⟩).card) ↔
    ¬ ω.AvoidsMeshPattern MeshPattern.perm132Star :=
  ⟨not_avoids_perm132Star_of_activeSitesAt_plateau hω,
    exists_activeSitesAt_plateau_of_not_avoids_perm132Star hω⟩

/-- A `123`-avoiding permutation `ω : Perm (Fin n)` has a weak plateau
`s[i] = s[i + 1] ≤ s[i + 2]` in its length-`n` signature `s = fullWestSignature perm123 ω` if
and only if `ω` does not avoid `132*`. -/
theorem exists_fullWestSignature_plateau_iff_not_avoids_perm132Star {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm123) :
    (∃ (i : ℕ) (hi : i + 2 < (fullWestSignature PatternPerm.perm123 ω).length),
      (fullWestSignature PatternPerm.perm123 ω)[i] =
        (fullWestSignature PatternPerm.perm123 ω)[i + 1] ∧
      (fullWestSignature PatternPerm.perm123 ω)[i + 1] ≤
        (fullWestSignature PatternPerm.perm123 ω)[i + 2]) ↔
    ¬ ω.AvoidsMeshPattern MeshPattern.perm132Star := by
  rw [← exists_activeSitesAt_plateau_iff_not_avoids_perm132Star hω]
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

end Perm123And132Star

end Papers.arxiv_2308_09344
