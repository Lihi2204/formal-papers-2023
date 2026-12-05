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

public import Papers.arxiv_2308_09344.WestRestriction
public import PaperLib.Combinatorics.PermutationPattern.MeshPattern
public import PaperLib.Combinatorics.PermutationPattern.WestBijection
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recurrences and Generating Series for OEIS A102407

Formalizes the difference and convolution recurrences for `g_n = |Av_n(132, 123*)|` and the
algebraic generating-series characterization for OEIS A102407 under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.09344».gSeq` and `Papers.«arxiv-2308.09344».fSeq`: exact cardinalities
  `g_n = |Av_n(132, 123*)|` and auxiliary counts `f_n`.
- `Papers.«arxiv-2308.09344».fSeq_eq_sub`, `Papers.«arxiv-2308.09344».gSeq_conv_eq_add`, and
  `Papers.«arxiv-2308.09344».gSeq_recurrence`: difference, convolution, and A102407 recurrence
  identities.
- `Papers.«arxiv-2308.09344».a102407` and `Papers.«arxiv-2308.09344».gSeq_eq_a102407`: computable
  OEIS A102407 sequence and equality `g_n = a102407 n`, with initial values
  `gSeq_zero`..`gSeq_eight` (`1, 1, 2, 4, 10, 26, 72, 206, 606`).
- `Papers.«arxiv-2308.09344».gSeries`, `Papers.«arxiv-2308.09344».gSeries_quadratic_eq`,
  `Papers.«arxiv-2308.09344».gSeries_discriminant_eq`, and
  `Papers.«arxiv-2308.09344».eq_gSeries_of_quadratic_eq`: ordinary generating series `G(X)` and its
  quadratic functional equation, discriminant identity, and uniqueness.

## Source correspondence

Corresponds to Christopher Bao, Giulio Cerbai, Yunseo Choi, Katelyn Gan, and Owen Zhang,
*On a conjecture on pattern-avoiding machines*, `arXiv:2308.09344v1`
(`paper_single_file.tex`):
- Section 3 (`\label{section_132_321}`): `gSeq`, `fSeq`.
- Lemma 3.19 (`\label{recursion1}`): `fSeq_eq_sub`.
- Lemma 3.20 (`\label{recursion2}`): `gSeq_conv_eq_add`.
- Proof of Theorem 1.1 (`\label{main}`, lines 606–620): `gSeq_recurrence`, `a102407`,
  `gSeq_eq_a102407`, `gSeries`, `gSeries_quadratic_eq`, `gSeries_discriminant_eq`, and
  `eq_gSeries_of_quadratic_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09344

open Equiv (Perm)
open Equiv.Perm PatternPerm


private lemma symm_castSucc_eq_succAbove_deleteMax {n : ℕ} (u : Perm (Fin (n + 1))) (v : Fin n) :
    u.symm v.castSucc = (u.symm (Fin.last n)).succAbove ((deleteMax u).symm v) := by
  conv_lhs => rw [← insertMax_deleteMax u]
  rw [insertMax_symm_castSucc]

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


noncomputable section EnumerationAndGeneratingSeries

/-- The number `g_n = |Av_n(132, 123*)|` of permutations of `Fin n` avoiding `132` and `123*`. -/
def gSeq (n : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Perm (Fin n) ↦
    ω.AvoidsPattern PatternPerm.perm132 ∧ ω.AvoidsMeshPattern MeshPattern.perm123Star).card

/-- The auxiliary count `f_n` of `132`-avoiding permutations `ω : Perm (Fin n)` (`n ≥ 2`) whose
maximum immediately follows `n - 2` at an index `≥ 2` and whose `(n - 1)` smallest elements
avoid `123*` (with `f_0 = f_1 = 0`). -/
def fSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
    (Finset.univ.filter fun ω : Perm (Fin (m + 2)) ↦
      ω.AvoidsPattern PatternPerm.perm132 ∧
        1 ≤ (ω.symm ⟨m, by omega⟩).val ∧
        (ω.symm (Fin.last (m + 1))).val = (ω.symm ⟨m, by omega⟩).val + 1 ∧
        (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star).card

private lemma insertMax_succ_symm_last_avoids_perm132 {m : ℕ} {w : Perm (Fin (m + 1))}
    (hw : w.AvoidsPattern PatternPerm.perm132) :
    (insertMax w (w.symm (Fin.last m)).succ).AvoidsPattern PatternPerm.perm132 :=
  (mem_activeSites _ _ _).mp (succ_symm_last_mem_activeSites_perm132 hw)

private lemma insertMax_zero_avoids_perm123Star {m : ℕ} {v : Perm (Fin m)}
    (hv : v.AvoidsMeshPattern MeshPattern.perm123Star) :
    (insertMax v 0).AvoidsMeshPattern MeshPattern.perm123Star := by
  rw [avoidsMeshPattern_perm123Star_iff] at hv ⊢
  intro i j hj hij hωij hadj
  have hi_ne0 : i ≠ 0 := fun hi0 ↦ by
    subst hi0; rw [insertMax_apply_self] at hωij; exact not_lt_of_ge (Fin.le_last _) hωij
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi_ne0
  have hj_ne0 : j ≠ 0 := (Fin.pos_of_ne_zero hi_ne0).trans hij |>.ne'
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj_ne0
  rw [insertMax_apply_succAbove, insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hωij
  have hb1 : b.val + 1 < m := by simp at hj; omega
  have heq_next : (⟨(Fin.succAbove 0 b).val + 1, hj⟩ : Fin (m + 1)) =
      Fin.succAbove 0 ⟨b.val + 1, hb1⟩ := Fin.ext (by simp)
  rw [heq_next, insertMax_apply_succAbove, insertMax_apply_succAbove] at hadj
  simp only [Fin.val_castSucc] at hadj
  exact hv a b hb1 (Fin.succAbove_lt_succAbove_iff.mp hij) hωij hadj

private lemma symm_secondMax_eq_succAbove_deleteMax {m : ℕ} (ω : Perm (Fin (m + 2))) :
    ω.symm ⟨m, by omega⟩ =
      (ω.symm (Fin.last (m + 1))).succAbove ((deleteMax ω).symm (Fin.last m)) :=
  symm_castSucc_eq_succAbove_deleteMax ω (Fin.last m)

private lemma adj_max_iff_deleteMax {m : ℕ} (ω : Perm (Fin (m + 2))) :
    (ω.symm (Fin.last (m + 1))).val = (ω.symm ⟨m, by omega⟩).val + 1 ↔
      ω.symm (Fin.last (m + 1)) = ((deleteMax ω).symm (Fin.last m)).succ := by
  let p := ω.symm (Fin.last (m + 1))
  let q := (deleteMax ω).symm (Fin.last m)
  have hsec := symm_secondMax_eq_succAbove_deleteMax ω
  change p.val = (ω.symm ⟨m, by omega⟩).val + 1 ↔ p = q.succ
  rw [hsec]
  constructor
  · intro hval
    by_cases hqp : q.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt p q hqp] at hval
      simp only [Fin.val_castSucc] at hval
      exact Fin.ext (by simp; omega)
    · rw [Fin.succAbove_of_le_castSucc p q (not_lt.mp hqp)] at hval
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hqp hval
      omega
  · intro hpq
    have hqp : q.castSucc < p := by rw [hpq]; exact Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt p q hqp, hpq]
    simp

private lemma card_adjMax_avoid132_del123Star (m : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin (m + 2)) ↦
      ω.AvoidsPattern PatternPerm.perm132 ∧
        (ω.symm (Fin.last (m + 1))).val = (ω.symm ⟨m, by omega⟩).val + 1 ∧
        (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star).card = gSeq (m + 1) := by
  dsimp [gSeq]
  refine Finset.card_bij (fun ω _ ↦ deleteMax ω) (fun ω hω ↦ ?_)
    (fun ω₁ hω₁ ω₂ hω₂ hdel ↦ ?_) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact ⟨hω.1.deleteMax, hω.2.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
    have hp1 := (adj_max_iff_deleteMax ω₁).mp hω₁.2.1
    have hp2 := (adj_max_iff_deleteMax ω₂).mp hω₂.2.1
    rw [← insertMax_deleteMax ω₁, ← insertMax_deleteMax ω₂, hp1, hp2, hdel]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    let ω := insertMax w (w.symm (Fin.last m)).succ
    refine ⟨ω, ?_, deleteMax_insertMax w _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω, deleteMax_insertMax]
    refine ⟨insertMax_succ_symm_last_avoids_perm132 hw.1, ?_, hw.2⟩
    exact (adj_max_iff_deleteMax ω).mpr (by simp [ω, deleteMax_insertMax])

private lemma card_zeroAdjMax_avoid132_del123Star (m : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin (m + 2)) ↦
      (ω.AvoidsPattern PatternPerm.perm132 ∧
        (ω.symm (Fin.last (m + 1))).val = (ω.symm ⟨m, by omega⟩).val + 1 ∧
        (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star) ∧
      (ω.symm ⟨m, by omega⟩).val = 0).card = gSeq m := by
  dsimp [gSeq]
  refine Finset.card_bij (fun ω _ ↦ deleteMax (deleteMax ω)) (fun ω hω ↦ ?_)
    (fun ω₁ hω₁ ω₂ hω₂ hdel2 ↦ ?_) (fun v hv ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact deleteMax_avoids_perm132_perm123Star ⟨hω.1.1.deleteMax, hω.1.2.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
    have hq0_1 : (deleteMax ω₁).symm (Fin.last m) = 0 := by
      have hsec1 := symm_secondMax_eq_succAbove_deleteMax ω₁
      have hp1 := (adj_max_iff_deleteMax ω₁).mp hω₁.1.2.1
      rw [hp1, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at hsec1
      have h0_1 := hω₁.2
      have h1 := congrArg Fin.val hsec1
      simp only [Fin.val_castSucc] at h1
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
    have hq0_2 : (deleteMax ω₂).symm (Fin.last m) = 0 := by
      have hsec2 := symm_secondMax_eq_succAbove_deleteMax ω₂
      have hp2 := (adj_max_iff_deleteMax ω₂).mp hω₂.1.2.1
      rw [hp2, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at hsec2
      have h0_2 := hω₂.2
      have h2 := congrArg Fin.val hsec2
      simp only [Fin.val_castSucc] at h2
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
    have hw_eq : deleteMax ω₁ = deleteMax ω₂ := by
      rw [← insertMax_deleteMax (deleteMax ω₁), ← insertMax_deleteMax (deleteMax ω₂),
        hq0_1, hq0_2, hdel2]
    have hp1 := (adj_max_iff_deleteMax ω₁).mp hω₁.1.2.1
    have hp2 := (adj_max_iff_deleteMax ω₂).mp hω₂.1.2.1
    rw [← insertMax_deleteMax ω₁, ← insertMax_deleteMax ω₂, hp1, hp2, hw_eq]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    let w := insertMax v 0
    let ω := insertMax w 1
    have hw_av132 : w.AvoidsPattern PatternPerm.perm132 :=
      (mem_activeSites _ _ _).mp (zero_mem_activeSites_perm132 hv.1)
    have hw_symm : w.symm (Fin.last m) = 0 := insertMax_symm_last v 0
    have h1_eq : (1 : Fin (m + 2)) = (w.symm (Fin.last m)).succ := by rw [hw_symm]; rfl
    have hdel_ω : deleteMax ω = w := deleteMax_insertMax w 1
    have hdel_w : deleteMax w = v := deleteMax_insertMax v 0
    refine ⟨ω, ?_, by rw [hdel_ω, hdel_w]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω, hdel_ω]
    refine ⟨⟨?_, ?_, insertMax_zero_avoids_perm123Star hv.2⟩, ?_⟩
    · rw [h1_eq]; exact insertMax_succ_symm_last_avoids_perm132 hw_av132
    · rw [adj_max_iff_deleteMax, hdel_ω, hw_symm, insertMax_symm_last]; rfl
    · have hsec := symm_secondMax_eq_succAbove_deleteMax ω
      rw [hdel_ω, hw_symm, insertMax_symm_last] at hsec
      rw [hsec]; rfl

/-- Difference identity `f_n + g_{n - 2} = g_{n - 1}` for all `n ≥ 2`. -/
theorem fSeq_eq_sub {n : ℕ} (hn : 2 ≤ n) :
    fSeq n + gSeq (n - 2) = gSeq (n - 1) ∧ gSeq (n - 2) ≤ gSeq (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  simp only [Nat.add_sub_cancel, hm1]
  let Sall : Finset (Perm (Fin (m + 2))) := Finset.univ.filter fun ω ↦
    ω.AvoidsPattern PatternPerm.perm132 ∧
      (ω.symm (Fin.last (m + 1))).val = (ω.symm ⟨m, by omega⟩).val + 1 ∧
      (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star
  let Szero : Finset (Perm (Fin (m + 2))) := Sall.filter fun ω ↦
    (ω.symm ⟨m, by omega⟩).val = 0
  let Spos : Finset (Perm (Fin (m + 2))) := Sall.filter fun ω ↦
    ¬ ((ω.symm ⟨m, by omega⟩).val = 0)
  have hSpos_eq : Spos.card = fSeq (m + 2) := by
    dsimp [fSeq]
    congr 1; ext ω
    simp only [Spos, Sall, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, hne0⟩ ↦ ⟨h1, Nat.pos_of_ne_zero hne0, h2, h3⟩,
      fun ⟨h1, hge1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, Nat.ne_of_gt hge1⟩⟩
  have hSzero_eq : Szero.card = gSeq m := by
    rw [← card_zeroAdjMax_avoid132_del123Star m]
    congr 1; ext ω
    simp only [Szero, Sall, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpart : Szero.card + Spos.card = Sall.card :=
    Finset.card_filter_add_card_filter_not (s := Sall) (fun ω : Perm (Fin (m + 2)) ↦
      (ω.symm ⟨m, by omega⟩).val = 0)
  rw [hSpos_eq, hSzero_eq, card_adjMax_avoid132_del123Star m] at hpart
  exact ⟨by omega, by omega⟩

private def permCast {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) : Perm (Fin n) where
  toFun x := ⟨(ω ⟨x.val, by omega⟩).val, by have := (ω ⟨x.val, by omega⟩).isLt; omega⟩
  invFun y := ⟨(ω.symm ⟨y.val, by omega⟩).val, by have := (ω.symm ⟨y.val, by omega⟩).isLt; omega⟩
  left_inv x := by ext; dsimp; exact congrArg Fin.val (ω.symm_apply_apply _)
  right_inv y := by ext; dsimp; exact congrArg Fin.val (ω.apply_symm_apply _)

private lemma permCast_apply_val {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) (x : Fin n) :
    (permCast h ω x).val = (ω ⟨x.val, by omega⟩).val := rfl

private lemma permCast_symm_apply_val {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) (y : Fin n) :
    ((permCast h ω).symm y).val = (ω.symm ⟨y.val, by omega⟩).val := rfl

private def skewToFun (i r : ℕ) (α : Perm (Fin i)) (β : Perm (Fin r))
    (x : Fin (i + 1 + r)) : Fin (i + 1 + r) :=
  if h1 : x.val < i then
    ⟨r + (α ⟨x.val, h1⟩).val, by omega⟩
  else if h2 : x.val = i then
    ⟨i + r, by omega⟩
  else
    ⟨(β ⟨x.val - (i + 1), by omega⟩).val, by omega⟩

private def skewInvFun (i r : ℕ) (α : Perm (Fin i)) (β : Perm (Fin r))
    (v : Fin (i + 1 + r)) : Fin (i + 1 + r) :=
  if hv1 : v.val = i + r then
    ⟨i, by omega⟩
  else if hv2 : r ≤ v.val then
    ⟨(α.symm ⟨v.val - r, by omega⟩).val, by omega⟩
  else
    ⟨i + 1 + (β.symm ⟨v.val, by omega⟩).val, by omega⟩

private lemma skewToFun_of_lt {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r))
    {x : Fin (i + 1 + r)} (hx : x.val < i) :
    (skewToFun i r α β x).val = r + (α ⟨x.val, hx⟩).val := by
  simp only [skewToFun, hx, ↓reduceDIte]

private lemma skewToFun_of_eq {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r))
    {x : Fin (i + 1 + r)} (hx : x.val = i) :
    (skewToFun i r α β x).val = i + r := by
  unfold skewToFun
  rw [dite_eq_right (fun h ↦ by omega), dite_eq_left hx]

private lemma skewToFun_of_gt {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r))
    {x : Fin (i + 1 + r)} (hx : i < x.val) :
    (skewToFun i r α β x).val = (β ⟨x.val - (i + 1), by omega⟩).val := by
  unfold skewToFun
  rw [dite_eq_right (fun h ↦ by omega), dite_eq_right (fun h ↦ by omega)]

private lemma skewInvFun_of_eq {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r))
    {v : Fin (i + 1 + r)} (hv : v.val = i + r) :
    (skewInvFun i r α β v).val = i := by
  simp only [skewInvFun, hv, ↓reduceDIte]

private lemma skewInvFun_of_ge {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r))
    {v : Fin (i + 1 + r)} (hv1 : v.val ≠ i + r) (hv2 : r ≤ v.val) :
    (skewInvFun i r α β v).val = (α.symm ⟨v.val - r, by omega⟩).val := by
  simp only [skewInvFun, hv1, hv2, ↓reduceDIte]

private lemma skewInvFun_of_lt {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r))
    {v : Fin (i + 1 + r)} (hv : v.val < r) :
    (skewInvFun i r α β v).val = i + 1 + (β.symm ⟨v.val, by omega⟩).val := by
  unfold skewInvFun
  rw [dite_eq_right (fun h ↦ by omega), dite_eq_right (fun h ↦ by omega)]

private def skewInsertMax (i r : ℕ) (α : Perm (Fin i)) (β : Perm (Fin r)) :
    Perm (Fin (i + 1 + r)) where
  toFun := skewToFun i r α β
  invFun := skewInvFun i r α β
  left_inv x := by
    ext
    by_cases h1 : x.val < i
    · have hne : (skewToFun i r α β x).val ≠ i + r := by
        rw [skewToFun_of_lt α β h1]
        have hlt : (α ⟨x.val, h1⟩).val < i := (α _).isLt
        omega
      have hge : r ≤ (skewToFun i r α β x).val := by
        rw [skewToFun_of_lt α β h1]; omega
      rw [skewInvFun_of_ge α β hne hge]
      have hs : (⟨(skewToFun i r α β x).val - r, by omega⟩ : Fin i) = α ⟨x.val, h1⟩ := by
        ext; dsimp; rw [skewToFun_of_lt α β h1]; omega
      rw [hs, Equiv.symm_apply_apply]
    · by_cases h2 : x.val = i
      · rw [skewInvFun_of_eq α β (skewToFun_of_eq α β h2)]; exact h2.symm
      · have hlt : (skewToFun i r α β x).val < r := by
          rw [skewToFun_of_gt α β (by omega)]; exact (β _).isLt
        rw [skewInvFun_of_lt α β hlt]
        have hs : (⟨(skewToFun i r α β x).val, by omega⟩ : Fin r) =
            β ⟨x.val - (i + 1), by omega⟩ := by
          ext; dsimp; exact skewToFun_of_gt α β (by omega)
        rw [hs, Equiv.symm_apply_apply]; dsimp; omega
  right_inv v := by
    ext
    by_cases hv1 : v.val = i + r
    · rw [skewToFun_of_eq α β (skewInvFun_of_eq α β hv1)]; exact hv1.symm
    · by_cases hv2 : r ≤ v.val
      · have hlt : (skewInvFun i r α β v).val < i := by
          rw [skewInvFun_of_ge α β hv1 hv2]; exact (α.symm _).isLt
        rw [skewToFun_of_lt α β hlt]
        have hs : (⟨(skewInvFun i r α β v).val, hlt⟩ : Fin i) =
            α.symm ⟨v.val - r, by omega⟩ := by
          ext; dsimp; exact skewInvFun_of_ge α β hv1 hv2
        rw [hs, Equiv.apply_symm_apply]; dsimp; omega
      · have hgt : i < (skewInvFun i r α β v).val := by
          rw [skewInvFun_of_lt α β (by omega)]; omega
        rw [skewToFun_of_gt α β hgt]
        have hs : (⟨(skewInvFun i r α β v).val - (i + 1), by omega⟩ : Fin r) =
            β.symm ⟨v.val, by omega⟩ := by
          ext; dsimp; rw [skewInvFun_of_lt α β (by omega)]; omega
        rw [hs, Equiv.apply_symm_apply]

private lemma skewInsertMax_apply_of_lt {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r))
    {x : Fin (i + 1 + r)} (hx : x.val < i) :
    (skewInsertMax i r α β x).val = r + (α ⟨x.val, hx⟩).val :=
  skewToFun_of_lt α β hx

private lemma skewInsertMax_apply_of_eq {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r)) :
    skewInsertMax i r α β ⟨i, by omega⟩ = ⟨i + r, by omega⟩ :=
  Fin.ext (skewToFun_of_eq α β rfl)

private lemma skewInsertMax_apply_of_gt {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r))
    {x : Fin (i + 1 + r)} (hx : i < x.val) :
    (skewInsertMax i r α β x).val = (β ⟨x.val - (i + 1), by omega⟩).val :=
  skewToFun_of_gt α β hx

private lemma skewInsertMax_avoids_perm132_iff {i r : ℕ} (α : Perm (Fin i)) (β : Perm (Fin r)) :
    (skewInsertMax i r α β).AvoidsPattern PatternPerm.perm132 ↔
      α.AvoidsPattern PatternPerm.perm132 ∧ β.AvoidsPattern PatternPerm.perm132 := by
  rw [avoidsPattern_perm132_iff, avoidsPattern_perm132_iff, avoidsPattern_perm132_iff]
  constructor
  · intro h
    refine ⟨fun a b c hab hbc ⟨hac, hcb⟩ ↦ ?_, fun a b c hab hbc ⟨hac, hcb⟩ ↦ ?_⟩
    · refine h ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩
        (Fin.lt_def.mpr hab) (Fin.lt_def.mpr hbc) ⟨?_, ?_⟩
      · rw [Fin.lt_def, skewInsertMax_apply_of_lt _ _ (by dsimp; omega),
          skewInsertMax_apply_of_lt _ _ (by dsimp; omega)]
        exact Nat.add_lt_add_left hac r
      · rw [Fin.lt_def, skewInsertMax_apply_of_lt _ _ (by dsimp; omega),
          skewInsertMax_apply_of_lt _ _ (by dsimp; omega)]
        exact Nat.add_lt_add_left hcb r
    · refine h ⟨i + 1 + a.val, by omega⟩ ⟨i + 1 + b.val, by omega⟩ ⟨i + 1 + c.val, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) ⟨?_, ?_⟩
      · rw [Fin.lt_def, skewInsertMax_apply_of_gt _ _ (by dsimp; omega),
          skewInsertMax_apply_of_gt _ _ (by dsimp; omega)]
        have ha_eq : (⟨i + 1 + a.val - (i + 1), by omega⟩ : Fin r) = a :=
          Fin.ext (by dsimp; omega)
        have hc_eq : (⟨i + 1 + c.val - (i + 1), by omega⟩ : Fin r) = c :=
          Fin.ext (by dsimp; omega)
        rw [ha_eq, hc_eq]; exact hac
      · rw [Fin.lt_def, skewInsertMax_apply_of_gt _ _ (by dsimp; omega),
          skewInsertMax_apply_of_gt _ _ (by dsimp; omega)]
        have hb_eq : (⟨i + 1 + b.val - (i + 1), by omega⟩ : Fin r) = b :=
          Fin.ext (by dsimp; omega)
        have hc_eq : (⟨i + 1 + c.val - (i + 1), by omega⟩ : Fin r) = c :=
          Fin.ext (by dsimp; omega)
        rw [hb_eq, hc_eq]; exact hcb
  · rintro ⟨hα, hβ⟩ a b c hab hbc ⟨hac, hcb⟩
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have hac' : (skewInsertMax i r α β a).val < (skewInsertMax i r α β c).val := hac
    have hcb' : (skewInsertMax i r α β c).val < (skewInsertMax i r α β b).val := hcb
    by_cases hci : c.val < i
    · have hai : a.val < i := Nat.lt_trans hab' (Nat.lt_trans hbc' hci)
      have hbi : b.val < i := Nat.lt_trans hbc' hci
      rw [skewInsertMax_apply_of_lt _ _ hai, skewInsertMax_apply_of_lt _ _ hci] at hac'
      rw [skewInsertMax_apply_of_lt _ _ hbi, skewInsertMax_apply_of_lt _ _ hci] at hcb'
      exact hα ⟨a.val, hai⟩ ⟨b.val, hbi⟩ ⟨c.val, hci⟩ (Fin.lt_def.mpr hab') (Fin.lt_def.mpr hbc')
        ⟨by omega, by omega⟩
    · by_cases hce : c.val = i
      · have hc_eq : c = ⟨i, by omega⟩ := Fin.ext hce
        rw [hc_eq] at hcb'
        have hc_val : (skewInsertMax i r α β ⟨i, by omega⟩).val = i + r :=
          congrArg Fin.val (skewInsertMax_apply_of_eq α β)
        have hlt_b : (skewInsertMax i r α β b).val < i + 1 + r := (skewInsertMax i r α β b).isLt
        omega
      · by_cases hai : a.val < i
        · have hge : r ≤ (skewInsertMax i r α β a).val := by
            rw [skewInsertMax_apply_of_lt _ _ hai]; omega
          have hlt : (skewInsertMax i r α β c).val < r := by
            rw [skewInsertMax_apply_of_gt _ _ (by omega)]; exact (β _).isLt
          omega
        · by_cases hae : a.val = i
          · have ha_eq : a = ⟨i, by omega⟩ := Fin.ext hae
            rw [ha_eq] at hac'
            have ha_val : (skewInsertMax i r α β ⟨i, by omega⟩).val = i + r :=
              congrArg Fin.val (skewInsertMax_apply_of_eq α β)
            have hlt_c : (skewInsertMax i r α β c).val < i + 1 + r := (skewInsertMax i r α β c).isLt
            omega
          · rw [skewInsertMax_apply_of_gt _ _ (by omega),
              skewInsertMax_apply_of_gt _ _ (by omega)] at hac' hcb'
            exact hβ ⟨a.val - (i + 1), by omega⟩ ⟨b.val - (i + 1), by omega⟩
              ⟨c.val - (i + 1), by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
              (Fin.lt_def.mpr (by dsimp; omega)) ⟨hac', hcb'⟩

private lemma skewInsertMax_cast_symm_last {i r n : ℕ} (h : i + 1 + r = n + 1)
    (α : Perm (Fin i)) (β : Perm (Fin r)) :
    (permCast h (skewInsertMax i r α β)).symm (Fin.last n) = ⟨i, by omega⟩ := by
  apply (permCast h (skewInsertMax i r α β)).injective
  rw [Equiv.apply_symm_apply]
  ext
  rw [permCast_apply_val]
  have hval : (skewInsertMax i r α β ⟨i, by omega⟩).val = i + r :=
    congrArg Fin.val (skewInsertMax_apply_of_eq α β)
  rw [hval]; simp; omega

private lemma deleteMax_skewInsertMax_of_lt {i r : ℕ} (h : i + 1 + r = (i + r) + 1)
    (α : Perm (Fin i)) (β : Perm (Fin r)) {x : Fin (i + r)} (hx : x.val < i) :
    (deleteMax (permCast h (skewInsertMax i r α β)) x).val = r + (α ⟨x.val, hx⟩).val := by
  let ω := permCast h (skewInsertMax i r α β)
  have hval : (deleteMax ω x).val = (ω ((ω.symm (Fin.last (i + r))).succAbove x)).val :=
    congrArg Fin.val (castSucc_deleteMax ω x)
  have hsymm : ω.symm (Fin.last (i + r)) = ⟨i, by omega⟩ :=
    skewInsertMax_cast_symm_last h α β
  rw [hval, hsymm, Fin.succAbove_of_castSucc_lt _ x (Fin.lt_def.mpr (by dsimp; omega)),
    permCast_apply_val, skewInsertMax_apply_of_lt _ _ (by dsimp; omega)]
  congr 2

private lemma deleteMax_skewInsertMax_of_ge {i r : ℕ} (h : i + 1 + r = (i + r) + 1)
    (α : Perm (Fin i)) (β : Perm (Fin r)) {x : Fin (i + r)} (hx : i ≤ x.val) :
    (deleteMax (permCast h (skewInsertMax i r α β)) x).val = (β ⟨x.val - i, by omega⟩).val := by
  let ω := permCast h (skewInsertMax i r α β)
  have hval : (deleteMax ω x).val = (ω ((ω.symm (Fin.last (i + r))).succAbove x)).val :=
    congrArg Fin.val (castSucc_deleteMax ω x)
  have hsymm : ω.symm (Fin.last (i + r)) = ⟨i, by omega⟩ :=
    skewInsertMax_cast_symm_last h α β
  rw [hval, hsymm, Fin.succAbove_of_le_castSucc _ x (Fin.le_iff_val_le_val.mpr (by dsimp; omega)),
    permCast_apply_val, skewInsertMax_apply_of_gt _ _ (by simp; omega)]
  congr 2; ext; simp

private lemma deleteMax_skewInsertMax_avoids_perm123Star_iff {i r : ℕ}
    (h : i + 1 + r = (i + r) + 1) (α : Perm (Fin i)) (β : Perm (Fin r)) :
    (deleteMax (permCast h (skewInsertMax i r α β))).AvoidsMeshPattern MeshPattern.perm123Star ↔
      α.AvoidsMeshPattern MeshPattern.perm123Star ∧
        β.AvoidsMeshPattern MeshPattern.perm123Star := by
  rw [avoidsMeshPattern_perm123Star_iff, avoidsMeshPattern_perm123Star_iff,
    avoidsMeshPattern_perm123Star_iff]
  constructor
  · intro hdel
    refine ⟨fun a b hb hab hαab hadj ↦ ?_, fun a b hb hab hβab hadj ↦ ?_⟩
    · refine hdel ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (by dsimp; omega) (Fin.lt_def.mpr hab) ?_ ?_
      · rw [Fin.lt_def, deleteMax_skewInsertMax_of_lt h _ _ (by dsimp; omega),
          deleteMax_skewInsertMax_of_lt h _ _ (by dsimp; omega)]
        exact Nat.add_lt_add_left hαab r
      · rw [deleteMax_skewInsertMax_of_lt h _ _ (by dsimp; omega),
          deleteMax_skewInsertMax_of_lt h _ _ (by dsimp; omega)]
        have hb1_eq : (⟨(⟨(⟨b.val, by omega⟩ : Fin (i + r)).val + 1, by dsimp; omega⟩ :
            Fin (i + r)).val, by dsimp; omega⟩ : Fin i) = ⟨b.val + 1, hb⟩ := Fin.ext rfl
        have hb_eq : (⟨(⟨b.val, by omega⟩ : Fin (i + r)).val, by dsimp; omega⟩ : Fin i) = b :=
          Fin.ext rfl
        rw [hb1_eq, hb_eq]; omega
    · refine hdel ⟨i + a.val, by omega⟩ ⟨i + b.val, by omega⟩ (by dsimp; omega)
        (Fin.lt_def.mpr (by dsimp; omega)) ?_ ?_
      · rw [Fin.lt_def, deleteMax_skewInsertMax_of_ge h _ _ (by dsimp; omega),
          deleteMax_skewInsertMax_of_ge h _ _ (by dsimp; omega)]
        have ha_eq : (⟨(⟨i + a.val, by omega⟩ : Fin (i + r)).val - i, by dsimp; omega⟩ : Fin r) =
            a := Fin.ext (by simp)
        have hb_eq : (⟨(⟨i + b.val, by omega⟩ : Fin (i + r)).val - i, by dsimp; omega⟩ : Fin r) =
            b := Fin.ext (by simp)
        rw [ha_eq, hb_eq]; exact hβab
      · rw [deleteMax_skewInsertMax_of_ge h _ _ (by dsimp; omega),
          deleteMax_skewInsertMax_of_ge h _ _ (by dsimp; omega)]
        have hb1_eq : (⟨(⟨(⟨i + b.val, by omega⟩ : Fin (i + r)).val + 1, by dsimp; omega⟩ :
            Fin (i + r)).val - i, by dsimp; omega⟩ : Fin r) = ⟨b.val + 1, hb⟩ :=
          Fin.ext (by simp; omega)
        have hb_eq : (⟨(⟨i + b.val, by omega⟩ : Fin (i + r)).val - i, by dsimp; omega⟩ : Fin r) =
            b := Fin.ext (by simp)
        rw [hb1_eq, hb_eq]; exact hadj
  · rintro ⟨hα, hβ⟩ a b hb hab hwab hadj
    have hab' : a.val < b.val := hab
    have hwab' : (deleteMax (permCast h (skewInsertMax i r α β)) a).val <
        (deleteMax (permCast h (skewInsertMax i r α β)) b).val := hwab
    by_cases hbi : b.val < i
    · have hai : a.val < i := Nat.lt_trans hab' hbi
      by_cases hb1 : b.val + 1 < i
      · rw [deleteMax_skewInsertMax_of_lt h _ _ hai,
          deleteMax_skewInsertMax_of_lt h _ _ hbi] at hwab'
        rw [deleteMax_skewInsertMax_of_lt h _ _ hb1,
          deleteMax_skewInsertMax_of_lt h _ _ hbi] at hadj
        exact hα ⟨a.val, hai⟩ ⟨b.val, hbi⟩ hb1 (Fin.lt_def.mpr hab')
          (Nat.add_lt_add_iff_left.mp hwab') (Nat.add_left_cancel hadj)
      · rw [deleteMax_skewInsertMax_of_ge h _ _ (by dsimp; omega),
          deleteMax_skewInsertMax_of_lt h _ _ hbi] at hadj
        have hlt_r : (β ⟨(⟨b.val + 1, hb⟩ : Fin (i + r)).val - i, by omega⟩).val < r :=
          (β _).isLt
        omega
    · by_cases hai : a.val < i
      · rw [deleteMax_skewInsertMax_of_lt h _ _ hai,
          deleteMax_skewInsertMax_of_ge h _ _ (by omega)] at hwab'
        have hlt_r : (β ⟨b.val - i, by omega⟩).val < r := (β _).isLt
        omega
      · rw [deleteMax_skewInsertMax_of_ge h _ _ (by omega),
          deleteMax_skewInsertMax_of_ge h _ _ (by omega)] at hwab'
        rw [deleteMax_skewInsertMax_of_ge h _ _ (by dsimp; omega),
          deleteMax_skewInsertMax_of_ge h _ _ (by omega)] at hadj
        refine hβ ⟨a.val - i, by omega⟩ ⟨b.val - i, by omega⟩ (by dsimp; omega)
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr hwab') ?_
        have hb1_eq : (⟨(b.val - i) + 1, by omega⟩ : Fin r) =
            ⟨(⟨b.val + 1, hb⟩ : Fin (i + r)).val - i, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hb1_eq]; exact hadj

private lemma skew_left_ge_of_avoids_perm132 {i r : ℕ}
    {ω : Perm (Fin (i + 1 + r))} (hω : ω.AvoidsPattern PatternPerm.perm132)
    (hmax_i : ω ⟨i, by omega⟩ = ⟨i + r, by omega⟩)
    (a : Fin (i + 1 + r)) (ha : a.val < i) :
    r ≤ (ω a).val ∧ (ω a).val < i + r := by
  have hne_last : (ω a).val ≠ i + r := fun h ↦ by
    have heq_last : ω a = ⟨i + r, by omega⟩ := Fin.ext h
    have := congrArg Fin.val (ω.injective (heq_last.trans hmax_i.symm)); dsimp at this; omega
  have hwa_lt : (ω a).val < i + r := by have := (ω a).isLt; omega
  refine ⟨?_, hwa_lt⟩
  have hrb_lt : ∀ b : Fin (i + 1 + r), i < b.val → (ω b).val < (ω a).val := by
    intro b hb
    have hib : (⟨i, by omega⟩ : Fin (i + 1 + r)) < b := Fin.lt_def.mpr hb
    have hab : a < ⟨i, by omega⟩ := Fin.lt_def.mpr ha
    have hwb_ne : (ω b).val ≠ i + r := fun h ↦
      hib.ne' (ω.injective ((Fin.ext h).trans hmax_i.symm))
    have hwb_lt : (ω b).val < i + r := by have := (ω b).isLt; omega
    have hne_ab : (ω b).val ≠ (ω a).val := fun h ↦
      (hab.trans hib).ne' (ω.injective (Fin.ext h))
    by_contra! hle
    have h13 : ω a < ω b := Fin.lt_def.mpr (by omega)
    have h32 : ω b < ω ⟨i, by omega⟩ := by rw [hmax_i]; exact Fin.lt_def.mpr hwb_lt
    exact (avoidsPattern_perm132_iff ω).mp hω a ⟨i, by omega⟩ b hab hib ⟨h13, h32⟩
  let R : Finset (Fin (i + 1 + r)) := Finset.univ.filter fun b ↦ i < b.val
  have hR_card : R.card = r := by
    refine (Finset.card_bij (fun b hb ↦ (⟨b.val - (i + 1), by
          have := (Finset.mem_filter.mp hb).2; have := b.isLt; omega⟩ : Fin r))
        (fun _ _ ↦ Finset.mem_univ _) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_) (fun k _ ↦ ?_)).trans
      (Finset.card_fin r)
    · have h1 := (Finset.mem_filter.mp hb₁).2; have h2 := (Finset.mem_filter.mp hb₂).2
      have hv : b₁.val - (i + 1) = b₂.val - (i + 1) := by simpa [Fin.ext_iff] using h
      exact Fin.ext (by omega)
    · exact ⟨⟨i + 1 + k.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  have hsub : R.image (fun b ↦ (ω b).val) ⊆ Finset.range (ω a).val := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨b, hbR, rfl⟩
    exact Finset.mem_range.mpr (hrb_lt b (Finset.mem_filter.mp hbR).2)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective R (fun b₁ b₂ h ↦ ω.injective (Fin.ext h)), hR_card,
    Finset.card_range] at hle
  exact hle

private lemma skew_right_lt_of_avoids_perm132 {i r : ℕ}
    {ω : Perm (Fin (i + 1 + r))} (hω : ω.AvoidsPattern PatternPerm.perm132)
    (hmax_i : ω ⟨i, by omega⟩ = ⟨i + r, by omega⟩)
    (b : Fin (i + 1 + r)) (hb : i < b.val) :
    (ω b).val < r := by
  by_contra! hge_r
  have hne_last : (ω b).val ≠ i + r := fun h ↦ by
    have heq_last : ω b = ⟨i + r, by omega⟩ := Fin.ext h
    have := congrArg Fin.val (ω.injective (heq_last.trans hmax_i.symm)); dsimp at this; omega
  have hwb_lt : (ω b).val < i + r := by have := (ω b).isLt; omega
  let L : Finset (Fin (i + 1 + r)) := insert b (Finset.univ.filter fun a ↦ a.val < i)
  let T : Finset ℕ := Finset.Ico r (i + r)
  have hL_card : L.card = i + 1 := by
    rw [Finset.card_insert_of_notMem (by simp; omega)]
    have hfilt : (Finset.univ.filter fun a : Fin (i + 1 + r) ↦ a.val < i).card = i := by
      refine (Finset.card_bij (fun a ha ↦ (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin i))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)) (fun k _ ↦ ?_)).trans
        (Finset.card_fin i)
      exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
    omega
  have hsub : L.image (fun x ↦ (ω x).val) ⊆ T := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hxL, rfl⟩
    rcases Finset.mem_insert.mp hxL with hxb | hx_filt
    · rw [hxb]; exact Finset.mem_Ico.mpr ⟨hge_r, hwb_lt⟩
    · exact Finset.mem_Ico.mpr
        (skew_left_ge_of_avoids_perm132 hω hmax_i x (Finset.mem_filter.mp hx_filt).2)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective L (fun x₁ x₂ h ↦ ω.injective (Fin.ext h)), hL_card] at hle
  simp only [T, Nat.card_Ico] at hle
  omega

private lemma exists_skewInsertMax_of_avoids_perm132 {i r : ℕ}
    {ω : Perm (Fin (i + 1 + r))} (hω : ω.AvoidsPattern PatternPerm.perm132)
    (hpos : ω.symm ⟨i + r, by omega⟩ = ⟨i, by omega⟩) :
    ∃ (α : Perm (Fin i)) (β : Perm (Fin r)), skewInsertMax i r α β = ω := by
  have hmax_i : ω ⟨i, by omega⟩ = ⟨i + r, by omega⟩ := by
    rw [← hpos, Equiv.apply_symm_apply]
  have hleft_ge := skew_left_ge_of_avoids_perm132 hω hmax_i
  have hright_lt := skew_right_lt_of_avoids_perm132 hω hmax_i
  have hleft_inv_ge : ∀ v : Fin (i + 1 + r), r ≤ v.val → v.val < i + r → (ω.symm v).val < i := by
    intro v hv1 hv2
    by_contra! hge
    have hne : (ω.symm v).val ≠ i := fun h ↦ by
      have := congrArg (fun z ↦ (ω z).val) (show ω.symm v = ⟨i, by omega⟩ from Fin.ext h)
      rw [Equiv.apply_symm_apply, hmax_i] at this; dsimp at this; omega
    have hlt := hright_lt (ω.symm v) (by omega)
    rw [Equiv.apply_symm_apply] at hlt; omega
  have hright_inv_gt : ∀ v : Fin (i + 1 + r), v.val < r → i < (ω.symm v).val := by
    intro v hv
    by_contra! hle
    have hne : (ω.symm v).val ≠ i := fun h ↦ by
      have := congrArg (fun z ↦ (ω z).val) (show ω.symm v = ⟨i, by omega⟩ from Fin.ext h)
      rw [Equiv.apply_symm_apply, hmax_i] at this; dsimp at this; omega
    have hge := (hleft_ge (ω.symm v) (by omega)).1
    rw [Equiv.apply_symm_apply] at hge; omega
  let α : Perm (Fin i) :=
    { toFun := fun a ↦ ⟨(ω ⟨a.val, by omega⟩).val - r, by
        have := hleft_ge ⟨a.val, by omega⟩ a.isLt; omega⟩
      invFun := fun u ↦ ⟨(ω.symm ⟨r + u.val, by omega⟩).val,
        hleft_inv_ge ⟨r + u.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
      left_inv := fun a ↦ by
        ext; dsimp
        have h1 := hleft_ge ⟨a.val, by omega⟩ a.isLt
        have hs : (⟨r + ((ω ⟨a.val, by omega⟩).val - r), by omega⟩ : Fin (i + 1 + r)) =
            ω ⟨a.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hval := congrArg (fun z : Fin (i + 1 + r) ↦ (ω.symm z).val) hs
        rw [Equiv.symm_apply_apply] at hval
        exact hval
      right_inv := fun u ↦ by
        ext; dsimp
        have hlt_all := (ω.symm ⟨r + u.val, by omega⟩).isLt
        have hs : (⟨(ω.symm ⟨r + u.val, by omega⟩).val, hlt_all⟩ : Fin (i + 1 + r)) =
            ω.symm ⟨r + u.val, by omega⟩ := Fin.ext rfl
        have hval := congrArg (fun z : Fin (i + 1 + r) ↦ (ω z).val) hs
        rw [Equiv.apply_symm_apply] at hval ⊢
        dsimp at hval ⊢; omega }
  let β : Perm (Fin r) :=
    { toFun := fun b ↦ ⟨(ω ⟨i + 1 + b.val, by omega⟩).val,
        hright_lt ⟨i + 1 + b.val, by omega⟩ (by dsimp; omega)⟩
      invFun := fun u ↦ ⟨(ω.symm ⟨u.val, by omega⟩).val - (i + 1), by
        have := hright_inv_gt ⟨u.val, by omega⟩ u.isLt
        have hlt_all := (ω.symm ⟨u.val, by omega⟩).isLt
        omega⟩
      left_inv := fun b ↦ by
        ext; dsimp
        have hlt_all := (ω ⟨i + 1 + b.val, by omega⟩).isLt
        have hs : (⟨(ω ⟨i + 1 + b.val, by omega⟩).val, hlt_all⟩ : Fin (i + 1 + r)) =
            ω ⟨i + 1 + b.val, by omega⟩ := Fin.ext rfl
        have hval := congrArg (fun z : Fin (i + 1 + r) ↦ (ω.symm z).val) hs
        rw [Equiv.symm_apply_apply] at hval ⊢
        dsimp at hval ⊢; omega
      right_inv := fun u ↦ by
        ext; dsimp
        have hgt := hright_inv_gt ⟨u.val, by omega⟩ u.isLt
        have hs : (⟨i + 1 + ((ω.symm ⟨u.val, by omega⟩).val - (i + 1)), by omega⟩ :
            Fin (i + 1 + r)) = ω.symm ⟨u.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hval := congrArg (fun z : Fin (i + 1 + r) ↦ (ω z).val) hs
        rw [Equiv.apply_symm_apply] at hval
        exact hval }
  refine ⟨α, β, ?_⟩
  ext x
  by_cases h1 : x.val < i
  · rw [skewInsertMax_apply_of_lt _ _ h1]
    have := (hleft_ge x h1).1; dsimp [α]; omega
  · by_cases h2 : x.val = i
    · have hx : x = ⟨i, by omega⟩ := Fin.ext h2
      rw [hx, skewInsertMax_apply_of_eq, hmax_i]
    · rw [skewInsertMax_apply_of_gt _ _ (by omega)]
      dsimp [β]
      exact congrArg Fin.val (congrArg ω (Fin.ext (by dsimp; omega)))

private lemma permCast_avoidsPattern_iff {n m : ℕ} (h : n = m) (π : PatternPerm)
    (ω : Perm (Fin n)) :
    (permCast h ω).AvoidsPattern π ↔ ω.AvoidsPattern π := by
  subst h
  have hid : permCast rfl ω = ω := by ext x; rw [permCast_apply_val]
  rw [hid]

private lemma permCast_avoids_perm132_and_del123Star_iff {a b n m : ℕ}
    (ha : a = n + 1) (hb : b = m + 1) (hab : a = b) (ω : Perm (Fin a)) :
    ((permCast hb (permCast hab ω)).AvoidsPattern PatternPerm.perm132 ∧
      (deleteMax (permCast hb (permCast hab ω))).AvoidsMeshPattern MeshPattern.perm123Star) ↔
    ((permCast ha ω).AvoidsPattern PatternPerm.perm132 ∧
      (deleteMax (permCast ha ω)).AvoidsMeshPattern MeshPattern.perm123Star) := by
  subst ha hb
  obtain rfl : n = m := Nat.succ.inj hab
  have hid : ∀ u : Perm (Fin (n + 1)), permCast rfl u = u := fun u ↦ by
    ext x; rw [permCast_apply_val]
  rw [hid, hid]

private lemma card_avoid132_del123Star_eq_sum (m : ℕ) :
    ∑ i ∈ Finset.range (m + 2), gSeq i * gSeq (m + 2 - 1 - i) =
      (Finset.univ.filter fun ω : Perm (Fin (m + 2)) ↦
        ω.AvoidsPattern PatternPerm.perm132 ∧
          (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star).card := by
  let Gi (i : ℕ) : Finset (Perm (Fin i)) := Finset.univ.filter fun α ↦
    α.AvoidsPattern PatternPerm.perm132 ∧ α.AvoidsMeshPattern MeshPattern.perm123Star
  have h1 : ∀ i ∈ Finset.range (m + 2),
      gSeq i * gSeq (m + 2 - 1 - i) = (Gi i ×ˢ Gi (m + 1 - i)).card := by
    intro i _
    rw [Finset.card_product, show m + 2 - 1 - i = m + 1 - i by omega]; rfl
  rw [Finset.sum_congr rfl h1, ← Finset.card_sigma]
  refine Finset.card_bij
    (fun x (hx : x ∈ (Finset.range (m + 2)).sigma fun i ↦ Gi i ×ˢ Gi (m + 1 - i)) ↦
      permCast (by have := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1; omega)
        (skewInsertMax x.1 (m + 1 - x.1) x.2.1 x.2.2))
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun ω hω ↦ ?_)
  · rcases Finset.mem_sigma.mp hx with ⟨hi, hpair⟩
    have hi_lt : x.1 < m + 2 := Finset.mem_range.mp hi
    rcases Finset.mem_product.mp hpair with ⟨hα, hβ⟩
    have hα' := (Finset.mem_filter.mp hα).2
    have hβ' := (Finset.mem_filter.mp hβ).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : x.1 + 1 + (m + 1 - x.1) = m + 2 := by omega
    have hcast1 : x.1 + 1 + (m + 1 - x.1) = (x.1 + (m + 1 - x.1)) + 1 := by omega
    exact (permCast_avoids_perm132_and_del123Star_iff hcast1 rfl hcast _).mpr
      ⟨(permCast_avoidsPattern_iff hcast1 _ _).mpr
          ((skewInsertMax_avoids_perm132_iff x.2.1 x.2.2).mpr ⟨hα'.1, hβ'.1⟩),
        (deleteMax_skewInsertMax_avoids_perm123Star_iff hcast1 x.2.1 x.2.2).mpr
          ⟨hα'.2, hβ'.2⟩⟩
  · have hi1 : x₁.1 < m + 2 := Finset.mem_range.mp (Finset.mem_sigma.mp hx₁).1
    have hi2 : x₂.1 < m + 2 := Finset.mem_range.mp (Finset.mem_sigma.mp hx₂).1
    have hi_eq : x₁.1 = x₂.1 := by
      have h := congrArg (fun u : Perm (Fin (m + 2)) ↦ (u.symm (Fin.last (m + 1))).val) heq
      rw [skewInsertMax_cast_symm_last, skewInsertMax_cast_symm_last] at h; exact h
    rcases x₁ with ⟨i₁, α₁, β₁⟩
    rcases x₂ with ⟨i₂, α₂, β₂⟩
    dsimp at hi_eq; subst hi_eq
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · ext a
      have h := congrArg (fun u : Perm (Fin (m + 2)) ↦ (u ⟨a.val, by omega⟩).val) heq
      rw [permCast_apply_val, permCast_apply_val] at h
      rw [skewInsertMax_apply_of_lt _ _ a.isLt, skewInsertMax_apply_of_lt _ _ a.isLt] at h
      dsimp at h
      exact Nat.add_left_cancel h
    · ext b
      have hb_lt : b.val < m + 1 - i₁ := b.isLt
      have h := congrArg (fun u : Perm (Fin (m + 2)) ↦ (u ⟨i₁ + 1 + b.val, by omega⟩).val) heq
      rw [permCast_apply_val, permCast_apply_val] at h
      dsimp at h
      rw [skewInsertMax_apply_of_gt _ _ (by dsimp; omega),
        skewInsertMax_apply_of_gt _ _ (by dsimp; omega)] at h
      have hs : (⟨i₁ + 1 + b.val - (i₁ + 1), by omega⟩ : Fin (m + 1 - i₁)) = b :=
        Fin.ext (by dsimp; omega)
      rw [hs] at h; exact h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    let i := (ω.symm (Fin.last (m + 1))).val
    have hi_lt : i < m + 2 := (ω.symm (Fin.last (m + 1))).isLt
    have hlen : i + 1 + (m + 1 - i) = m + 2 := by omega
    have hlen1 : i + 1 + (m + 1 - i) = (i + (m + 1 - i)) + 1 := by omega
    let ω₀ : Perm (Fin (i + 1 + (m + 1 - i))) := permCast hlen.symm ω
    have hω₀ : (permCast hlen1 ω₀).AvoidsPattern PatternPerm.perm132 ∧
        (deleteMax (permCast hlen1 ω₀)).AvoidsMeshPattern MeshPattern.perm123Star := by
      have hback : permCast hlen ω₀ = ω := by
        ext x; rw [permCast_apply_val, permCast_apply_val]
      exact (permCast_avoids_perm132_and_del123Star_iff hlen1 rfl hlen ω₀).mp (hback ▸ hω)
    have hpos : ω₀.symm ⟨i + (m + 1 - i), by omega⟩ = ⟨i, by omega⟩ := by
      ext
      rw [permCast_symm_apply_val]
      have hlast : (⟨(⟨i + (m + 1 - i), by omega⟩ : Fin (i + 1 + (m + 1 - i))).val,
          by dsimp; omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by simp; omega)
      rw [hlast]
    obtain ⟨α, β, hskew⟩ := exists_skewInsertMax_of_avoids_perm132
      ((permCast_avoidsPattern_iff hlen1 _ ω₀).mp hω₀.1) hpos
    rw [← hskew] at hω₀
    have hαβ_132 := (skewInsertMax_avoids_perm132_iff α β).mp
      ((permCast_avoidsPattern_iff hlen1 _ _).mp hω₀.1)
    have hαβ_123 := (deleteMax_skewInsertMax_avoids_perm123Star_iff hlen1 α β).mp hω₀.2
    refine ⟨⟨i, ⟨α, β⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi_lt,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαβ_132.1, hαβ_123.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαβ_132.2, hαβ_123.2⟩⟩⟩, ?_⟩
    ext x
    rw [permCast_apply_val, hskew, permCast_apply_val]

/-- Convolution identity `∑_{i < n} g_i g_{n - 1 - i} = g_n + f_n` for all `n ≥ 2`. -/
theorem gSeq_conv_eq_add {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range n, gSeq i * gSeq (n - 1 - i) = gSeq n + fSeq n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let M : Finset (Perm (Fin (m + 2))) := Finset.univ.filter fun ω ↦
    ω.AvoidsPattern PatternPerm.perm132 ∧ (deleteMax ω).AvoidsMeshPattern MeshPattern.perm123Star
  let Gset : Finset (Perm (Fin (m + 2))) := M.filter fun ω ↦
    ω.AvoidsMeshPattern MeshPattern.perm123Star
  let Fset : Finset (Perm (Fin (m + 2))) := M.filter fun ω ↦
    ¬ ω.AvoidsMeshPattern MeshPattern.perm123Star
  have hG_eq : Gset.card = gSeq (m + 2) := by
    dsimp [gSeq]
    congr 1; ext ω
    simp only [Gset, M, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1,
      (deleteMax_avoids_perm132_perm123Star ⟨h1, h2⟩).2⟩, h2⟩⟩
  have hF_eq : Fset.card = fSeq (m + 2) := by
    dsimp [fSeq]
    congr 1; ext ω
    simp only [Fset, M, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h132, hdel123⟩, hnot⟩
      obtain ⟨hp_ge2, hsec_val, _⟩ :=
        symm_last_eq_of_contains_perm123Star_of_deleteMax_avoids hnot hdel123
      let p := ω.symm (Fin.last (m + 1))
      have hs_eq : ω.symm ⟨m, by omega⟩ = ⟨p.val - 1, by omega⟩ := by
        apply ω.injective; rw [Equiv.apply_symm_apply]; exact hsec_val.symm
      refine ⟨h132, ?_, ?_, hdel123⟩ <;> (rw [hs_eq]; dsimp; omega)
    · rintro ⟨h132, hge1, hadj, hdel123⟩
      refine ⟨⟨h132, hdel123⟩, fun hav ↦ ?_⟩
      let s := ω.symm ⟨m, by omega⟩
      let p := ω.symm (Fin.last (m + 1))
      have h0_lt_s : (0 : Fin (m + 2)) < s := Fin.lt_def.mpr hge1
      have hs1_lt : s.val + 1 < m + 2 := hadj ▸ p.isLt
      have hp_eq : p = ⟨s.val + 1, hs1_lt⟩ := Fin.ext hadj
      have hω0_ne_s : ω 0 ≠ ω s := fun h ↦ h0_lt_s.ne (ω.injective h)
      have hω0_lt_s : ω 0 < ω s := by
        have hne_last : ω 0 ≠ Fin.last (m + 1) := fun h ↦ by
          have : p = 0 := (Equiv.symm_apply_eq ω).mpr h.symm
          have := congrArg Fin.val this; dsimp [p] at this; omega
        have hne_m : (ω 0).val ≠ m := fun h ↦
          hω0_ne_s (by rw [Equiv.apply_symm_apply]; exact Fin.ext h)
        have := (ω 0).isLt; have := Fin.val_ne_of_ne hne_last; simp at this
        rw [Equiv.apply_symm_apply]
        exact Fin.lt_def.mpr (by dsimp; omega)
      refine (avoidsMeshPattern_perm123Star_iff ω).mp hav 0 s hs1_lt h0_lt_s hω0_lt_s ?_
      rw [← hp_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; simp
  have hM_card : M.card = gSeq (m + 2) + fSeq (m + 2) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := M) (fun ω ↦ ω.AvoidsMeshPattern MeshPattern.perm123Star)
    rw [hG_eq, hF_eq] at hpart
    exact hpart.symm
  exact (card_avoid132_del123Star_eq_sum m).trans hM_card

/-- Initial value `g_0 = 1`. -/
theorem gSeq_zero : gSeq 0 = 1 := by
  have h : (Finset.univ.filter fun ω : Perm (Fin 0) ↦
      ω.AvoidsPattern PatternPerm.perm132 ∧ ω.AvoidsMeshPattern MeshPattern.perm123Star) =
      {1} := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subsingleton.elim ω 1, iff_true]
    exact ⟨avoidsPattern_zero _ _, avoidsMeshPattern_zero _ _⟩
  rw [gSeq, h, Finset.card_singleton]

/-- Initial value `g_1 = 1`. -/
theorem gSeq_one : gSeq 1 = 1 := by
  have h : (Finset.univ.filter fun ω : Perm (Fin 1) ↦
      ω.AvoidsPattern PatternPerm.perm132 ∧ ω.AvoidsMeshPattern MeshPattern.perm123Star) =
      {1} := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subsingleton.elim ω 1, iff_true]
    exact ⟨avoidsPattern_of_lt _ (by decide), avoidsMeshPattern_of_lt _ (by decide)⟩
  rw [gSeq, h, Finset.card_singleton]

/-- Recurrence relation for OEIS A102407: for `n ≥ 2`,
`g_n + g_{n - 1} = ∑_{i < n} g_i g_{n - 1 - i} + g_{n - 2}`. -/
theorem gSeq_recurrence {n : ℕ} (hn : 2 ≤ n) :
    gSeq n + gSeq (n - 1) =
      ∑ i ∈ Finset.range n, gSeq i * gSeq (n - 1 - i) + gSeq (n - 2) := by
  have h1 := (fSeq_eq_sub hn).1
  have h2 := gSeq_conv_eq_add hn
  omega

private lemma gSeq_succ_succ (m : ℕ) :
    gSeq (m + 2) =
      (∑ i ∈ Finset.range (m + 2), gSeq i * gSeq (m + 1 - i)) + gSeq m - gSeq (m + 1) := by
  have h := gSeq_recurrence (n := m + 2) (by omega)
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  simp only [h1, h2] at h
  omega

end EnumerationAndGeneratingSeries

section A102407Computable

/-- Computable recurrence for the OEIS A102407 sequence (`1, 1, 2, 4, 10, 26, 72, 206, 606, ...`):
`a_0 = a_1 = 1` and `a_{m+2} = (∑_{i < m+2} a_i a_{m+1-i}) + a_m - a_{m+1}`. -/
def a102407 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    (∑ i : Fin (m + 2), a102407 i.val * a102407 (m + 1 - i.val)) + a102407 m - a102407 (m + 1)
decreasing_by
  all_goals (try have := i.isLt); omega

/-- Initial value `a102407 0 = 1`. -/
@[simp] theorem a102407_zero : a102407 0 = 1 := by rw [a102407]

/-- Initial value `a102407 1 = 1`. -/
@[simp] theorem a102407_one : a102407 1 = 1 := by rw [a102407]

/-- Unfolding recurrence for `a102407 (m + 2)` over `Finset.range (m + 2)`. -/
theorem a102407_succ_succ (m : ℕ) :
    a102407 (m + 2) =
      (∑ i ∈ Finset.range (m + 2), a102407 i * a102407 (m + 1 - i)) +
        a102407 m - a102407 (m + 1) := by
  rw [a102407, ← Fin.sum_univ_eq_sum_range (fun i ↦ a102407 i * a102407 (m + 1 - i)) (m + 2)]

/-- For every `n : ℕ`, `g_n = |Av_n(132, 123*)|` equals the `n`-th OEIS A102407 term `a102407 n`. -/
theorem gSeq_eq_a102407 (n : ℕ) : gSeq n = a102407 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact gSeq_zero.trans a102407_zero.symm
    · exact gSeq_one.trans a102407_one.symm
    · rw [gSeq_succ_succ m, a102407_succ_succ m, ih m (by omega), ih (m + 1) (by omega)]
      have hsum : ∑ i ∈ Finset.range (m + 2), gSeq i * gSeq (m + 1 - i) =
          ∑ i ∈ Finset.range (m + 2), a102407 i * a102407 (m + 1 - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi_lt : i < m + 2 := Finset.mem_range.mp hi
          rw [ih i hi_lt, ih (m + 1 - i) (by omega)]
      rw [hsum]

@[simp] private lemma a102407_two : a102407 2 = 2 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, a102407_succ_succ]; simp [Finset.sum_range_succ]

@[simp] private lemma a102407_three : a102407 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, a102407_succ_succ]; simp [Finset.sum_range_succ]

@[simp] private lemma a102407_four : a102407 4 = 10 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, a102407_succ_succ]; simp [Finset.sum_range_succ]

@[simp] private lemma a102407_five : a102407 5 = 26 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, a102407_succ_succ]; simp [Finset.sum_range_succ]

@[simp] private lemma a102407_six : a102407 6 = 72 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, a102407_succ_succ]; simp [Finset.sum_range_succ]

@[simp] private lemma a102407_seven : a102407 7 = 206 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, a102407_succ_succ]; simp [Finset.sum_range_succ]

@[simp] private lemma a102407_eight : a102407 8 = 606 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, a102407_succ_succ]; simp [Finset.sum_range_succ]

/-- Value `g_2 = 2`. -/
theorem gSeq_two : gSeq 2 = 2 := (gSeq_eq_a102407 2).trans a102407_two

/-- Value `g_3 = 4`. -/
theorem gSeq_three : gSeq 3 = 4 := (gSeq_eq_a102407 3).trans a102407_three

/-- Value `g_4 = 10`. -/
theorem gSeq_four : gSeq 4 = 10 := (gSeq_eq_a102407 4).trans a102407_four

/-- Value `g_5 = 26`. -/
theorem gSeq_five : gSeq 5 = 26 := (gSeq_eq_a102407 5).trans a102407_five

/-- Value `g_6 = 72`. -/
theorem gSeq_six : gSeq 6 = 72 := (gSeq_eq_a102407 6).trans a102407_six

/-- Value `g_7 = 206`. -/
theorem gSeq_seven : gSeq 7 = 206 := (gSeq_eq_a102407 7).trans a102407_seven

/-- Value `g_8 = 606`. -/
theorem gSeq_eight : gSeq 8 = 606 := (gSeq_eq_a102407 8).trans a102407_eight

end A102407Computable

noncomputable section GeneratingSeries

/-- Ordinary generating function `G(X) = ∑_{n ≥ 0} g_n X^n` for `g_n = |Av_n(132, 123*)|`. -/
def gSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (gSeq n : ℚ)

/-- The `n`-th coefficient of `gSeries` equals `(gSeq n : ℚ)`. -/
@[simp] theorem coeff_gSeries (n : ℕ) :
    PowerSeries.coeff n gSeries = (gSeq n : ℚ) :=
  PowerSeries.coeff_mk n _

private lemma coeff_one_X_sq_mul (F : PowerSeries ℚ) :
    PowerSeries.coeff 1 (PowerSeries.X ^ 2 * F) = 0 := by
  rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul, PowerSeries.constantCoeff_X, zero_mul]

private lemma coeff_m2_quadratic_rhs (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 2) (PowerSeries.X * F ^ 2 + PowerSeries.X ^ 2 * F +
      (PowerSeries.X + 1)) =
    ∑ x ∈ Finset.range (m + 2), PowerSeries.coeff x F * PowerSeries.coeff (m + 1 - x) F +
      PowerSeries.coeff m F := by
  have hX2 : PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * F) = PowerSeries.coeff m F := by
    rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX1 : PowerSeries.coeff (m + 2) (PowerSeries.X + 1 : PowerSeries ℚ) = 0 := by
    rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_one]; simp
  rw [map_add, map_add, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hX2, hX1, add_zero]

private lemma quadratic_of_rec_ring {R : Type*} [CommRing R] (X G : R)
    (h : G + X * G = X * G ^ 2 + X ^ 2 * G + (X + 1)) :
    X * G ^ 2 + (X ^ 2 - X - 1) * G + (X + 1) = 0 := by
  linear_combination -h

private lemma rec_of_quadratic_ring {R : Type*} [CommRing R] (X F : R)
    (h : X * F ^ 2 + (X ^ 2 - X - 1) * F + (X + 1) = 0) :
    F + X * F = X * F ^ 2 + X ^ 2 * F + (X + 1) := by
  linear_combination -h

private lemma discriminant_of_quadratic_ring {R : Type*} [CommRing R] (X G : R)
    (h : X * G ^ 2 + (X ^ 2 - X - 1) * G + (X + 1) = 0) :
    (1 + X - X ^ 2 - 2 * X * G) ^ 2 = 1 - 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
  linear_combination 4 * X * h

/-- Quadratic functional equation `X G(X)^2 + (X^2 - X - 1) G(X) + (X + 1) = 0` for `gSeries`. -/
theorem gSeries_quadratic_eq :
    PowerSeries.X * gSeries ^ 2 +
      (PowerSeries.X ^ 2 - PowerSeries.X - 1) * gSeries + (PowerSeries.X + 1) = 0 := by
  refine quadratic_of_rec_ring PowerSeries.X gSeries ?_
  apply PowerSeries.ext; intro n
  rcases n with _ | _ | m
  · simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_one]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_gSeries, gSeq_zero]
    norm_num
  · rw [map_add, map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_one_X_sq_mul, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one]
    simp [gSeq_zero, gSeq_one]
  · rw [map_add, PowerSeries.coeff_succ_X_mul, coeff_m2_quadratic_rhs]
    simp only [coeff_gSeries]
    have hnat := gSeq_recurrence (n := m + 2) (by omega)
    have h1 : m + 2 - 1 = m + 1 := by omega
    have h2 : m + 2 - 2 = m := by omega
    simp only [h1, h2] at hnat
    exact_mod_cast hnat

/-- Discriminant identity `(1 + X - X^2 - 2 X G(X))^2 = 1 - 2 X - 5 X^2 - 2 X^3 + X^4`. -/
theorem gSeries_discriminant_eq :
    (1 + PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X * gSeries) ^ 2 =
      1 - 2 * PowerSeries.X - 5 * PowerSeries.X ^ 2 -
        2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 :=
  discriminant_of_quadratic_ring PowerSeries.X gSeries gSeries_quadratic_eq

/-- Uniqueness of `gSeries`: any formal power series `F : PowerSeries ℚ` satisfying the
quadratic equation `X F^2 + (X^2 - X - 1) F + (X + 1) = 0` equals `gSeries`. -/
theorem eq_gSeries_of_quadratic_eq {F : PowerSeries ℚ}
    (hq : PowerSeries.X * F ^ 2 +
      (PowerSeries.X ^ 2 - PowerSeries.X - 1) * F + (PowerSeries.X + 1) = 0) :
    F = gSeries := by
  have hrec : F + PowerSeries.X * F =
      PowerSeries.X * F ^ 2 + PowerSeries.X ^ 2 * F + (PowerSeries.X + 1) :=
    rec_of_quadratic_ring PowerSeries.X F hq
  apply PowerSeries.ext; intro n
  rw [coeff_gSeries]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · have h0 := congrArg (PowerSeries.coeff 0) hrec
      simp [gSeq_zero] at h0 ⊢; linarith
    · have h0 := ih 0 (by decide)
      have h1 := congrArg (PowerSeries.coeff 1) hrec
      rw [map_add, map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        coeff_one_X_sq_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one] at h1
      simp [h0, gSeq_zero, gSeq_one] at h1 ⊢; linarith
    · have hm2 := congrArg (PowerSeries.coeff (m + 2)) hrec
      rw [map_add, PowerSeries.coeff_succ_X_mul, coeff_m2_quadratic_rhs] at hm2
      have hsum : ∑ x ∈ Finset.range (m + 2),
          PowerSeries.coeff x F * PowerSeries.coeff (m + 1 - x) F =
          ∑ x ∈ Finset.range (m + 2), (gSeq x : ℚ) * (gSeq (m + 1 - x) : ℚ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hx_lt : x < m + 2 := Finset.mem_range.mp hx
          rw [ih x hx_lt, ih (m + 1 - x) (by omega)]
      rw [hsum, ih (m + 1) (by omega), ih m (by omega)] at hm2
      have hnat : (gSeq (m + 2) : ℚ) + (gSeq (m + 1) : ℚ) =
          ∑ x ∈ Finset.range (m + 2), (gSeq x : ℚ) * (gSeq (m + 1 - x) : ℚ) +
            (gSeq m : ℚ) := by
        have h := gSeq_recurrence (n := m + 2) (by omega)
        have h1 : m + 2 - 1 = m + 1 := by omega
        have h2 : m + 2 - 2 = m := by omega
        simp only [h1, h2] at h
        exact_mod_cast h
      linarith

end GeneratingSeries

end Papers.arxiv_2308_09344
