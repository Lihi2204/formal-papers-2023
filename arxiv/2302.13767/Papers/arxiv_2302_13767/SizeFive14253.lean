module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.InsertionHelpers

import Mathlib.Tactic.Linarith

/-!
# Enumeration of `F_n(321, 14253)`

Complete formalization of Subsection 4.1 from Yujie Du and Philip B. Zhang, *On enumeration of
pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v3`, staged in
`Fishburn.tex`), proving under standard Lean axioms that
`|F_n(321, 14253)| = 2 ^ n - n.choose 2 - 1` for every `1 ≤ n`:

- **`π₁ = 1`**: `1 ⊕ τ` reduction to `F_{n-1}(321, 3142)`, giving `2 ^ (n - 2)`.
- **`π₂ = 1`** classified by head value `k₀ = (ω 0).val` (`π₁ = k₀ + 1`):
  `k₀ = 1` gives `2 ^ (n - 3)`; `2 ≤ k₀ ≤ n - 2` gives
  `2 ^ (n - 2 - k₀) + (k₀ - 1) * (2 ^ (n - 1 - k₀) - 1)` (with `3 * n - 10` at `π₁ = n - 2` and
  `n - 2` at `π₁ = n - 1`); and `k₀ = n - 1` gives `1`.

## Main declarations

- `Papers.arxiv_2302_13767.fishburnAvoidingPos2Head14253`: head-value slice of `F_n^{(2)}`.
- `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_perm14253`,
  `Papers.arxiv_2302_13767.card_pos2_perm14253_head_one`,
  `Papers.arxiv_2302_13767.card_pos2_perm14253_head_mid`,
  `Papers.arxiv_2302_13767.card_pos2_perm14253_head_sub_three`,
  `Papers.arxiv_2302_13767.card_pos2_perm14253_head_sub_two`,
  `Papers.arxiv_2302_13767.card_pos2_perm14253_head_last`: subcase enumerations.
- `Papers.arxiv_2302_13767.thm_321_14253`, `Papers.arxiv_2302_13767.thm_321_14253_int`:
  main enumeration `|F_n(321, 14253)| = 2 ^ n - n.choose 2 - 1` (`1 ≤ n`).
- `Papers.arxiv_2302_13767.size_five_14253_witnesses`: concrete `Fin 4` evaluation witnesses.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v3`), Subsection 4.1:
  Theorem  (lines 851–856) and proof (lines 876–947).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section DirectSumAndOrderHelpers

private lemma isFishburn_castPerm_local {a b : ℕ} (h : a = b) (σ : Perm (Fin a)) :
    (castPerm h σ).IsFishburn ↔ σ.IsFishburn := by subst h; rw [castPerm_refl]

private lemma perm231_le_perm14253 : PatternPerm.perm231 ≤ perm14253 := by decide
private lemma perm3142_le_perm14253 : PatternPerm.perm3142 ≤ perm14253 := by decide

private lemma eq_perm1_and_perm3142_of_perm14253_eq_directSum {π₁ π₂ : PatternPerm}
    (h : perm14253 = π₁.directSum π₂) :
    π₁ = PatternPerm.perm1 ∧ π₂ = PatternPerm.perm3142 := by
  have hr_pos : 0 < π₁.size := π₁.size_pos
  have h2_pos : 0 < π₂.size := π₂.size_pos
  have hsz : 5 = π₁.size + π₂.size := by
    simpa only [size_perm14253, PatternPerm.size_directSum] using congrArg PatternPerm.size h
  by_cases hr1 : π₁.size = 1
  · have h1 : π₁ = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one hr1
    subst h1
    exact ⟨rfl, (directSum_cancel_left (perm14253_eq_directSum.symm.trans h)).symm⟩
  · exfalso
    have hv1 := (PatternPerm.ext_iff.mp h).2 ⟨1, by decide⟩
    have hv4 := (PatternPerm.ext_iff.mp h).2 ⟨4, by decide⟩
    rw [PatternPerm.val_perm_directSum] at hv1 hv4
    have hlt1 : (((⟨1, by decide⟩ : Fin perm14253.size).cast
        (congrArg PatternPerm.size h)).val < π₁.size) := by simp only [Fin.val_cast]; omega
    have hge4 : ¬ (((⟨4, by decide⟩ : Fin perm14253.size).cast
        (congrArg PatternPerm.size h)).val < π₁.size) := by simp only [Fin.val_cast]; omega
    rw [dite_eq_left_of_eq_true (eq_true hlt1)] at hv1
    rw [dite_eq_right_of_eq_false (eq_false hge4)] at hv4
    have hlt_r := (π₁.perm ⟨1, hlt1⟩).isLt
    have hp1 : (perm14253.perm ⟨1, by decide⟩).val = 3 := by decide
    have hp4 : (perm14253.perm ⟨4, by decide⟩).val = 2 := by decide
    rw [hp1] at hv1; rw [hp4] at hv4
    change 3 = (π₁.perm ⟨1, hlt1⟩).val at hv1; omega

private lemma avoidsPattern_directSum_perm14253_iff {a b : ℕ} {σ : Perm (Fin (a + 1))}
    (hσ : σ.AvoidsPattern perm14253) (τ : Perm (Fin b)) :
    (directSum σ τ).AvoidsPattern perm14253 ↔ τ.AvoidsPattern PatternPerm.perm3142 := by
  rw [avoidsPattern_iff, avoidsPattern_iff, containsPattern_directSum_iff]
  refine ⟨fun h hc ↦ h (Or.inr (Or.inr ⟨PatternPerm.perm1, PatternPerm.perm3142,
    perm14253_eq_directSum, containsPattern_perm1 (Nat.succ_pos a) σ, hc⟩)), ?_⟩
  rintro h (hc | hc | ⟨π₁, π₂, heq, _, hc2⟩)
  · exact (avoidsPattern_iff _ _).mp hσ hc
  · exact h (hc.of_le perm3142_le_perm14253)
  · rcases eq_perm1_and_perm3142_of_perm14253_eq_directSum heq with ⟨_, rfl⟩; exact h hc2

private lemma mem_fishburnAvoiding_castPerm_directSum_iff {a b n : ℕ} (h : (a + 1) + b = n)
    {σ : Perm (Fin (a + 1))} (hσ_fb : σ.IsFishburn)
    (hσ_321 : σ.AvoidsPattern PatternPerm.perm321) (hσ_14253 : σ.AvoidsPattern perm14253)
    (τ : Perm (Fin b)) :
    castPerm h (directSum σ τ) ∈ fishburnAvoiding n [PatternPerm.perm321, perm14253] ↔
      τ ∈ fishburnAvoiding b [PatternPerm.perm321, PatternPerm.perm3142] := by
  rw [mem_fishburnAvoiding_pair, mem_fishburnAvoiding_pair, isFishburn_castPerm_local,
    isFishburn_directSum_iff, avoidsPattern_castPerm_iff, avoidsPattern_castPerm_iff,
    avoidsPattern_directSum_perm321_iff, avoidsPattern_directSum_perm14253_iff hσ_14253]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hσ_fb, h1⟩, ⟨hσ_321, h2⟩, h3⟩⟩

private lemma exists_directSum_of_prefix_eq {M r n : ℕ} (hMr : M + r = n) (σ : Perm (Fin M))
    {ω : Perm (Fin n)}
    (hpre : ∀ x : Fin M, (ω ⟨x.val, by have := x.isLt; omega⟩).val = (σ x).val) :
    ∃ τ : Perm (Fin r), ω = castPerm hMr (directSum σ τ) := by
  have hsym_lt : ∀ v : Fin M, (ω.symm ⟨v.val, by have := v.isLt; omega⟩).val < M := fun v ↦ by
    let x := σ.symm v
    have hx : ω ⟨x.val, by have := x.isLt; omega⟩ = ⟨v.val, by have := v.isLt; omega⟩ :=
      Fin.ext ((hpre x).trans (congrArg Fin.val (σ.apply_symm_apply v)))
    rw [(Equiv.symm_apply_eq ω).mpr hx.symm]; exact x.isLt
  have hval_ge : ∀ j : Fin r, M ≤ (ω ⟨M + j.val, by have := j.isLt; omega⟩).val := fun j ↦ by
    by_contra hlt
    have hv := hsym_lt ⟨(ω ⟨M + j.val, by have := j.isLt; omega⟩).val, not_le.mp hlt⟩
    have heq : (⟨(ω ⟨M + j.val, by have := j.isLt; omega⟩).val,
        by have := j.isLt; omega⟩ : Fin n) = ω ⟨M + j.val, by have := j.isLt; omega⟩ := Fin.ext rfl
    rw [heq, Equiv.symm_apply_apply] at hv; dsimp at hv; omega
  have hsym_ge : ∀ u : Fin r, M ≤ (ω.symm ⟨M + u.val, by have := u.isLt; omega⟩).val := fun u ↦ by
    by_contra hlt
    let p := ω.symm ⟨M + u.val, by have := u.isLt; omega⟩
    have h1 := hpre ⟨p.val, not_le.mp hlt⟩
    have hp_eq : (⟨p.val, p.isLt⟩ : Fin n) = p := Fin.ext rfl
    rw [hp_eq, Equiv.apply_symm_apply] at h1
    have h2 := (σ ⟨p.val, not_le.mp hlt⟩).isLt; dsimp at h1; omega
  let τ : Perm (Fin r) :=
    { toFun := fun j ↦ ⟨(ω ⟨M + j.val, by have := j.isLt; omega⟩).val - M,
        by have := hval_ge j; have := (ω ⟨M + j.val, by have := j.isLt; omega⟩).isLt; omega⟩
      invFun := fun u ↦ ⟨(ω.symm ⟨M + u.val, by have := u.isLt; omega⟩).val - M,
        by have := hsym_ge u; have := (ω.symm ⟨M + u.val, by have := u.isLt; omega⟩).isLt; omega⟩
      left_inv := fun j ↦ Fin.ext <| by
        have hg := hval_ge j
        have hidx : (⟨M + ((ω ⟨M + j.val, by have := j.isLt; omega⟩).val - M),
            by have := j.isLt; omega⟩ : Fin n) = ω ⟨M + j.val, by have := j.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only; rw [hidx, Equiv.symm_apply_apply]; dsimp; omega
      right_inv := fun u ↦ Fin.ext <| by
        have hg := hsym_ge u
        have hidx : (⟨M + ((ω.symm ⟨M + u.val, by have := u.isLt; omega⟩).val - M),
            by have := u.isLt; omega⟩ : Fin n) = ω.symm ⟨M + u.val, by have := u.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only; rw [hidx, Equiv.apply_symm_apply]; dsimp; omega }
  have hτ_val : ∀ j : Fin r, (τ j).val = (ω ⟨M + j.val, by have := j.isLt; omega⟩).val - M :=
    fun _ ↦ rfl
  refine ⟨τ, ?_⟩
  ext x; rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
  split_ifs with hx
  · exact (congrArg (fun z ↦ (ω z).val) (Fin.ext rfl : x = ⟨x.val, x.isLt⟩)).trans
      (hpre ⟨x.val, hx⟩)
  · rw [hτ_val]
    have hg := hval_ge ⟨x.val - M, by have := x.isLt; omega⟩
    have hxeq : ω ⟨M + (x.val - M), by have := x.isLt; omega⟩ = ω x :=
      congrArg ω (Fin.ext (by dsimp; omega))
    dsimp only at hg ⊢; rw [hxeq] at hg ⊢; omega

private lemma le_of_strictMono_sub {M : ℕ} {f g : Fin M → ℕ} (hf : StrictMono f)
    (hg : StrictMono g) (h : ∀ a : Fin M, ∃ b : Fin M, f a = g b) : ∀ a : Fin M, g a ≤ f a := by
  suffices hval : ∀ v : ℕ, ∀ hv : v < M, g ⟨v, hv⟩ ≤ f ⟨v, hv⟩ from fun a ↦ hval a.val a.isLt
  intro v; induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv; obtain ⟨b, hb⟩ := h ⟨v, hv⟩; rw [hb]
    refine hg.monotone (Fin.le_def.mpr ?_); dsimp only
    by_cases hv0 : v = 0
    · omega
    · have ih' := ih (v - 1) (by omega) (by omega)
      have hlt : f ⟨v - 1, by omega⟩ < g b :=
        hb ▸ hf (Fin.lt_def.mpr (by dsimp; omega))
      have hlt_b : (⟨v - 1, by omega⟩ : Fin M) < b := hg.lt_iff_lt.mp (lt_of_le_of_lt ih' hlt)
      have hb_lt : v - 1 < b.val := hlt_b; omega

private lemma strictMono_fin_eq_of_image_subset {M : ℕ} {f g : Fin M → ℕ} (hf : StrictMono f)
    (hg : StrictMono g) (hsub : ∀ a : Fin M, ∃ b : Fin M, f a = g b) :
    ∀ a : Fin M, f a = g a := by
  have himg_sub : Finset.univ.image f ⊆ Finset.univ.image g := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    rcases hsub a with ⟨b, hb⟩; exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩
  have hcf : (Finset.univ.image f).card = M := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  have hcg : (Finset.univ.image g).card = M := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
  have himg_eq := Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hsup : ∀ b : Fin M, ∃ a : Fin M, g b = f a := fun b ↦ by
    rcases Finset.mem_image.mp (himg_eq ▸ Finset.mem_image_of_mem g (Finset.mem_univ b)) with
      ⟨a, _, ha⟩
    exact ⟨a, ha.symm⟩
  exact fun a ↦ le_antisymm (le_of_strictMono_sub hg hf hsup a)
    (le_of_strictMono_sub hf hg hsub a)

private lemma isFishburn_of_pred_pos_lt_local {n : ℕ} (ω : Perm (Fin n))
    (hpred : ∀ i k : Fin n, k.val = i.val + 1 → ω i < ω k → 0 < (ω i).val →
      ∃ p : Fin n, p < k ∧ (ω p).val + 1 = (ω i).val) : ω.IsFishburn := by
  rw [isFishburn_iff_forall]; intro i k j hik hkj _ hikv hval
  obtain ⟨p, hpk, hpv⟩ := hpred i k hik hikv (by omega)
  exact (hpk.trans hkj).ne (ω.injective (Fin.ext (by omega)))

end DirectSumAndOrderHelpers

section SingleSitePrefixBlock

private def prefFun (k₀ i s l₀ x : ℕ) : ℕ :=
  if x = 0 then k₀ else if x ≤ i then x - 1 else if x < i + s then k₀ + (x - i)
  else if x = i + s then l₀ else if x ≤ k₀ + s then x - s - 1 else x - 1

private def prefInvFun (k₀ i s l₀ v : ℕ) : ℕ :=
  if v < i then v + 1 else if v < k₀ then v + s + 1 else if v = k₀ then 0
  else if v < k₀ + s then i + (v - k₀) else if v < l₀ then v + 1 else i + s

private lemma prefFun_lt {k₀ i s l₀ x : ℕ} (hi1 : 1 ≤ i) (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀)
    (hx : x < l₀ + 1) : prefFun k₀ i s l₀ x < l₀ + 1 := by
  dsimp only [prefFun]; split_ifs <;> omega

private lemma prefInvFun_lt {k₀ i s l₀ v : ℕ} (hk₀ : 2 ≤ k₀) (hik : i ≤ k₀ - 1)
    (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) (hv : v < l₀ + 1) :
    prefInvFun k₀ i s l₀ v < l₀ + 1 := by
  have hik' : i + 1 ≤ k₀ := by omega
  dsimp only [prefInvFun]; split_ifs <;> omega

private lemma prefInvFun_prefFun {k₀ i s l₀ x : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i)
    (hik : i ≤ k₀ - 1) (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) (hx : x < l₀ + 1) :
    prefInvFun k₀ i s l₀ (prefFun k₀ i s l₀ x) = x := by
  have hik' : i + 1 ≤ k₀ := by omega
  dsimp only [prefFun]; split_ifs <;> (dsimp only [prefInvFun]; split_ifs <;> omega)

private lemma prefFun_prefInvFun {k₀ i s l₀ v : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i)
    (hik : i ≤ k₀ - 1) (hs : 1 ≤ s) (_hl : k₀ + s ≤ l₀) (hv : v < l₀ + 1) :
    prefFun k₀ i s l₀ (prefInvFun k₀ i s l₀ v) = v := by
  have hik' : i + 1 ≤ k₀ := by omega
  by_cases hv1 : v < i
  · have hinv : prefInvFun k₀ i s l₀ v = v + 1 := by
      dsimp only [prefInvFun]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv1 h)]
    rw [hinv]; dsimp only [prefFun]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; omega
  · by_cases hv2 : v < k₀
    · have hinv : prefInvFun k₀ i s l₀ v = v + s + 1 := by
        dsimp only [prefInvFun]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv1), ite_eq_left_iff.mpr (fun h ↦ absurd hv2 h)]
      rw [hinv]; dsimp only [prefFun]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega)]; omega
    · by_cases hv3 : v = k₀
      · have hinv : prefInvFun k₀ i s l₀ v = 0 := by
          dsimp only [prefInvFun]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hv2), ite_eq_left_iff.mpr (fun h ↦ absurd hv3 h)]
        rw [hinv]; dsimp only [prefFun]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact hv3.symm
      · by_cases hv4 : v < k₀ + s
        · have hinv : prefInvFun k₀ i s l₀ v = i + (v - k₀) := by
            dsimp only [prefInvFun]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hv2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hv3),
              ite_eq_left_iff.mpr (fun h ↦ absurd hv4 h)]
          rw [hinv]; dsimp only [prefFun]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by omega)]; omega
        · by_cases hv5 : v < l₀
          · have hinv : prefInvFun k₀ i s l₀ v = v + 1 := by
              dsimp only [prefInvFun]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hv2),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hv3),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hv4),
                ite_eq_left_iff.mpr (fun h ↦ absurd hv5 h)]
            rw [hinv]; dsimp only [prefFun]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega)]; omega
          · have hinv : prefInvFun k₀ i s l₀ v = i + s := by
              dsimp only [prefInvFun]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hv2),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hv3),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hv4),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hv5)]
            rw [hinv]; dsimp only [prefFun]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; omega

private def prefPerm {k₀ i s l₀ : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i) (hik : i ≤ k₀ - 1)
    (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) : Perm (Fin (l₀ + 1)) where
  toFun x := ⟨prefFun k₀ i s l₀ x.val, prefFun_lt hi1 hs hl x.isLt⟩
  invFun v := ⟨prefInvFun k₀ i s l₀ v.val, prefInvFun_lt hk₀ hik hs hl v.isLt⟩
  left_inv x := Fin.ext (prefInvFun_prefFun hk₀ hi1 hik hs hl x.isLt)
  right_inv v := Fin.ext (prefFun_prefInvFun hk₀ hi1 hik hs hl v.isLt)

private lemma val_prefPerm {k₀ i s l₀ : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i) (hik : i ≤ k₀ - 1)
    (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) (x : Fin (l₀ + 1)) :
    (prefPerm hk₀ hi1 hik hs hl x).val = prefFun k₀ i s l₀ x.val := rfl

private lemma val_prefPerm_symm {k₀ i s l₀ : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i) (hik : i ≤ k₀ - 1)
    (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) (v : Fin (l₀ + 1)) :
    ((prefPerm hk₀ hi1 hik hs hl).symm v).val = prefInvFun k₀ i s l₀ v.val := rfl

private lemma prefFun_inv_structure {k₀ i s l₀ x y : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i)
    (hik : i ≤ k₀ - 1) (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) (hy : y ≤ l₀) (hxy : x < y)
    (hinv : prefFun k₀ i s l₀ y < prefFun k₀ i s l₀ x) :
    (x = 0 ∨ (i + 1 ≤ x ∧ x ≤ i + s)) ∧ ¬ (y = 0 ∨ (i + 1 ≤ y ∧ y ≤ i + s)) := by
  have hik' : i + 1 ≤ k₀ := by omega
  have _ := hy
  dsimp only [prefFun] at hinv; split_ifs at hinv <;> omega

private lemma prefPerm_isFishburn {k₀ i s l₀ : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i)
    (hik : i ≤ k₀ - 1) (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) :
    (prefPerm hk₀ hi1 hik hs hl).IsFishburn := by
  have hik' : i + 1 ≤ k₀ := by omega
  let σ := prefPerm hk₀ hi1 hik hs hl
  refine isFishburn_of_pred_pos_lt_local σ fun p q hpq hpqv hp_pos ↦ ?_
  let v := (σ p).val
  have hv_lt : v < l₀ := by
    have hq_lt := (σ q).isLt; have hpq_v : v < (σ q).val := hpqv; omega
  have hp_val : p.val = prefInvFun k₀ i s l₀ v := by
    rw [← σ.symm_apply_apply p, val_prefPerm_symm]
  have hv_ne : v ≠ k₀ := fun hvk ↦ by
    have hp0 : p.val = 0 := by rw [hp_val, hvk]; dsimp [prefInvFun]; split_ifs <;> omega
    have hq1 : q.val = 1 := by omega
    have hqv : (σ q).val = 0 := by rw [val_prefPerm, hq1]; dsimp [prefFun]; split_ifs; omega
    have hpq_v : v < (σ q).val := hpqv; omega
  refine ⟨σ.symm ⟨v - 1, by omega⟩, Fin.lt_def.mpr ?_, ?_⟩
  · change prefInvFun k₀ i s l₀ (v - 1) < q.val
    rw [hpq, hp_val]; dsimp only [prefInvFun]; split_ifs <;> omega
  · have hrv : (σ (σ.symm ⟨v - 1, by omega⟩)).val = v - 1 :=
      congrArg Fin.val (σ.apply_symm_apply _)
    omega

private lemma prefPerm_avoids_perm321 {k₀ i s l₀ : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i)
    (hik : i ≤ k₀ - 1) (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) :
    (prefPerm hk₀ hi1 hik hs hl).AvoidsPattern PatternPerm.perm321 := by
  rw [avoidsPattern_perm321_iff]; intro a b c hab hbc ⟨hcb, hba⟩
  have h1 := prefFun_inv_structure hk₀ hi1 hik hs hl (Nat.lt_succ_iff.mp b.isLt) hab hba
  have h2 := prefFun_inv_structure hk₀ hi1 hik hs hl (Nat.lt_succ_iff.mp c.isLt) hbc hcb
  exact h1.2 h2.1

private lemma prefPerm_avoids_perm14253 {k₀ i s l₀ : ℕ} (hk₀ : 2 ≤ k₀) (hi1 : 1 ≤ i)
    (hik : i ≤ k₀ - 1) (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀) :
    (prefPerm hk₀ hi1 hik hs hl).AvoidsPattern perm14253 := by
  rw [avoidsPattern_perm14253_iff]; intro a b c d e hab hbc hcd hde ⟨_, hce, heb, hbd⟩
  have h1 := prefFun_inv_structure hk₀ hi1 hik hs hl (Nat.lt_succ_iff.mp c.isLt) hbc
    (hce.trans heb)
  have h2 := prefFun_inv_structure hk₀ hi1 hik hs hl (Nat.lt_succ_iff.mp e.isLt) hde
    (heb.trans hbd)
  have hab' : a.val < b.val := hab; have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd; omega

end SingleSitePrefixBlock

section Pos2HeadSlicesAndStructure

/-- The slice of `F_n^{(2)}(321, 14253)` consisting of permutations whose head entry `ω 0` has
0-indexed value `k₀` (1-indexed `π₁ = k₀ + 1`). -/
@[expose] def fishburnAvoidingPos2Head14253 (n k₀ : ℕ) : Finset (Perm (Fin n)) :=
  (fishburnAvoidingPos2 n [perm14253]).filter fun ω ↦ ∃ h : 0 < n, (ω ⟨0, h⟩).val = k₀

/-- Definitional unfolding of `fishburnAvoidingPos2Head14253`. -/
theorem fishburnAvoidingPos2Head14253_def (n k₀ : ℕ) :
    fishburnAvoidingPos2Head14253 n k₀ =
      (fishburnAvoidingPos2 n [perm14253]).filter fun ω ↦ ∃ h : 0 < n, (ω ⟨0, h⟩).val = k₀ := rfl

@[simp, grind =] theorem mem_fishburnAvoidingPos2Head14253 {n k₀ : ℕ} {ω : Perm (Fin n)} :
    ω ∈ fishburnAvoidingPos2Head14253 n k₀ ↔
      ω ∈ fishburnAvoidingPos2 n [perm14253] ∧ ∃ h : 0 < n, (ω ⟨0, h⟩).val = k₀ := by
  simp only [fishburnAvoidingPos2Head14253_def, Finset.mem_filter]

private lemma mem_pos2Head_of_lt {n k₀ : ℕ} (h1 : 1 < n) (ω : Perm (Fin n)) :
    ω ∈ fishburnAvoidingPos2Head14253 n k₀ ↔
      ω ∈ fishburnAvoiding n [PatternPerm.perm321, perm14253] ∧
        (ω ⟨0, by omega⟩).val = k₀ ∧ (ω ⟨1, h1⟩).val = 0 := by
  rw [mem_fishburnAvoidingPos2Head14253, mem_fishburnAvoidingPos2_of_lt h1]
  exact ⟨fun ⟨⟨hmem, hω1⟩, _, hω0⟩ ↦ ⟨hmem, hω0, congrArg Fin.val hω1⟩,
    fun ⟨hmem, hω0, hω1⟩ ↦ ⟨⟨hmem, Fin.ext hω1⟩, by omega, hω0⟩⟩

private lemma pos2_strictMono_below_head {n k₀ : ℕ} (h1 : 1 < n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321) (h0 : (ω ⟨0, by omega⟩).val = k₀)
    (hk_lt : k₀ < n) :
    StrictMono (fun v : Fin k₀ ↦ (ω.symm ⟨v.val, lt_trans v.isLt hk_lt⟩).val) := by
  intro u v huv
  let pu := ω.symm ⟨u.val, lt_trans u.isLt hk_lt⟩
  let pv := ω.symm ⟨v.val, lt_trans v.isLt hk_lt⟩
  have hpu_v : (ω pu).val = u.val := congrArg Fin.val (ω.apply_symm_apply _)
  have hpv_v : (ω pv).val = v.val := congrArg Fin.val (ω.apply_symm_apply _)
  rcases lt_or_gt_of_ne (show pu ≠ pv from fun h ↦ huv.ne (Fin.ext (by
      have heq := congrArg (fun z ↦ (ω z).val) h
      rw [hpu_v, hpv_v] at heq; exact heq))) with hlt | hgt
  · exact Fin.lt_def.mp hlt
  · exfalso
    have hpv_pos : (⟨0, by omega⟩ : Fin n) < pv := Fin.lt_def.mpr <| Nat.pos_of_ne_zero fun hz ↦ by
      have hpz : pv = ⟨0, by omega⟩ := Fin.ext hz
      rw [hpz, h0] at hpv_v; exact absurd hpv_v (ne_of_gt v.isLt)
    exact (avoidsPattern_perm321_iff ω).mp h321 ⟨0, by omega⟩ pv pu hpv_pos hgt
      ⟨Fin.lt_def.mpr (by rw [hpu_v, hpv_v]; exact huv),
       Fin.lt_def.mpr (by rw [hpv_v, h0]; exact v.isLt)⟩

private lemma pos2_symm_ge_add_one {n k₀ : ℕ} (h1 : 1 < n) {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321) (h0 : (ω ⟨0, by omega⟩).val = k₀)
    (hω1 : (ω ⟨1, h1⟩).val = 0) (hk_lt : k₀ < n) (v : Fin k₀) :
    v.val + 1 ≤ (ω.symm ⟨v.val, lt_trans v.isLt hk_lt⟩).val := by
  have hsm := pos2_strictMono_below_head h1 h321 h0 hk_lt
  obtain ⟨r, hr⟩ : ∃ r, v.val = r := ⟨v.val, rfl⟩
  induction r generalizing v with
  | zero =>
    have hv0 : (⟨v.val, lt_trans v.isLt hk_lt⟩ : Fin n) = ω ⟨1, h1⟩ := Fin.ext (hr.trans hω1.symm)
    rw [hv0, Equiv.symm_apply_apply]; dsimp; omega
  | succ r ih =>
    have h1' := ih ⟨r, by omega⟩ rfl
    have h2' : (ω.symm ⟨r, by omega⟩).val < (ω.symm ⟨v.val, lt_trans v.isLt hk_lt⟩).val :=
      hsm (a := ⟨r, by omega⟩) (b := v) (Fin.lt_def.mpr (by dsimp; omega))
    dsimp only at h1'; omega

private lemma pos2_prefix_eq_headLastPerm {n k₀ : ℕ} (h1 : 1 < n) (hk₁ : 1 ≤ k₀) (hk_lt : k₀ < n)
    {ω : Perm (Fin n)} (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h0 : (ω ⟨0, by omega⟩).val = k₀) (hω1 : (ω ⟨1, h1⟩).val = 0)
    (hlast : (ω.symm ⟨k₀ - 1, by omega⟩).val ≤ k₀) (x : Fin (k₀ + 1)) :
    (ω ⟨x.val, by have := x.isLt; omega⟩).val = (headLastPerm k₀ x).val := by
  let f : Fin k₀ → ℕ := fun v ↦ (ω.symm ⟨v.val, lt_trans v.isLt hk_lt⟩).val
  let g : Fin k₀ → ℕ := fun v ↦ v.val + 1
  have hf_sm : StrictMono f := pos2_strictMono_below_head h1 h321 h0 hk_lt
  have hfg : ∀ v : Fin k₀, f v = g v :=
    strictMono_fin_eq_of_image_subset hf_sm (fun _ _ hab ↦ Nat.add_lt_add_right hab 1) fun v ↦ by
      have hge := pos2_symm_ge_add_one h1 h321 h0 hω1 hk_lt v
      have hle : f v ≤ f ⟨k₀ - 1, by omega⟩ :=
        hf_sm.monotone (Fin.le_def.mpr (by have := v.isLt; dsimp; omega))
      have htop : f ⟨k₀ - 1, by omega⟩ ≤ k₀ := hlast
      dsimp only [f] at hge hle htop ⊢
      exact ⟨⟨(ω.symm ⟨v.val, lt_trans v.isLt hk_lt⟩).val - 1, by omega⟩, by dsimp [g]; omega⟩
  by_cases hx0 : x.val = 0
  · have hx_eq : x = 0 := Fin.ext hx0
    have hidx0 : (⟨x.val, by have := x.isLt; omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hx0
    rw [hidx0, h0, hx_eq, headLastPerm_zero, Fin.val_last]
  · rw [val_headLastPerm_of_pos (Nat.pos_of_ne_zero hx0)]
    have hfv := hfg ⟨x.val - 1, by have := x.isLt; omega⟩
    dsimp only [f, g] at hfv
    have hidx : ω.symm ⟨x.val - 1, by have := x.isLt; omega⟩ =
        ⟨x.val, by have := x.isLt; omega⟩ := Fin.ext (by dsimp; omega)
    simpa only [Equiv.apply_symm_apply] using (congrArg (fun z ↦ (ω z).val) hidx).symm

private lemma pos2_mid_case_zero {n k₀ : ℕ} (hn : 4 ≤ n) (hk₁ : 2 ≤ k₀) (hk₂ : k₀ ≤ n - 2)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2Head14253 n k₀)
    (hlast : (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀) :
    ∃ τ : Perm (Fin (n - 1 - k₀)),
      τ ∈ fishburnAvoiding (n - 1 - k₀) [PatternPerm.perm321, PatternPerm.perm3142] ∧
        ω = castPerm (by omega : (k₀ + 1) + (n - 1 - k₀) = n)
          (directSum (headLastPerm k₀) τ) := by
  rcases (mem_pos2Head_of_lt (by omega) ω).mp hω with ⟨hmem, h0, hω1⟩
  rcases mem_fishburnAvoiding_pair.mp hmem with ⟨_, h321, _⟩
  obtain ⟨τ, hω_eq⟩ := exists_directSum_of_prefix_eq (by omega : (k₀ + 1) + (n - 1 - k₀) = n)
    (headLastPerm k₀)
    (pos2_prefix_eq_headLastPerm (by omega) (by omega) (by omega) h321 h0 hω1 (by omega))
  exact ⟨τ, (mem_fishburnAvoiding_castPerm_directSum_iff _ (headLastPerm_isFishburn k₀)
    (headLastPerm_avoidsPattern_perm321 k₀)
    (headLastPerm_avoidsPattern_of_perm231_le k₀ perm231_le_perm14253) τ).mp (hω_eq ▸ hmem),
    hω_eq⟩

private lemma pos2_mid_case_pos {n k₀ : ℕ} (hn : 4 ≤ n) (hk₁ : 2 ≤ k₀) (hk₂ : k₀ ≤ n - 2)
    {ω : Perm (Fin n)} (hω : ω ∈ fishburnAvoidingPos2Head14253 n k₀)
    (hlast_gt : k₀ < (ω.symm ⟨k₀ - 1, by omega⟩).val) :
    ∃ (i s l₀ : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k₀ - 1) (hs1 : 1 ≤ s) (hl1 : k₀ + s ≤ l₀)
      (hl2 : l₀ ≤ n - 1) (τ : Perm (Fin (n - 1 - l₀))),
      τ ∈ fishburnAvoiding (n - 1 - l₀) [PatternPerm.perm321, PatternPerm.perm3142] ∧
        ω = castPerm (by omega : (l₀ + 1) + (n - 1 - l₀) = n)
          (directSum (prefPerm hk₁ hi1 hik hs1 hl1) τ) := by
  rcases (mem_pos2Head_of_lt (by omega) ω).mp hω with ⟨hmem, h0, hω1⟩
  rcases mem_fishburnAvoiding_pair.mp hmem with ⟨hfb, h321, h14253⟩
  let p_last : Fin n := ω.symm ⟨k₀ - 1, by omega⟩
  have hp_last_v : (ω p_last).val = k₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
  let s : ℕ := p_last.val - k₀
  have hs1 : 1 ≤ s := by dsimp [s, p_last]; omega
  have hp_eq : p_last.val = k₀ + s := by dsimp [s, p_last]; omega
  have hks_lt : k₀ + s < n := hp_eq ▸ p_last.isLt
  have hf_sm := pos2_strictMono_below_head (by omega) h321 h0 (by omega : k₀ < n)
  let lowMap : Fin k₀ → Fin n := fun v ↦ ω.symm ⟨v.val, by have := v.isLt; omega⟩
  let V_low : Finset (Fin n) := insert ⟨0, by omega⟩ (Finset.univ.image lowMap)
  have h0_not_img : (⟨0, by omega⟩ : Fin n) ∉ Finset.univ.image lowMap := fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨v, _, hv⟩
    have hv' := congrArg (fun z ↦ (ω z).val) hv
    simp only [lowMap, Equiv.apply_symm_apply, h0] at hv'; exact absurd hv' (ne_of_lt v.isLt)
  have hlow_inj : Function.Injective lowMap := fun a b hab ↦
    Fin.ext (by simpa [lowMap] using congrArg (fun z ↦ (ω z).val) hab)
  have hV_sub : V_low ⊆ Finset.Iic p_last := fun x hx ↦ Finset.mem_Iic.mpr <| by
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact Fin.le_def.mpr (Nat.zero_le _)
    · rcases Finset.mem_image.mp hx_img with ⟨v, _, rfl⟩
      exact Fin.le_def.mpr (hf_sm.monotone (a := v) (b := ⟨k₀ - 1, by omega⟩)
        (Fin.le_def.mpr (by have := v.isLt; dsimp; omega)))
  let U : Finset (Fin n) := Finset.Iic p_last \ V_low
  have hU_card : U.card = s := by
    rw [Finset.card_sdiff_of_subset hV_sub, Fin.card_Iic,
      Finset.card_insert_of_notMem h0_not_img, Finset.card_image_of_injective _ hlow_inj,
      Finset.card_univ, Fintype.card_fin, hp_eq]; omega
  have hU_iff : ∀ x : Fin n, x ∈ U ↔ x < p_last ∧ k₀ < (ω x).val := fun x ↦ by
    simp only [U, Finset.mem_sdiff, Finset.mem_Iic, V_low, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun ⟨hx_le, hx0, hx_low⟩ ↦ ?_, fun ⟨hx_lt, hgt_k⟩ ↦ ?_⟩
    · have hge_k : k₀ ≤ (ω x).val := by
        by_contra hlt; exact hx_low ⟨(ω x).val, not_le.mp hlt⟩ (ω.symm_apply_apply x)
      have hgt_k : k₀ < (ω x).val := lt_of_le_of_ne hge_k fun heq ↦
        hx0 (ω.injective (Fin.ext (heq.symm.trans h0.symm)))
      exact ⟨lt_of_le_of_ne hx_le fun heq ↦ by rw [heq, hp_last_v] at hgt_k; omega, hgt_k⟩
    · refine ⟨hx_lt.le, fun heq ↦ by rw [heq, h0] at hgt_k; omega, fun v hv ↦ ?_⟩
      have hv' := congrArg (fun z ↦ (ω z).val) hv
      simp only [lowMap, Equiv.apply_symm_apply] at hv'; have := v.isLt; omega
  have hU_mono : ∀ x y : Fin n, x ∈ U → y ∈ U → x < y → ω x < ω y := fun x y hx hy hxy ↦ by
    rcases (hU_iff x).mp hx with ⟨_, hxk⟩; rcases (hU_iff y).mp hy with ⟨hyp, hyk⟩
    rcases lt_or_gt_of_ne (fun h ↦ hxy.ne (ω.injective h)) with hlt | hgt
    · exact hlt
    · exact absurd ⟨Fin.lt_def.mpr (by rw [hp_last_v]; omega), hgt⟩
        ((avoidsPattern_perm321_iff ω).mp h321 x y p_last hxy hyp)
  have hU_gt_one : ∀ x : Fin n, x ∈ U → 2 ≤ x.val := fun x hx ↦ by
    have hxk := ((hU_iff x).mp hx).2
    have hne0 : x.val ≠ 0 := fun hz ↦ by
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext hz; rw [hx0, h0] at hxk; omega
    have hne1 : x.val ≠ 1 := fun h1' ↦ by
      have hx1 : x = ⟨1, by omega⟩ := Fin.ext h1'; rw [hx1, hω1] at hxk; omega
    omega
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let u_min := U.min' hU_ne; let u_max := U.max' hU_ne
  have hu_min_mem : u_min ∈ U := U.min'_mem hU_ne
  have hu_max_mem : u_max ∈ U := U.max'_mem hU_ne
  have hU_eq_Icc : U = Finset.Icc u_min u_max := by
    ext z; rw [Finset.mem_Icc]
    refine ⟨fun hz ↦ ⟨U.min'_le z hz, U.le_max' z hz⟩, fun ⟨h1z, h2z⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le h1z with rfl | hmin_lt
    · exact hu_min_mem
    · rcases eq_or_lt_of_le h2z with rfl | hlt_max
      · exact hu_max_mem
      · by_contra hz_not
        have hzp : z < p_last := hlt_max.trans ((hU_iff u_max).mp hu_max_mem).1
        have hzv_le : (ω z).val ≤ k₀ := not_lt.mp fun hgt ↦ hz_not ((hU_iff z).mpr ⟨hzp, hgt⟩)
        have hmin2 := hU_gt_one u_min hu_min_mem
        have h1_lt_min : (⟨1, by omega⟩ : Fin n) < u_min := Fin.lt_def.mpr (by dsimp; omega)
        have h0_lt_z : (⟨0, by omega⟩ : Fin n) < z :=
          (Fin.lt_def.mpr Nat.zero_lt_one).trans (h1_lt_min.trans hmin_lt)
        have hzv_ne0 : (ω z).val ≠ 0 := fun hz0 ↦
          (h1_lt_min.trans hmin_lt).ne' (ω.injective (Fin.ext (hz0.trans hω1.symm)))
        have hzv_nek : (ω z).val ≠ k₀ := fun hzk ↦
          h0_lt_z.ne' (ω.injective (Fin.ext (hzk.trans h0.symm)))
        have hzv_nek1 : (ω z).val ≠ k₀ - 1 := fun hzk1 ↦
          hzp.ne (ω.injective (Fin.ext (hzk1.trans hp_last_v.symm)))
        have hmin_k := ((hU_iff u_min).mp hu_min_mem).2
        exact (avoidsPattern_perm14253_iff ω).mp h14253 ⟨1, by omega⟩ u_min z u_max p_last
          h1_lt_min hmin_lt hlt_max ((hU_iff u_max).mp hu_max_mem).1
          ⟨Fin.lt_def.mpr (by rw [hω1]; omega), Fin.lt_def.mpr (by rw [hp_last_v]; omega),
           Fin.lt_def.mpr (by rw [hp_last_v]; omega),
           hU_mono u_min u_max hu_min_mem hu_max_mem (hmin_lt.trans hlt_max)⟩
  have hu_max_eq : u_max.val = u_min.val + s - 1 := by
    have hc := congrArg Finset.card hU_eq_Icc
    rw [hU_card, Fin.card_Icc] at hc
    have hle : u_min.val ≤ u_max.val := U.min'_le u_max hu_max_mem; omega
  let i : ℕ := u_min.val - 1
  have hmin2 := hU_gt_one u_min hu_min_mem
  have hi1 : 1 ≤ i := by dsimp [i]; omega
  have hik : i ≤ k₀ - 1 := by
    have hlt : u_max.val < p_last.val := ((hU_iff u_max).mp hu_max_mem).1; dsimp [i]; omega
  have hU_mem_val : ∀ x : Fin n, x ∈ U ↔ i + 1 ≤ x.val ∧ x.val ≤ i + s := fun x ↦ by
    rw [hU_eq_Icc, Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp [i]; omega
  let gLow : Fin k₀ → ℕ := fun v ↦ if v.val < i then v.val + 1 else v.val + s + 1
  have hgLow_sm : StrictMono gLow := fun a b hab ↦ by
    have hab' : a.val < b.val := hab; dsimp [gLow]; split_ifs <;> omega
  have hLow_eq : ∀ v : Fin k₀, (lowMap v).val = gLow v :=
    strictMono_fin_eq_of_image_subset hf_sm hgLow_sm fun v ↦ by
      let x := lowMap v
      have hx_le : x.val ≤ k₀ + s := by
        have hx_p : lowMap v ≤ p_last := Finset.mem_Iic.mp (hV_sub (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem lowMap (Finset.mem_univ v))))
        have hx_pv : (lowMap v).val ≤ p_last.val := Fin.le_def.mp hx_p
        dsimp [x]; omega
      have hx_pos : 1 ≤ x.val := by
        have := pos2_symm_ge_add_one (by omega) h321 h0 hω1 (by omega) v; dsimp [x, lowMap]; omega
      have hx_not_U : ¬ (i + 1 ≤ x.val ∧ x.val ≤ i + s) := fun hxU ↦ by
        have hv1 := ((hU_iff x).mp ((hU_mem_val x).mpr hxU)).2
        have hv2 : (ω x).val = v.val := congrArg Fin.val (ω.apply_symm_apply _)
        have := v.isLt; omega
      by_cases hxi : x.val ≤ i
      · exact ⟨⟨x.val - 1, by omega⟩, by dsimp [gLow]; split_ifs <;> omega⟩
      · exact ⟨⟨x.val - s - 1, by omega⟩, by dsimp [gLow]; split_ifs <;> omega⟩
  have hslot_init : ∀ t : ℕ, (ht : t + 1 < s) → (ω ⟨i + 1 + t, by omega⟩).val = k₀ + 1 + t := by
    intro t; induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      let pt : Fin n := ⟨i + 1 + t, by omega⟩
      let pn : Fin n := ⟨i + 1 + (t + 1), by omega⟩
      have hpt_U : pt ∈ U := (hU_mem_val pt).mpr (by dsimp [pt]; omega)
      have hpn_U : pn ∈ U := (hU_mem_val pn).mpr (by dsimp [pn]; omega)
      have hpt_gt : k₀ + t < (ω pt).val := by
        by_cases ht0 : t = 0
        · subst ht0; simpa using ((hU_iff pt).mp hpt_U).2
        · have hprev := ih (t - 1) (by omega) (by omega)
          have hlt := hU_mono ⟨i + 1 + (t - 1), by omega⟩ pt
            ((hU_mem_val _).mpr (by dsimp; omega)) hpt_U (Fin.lt_def.mpr (by dsimp [pt]; omega))
          have hlt' : (ω ⟨i + 1 + (t - 1), by omega⟩).val < (ω pt).val := hlt; omega
      have hptn : ω pt < ω pn :=
        hU_mono pt pn hpt_U hpn_U (Fin.lt_def.mpr (by dsimp [pt, pn]; omega))
      by_contra hne
      have hpt_ne : (ω pt).val ≠ k₀ + 1 + t := hne
      let j : Fin n := ω.symm ⟨(ω pt).val - 1, by have := (ω pt).isLt; omega⟩
      have hjv : (ω j).val = (ω pt).val - 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hj_gt_pn : pn < j := by
        by_contra hj_le
        have hj_U : j ∈ U := (hU_iff j).mpr
          ⟨(not_lt.mp hj_le).trans_lt ((hU_iff pn).mp hpn_U).1, by omega⟩
        have hj_ge : i + 1 ≤ j.val := ((hU_mem_val j).mp hj_U).1
        have hj_le' : j.val ≤ i + 1 + (t + 1) := not_lt.mp hj_le
        have hne_pt : j.val ≠ i + 1 + t := fun h ↦ by
          have hjp : j = pt := Fin.ext h; rw [hjp] at hjv; omega
        have hne_pn : j.val ≠ i + 1 + (t + 1) := fun h ↦ by
          have hjp : j = pn := Fin.ext h
          rw [hjp] at hjv; have : (ω pt).val < (ω pn).val := hptn; omega
        have hj_r := ih (j.val - (i + 1)) (by omega) (by omega)
        have hj_eq : (⟨i + 1 + (j.val - (i + 1)), by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        rw [hj_eq] at hj_r; omega
      exact (isFishburn_iff_forall ω).mp hfb pt pn j (by dsimp [pt, pn]; omega) hj_gt_pn
        (Fin.lt_def.mpr (by omega)) hptn (by omega)
  let p_topU : Fin n := ⟨i + s, by omega⟩
  have hp_topU_mem : p_topU ∈ U := (hU_mem_val p_topU).mpr (by dsimp [p_topU]; omega)
  let l₀ : ℕ := (ω p_topU).val
  have hl2 : l₀ ≤ n - 1 := by have := (ω p_topU).isLt; dsimp [l₀]; omega
  have hl1 : k₀ + s ≤ l₀ := by
    by_cases hs_eq1 : s = 1
    · have hk_lt := ((hU_iff p_topU).mp hp_topU_mem).2; dsimp [l₀]; omega
    · have hprev := hslot_init (s - 2) (by omega)
      have hlt : (ω ⟨i + 1 + (s - 2), by omega⟩).val < l₀ :=
        hU_mono ⟨i + 1 + (s - 2), by omega⟩ p_topU ((hU_mem_val _).mpr (by dsimp; omega))
          hp_topU_mem (Fin.lt_def.mpr (by dsimp [p_topU]; omega))
      omega
  have hpre_init : ∀ x : ℕ, (hx : x ≤ k₀ + s) → (ω ⟨x, by omega⟩).val = prefFun k₀ i s l₀ x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; dsimp [prefFun]; exact h0
    · by_cases hxi : x ≤ i
      · have hxn : x < n := by omega
        have hlow := hLow_eq ⟨x - 1, by omega⟩; dsimp only [gLow] at hlow
        rw [ite_eq_left_iff.mpr (by omega)] at hlow
        have hlow_eq : lowMap ⟨x - 1, by omega⟩ = ⟨x, hxn⟩ := Fin.ext (by dsimp; omega)
        have happ : (ω ⟨x, hxn⟩).val = x - 1 := by
          simpa [lowMap] using (congrArg (fun z ↦ (ω z).val) hlow_eq).symm
        rw [show (⟨x, by omega⟩ : Fin n) = ⟨x, hxn⟩ from rfl, happ]
        dsimp [prefFun]; split_ifs; omega
      · by_cases hxs : x < i + s
        · have hs_val := hslot_init (x - (i + 1)) (by omega)
          have hidx : (⟨i + 1 + (x - (i + 1)), by omega⟩ : Fin n) = ⟨x, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hs_val; dsimp [prefFun]; split_ifs; omega
        · by_cases hxeq : x = i + s
          · rw [(Fin.ext hxeq : (⟨x, by omega⟩ : Fin n) = p_topU)]
            dsimp [prefFun]; split_ifs; omega
          · have hxn : x < n := by omega
            have hlow := hLow_eq ⟨x - s - 1, by omega⟩; dsimp only [gLow] at hlow
            rw [ite_eq_right_iff.mpr (by omega)] at hlow
            have hlow_eq : lowMap ⟨x - s - 1, by omega⟩ = ⟨x, hxn⟩ := Fin.ext (by dsimp; omega)
            have happ : (ω ⟨x, hxn⟩).val = x - s - 1 := by
              simpa [lowMap] using (congrArg (fun z ↦ (ω z).val) hlow_eq).symm
            rw [show (⟨x, by omega⟩ : Fin n) = ⟨x, hxn⟩ from rfl, happ]
            dsimp [prefFun]; split_ifs; omega
  have hmid_gt : ∀ v : ℕ, (hv1 : k₀ + s ≤ v) → (hv2 : v < l₀) →
      k₀ + s < (ω.symm ⟨v, by omega⟩).val := by
    intro v hv1 hv2; by_contra hle
    let q := ω.symm ⟨v, by omega⟩
    have hpre_q := hpre_init q.val (not_lt.mp hle)
    rw [(Fin.ext rfl : (⟨q.val, by omega⟩ : Fin n) = q), Equiv.apply_symm_apply] at hpre_q
    dsimp only [prefFun] at hpre_q; split_ifs at hpre_q <;> omega
  let d : ℕ := l₀ - (k₀ + s)
  let midPos : Fin d → ℕ := fun t ↦ (ω.symm ⟨k₀ + s + t.val, by have := t.isLt; omega⟩).val
  have hmid_sm : StrictMono midPos := fun a b hab ↦ by
    let pa := ω.symm ⟨k₀ + s + a.val, by have := a.isLt; omega⟩
    let pb := ω.symm ⟨k₀ + s + b.val, by have := b.isLt; omega⟩
    have hpa_v : (ω pa).val = k₀ + s + a.val := congrArg Fin.val (ω.apply_symm_apply _)
    have hpb_v : (ω pb).val = k₀ + s + b.val := congrArg Fin.val (ω.apply_symm_apply _)
    rcases lt_or_gt_of_ne (show pa ≠ pb from fun h ↦ hab.ne (Fin.ext (by
        have := congrArg (fun z ↦ (ω z).val) h; rw [hpa_v, hpb_v] at this; omega))) with
      hlt | hgt
    · exact Fin.lt_def.mp hlt
    · exfalso
      have hpb_gt := hmid_gt (k₀ + s + b.val) (by omega) (by have := b.isLt; omega)
      exact (avoidsPattern_perm321_iff ω).mp h321 p_topU pb pa
        (Fin.lt_def.mpr (by dsimp [p_topU]; omega)) hgt
        ⟨Fin.lt_def.mpr (by rw [hpa_v, hpb_v]; exact Nat.add_lt_add_left hab _),
         Fin.lt_def.mpr (by rw [hpb_v]; change k₀ + s + b.val < l₀; have := b.isLt; omega)⟩
  have hmid_eq : ∀ t : Fin d, midPos t = k₀ + s + 1 + t.val := by
    by_cases hd0 : d = 0
    · intro t; exact Fin.elim0 (t.cast hd0)
    · let q_top : Fin n := ω.symm ⟨l₀ - 1, by omega⟩
      have hq_top_v : (ω q_top).val = l₀ - 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hno_gt_l : ∀ y : Fin n, p_last < y → y ≤ q_top →
          k₀ + s ≤ (ω y).val ∧ (ω y).val < l₀ := fun y hyp hyq ↦ by
        have hy_ge : k₀ + s ≤ (ω y).val := by
          by_contra hlt_ks
          by_cases hlt_k : (ω y).val < k₀
          · exact not_le_of_gt hyp (Finset.mem_Iic.mp (hV_sub (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr
                ⟨⟨(ω y).val, hlt_k⟩, Finset.mem_univ _, ω.symm_apply_apply y⟩))))
          · by_cases heq_k : (ω y).val = k₀
            · rw [ω.injective (Fin.ext (heq_k.trans h0.symm))] at hyp
              exact absurd (Fin.lt_def.mp hyp) (Nat.not_lt_zero _)
            · have hs_val := hslot_init ((ω y).val - (k₀ + 1)) (by omega)
              have hyeq : y = ⟨i + 1 + ((ω y).val - (k₀ + 1)), by omega⟩ :=
                ω.injective (Fin.ext (by omega))
              exact lt_asymm hyp (Fin.lt_def.mpr (by rw [hyeq, hp_eq]; dsimp; omega))
        refine ⟨hy_ge, ?_⟩
        rcases eq_or_lt_of_le hyq with rfl | hy_lt_q
        · rw [hq_top_v]; omega
        · by_contra hge_l
          have hgt_l : l₀ < (ω y).val := lt_of_le_of_ne (not_lt.mp hge_l) fun heq ↦
            lt_asymm hyp (ω.injective (Fin.ext heq.symm) ▸ ((hU_iff p_topU).mp hp_topU_mem).1)
          exact (avoidsPattern_perm14253_iff ω).mp h14253 ⟨1, by omega⟩ p_topU p_last y q_top
            (Fin.lt_def.mpr (by dsimp [p_topU]; omega)) ((hU_iff p_topU).mp hp_topU_mem).1 hyp
            hy_lt_q ⟨Fin.lt_def.mpr (by rw [hω1, hp_last_v]; omega),
              Fin.lt_def.mpr (by rw [hp_last_v, hq_top_v]; omega),
              Fin.lt_def.mpr (by rw [hq_top_v]; change l₀ - 1 < l₀; omega), Fin.lt_def.mpr hgt_l⟩
      have hsub_mid : Finset.Ioc p_last q_top ⊆ (Finset.univ : Finset (Fin d)).image
          (fun t ↦ ω.symm ⟨k₀ + s + t.val, by have := t.isLt; omega⟩) := fun y hy ↦ by
        rcases Finset.mem_Ioc.mp hy with ⟨h1y, h2y⟩
        have hb := hno_gt_l y h1y h2y
        refine Finset.mem_image.mpr ⟨⟨(ω y).val - (k₀ + s), by omega⟩, Finset.mem_univ _, ?_⟩
        have hidx : (⟨k₀ + s + ((ω y).val - (k₀ + s)), by omega⟩ : Fin n) = ω y :=
          Fin.ext (by dsimp; omega)
        rw [hidx, Equiv.symm_apply_apply]
      have hcard_le : (Finset.Ioc p_last q_top).card ≤ d :=
        (Finset.card_le_card hsub_mid).trans (Finset.card_image_le.trans (by simp))
      rw [Fin.card_Ioc, hp_eq] at hcard_le
      exact strictMono_fin_eq_of_image_subset hmid_sm (fun _ _ hab ↦ Nat.add_lt_add_left hab _)
        fun t ↦ by
          have ht_gt : k₀ + s < midPos t :=
            hmid_gt (k₀ + s + t.val) (by omega) (by have := t.isLt; omega)
          have ht_le : midPos t ≤ midPos ⟨d - 1, by omega⟩ :=
            hmid_sm.monotone (Fin.le_def.mpr (by have := t.isLt; dsimp; omega))
          have hlast_mid : midPos ⟨d - 1, by omega⟩ = q_top.val := by
            dsimp only [midPos, q_top]; congr 2; ext; dsimp; omega
          exact ⟨⟨midPos t - (k₀ + s + 1), by omega⟩, by dsimp; omega⟩
  have hpre : ∀ x : Fin (l₀ + 1),
      (ω ⟨x.val, by have := x.isLt; omega⟩).val = (prefPerm hk₁ hi1 hik hs1 hl1 x).val := fun x ↦ by
    rw [val_prefPerm]
    by_cases hx_ks : x.val ≤ k₀ + s
    · exact hpre_init x.val hx_ks
    · have hxn : x.val < n := by have := x.isLt; omega
      have hxt : x.val - (k₀ + s + 1) < d := by have := x.isLt; omega
      have hm := hmid_eq ⟨x.val - (k₀ + s + 1), hxt⟩
      dsimp only [midPos] at hm
      have heq_pos :
          ω.symm ⟨k₀ + s + (x.val - (k₀ + s + 1)), by have := x.isLt; omega⟩ = ⟨x.val, hxn⟩ :=
        Fin.ext (by dsimp at hm ⊢; omega)
      have happ : (ω ⟨x.val, hxn⟩).val = k₀ + s + (x.val - (k₀ + s + 1)) := by
        simpa using (congrArg (fun z ↦ (ω z).val) heq_pos).symm
      rw [show (⟨x.val, by have := x.isLt; omega⟩ : Fin n) = ⟨x.val, hxn⟩ from rfl, happ]
      dsimp only [prefFun]; split_ifs <;> omega
  obtain ⟨τ, hω_eq⟩ := exists_directSum_of_prefix_eq
    (by omega : (l₀ + 1) + (n - 1 - l₀) = n) (prefPerm hk₁ hi1 hik hs1 hl1) hpre
  exact ⟨i, s, l₀, hi1, hik, hs1, hl1, hl2, τ, (mem_fishburnAvoiding_castPerm_directSum_iff _
    (prefPerm_isFishburn hk₁ hi1 hik hs1 hl1) (prefPerm_avoids_perm321 hk₁ hi1 hik hs1 hl1)
    (prefPerm_avoids_perm14253 hk₁ hi1 hik hs1 hl1) τ).mp (hω_eq ▸ hmem), hω_eq⟩

end Pos2HeadSlicesAndStructure

section SubcaseEnumerations

private lemma sum_Icc_succ_top {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.Icc a (b + 1), f x) = (∑ x ∈ Finset.Icc a b, f x) + f (b + 1) := by
  have heq : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_succ_bot {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.Icc a b, f x) = f a + ∑ x ∈ Finset.Icc (a + 1) b, f x := by
  have heq : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [heq, Finset.sum_insert (by simp)]

/-- For `2 ≤ n`, `|F_n^{(1)}(321, 14253)| = 2 ^ (n - 2)`. -/
theorem card_fishburnAvoidingPos1_perm14253 {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoidingPos1 n [perm14253]).card = 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (fishburnAvoidingPos1 ((m + 1) + 1) [perm14253]).card = 2 ^ m
  rw [perm14253_eq_directSum, card_fishburnAvoidingPos1_succ_directSum_one,
    lem_3142 (by omega : 1 ≤ m + 1)]; rfl

/-- For `3 ≤ n`, the `π₁ = 2` (`k₀ = 1`) slice of `F_n^{(2)}(321, 14253)` has cardinality
`2 ^ (n - 3)`. -/
theorem card_pos2_perm14253_head_one {n : ℕ} (hn : 3 ≤ n) :
    (fishburnAvoidingPos2Head14253 n 1).card = 2 ^ (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let N := m + 1
  change (fishburnAvoidingPos2Head14253 (N + 2) 1).card = 2 ^ m
  have himg : fishburnAvoidingPos2Head14253 (N + 2) 1 =
      (fishburnAvoiding N [PatternPerm.perm321, PatternPerm.perm3142]).image prependTwoOne := by
    ext ω; rw [Finset.mem_image, mem_pos2Head_of_lt (by omega)]
    have hiff : ∀ τ : Perm (Fin N),
        prependTwoOne τ ∈ fishburnAvoiding (N + 2) [PatternPerm.perm321, perm14253] ↔
          τ ∈ fishburnAvoiding N [PatternPerm.perm321, PatternPerm.perm3142] := fun τ ↦ by
      rw [mem_fishburnAvoiding_pair, mem_fishburnAvoiding_pair, isFishburn_prependTwoOne_iff,
        avoidsPattern_prependTwoOne_perm321_iff, perm14253_eq_directSum,
        avoidsPattern_prependTwoOne_directSum_one_iff τ (by decide)]
    refine ⟨fun ⟨hmem, h0, h1⟩ ↦ ?_, ?_⟩
    · let τ := prependTwoOneEquiv N ⟨ω, Fin.ext h0, Fin.ext h1⟩
      have hpr : prependTwoOne τ = ω :=
        prependTwoOne_prependTwoOneEquiv N ⟨ω, Fin.ext h0, Fin.ext h1⟩
      exact ⟨τ, (hiff τ).mp (hpr.symm ▸ hmem), hpr⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨(hiff τ).mpr hτ, congrArg Fin.val (prependTwoOne_zero τ),
        congrArg Fin.val (prependTwoOne_one τ)⟩
  rw [himg, Finset.card_image_of_injective _ prependTwoOne_injective, lem_3142 (by omega : 1 ≤ N)]
  rfl

/-- For `2 ≤ n`, the `π₁ = n` (`k₀ = n - 1`) slice of `F_n^{(2)}(321, 14253)` has
cardinality `1`. -/
theorem card_pos2_perm14253_head_last {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoidingPos2Head14253 n (n - 1)).card = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let k := m + 1
  change (fishburnAvoidingPos2Head14253 (k + 1) k).card = 1
  have heq_set : fishburnAvoidingPos2Head14253 (k + 1) k = {headLastPerm k} := by
    ext ω; rw [Finset.mem_singleton, mem_pos2Head_of_lt (by omega)]
    refine ⟨fun ⟨hmem, h0, h1⟩ ↦ ?_, ?_⟩
    · rcases mem_fishburnAvoiding_pair.mp hmem with ⟨_, h321, _⟩
      ext x
      exact pos2_prefix_eq_headLastPerm (by omega) (by omega) (by omega) h321 h0 h1
        (Nat.lt_succ_iff.mp (ω.symm ⟨k - 1, by omega⟩).isLt) x
    · rintro rfl
      exact ⟨mem_fishburnAvoiding_pair.mpr ⟨headLastPerm_isFishburn k,
        headLastPerm_avoidsPattern_perm321 k,
        headLastPerm_avoidsPattern_of_perm231_le k perm231_le_perm14253⟩,
        rfl, val_headLastPerm_of_pos Nat.zero_lt_one⟩
  rw [heq_set, Finset.card_singleton]

private def piecePos2Mid (n k₀ i s l₀ : ℕ) : Finset (Perm (Fin n)) :=
  if h : 2 ≤ k₀ ∧ 1 ≤ i ∧ i ≤ k₀ - 1 ∧ 1 ≤ s ∧ k₀ + s ≤ l₀ ∧
      (l₀ + 1) + (n - 1 - l₀) = n then
    (fishburnAvoiding (n - 1 - l₀) [PatternPerm.perm321, PatternPerm.perm3142]).image
      fun τ ↦ castPerm h.2.2.2.2.2
        (directSum (prefPerm h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1) τ)
  else ∅

private lemma castPerm_directSum_prefPerm_params {n k₀ i s l₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hi1 : 1 ≤ i) (hik : i ≤ k₀ - 1) (hs : 1 ≤ s) (hl : k₀ + s ≤ l₀)
    (hln : (l₀ + 1) + (n - 1 - l₀) = n) (τ : Perm (Fin (n - 1 - l₀))) :
    let ω := castPerm hln (directSum (prefPerm hk₀ hi1 hik hs hl) τ)
    (ω ⟨0, by omega⟩).val = k₀ ∧ (ω ⟨1, by omega⟩).val = 0 ∧
      (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀ + s ∧ (ω ⟨i + s, by omega⟩).val = l₀ ∧
      (∀ x : ℕ, (hx1 : 1 ≤ x) → (hxi : x ≤ i) → (ω ⟨x, by omega⟩).val = x - 1) ∧
      k₀ < (ω ⟨i + 1, by omega⟩).val := by
  intro ω
  have hpre : ∀ x : ℕ, (hx : x ≤ l₀) → (ω ⟨x, by omega⟩).val = prefFun k₀ i s l₀ x := fun x hx ↦ by
    dsimp only [ω]; rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
    rw [dite_eq_left_of_eq_true (eq_true (by omega : x < l₀ + 1)), val_prefPerm]
  refine ⟨by rw [hpre 0 (by omega)]; dsimp [prefFun],
    by rw [hpre 1 (by omega)]; dsimp [prefFun]; split_ifs; omega, ?_,
    by rw [hpre (i + s) (by omega)]; dsimp [prefFun]; split_ifs <;> omega,
    fun x hx1 hxi ↦ by rw [hpre x (by omega)]; dsimp [prefFun]; split_ifs <;> omega,
    by rw [hpre (i + 1) (by omega)]; dsimp [prefFun]; split_ifs <;> omega⟩
  have hks : ω ⟨k₀ + s, by omega⟩ = ⟨k₀ - 1, by omega⟩ :=
    Fin.ext (by rw [hpre (k₀ + s) hl]; dsimp [prefFun]; split_ifs <;> omega)
  exact congrArg Fin.val ((Equiv.symm_apply_eq ω).mpr hks.symm)

private lemma disjoint_piecePos2Mid {n k₀ i₁ s₁ l₁ i₂ s₂ l₂ : ℕ}
    (hne : (i₁, s₁, l₁) ≠ (i₂, s₂, l₂)) :
    Disjoint (piecePos2Mid n k₀ i₁ s₁ l₁) (piecePos2Mid n k₀ i₂ s₂ l₂) := by
  rw [Finset.disjoint_left]; intro ω hm1 hm2
  dsimp only [piecePos2Mid] at hm1 hm2
  split_ifs at hm1 with h1; swap; · exact Finset.notMem_empty ω hm1
  split_ifs at hm2 with h2; swap; · exact Finset.notMem_empty ω hm2
  rcases Finset.mem_image.mp hm1 with ⟨τ₁, _, rfl⟩
  rcases Finset.mem_image.mp hm2 with ⟨τ₂, _, heq⟩
  have hp1 := castPerm_directSum_prefPerm_params h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
    h1.2.2.2.2.2 τ₁
  have hp2 := castPerm_directSum_prefPerm_params h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1
    h2.2.2.2.2.2 τ₂
  dsimp only at hp1 hp2
  have hs_eq : s₁ = s₂ := by have hsym2 := hp2.2.2.1; rw [heq, hp1.2.2.1] at hsym2; omega
  have hi_eq : i₁ = i₂ := by
    by_contra hne_i; rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · have hlt_k := hp2.2.2.2.2.1 (i₁ + 1) (by omega) (by omega)
      rw [heq] at hlt_k; have := hp1.2.2.2.2.2; omega
    · have hlt_k := hp1.2.2.2.2.1 (i₂ + 1) (by omega) (by omega)
      have hgt_k := hp2.2.2.2.2.2; rw [heq] at hgt_k; omega
  have hl_eq : l₁ = l₂ := by
    have hl2' := hp2.2.2.2.1; rw [heq] at hl2'
    rw [(Fin.ext (by dsimp; omega) : (⟨i₂ + s₂, by omega⟩ : Fin n) = ⟨i₁ + s₁, by omega⟩)] at hl2'
    exact hp1.2.2.2.1.symm.trans hl2'
  exact hne (by rw [hi_eq, hs_eq, hl_eq])

private lemma card_fishburnAvoiding_zero_perm3142 :
    (fishburnAvoiding 0 [PatternPerm.perm321, PatternPerm.perm3142]).card = 1 := by decide

private lemma sum_pow_two_sub {a b : ℕ} (hab : a ≤ b + 1) :
    (∑ x ∈ Finset.Icc a b, 2 ^ (b - x)) = 2 ^ (b + 1 - a) - 1 := by
  obtain ⟨d, hd⟩ : ∃ d, b + 1 - a = d := ⟨b + 1 - a, rfl⟩
  induction d generalizing a with
  | zero => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hd]; rfl
  | succ d ih =>
    rw [sum_Icc_succ_bot (by omega), ih (by omega) (by omega)]
    have hpow : 2 ^ (b - a) = 2 ^ d := by congr 1; omega
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [hpow, hd, pow_succ', show b + 1 - (a + 1) = d by omega]; omega

/-- For `4 ≤ n` and `2 ≤ k₀ ≤ n - 2` (`3 ≤ π₁ ≤ n - 1`), the `k₀`-slice of
`F_n^{(2)}(321, 14253)` has cardinality
`2 ^ (n - 2 - k₀) + (k₀ - 1) * (2 ^ (n - 1 - k₀) - 1)`. -/
theorem card_pos2_perm14253_head_mid {n k₀ : ℕ} (hn : 4 ≤ n) (hk₁ : 2 ≤ k₀)
    (hk₂ : k₀ ≤ n - 2) :
    (fishburnAvoidingPos2Head14253 n k₀).card =
      2 ^ (n - 2 - k₀) + (k₀ - 1) * (2 ^ (n - 1 - k₀) - 1) := by
  let S := fishburnAvoidingPos2Head14253 n k₀
  let S₀ := S.filter fun ω ↦ (ω.symm ⟨k₀ - 1, by omega⟩).val = k₀
  let S₁ := S.filter fun ω ↦ ¬ ((ω.symm ⟨k₀ - 1, by omega⟩).val = k₀)
  have hsplit : S.card = S₀.card + S₁.card := (Finset.card_filter_add_card_filter_not _).symm
  have hkn : (k₀ + 1) + (n - 1 - k₀) = n := by omega
  have hS₀_eq : S₀ = (fishburnAvoiding (n - 1 - k₀)
      [PatternPerm.perm321, PatternPerm.perm3142]).image
      (fun τ ↦ castPerm hkn (directSum (headLastPerm k₀) τ)) := by
    ext ω; rw [Finset.mem_image]; simp only [S₀, S, Finset.mem_filter]
    refine ⟨fun ⟨hωS, hlast⟩ ↦ ?_, ?_⟩
    · rcases pos2_mid_case_zero hn hk₁ hk₂ hωS hlast with ⟨τ, hτ, hω_eq⟩
      exact ⟨τ, hτ, hω_eq.symm⟩
    · rintro ⟨τ, hτ, rfl⟩
      have h1v : (castPerm hkn (directSum (headLastPerm k₀) τ) ⟨1, by omega⟩).val = 0 := by
        rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
        rw [dite_eq_left_of_eq_true (eq_true (by omega : 1 < k₀ + 1)),
          val_headLastPerm_of_pos Nat.zero_lt_one]
        rfl
      have hk_eq : castPerm hkn (directSum (headLastPerm k₀) τ) ⟨k₀, by omega⟩ =
          ⟨k₀ - 1, by omega⟩ := Fin.ext <| by
        rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
        rw [dite_eq_left_of_eq_true (eq_true (by omega : k₀ < k₀ + 1)),
          val_headLastPerm_of_pos (by dsimp; omega)]
      exact ⟨(mem_pos2Head_of_lt (by omega) _).mpr
        ⟨(mem_fishburnAvoiding_castPerm_directSum_iff hkn (headLastPerm_isFishburn k₀)
          (headLastPerm_avoidsPattern_perm321 k₀)
          (headLastPerm_avoidsPattern_of_perm231_le k₀ perm231_le_perm14253) τ).mpr hτ,
        head_castPerm_directSum_headLastPerm (by omega) hkn τ, h1v⟩,
        congrArg Fin.val ((Equiv.symm_apply_eq _).mpr hk_eq.symm)⟩
  have hS₀_card : S₀.card = 2 ^ (n - 2 - k₀) := by
    rw [hS₀_eq, Finset.card_image_of_injective _
      (fun _ _ heq ↦ (directSum_inj.mp (castPerm_injective hkn heq)).2),
      lem_3142 (by omega : 1 ≤ n - 1 - k₀)]
    congr 1; omega
  let P_idx : Finset (ℕ × Sigma fun _ : ℕ ↦ ℕ) :=
    Finset.Icc 1 (k₀ - 1) ×ˢ (Finset.Icc 1 (n - 1 - k₀)).sigma fun s ↦ Finset.Icc (k₀ + s) (n - 1)
  have hS₁_eq : S₁ = P_idx.biUnion fun p ↦ piecePos2Mid n k₀ p.1 p.2.1 p.2.2 := by
    ext ω; simp only [S₁, Finset.mem_filter, P_idx, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_sigma, Finset.mem_Icc]
    refine ⟨fun ⟨hωS, hne_k⟩ ↦ ?_, ?_⟩
    · rcases (mem_pos2Head_of_lt (by omega) ω).mp hωS with ⟨hmem, h0, h1⟩
      rcases mem_fishburnAvoiding_pair.mp hmem with ⟨_, h321, _⟩
      have hge := pos2_symm_ge_add_one (by omega) h321 h0 h1 (by omega) ⟨k₀ - 1, by omega⟩
      rcases pos2_mid_case_pos hn hk₁ hk₂ hωS (by dsimp at hge; omega) with
        ⟨i, s, l₀, hi1, hik, hs1, hl1, hl2, τ, hτ, hω_eq⟩
      have hln : (l₀ + 1) + (n - 1 - l₀) = n := by omega
      have hs2 : s ≤ n - 1 - k₀ := by omega
      refine ⟨(i, ⟨s, l₀⟩), ⟨⟨hi1, hik⟩, ⟨hs1, hs2⟩, hl1, hl2⟩, ?_⟩
      dsimp only [piecePos2Mid]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hk₁, hi1, hik, hs1, hl1, hln⟩), hω_eq]
      exact Finset.mem_image_of_mem _ hτ
    · rintro ⟨⟨i, ⟨s, l₀⟩⟩, ⟨⟨hi1, hik⟩, ⟨hs1, hs2⟩, hl1, hl2⟩, hm⟩
      dsimp only at hi1 hik hs1 hs2 hl1 hl2
      have hln : (l₀ + 1) + (n - 1 - l₀) = n := by omega
      dsimp only [piecePos2Mid] at hm
      rw [dite_eq_left_of_eq_true (eq_true ⟨hk₁, hi1, hik, hs1, hl1, hln⟩)] at hm
      rcases Finset.mem_image.mp hm with ⟨τ, hτ, rfl⟩
      have hp := castPerm_directSum_prefPerm_params hk₁ hi1 hik hs1 hl1 hln τ
      dsimp only at hp
      exact ⟨(mem_pos2Head_of_lt (by omega) _).mpr ⟨(mem_fishburnAvoiding_castPerm_directSum_iff
        hln (prefPerm_isFishburn hk₁ hi1 hik hs1 hl1)
        (prefPerm_avoids_perm321 hk₁ hi1 hik hs1 hl1)
        (prefPerm_avoids_perm14253 hk₁ hi1 hik hs1 hl1) τ).mpr hτ, hp.1, hp.2.1⟩,
        by rw [hp.2.2.1]; omega⟩
  have hpiece_card : ∀ i s l₀ : ℕ, 1 ≤ i → i ≤ k₀ - 1 → 1 ≤ s → k₀ + s ≤ l₀ → l₀ ≤ n - 1 →
      (piecePos2Mid n k₀ i s l₀).card =
        (fishburnAvoiding (n - 1 - l₀) [PatternPerm.perm321, PatternPerm.perm3142]).card := by
    intro i s l₀ hi1 hik hs1 hl1 hl2
    have hln : (l₀ + 1) + (n - 1 - l₀) = n := by omega
    dsimp only [piecePos2Mid]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hk₁, hi1, hik, hs1, hl1, hln⟩)]
    exact Finset.card_image_of_injective _ fun _ _ heq ↦
      (directSum_inj.mp (castPerm_injective hln heq)).2
  have hS₁_card : S₁.card = (k₀ - 1) * (2 ^ (n - 1 - k₀) - 1) := by
    rw [hS₁_eq, Finset.card_biUnion]
    · dsimp only [P_idx]; rw [Finset.sum_product]
      trans ∑ _i ∈ Finset.Icc 1 (k₀ - 1), (2 ^ (n - 1 - k₀) - 1)
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
        rw [Finset.sum_sigma]
        trans ∑ s ∈ Finset.Icc 1 (n - 1 - k₀), 2 ^ (n - 1 - k₀ - s)
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
          have hn1 : n - 1 = (n - 2) + 1 := by omega
          rw [hn1, sum_Icc_succ_top (by omega), ← hn1,
            hpiece_card i s (n - 1) hi1 hik hs1 (by omega) le_rfl, Nat.sub_self,
            card_fishburnAvoiding_zero_perm3142]
          have hsum_mid : (∑ l₀ ∈ Finset.Icc (k₀ + s) (n - 2),
              (piecePos2Mid n k₀ i s l₀).card) =
              ∑ l₀ ∈ Finset.Icc (k₀ + s) (n - 2), 2 ^ (n - 2 - l₀) :=
            Finset.sum_congr rfl fun l₀ hl₀ ↦ by
              rcases Finset.mem_Icc.mp hl₀ with ⟨hl1, hl2⟩
              rw [hpiece_card i s l₀ hi1 hik hs1 hl1 (by omega),
                lem_3142 (by omega : 1 ≤ n - 1 - l₀)]; congr 1; omega
          rw [hsum_mid, sum_pow_two_sub (by omega)]
          have hexp : n - 2 + 1 - (k₀ + s) = n - 1 - k₀ - s := by omega
          have hpos : 1 ≤ 2 ^ (n - 1 - k₀ - s) := Nat.one_le_two_pow
          rw [hexp]; omega
        · simpa [show n - 1 - k₀ + 1 - 1 = n - 1 - k₀ by omega] using
            sum_pow_two_sub (a := 1) (b := n - 1 - k₀) (by omega)
      · rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    · rintro ⟨i₁, ⟨s₁, l₁⟩⟩ _ ⟨i₂, ⟨s₂, l₂⟩⟩ _ hne
      exact disjoint_piecePos2Mid fun heq ↦ hne <| by
        rcases Prod.mk.inj heq with ⟨rfl, hs⟩; rcases Prod.mk.inj hs with ⟨rfl, rfl⟩; rfl
  rw [hsplit, hS₀_card, hS₁_card]

/-- Explicit `π₁ = n - 2` (`k₀ = n - 3`) count for `6 ≤ n`:
`|fishburnAvoidingPos2Head14253 n (n - 3)| = 3 * n - 10`. -/
theorem card_pos2_perm14253_head_sub_three {n : ℕ} (hn : 6 ≤ n) :
    (fishburnAvoidingPos2Head14253 n (n - 3)).card = 3 * n - 10 := by
  rw [card_pos2_perm14253_head_mid (by omega) (by omega) (by omega)]
  rw [show n - 2 - (n - 3) = 1 by omega, show n - 1 - (n - 3) = 2 by omega]; norm_num; omega

/-- Explicit `π₁ = n - 1` (`k₀ = n - 2`) count for `4 ≤ n`:
`|fishburnAvoidingPos2Head14253 n (n - 2)| = n - 2`. -/
theorem card_pos2_perm14253_head_sub_two {n : ℕ} (hn : 4 ≤ n) :
    (fishburnAvoidingPos2Head14253 n (n - 2)).card = n - 2 := by
  rw [card_pos2_perm14253_head_mid hn (by omega) le_rfl, Nat.sub_self,
    show n - 1 - (n - 2) = 1 by omega]
  norm_num; omega

end SubcaseEnumerations

section MainEnumeration

private lemma choose_succ_two (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl, add_comm]

private lemma sum_sub_one_Icc (M : ℕ) (hM : 1 ≤ M) :
    (∑ k₀ ∈ Finset.Icc 2 M, (k₀ - 1)) + (M + 1) = (M + 1).choose 2 + 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · rw [sum_Icc_succ_top (by omega), Nat.add_sub_cancel, choose_succ_two (m + 1)]
      have ih' := ih (Nat.pos_of_ne_zero hm0)
      omega

private lemma choose_two_le_pow (n : ℕ) (hn : 1 ≤ n) : n.choose 2 + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have ih' := ih (Nat.pos_of_ne_zero hm0)
      rw [choose_succ_two m, pow_succ]
      have hm_lt : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
      omega

private lemma total_sum_closed_form (M : ℕ) (hM : 1 ≤ M) :
    2 ^ M + 2 ^ (M - 1) +
        (∑ k₀ ∈ Finset.Icc 2 M, (2 ^ (M - k₀) + (k₀ - 1) * (2 ^ (M + 1 - k₀) - 1))) + 1 =
      2 ^ (M + 2) - (M + 2).choose 2 - 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have ih' := ih hm1
      rw [sum_Icc_succ_top (by omega)]
      have htop : 2 ^ (m + 1 - (m + 1)) + (m + 1 - 1) * (2 ^ (m + 1 + 1 - (m + 1)) - 1) =
          m + 1 := by
        rw [Nat.sub_self, show m + 1 + 1 - (m + 1) = 1 by omega]; norm_num; omega
      have hrec : (∑ k₀ ∈ Finset.Icc 2 m,
            (2 ^ (m + 1 - k₀) + (k₀ - 1) * (2 ^ (m + 2 - k₀) - 1))) =
          2 * (∑ k₀ ∈ Finset.Icc 2 m, (2 ^ (m - k₀) + (k₀ - 1) * (2 ^ (m + 1 - k₀) - 1))) +
            ∑ k₀ ∈ Finset.Icc 2 m, (k₀ - 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
        rcases Finset.mem_Icc.mp hk₀ with ⟨hk₁, hk₂⟩
        have hp1 : 2 ^ (m + 1 - k₀) = 2 * 2 ^ (m - k₀) := by rw [← pow_succ']; congr 1; omega
        have hp2 : 2 ^ (m + 2 - k₀) = 4 * 2 ^ (m - k₀) := by
          rw [show m + 2 - k₀ = (m - k₀) + 2 by omega, pow_add]; ring
        have hp_pos : 1 ≤ 2 ^ (m - k₀) := Nat.one_le_two_pow
        rw [hp1, hp2]
        zify [show 1 ≤ 4 * 2 ^ (m - k₀) by omega, show 1 ≤ 2 * 2 ^ (m - k₀) by omega]; ring
      rw [htop]
      change 2 ^ (m + 1) + 2 ^ m + ((∑ k₀ ∈ Finset.Icc 2 m,
          (2 ^ (m + 1 - k₀) + (k₀ - 1) * (2 ^ (m + 2 - k₀) - 1))) + (m + 1)) + 1 =
        2 ^ (m + 3) - (m + 3).choose 2 - 1
      rw [hrec]
      have htri := sum_sub_one_Icc m hm1
      have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have hpowm : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hpow3 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := pow_succ' 2 (m + 2)
      have hch1 : (m + 3).choose 2 = (m + 2).choose 2 + (m + 2) := choose_succ_two (m + 2)
      have hch2 : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := choose_succ_two (m + 1)
      have hle_m2 := choose_two_le_pow (m + 2) (by omega)
      have hle_m3 := choose_two_le_pow (m + 3) (by omega)
      omega

private lemma card_pos2_perm14253_eq_sum_heads {n : ℕ} (hn : 4 ≤ n) :
    (fishburnAvoidingPos2 n [perm14253]).card =
      2 ^ (n - 3) +
        (∑ k₀ ∈ Finset.Icc 2 (n - 2),
          (2 ^ (n - 2 - k₀) + (k₀ - 1) * (2 ^ (n - 1 - k₀) - 1))) + 1 := by
  have hpart : fishburnAvoidingPos2 n [perm14253] =
      (Finset.Icc 1 (n - 1)).biUnion (fishburnAvoidingPos2Head14253 n) := by
    ext ω; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_fishburnAvoidingPos2Head14253]
    refine ⟨fun hω ↦ ?_, fun ⟨_, _, hω, _⟩ ↦ hω⟩
    rcases (mem_fishburnAvoidingPos2_of_lt (by omega) [perm14253] ω).mp hω with ⟨_, h1⟩
    have hk0_pos : 1 ≤ (ω ⟨0, by omega⟩).val := Nat.pos_of_ne_zero fun hz ↦ by
      have hv := congrArg Fin.val (ω.injective (Fin.ext (hz.trans (congrArg Fin.val h1).symm)))
      dsimp at hv; omega
    have hk0_lt := (ω ⟨0, by omega⟩).isLt
    exact ⟨(ω ⟨0, by omega⟩).val, ⟨hk0_pos, by omega⟩, hω, by omega, rfl⟩
  rw [hpart, Finset.card_biUnion]
  · have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [sum_Icc_succ_bot (by omega), hn1, sum_Icc_succ_top (by omega), ← hn1,
      card_pos2_perm14253_head_one (by omega), card_pos2_perm14253_head_last (by omega)]
    have hmid_sum : (∑ x ∈ Finset.Icc 2 (n - 2), (fishburnAvoidingPos2Head14253 n x).card) =
        ∑ k₀ ∈ Finset.Icc 2 (n - 2),
          (2 ^ (n - 2 - k₀) + (k₀ - 1) * (2 ^ (n - 1 - k₀) - 1)) :=
      Finset.sum_congr rfl fun k₀ hk₀ ↦
        card_pos2_perm14253_head_mid hn (Finset.mem_Icc.mp hk₀).1 (Finset.mem_Icc.mp hk₀).2
    rw [hmid_sum]; omega
  · intro a _ b _ hab
    change Disjoint _ _; rw [Finset.disjoint_left]; intro ω ha hb
    rcases (mem_fishburnAvoidingPos2Head14253.mp ha).2 with ⟨_, rfl⟩
    rcases (mem_fishburnAvoidingPos2Head14253.mp hb).2 with ⟨_, hb'⟩
    exact hab hb'

/-- For `1 ≤ n`, `|F_n(321, 14253)| = 2 ^ n - n.choose 2 - 1`. -/
theorem thm_321_14253 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, perm14253]).card = 2 ^ n - n.choose 2 - 1 := by
  by_cases hn4 : n < 4
  · match n, hn, hn4 with | 1, _, _ => decide | 2, _, _ => decide | 3, _, _ => decide
  · have hge4 : 4 ≤ n := not_lt.mp hn4
    rw [card_fishburnAvoiding_perm321_eq_add hn, card_fishburnAvoidingPos1_perm14253 (by omega),
      card_pos2_perm14253_eq_sum_heads hge4]
    have hcf := total_sum_closed_form (n - 2) (by omega)
    rw [show n - 2 - 1 = n - 3 by omega, show n - 2 + 1 = n - 1 by omega,
      show n - 2 + 2 = n by omega] at hcf
    rw [← hcf]; omega

/-- Integer-valued formulation of `|F_n(321, 14253)| = 2 ^ n - n.choose 2 - 1` for `1 ≤ n`. -/
theorem thm_321_14253_int {n : ℕ} (hn : 1 ≤ n) :
    ((fishburnAvoiding n [PatternPerm.perm321, perm14253]).card : ℤ) =
      (2 : ℤ) ^ n - (n.choose 2 : ℤ) - 1 := by
  rw [thm_321_14253 hn]
  have hle := choose_two_le_pow n hn
  zify [show n.choose 2 ≤ 2 ^ n by omega, show 1 ≤ 2 ^ n - n.choose 2 by omega]

end MainEnumeration

section NonVacuityWitnesses

/-- Concrete `Fin 4` evaluation witnesses for `F_n(321, 14253)` and its `Pos1`/`Pos2` slices. -/
theorem size_five_14253_witnesses :
    (fishburnAvoiding 4 [PatternPerm.perm321, perm14253]).card = 9 ∧
      (fishburnAvoidingPos1 4 [perm14253]).card = 4 ∧
      (fishburnAvoidingPos2 4 [perm14253]).card = 5 ∧
      (fishburnAvoidingPos2Head14253 4 1).card = 2 ∧
      (fishburnAvoidingPos2Head14253 4 2).card = 2 ∧
      (fishburnAvoidingPos2Head14253 4 3).card = 1 := by
  decide

end NonVacuityWitnesses

end Papers.arxiv_2302_13767
