module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_15520.BrooksSpaces
public import Papers.arxiv_2306_15520.GroupLinearIndep

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Ring

/-!
# Linear Independence of Brooks Counting Quasimorphism Bases

Linear independence of Brooks counting quasimorphisms `{quotBrooksQuasi 𝕜 α w | w ∈ W}` for
any Brooks basis representative set `W` satisfying `FreeGroup.IsBrooksBasisSet a₁ a₂ W` in
`FreeGroup.quotBrooks` over any non-ultrametric normed field, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_15520.FreeGroup.linearIndependent_quotBrooksQuasi_of_isBrooksBasisSet`.

## Source correspondence

- `\label{lemm:bind}` (`main.tex`):
  `FreeGroup.linearIndependent_quotBrooksQuasi_of_isBrooksBasisSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

namespace FreeGroup

section LinearIndependence

variable {α : Type*}

private lemma brooks_singleton_coeff_zero {𝕜 : Type*} [Ring 𝕜] [DecidableEq α]
    {W : Set (_root_.FreeGroup α)} {a₁ a₂ a : α} (hW : IsBrooksBasisSet a₁ a₂ W)
    (ha_pre : _root_.FreeGroup.of a ∈ brooksPreWords a₁ a₂) (s : Finset W) (g : W → 𝕜)
    (hsum : (∑ w ∈ s.filter (fun w ↦ w.1 = _root_.FreeGroup.of a ∨ w.1 = (_root_.FreeGroup.of a)⁻¹),
      if w.1 = _root_.FreeGroup.of a then g w else -g w) = 0) :
    ∀ w ∈ s.filter (fun w ↦ w.1 = _root_.FreeGroup.of a ∨ w.1 = (_root_.FreeGroup.of a)⁻¹),
      g w = 0 := by
  rw [isBrooksBasisSet_iff] at hW
  have hcard :=
    (ncard_pair_inter_eq_one_iff (_root_.FreeGroup.of_ne_one a)).mp
      (hW.2 (_root_.FreeGroup.of a) ha_pre)
  intro w hw
  have hsingle :
      ∀ v ∈ s.filter (fun w ↦ w.1 = _root_.FreeGroup.of a ∨ w.1 = (_root_.FreeGroup.of a)⁻¹),
        v = w := fun v hv ↦ by
    apply Subtype.ext
    rcases (Finset.mem_filter.mp hw).2 with hw1 | hw1 <;>
      rcases (Finset.mem_filter.mp hv).2 with hv1 | hv1
    · exact hv1.trans hw1.symm
    · exfalso; rcases hcard with ⟨_, hno⟩ | ⟨hno, _⟩ <;>
        [exact hno (hv1 ▸ v.2); exact hno (hw1 ▸ w.2)]
    · exfalso; rcases hcard with ⟨_, hno⟩ | ⟨hno, _⟩ <;>
        [exact hno (hw1 ▸ w.2); exact hno (hv1 ▸ v.2)]
    · exact hv1.trans hw1.symm
  have hsing :
      s.filter (fun w ↦ w.1 = _root_.FreeGroup.of a ∨ w.1 = (_root_.FreeGroup.of a)⁻¹) = {w} := by
    ext v; exact ⟨fun hv ↦ Finset.mem_singleton.mpr (hsingle v hv),
      fun hv ↦ Finset.mem_singleton.mp hv ▸ hw⟩
  rw [hsing, Finset.sum_singleton] at hsum
  split_ifs at hsum <;> [exact hsum; exact neg_eq_zero.mp hsum]

private lemma brooks_s3_eq_zero {𝕜 : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) {a₁ a₂ : α} (ha : a₁ ≠ a₂)
    {W : Set (_root_.FreeGroup α)} (hW : IsBrooksBasisSet a₁ a₂ W) (s₃ : Finset W) (g : W → 𝕜)
    (hs3_bas : ∀ w ∈ s₃, w.1 ∈ basisWords a₁ a₂ ∧ w.1⁻¹ ∈ basisWords a₁ a₂)
    (hbdd : ∃ C : ℝ, ∀ v : _root_.FreeGroup α,
      ‖(∑ w ∈ s₃, g w • brooksQuasi 𝕜 w.1) v‖ ≤ C) :
    ∀ w ∈ s₃, g w = 0 := by
  classical
  rw [isBrooksBasisSet_iff] at hW
  have hf3_bdd : (∑ w ∈ s₃, g w • (elemCountFun 𝕜 α w.1 - elemCountFun 𝕜 α w.1⁻¹)) ∈
      boundedKernel 𝕜 α := by
    rw [mem_boundedKernel_iff]
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, fun v ↦ ?_⟩
    have hval : (∑ w ∈ s₃, g w • (elemCountFun 𝕜 α w.1 - elemCountFun 𝕜 α w.1⁻¹) :
        countingSubmodule 𝕜 α).1 v = (∑ w ∈ s₃, g w • brooksQuasi 𝕜 w.1) v := by
      simp only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_sub, coe_elemCountFun,
        Finset.sum_apply, Pi.smul_apply, ← brooksQuasi_def]
    simpa only [hval] using hC v
  have hquot_zero : ∑ w ∈ s₃, g w • (quotElemCount 𝕜 α w.1 - quotElemCount 𝕜 α w.1⁻¹) = 0 := by
    have hq := (Submodule.Quotient.mk_eq_zero (boundedKernel 𝕜 α)).mpr hf3_bdd
    rw [← Submodule.mkQ_apply, map_sum] at hq
    simpa only [map_smul, map_sub, ← quotElemCount_def] using hq
  have hnot_inv : ∀ w ∈ W, w⁻¹ ∉ W := fun w hw ↦ by
    rcases (ncard_pair_inter_eq_one_iff
      ((mem_brooksPreWords_iff a₁ a₂ w).mp (hW.1 hw)).2).mp (hW.2 w (hW.1 hw)) with
      ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (h hw).elim
  let f₁ : {w : W // w ∈ s₃} → basisWords a₁ a₂ := fun w ↦ ⟨w.1.1, (hs3_bas w.1 w.2).1⟩
  let f₂ : {w : W // w ∈ s₃} → basisWords a₁ a₂ := fun w ↦ ⟨w.1.1⁻¹, (hs3_bas w.1 w.2).2⟩
  have hf₁ : Function.Injective f₁ := fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  have hf₂ : Function.Injective f₂ := fun a b h ↦
    Subtype.ext (Subtype.ext (inv_injective (Subtype.mk.inj h)))
  have hdisj_img : Disjoint (s₃.attach.image f₁) (s₃.attach.image f₂) := by
    rw [Finset.disjoint_left]; rintro u hu₁ hu₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hu₂
    exact hnot_inv b.1.1 b.1.2 (Subtype.mk.inj hab ▸ a.1.2)
  let c' : basisWords a₁ a₂ → 𝕜 := fun u ↦
    ∑ w ∈ s₃, if w.1 = u.1 then g w else if w.1⁻¹ = u.1 then -g w else 0
  have hc'1 : ∀ w : {w : W // w ∈ s₃}, c' (f₁ w) = g w.1 := fun w ↦ by
    refine (Finset.sum_eq_single w.1 (fun v _ hv ↦ ?_) (fun h ↦ (h w.2).elim)).trans ?_
    · have h1 : v.1 ≠ (f₁ w).1 := fun e ↦ hv (Subtype.ext e)
      have h2 : v.1⁻¹ ≠ (f₁ w).1 := fun e ↦
        hnot_inv v.1 v.2 (by change v.1⁻¹ = w.1.1 at e; exact e ▸ w.1.2)
      simp [h1, h2]
    · simp [f₁]
  have hc'2 : ∀ w : {w : W // w ∈ s₃}, c' (f₂ w) = -g w.1 := fun w ↦ by
    refine (Finset.sum_eq_single w.1 (fun v _ hv ↦ ?_) (fun h ↦ (h w.2).elim)).trans ?_
    · have h1 : v.1 ≠ (f₂ w).1 := fun e ↦
        hnot_inv w.1.1 w.1.2 (by change v.1 = w.1.1⁻¹ at e; rw [← e]; exact v.2)
      have h2 : v.1⁻¹ ≠ (f₂ w).1 := fun e ↦ hv (Subtype.ext (inv_injective e))
      simp [h1, h2]
    · have hne : w.1.1 ≠ w.1.1⁻¹ := fun e ↦ hnot_inv w.1.1 w.1.2 (e ▸ w.1.2)
      simp [f₂, hne]
  have hsum_comb :
      ∑ u ∈ s₃.attach.image f₁ ∪ s₃.attach.image f₂, c' u • quotElemCount 𝕜 α u.1 = 0 := by
    rw [Finset.sum_union hdisj_img, Finset.sum_image (fun a _ b _ h ↦ hf₁ h),
      Finset.sum_image (fun a _ b _ h ↦ hf₂ h), ← Finset.sum_add_distrib]
    have hcong : ∑ w ∈ s₃.attach,
        (c' (f₁ w) • quotElemCount 𝕜 α (f₁ w).1 +
          c' (f₂ w) • quotElemCount 𝕜 α (f₂ w).1) =
        ∑ w ∈ s₃, g w • (quotElemCount 𝕜 α w.1 - quotElemCount 𝕜 α w.1⁻¹) := by
      rw [← Finset.sum_attach s₃ (fun w ↦ g w • (quotElemCount 𝕜 α w.1 -
        quotElemCount 𝕜 α w.1⁻¹))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hc'1 w, hc'2 w]
      change g w.1 • quotElemCount 𝕜 α w.1.1 + (-g w.1) • quotElemCount 𝕜 α w.1.1⁻¹ =
        g w.1 • (quotElemCount 𝕜 α w.1.1 - quotElemCount 𝕜 α w.1.1⁻¹)
      rw [neg_smul, smul_sub, sub_eq_add_neg]
    exact hcong.trans hquot_zero
  intro w hw
  have hmem := Finset.mem_union_left (s₃.attach.image f₂)
    (Finset.mem_image_of_mem f₁ (Finset.mem_attach s₃ ⟨w, hw⟩))
  have hlin := linearIndependent_iff'.mp
    (linearIndependent_quotElemCount_basisWords (α := α) hArch ha)
    (s₃.attach.image f₁ ∪ s₃.attach.image f₂) c' hsum_comb (f₁ ⟨w, hw⟩) hmem
  simpa [hc'1 ⟨w, hw⟩] using hlin

private lemma brooks_x'_ne_zero_absurd {𝕜 : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) {a₁ a₂ : α} (ha : a₁ ≠ a₂)
    {W : Set (_root_.FreeGroup α)} (hW : IsBrooksBasisSet a₁ a₂ W)
    (s₃ : Finset W) (g : W → 𝕜) {x' : 𝕜} (hx0' : x' ≠ 0)
    (hs3_P : ∀ w ∈ s₃,
      w.1 ∉ ({_root_.FreeGroup.of a₁, (_root_.FreeGroup.of a₁)⁻¹,
        _root_.FreeGroup.of a₂, (_root_.FreeGroup.of a₂)⁻¹} : Set (_root_.FreeGroup α)))
    (hs3_prop : ∀ w ∈ s₃, w.1 ∈ basisPreWords a₁ a₂ ∧ w.1⁻¹ ∈ basisPreWords a₁ a₂ ∧
      w.1 ≠ 1 ∧ w.1⁻¹ ≠ 1)
    (hbdd : ∃ C : ℝ, ∀ v : _root_.FreeGroup α,
      ‖(x' • brooksQuasi 𝕜 (_root_.FreeGroup.of a₂) +
        ∑ w ∈ s₃, g w • brooksQuasi 𝕜 w.1) v‖ ≤ C) :
    False := by
  classical
  rw [isBrooksBasisSet_iff] at hW
  let f : _root_.FreeGroup α → 𝕜 :=
    x' • brooksQuasi 𝕜 (_root_.FreeGroup.of a₂) + ∑ w ∈ s₃, g w • brooksQuasi 𝕜 w.1
  let S3a := s₃.image (fun w : W ↦ w.1)
  let S3b := s₃.image (fun w : W ↦ w.1⁻¹)
  let S : Finset (_root_.FreeGroup α) :=
    {_root_.FreeGroup.of a₂, (_root_.FreeGroup.of a₂)⁻¹} ∪ (S3a ∪ S3b)
  have ha2_mem : _root_.FreeGroup.of a₂ ∈ S := Finset.mem_union_left _ (by simp)
  have hdisj_ab : Disjoint S3a S3b := by
    rw [Finset.disjoint_left]; intro u hua hub
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hua
    obtain ⟨b, hb_mem, hab⟩ := Finset.mem_image.mp hub
    rcases (ncard_pair_inter_eq_one_iff (hs3_prop b hb_mem).2.2.1).mp
      (hW.2 b.1 (hW.1 b.2)) with ⟨_, hno⟩ | ⟨hno, _⟩
    · exact hno (hab ▸ a.2)
    · exact hno b.2
  have hdisj_2_3 :
      Disjoint ({_root_.FreeGroup.of a₂, (_root_.FreeGroup.of a₂)⁻¹} : Finset (_root_.FreeGroup α))
        (S3a ∪ S3b) := by
    rw [Finset.disjoint_left]; intro u hu2 hu3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
    simp only [S3a, S3b, Finset.mem_union, Finset.mem_image] at hu3
    rcases hu3 with ⟨w, hw, hwu⟩ | ⟨w, hw, hwu⟩ <;>
      have hwP := hs3_P w hw <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwP
    · rcases hu2 with rfl | rfl
      · exact hwP.2.2.1 hwu
      · exact hwP.2.2.2 hwu
    · rcases hu2 with rfl | rfl
      · exact hwP.2.2.2 (by rw [← inv_inv w.1, hwu])
      · exact hwP.2.2.1 (inv_injective hwu)
  let c : _root_.FreeGroup α → 𝕜 := fun u ↦
    (if u = _root_.FreeGroup.of a₂ then x'
      else if u = (_root_.FreeGroup.of a₂)⁻¹ then -x' else 0) +
      ∑ w ∈ s₃, if w.1 = u then g w else if w.1⁻¹ = u then -g w else 0
  have hs3_zero_a2 :
      ∀ a ∈ ({_root_.FreeGroup.of a₂, (_root_.FreeGroup.of a₂)⁻¹} : Finset (_root_.FreeGroup α)),
        (∑ w ∈ s₃, if w.1 = a then g w else if w.1⁻¹ = a then -g w else 0) = 0 := fun a ha' ↦
    Finset.sum_eq_zero fun w hw ↦ by
      have hwP := hs3_P w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwP
      rcases Finset.mem_insert.mp ha' with rfl | ha''
      · simp [hwP.2.2.1,
          show w.1⁻¹ ≠ _root_.FreeGroup.of a₂ from fun h ↦ hwP.2.2.2 (by rw [← inv_inv w.1, h])]
      · rw [Finset.mem_singleton.mp ha'']
        simp [hwP.2.2.2,
          show w.1⁻¹ ≠ (_root_.FreeGroup.of a₂)⁻¹ from fun h ↦ hwP.2.2.1 (inv_injective h)]
  have hc_a2 : c (_root_.FreeGroup.of a₂) = x' := by
    simp [c, hs3_zero_a2 (_root_.FreeGroup.of a₂) (by simp)]
  have hc_a2inv : c (_root_.FreeGroup.of a₂)⁻¹ = -x' := by
    have h1 :
        (if (_root_.FreeGroup.of a₂)⁻¹ = _root_.FreeGroup.of a₂ then x'
          else if (_root_.FreeGroup.of a₂)⁻¹ = (_root_.FreeGroup.of a₂)⁻¹ then -x' else 0) =
          -x' := by
      simp [inv_ne_self_of_ne_one (_root_.FreeGroup.of_ne_one a₂)]
    dsimp only [c]; rw [h1, hs3_zero_a2 (_root_.FreeGroup.of a₂)⁻¹ (by simp), add_zero]
  have hc_3a : ∀ w ∈ s₃, c w.1 = g w := fun w hw ↦ by
    have hwP := hs3_P w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwP
    dsimp only [c]; simp only [hwP.2.2.1, hwP.2.2.2, ↓reduceIte, zero_add]
    refine (Finset.sum_eq_single w (fun v hv hne ↦ ?_) (fun h ↦ (h hw).elim)).trans (by simp)
    have h1 : v.1 ≠ w.1 := fun e ↦ hne (Subtype.ext e)
    have h2 : v.1⁻¹ ≠ w.1 := fun e ↦ (Finset.disjoint_left.mp hdisj_ab)
      (Finset.mem_image.mpr ⟨w, hw, rfl⟩) (Finset.mem_image.mpr ⟨v, hv, e⟩)
    simp [h1, h2]
  have hc_3b : ∀ w ∈ s₃, c w.1⁻¹ = -g w := fun w hw ↦ by
    have hwP := hs3_P w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwP
    have hne1 : w.1⁻¹ ≠ _root_.FreeGroup.of a₂ := fun h ↦ hwP.2.2.2 (by rw [← inv_inv w.1, h])
    have hne2 : w.1⁻¹ ≠ (_root_.FreeGroup.of a₂)⁻¹ := fun h ↦ hwP.2.2.1 (inv_injective h)
    dsimp only [c]; simp only [hne1, hne2, ↓reduceIte, zero_add]
    refine (Finset.sum_eq_single w (fun v hv hne ↦ ?_) (fun h ↦ (h hw).elim)).trans ?_
    · have h1 : v.1 ≠ w.1⁻¹ := fun e ↦ (Finset.disjoint_left.mp hdisj_ab)
        (Finset.mem_image.mpr ⟨v, hv, e⟩) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      simp [h1, show v.1⁻¹ ≠ w.1⁻¹ from fun e ↦ hne (Subtype.ext (inv_injective e))]
    · simp [show w.1 ≠ w.1⁻¹ from fun e ↦ (Finset.disjoint_left.mp hdisj_ab)
        (Finset.mem_image.mpr ⟨w, hw, e⟩) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)]
  have hf_as_sum : f = ∑ u ∈ S, c u • elemCount 𝕜 u := by
    ext v; simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      brooksQuasi_def, Pi.sub_apply]
    rw [Finset.sum_union hdisj_2_3, Finset.sum_union hdisj_ab]
    have ha2_sum :
        (∑ u ∈ ({_root_.FreeGroup.of a₂, (_root_.FreeGroup.of a₂)⁻¹} : Finset (_root_.FreeGroup α)),
          c u * elemCount 𝕜 u v) =
          x' * (elemCount 𝕜 (_root_.FreeGroup.of a₂) v -
            elemCount 𝕜 (_root_.FreeGroup.of a₂)⁻¹ v) := by
      rw [Finset.sum_pair (inv_ne_self_of_ne_one (_root_.FreeGroup.of_ne_one a₂)).symm, hc_a2,
        hc_a2inv]
      ring
    have h3a_sum : (∑ u ∈ S3a, c u * elemCount 𝕜 u v) = ∑ w ∈ s₃, g w * elemCount 𝕜 w.1 v := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
      exact Finset.sum_congr rfl fun w hw ↦ by rw [hc_3a w hw]
    have h3b_sum : (∑ u ∈ S3b, c u * elemCount 𝕜 u v) =
        ∑ w ∈ s₃, (-g w) * elemCount 𝕜 w.1⁻¹ v := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (inv_injective h))]
      exact Finset.sum_congr rfl fun w hw ↦ by rw [hc_3b w hw]
    rw [ha2_sum, h3a_sum, h3b_sum, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hS_prop : ∀ u ∈ S, u ≠ 1 ∧ u.toWord.head? ≠ some (a₁, true) ∧
      u.toWord.getLast? ≠ some (a₁, false) := fun u hu ↦ by
    simp only [S, S3a, S3b, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hu
    rcases hu with (rfl | rfl) | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨_root_.FreeGroup.of_ne_one a₂,
        by simp [_root_.FreeGroup.toWord_of, ha.symm], by simp [_root_.FreeGroup.toWord_of]⟩
    · exact ⟨inv_ne_one.mpr (_root_.FreeGroup.of_ne_one a₂),
        by simp [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of, _root_.FreeGroup.invRev],
        by simp [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of,
          _root_.FreeGroup.invRev, ha.symm]⟩
    · exact ⟨(hs3_prop w hw).2.2.1, ((mem_basisPreWords_iff a₁ a₂ w.1).mp (hs3_prop w hw).1).1,
        ((mem_basisPreWords_iff a₁ a₂ w.1).mp (hs3_prop w hw).1).2.2.1⟩
    · exact ⟨(hs3_prop w hw).2.2.2,
        ((mem_basisPreWords_iff a₁ a₂ w.1⁻¹).mp (hs3_prop w hw).2.1).1,
        ((mem_basisPreWords_iff a₁ a₂ w.1⁻¹).mp (hs3_prop w hw).2.1).2.2.1⟩
  have hfa2_val : f (_root_.FreeGroup.of a₂) = x' := by
    rw [hf_as_sum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ u ∈ S, c u * elemCount 𝕜 u (_root_.FreeGroup.of a₂) =
        if u = _root_.FreeGroup.of a₂ then c u else 0 := fun u hu ↦ by
      split_ifs with hua
      · subst hua; rw [elemCount_self (_root_.FreeGroup.of_ne_one a₂), mul_one]
      · have hle : (_root_.FreeGroup.of a₂).toWord.length ≤ u.toWord.length := by
          rw [_root_.FreeGroup.toWord_of, List.length_singleton]
          exact List.length_pos_iff.mpr
            (mt _root_.FreeGroup.toWord_eq_nil_iff.mp (hS_prop u hu).1)
        rw [elemCount_eq_zero_of_length_le_of_ne hle hua, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [ha2_mem, hc_a2]
  have hfa2inv_val : f (_root_.FreeGroup.of a₂)⁻¹ = -x' := by
    have hfinv : f (_root_.FreeGroup.of a₂)⁻¹ = -f (_root_.FreeGroup.of a₂) := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        brooksQuasi_apply_inv, mul_neg, Finset.sum_neg_distrib]; ring
    rw [hfinv, hfa2_val]
  let L := max 1 (S.sup fun u ↦ u.toWord.length)
  have hL1 : 1 ≤ L := le_max_left 1 _
  have hL : ∀ u ∈ S, u.toWord.length ≤ L := fun u hu ↦
    (Finset.le_sup (f := fun u : _root_.FreeGroup α ↦ u.toWord.length) hu).trans (le_max_right 1 _)
  have ha2_x : _root_.FreeGroup.of a₂ ≠ 1 ∧
    (_root_.FreeGroup.of a₂).toWord.head? ≠ some (a₁, true) ∧
      (_root_.FreeGroup.of a₂).toWord.getLast? ≠ some (a₁, false) :=
    ⟨_root_.FreeGroup.of_ne_one a₂,
      by simp [_root_.FreeGroup.toWord_of, ha.symm], by simp [_root_.FreeGroup.toWord_of]⟩
  have ha2_y : _root_.FreeGroup.of a₂ ≠ 1 ∧
      (_root_.FreeGroup.of a₂).toWord.head? ≠ some (a₁, false) ∧
      (_root_.FreeGroup.of a₂).toWord.getLast? ≠ some (a₁, true) :=
    ⟨_root_.FreeGroup.of_ne_one a₂,
      by simp [_root_.FreeGroup.toWord_of], by simp [_root_.FreeGroup.toWord_of, ha.symm]⟩
  have ha2inv_y : (_root_.FreeGroup.of a₂)⁻¹ ≠ 1 ∧
      (_root_.FreeGroup.of a₂)⁻¹.toWord.head? ≠ some (a₁, false) ∧
      (_root_.FreeGroup.of a₂)⁻¹.toWord.getLast? ≠ some (a₁, true) :=
    ⟨inv_ne_one.mpr (_root_.FreeGroup.of_ne_one a₂),
      by simp [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of,
        _root_.FreeGroup.invRev, ha.symm],
      by simp [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of, _root_.FreeGroup.invRev]⟩
  have hmid_eq :
      f ((_root_.FreeGroup.of a₁)⁻¹ ^ L * _root_.FreeGroup.of a₂ * _root_.FreeGroup.of a₁ ^ L) +
        f (_root_.FreeGroup.of a₂) = 0 := by
    by_contra hne0
    refine not_bounded_of_linear_growth hArch hbdd
      (fun k ↦ (_root_.FreeGroup.of a₂ * _root_.FreeGroup.of a₁ ^ L * _root_.FreeGroup.of a₂ *
        (_root_.FreeGroup.of a₁)⁻¹ ^ L) ^ (k + 1))
      (y₀ := f (_root_.FreeGroup.of a₂ * _root_.FreeGroup.of a₁ ^ L) + f (_root_.FreeGroup.of a₂))
      hne0 fun k ↦ ?_
    have hpow := sum_elemCount_sandwich_pow_eval c hS_prop hL1 hL ha2_x ha2_y k
    rw [← hf_as_sum] at hpow; exact hpow
  have hmid_val :
      f ((_root_.FreeGroup.of a₁)⁻¹ ^ L * _root_.FreeGroup.of a₂ * _root_.FreeGroup.of a₁ ^ L) =
        f (_root_.FreeGroup.of a₂)⁻¹ := by
    rw [hfa2inv_val]; exact eq_neg_of_add_eq_zero_left (hfa2_val ▸ hmid_eq)
  have hchar := NormedField.charZero_of_not_isUltrametricDist hArch
  have h2f_ne : (2 : 𝕜) * f (_root_.FreeGroup.of a₂)⁻¹ ≠ 0 := by
    rw [hfa2inv_val]
    exact mul_ne_zero (by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)) (neg_ne_zero.mpr hx0')
  exact not_bounded_of_linear_growth hArch hbdd
    (fun k ↦ (_root_.FreeGroup.of a₂ * _root_.FreeGroup.of a₁ ^ L * (_root_.FreeGroup.of a₂)⁻¹ *
      (_root_.FreeGroup.of a₁)⁻¹ ^ L) ^ (k + 1))
    (y₀ := f (_root_.FreeGroup.of a₂ * _root_.FreeGroup.of a₁ ^ L) +
      f (_root_.FreeGroup.of a₂)⁻¹) h2f_ne fun k ↦ by
      have hpow := sum_elemCount_sandwich_pow_eval c hS_prop hL1 hL ha2_x ha2inv_y k
      rw [← hf_as_sum] at hpow
      change f ((_root_.FreeGroup.of a₂ * _root_.FreeGroup.of a₁ ^ L *
        (_root_.FreeGroup.of a₂)⁻¹ * (_root_.FreeGroup.of a₁)⁻¹ ^ L) ^ (k + 1)) = _
      rw [hpow, hmid_val, two_mul]

private lemma sum_filter_brooks_pair {𝕜 : Type*} [Ring 𝕜] [DecidableEq α]
    {W : Set (_root_.FreeGroup α)} (a : α) (s : Finset W) (g : W → 𝕜) :
    ∑ w ∈ s.filter (fun w ↦ w.1 = _root_.FreeGroup.of a ∨ w.1 = (_root_.FreeGroup.of a)⁻¹),
        g w • brooksQuasi 𝕜 w.1 =
      (∑ w ∈ s.filter (fun w ↦ w.1 = _root_.FreeGroup.of a ∨ w.1 = (_root_.FreeGroup.of a)⁻¹),
        if w.1 = _root_.FreeGroup.of a then g w else -g w) •
          brooksQuasi 𝕜 (_root_.FreeGroup.of a) := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rcases (Finset.mem_filter.mp hw).2 with h | h
  · simp [h]
  · rw [h]; simp [inv_ne_self_of_ne_one (_root_.FreeGroup.of_ne_one a), brooksQuasi_inv]

/-- Every Brooks basis representative set `W` satisfying `IsBrooksBasisSet a₁ a₂ W` (with
`a₁ ≠ a₂`) yields a linearly independent family `{quotBrooksQuasi 𝕜 α w | w ∈ W}` in
`FreeGroup.quotBrooks 𝕜 α` over any non-ultrametric normed field `𝕜`. -/
theorem linearIndependent_quotBrooksQuasi_of_isBrooksBasisSet {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) {a₁ a₂ : α} (ha : a₁ ≠ a₂) {W : Set (_root_.FreeGroup α)}
    (hW : IsBrooksBasisSet a₁ a₂ W) :
    LinearIndependent 𝕜 fun w : W ↦ quotBrooksQuasi 𝕜 α w.1 := by
  classical
  have hW' := (isBrooksBasisSet_iff).mp hW
  rw [linearIndependent_iff']
  intro s g hs u₀ hu₀
  have hker : ∑ w ∈ s, g w • brooksQuasiFun 𝕜 α w.1 ∈ brooksBoundedKernel 𝕜 α := by
    rw [← Submodule.Quotient.mk_eq_zero (brooksBoundedKernel 𝕜 α), ← Submodule.mkQ_apply, map_sum]
    simp_rw [map_smul, ← quotBrooksQuasi_def]; exact hs
  obtain ⟨C, hC⟩ := mem_brooksBoundedKernel_iff.mp hker
  let f : _root_.FreeGroup α → 𝕜 := ∑ w ∈ s, g w • brooksQuasi 𝕜 w.1
  have hbdd : ∃ C : ℝ, ∀ v : _root_.FreeGroup α, ‖f v‖ ≤ C := ⟨C, fun v ↦ by
    simpa only [f, Submodule.coe_sum, SetLike.val_smul, coe_brooksQuasiFun] using hC v⟩
  let P1 : W → Prop := fun w ↦ w.1 = _root_.FreeGroup.of a₁ ∨ w.1 = (_root_.FreeGroup.of a₁)⁻¹
  let P2 : W → Prop := fun w ↦ w.1 = _root_.FreeGroup.of a₂ ∨ w.1 = (_root_.FreeGroup.of a₂)⁻¹
  let P3 : W → Prop := fun w ↦
    w.1 ∉ ({_root_.FreeGroup.of a₁, (_root_.FreeGroup.of a₁)⁻¹,
      _root_.FreeGroup.of a₂, (_root_.FreeGroup.of a₂)⁻¹} : Set (_root_.FreeGroup α))
  let s₁ := s.filter P1; let s₂ := s.filter P2; let s₃ := s.filter P3
  have hdisj12 : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun w _ hw1 hw2 ↦ by
    rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
    · exact ha (_root_.FreeGroup.of_injective (h1.symm.trans h2))
    · have := congrArg _root_.FreeGroup.toWord (h1.symm.trans h2)
      simp [_root_.FreeGroup.toWord_of, _root_.FreeGroup.toWord_inv,
        _root_.FreeGroup.invRev] at this
    · have := congrArg _root_.FreeGroup.toWord (h1.symm.trans h2)
      simp [_root_.FreeGroup.toWord_of, _root_.FreeGroup.toWord_inv,
        _root_.FreeGroup.invRev] at this
    · exact ha (_root_.FreeGroup.of_injective (inv_injective (h1.symm.trans h2)))
  have hpart_all : s = (s₁ ∪ s₂) ∪ s₃ := by
    ext w; simp only [s₁, s₂, s₃, P1, P2, P3, Finset.mem_union, Finset.mem_filter,
      Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hdisj12_3 : Disjoint (s₁ ∪ s₂) s₃ := by
    rw [Finset.disjoint_left]; intro w hw12 hw3
    simp only [s₁, s₂, s₃, P1, P2, P3, Finset.mem_union, Finset.mem_filter,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hw12 hw3; tauto
  let x : 𝕜 := ∑ w ∈ s₁, if w.1 = _root_.FreeGroup.of a₁ then g w else -g w
  let x' : 𝕜 := ∑ w ∈ s₂, if w.1 = _root_.FreeGroup.of a₂ then g w else -g w
  have hf_eq : f = x • brooksQuasi 𝕜 (_root_.FreeGroup.of a₁) +
      x' • brooksQuasi 𝕜 (_root_.FreeGroup.of a₂) + ∑ w ∈ s₃, g w • brooksQuasi 𝕜 w.1 := by
    dsimp only [f]; nth_rw 1 [hpart_all]
    rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12,
      sum_filter_brooks_pair a₁ s g, sum_filter_brooks_pair a₂ s g]
  have hs3_prop : ∀ w ∈ s₃, w.1 ∈ basisWords a₁ a₂ ∧ w.1⁻¹ ∈ basisWords a₁ a₂ ∧
      w.1 ∈ basisPreWords a₁ a₂ ∧ w.1⁻¹ ∈ basisPreWords a₁ a₂ ∧
      w.1 ≠ 1 ∧ w.1⁻¹ ≠ 1 := fun w hw ↦ by
    have hwP := (Finset.mem_filter.mp hw).2
    have hw_pre_set : w.1 ∈ brooksPreWords a₁ a₂ := hW'.1 w.2
    have hbas := mem_basisWords_and_inv_mem_basisWords_of_mem_brooksPreWords hw_pre_set hwP
    have hne1 : w.1 ≠ 1 := (mem_brooksPreWords_iff a₁ a₂ w.1).mp hw_pre_set |>.2
    simp only [P3, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwP
    have hpre1 : w.1 ∈ basisPreWords a₁ a₂ := by
      rcases (mem_basisWords_iff a₁ a₂ w.1).mp hbas.1 with ⟨h | h, _⟩
      · exact h
      · exact (hwP.2.1 h).elim
    exact ⟨hbas.1, hbas.2, hpre1, (inv_mem_basisPreWords_iff w.1).mpr hpre1, hne1,
      inv_ne_one.mpr hne1⟩
  by_cases hx0 : x = 0
  · by_cases hx0' : x' = 0
    · have hs1_zero := brooks_singleton_coeff_zero hW
        ((mem_brooksPreWords_iff a₁ a₂ (_root_.FreeGroup.of a₁)).mpr
          ⟨Or.inr (Or.inl rfl), _root_.FreeGroup.of_ne_one a₁⟩) s g hx0
      have hs2_zero := brooks_singleton_coeff_zero hW
        ((mem_brooksPreWords_iff a₁ a₂ (_root_.FreeGroup.of a₂)).mpr
          ⟨Or.inr (Or.inr rfl), _root_.FreeGroup.of_ne_one a₂⟩) s g hx0'
      have hbdd3 : ∃ C : ℝ, ∀ v : _root_.FreeGroup α,
          ‖(∑ w ∈ s₃, g w • brooksQuasi 𝕜 w.1) v‖ ≤ C := by
        obtain ⟨C', hC'⟩ := hbdd
        exact ⟨C', fun v ↦ by
          simpa only [hf_eq, hx0, hx0', zero_smul, zero_add, Pi.add_apply] using hC' v⟩
      have hs3_zero := brooks_s3_eq_zero hArch ha hW s₃ g
        (fun w hw ↦ ⟨(hs3_prop w hw).1, (hs3_prop w hw).2.1⟩) hbdd3
      have hu₀_part : u₀ ∈ s₁ ∨ u₀ ∈ s₂ ∨ u₀ ∈ s₃ := by
        rw [hpart_all, Finset.mem_union, Finset.mem_union] at hu₀; tauto
      rcases hu₀_part with hu1 | hu2 | hu3 <;>
        [exact hs1_zero u₀ hu1; exact hs2_zero u₀ hu2; exact hs3_zero u₀ hu3]
    · exfalso; obtain ⟨C', hC'⟩ := hbdd
      exact brooks_x'_ne_zero_absurd hArch ha hW s₃ g hx0'
        (fun w hw ↦ (Finset.mem_filter.mp hw).2) (fun w hw ↦ (hs3_prop w hw).2.2)
        ⟨C', fun v ↦ by simpa only [hf_eq, hx0, zero_smul, zero_add] using hC' v⟩
  · exfalso
    refine not_bounded_of_linear_growth hArch hbdd
      (fun k ↦ (_root_.FreeGroup.of a₁) ^ k) (y₀ := 0) hx0 fun k ↦ ?_
    rw [zero_add, hf_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have h1 : brooksQuasi 𝕜 (_root_.FreeGroup.of a₁) ((_root_.FreeGroup.of a₁) ^ k) = (k : 𝕜) := by
      rw [brooksQuasi_def, Pi.sub_apply, elemCount_self_of_pow a₁ k,
        elemCount_of_ne_one_of_pow (inv_ne_one.mpr (_root_.FreeGroup.of_ne_one a₁))
          (by rw [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of]
              simp [_root_.FreeGroup.invRev]) k, sub_zero]
    have h2 : brooksQuasi 𝕜 (_root_.FreeGroup.of a₂) ((_root_.FreeGroup.of a₁) ^ k) = 0 := by
      rw [brooksQuasi_def, Pi.sub_apply,
        elemCount_of_ne_one_of_pow (_root_.FreeGroup.of_ne_one a₂)
          (by simp [_root_.FreeGroup.toWord_of, ha.symm]) k,
        elemCount_of_ne_one_of_pow (inv_ne_one.mpr (_root_.FreeGroup.of_ne_one a₂))
          (by rw [_root_.FreeGroup.toWord_inv, _root_.FreeGroup.toWord_of]
              simp [_root_.FreeGroup.invRev]) k, sub_zero]
    have h3 : (∑ w ∈ s₃, g w * brooksQuasi 𝕜 w.1 ((_root_.FreeGroup.of a₁) ^ k)) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have hp := hs3_prop w hw
        rw [brooksQuasi_def, Pi.sub_apply,
          elemCount_of_ne_one_of_pow hp.2.2.2.2.1
            ((mem_basisPreWords_iff a₁ a₂ w.1).mp hp.2.2.1).1 k,
          elemCount_of_ne_one_of_pow hp.2.2.2.2.2
            ((mem_basisPreWords_iff a₁ a₂ w.1⁻¹).mp hp.2.2.2.1).1 k, sub_zero, mul_zero]
    rw [h1, h2, mul_zero, add_zero, h3, add_zero, mul_comm]

end LinearIndependence

end FreeGroup

end Papers.arxiv_2306_15520
