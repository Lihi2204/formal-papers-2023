module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.ExtremumMPG
public import Papers.arxiv_2309_09999.TilingCollections

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# The Second Fundamental Theorem v1 (`RGB2_nolineno.tex:579-610`)

Formalizes the outer `4`-gon boundary correspondence on $Q = M - \{e\}$ (`deleteEdge_step0`,
`deleteEdge_outerQuadEdge_eq`), Klein four-group recoloring helpers (`exists_klein_recolor_three`,
`exists_klein_recolor_two`), and the first version of the Second Fundamental Theorem
(`thm:4ColorableIfandOnlyIf`, `thm:4ColorableIfandOnlyIf2`) of Section 12 of `arXiv:2309.09999v1`.

## Main declarations

* `Papers.arxiv_2309_09999.colorable_four_iff_gt2g_east_or_slash_nonempty`
  (`thm:4ColorableIfandOnlyIf`)
* `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_gt2g_east_slash_empty`
  (`thm:4ColorableIfandOnlyIf2`)

## Formalization notes

* Both `colorable_four_iff_gt2g_east_or_slash_nonempty` and
  `isExtremumNon4ColorableMPG_iff_gt2g_east_slash_empty` include `4 ≤ Nat.card V` (implicitly
  assumed in `RGB2_nolineno.tex:588-601` so `Q = M - {e}` is `2`-connected and forms a `4`-semi-MPG,
  excluding `K₃`).
* `isExtremumNon4ColorableMPG_iff_gt2g_east_slash_empty` parameterizes the extremum order
  `ω = Nat.card V₀` via an explicit witness `M₀ : PlanarMap G₀` satisfying
  `IsExtremumNon4ColorableMPG M₀`, matching `RGB2_nolineno.tex:721-722` (where `ω` is defined
  conditional on $e\mathcal{MPGN}4 \neq \emptyset$) without assuming the Four Color Theorem fails.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section SecondFundamentalV1

variable {V : Type*}

/-- Boundary dart correspondences along the outer `4`-gon of `deleteEdge` for an MPG `M`. -/
lemma deleteEdge_step0 [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    let h3 := isVertexConnected_three_of_isMPG hM hcard4
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hM.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hM d₀
    dartInclDeleteEdge d₀ d_out = M.facePerm d₀.symm ∧
    dartInclDeleteEdge d₀ (Q.facePerm d_out) = (M.facePerm ^ 2) d₀.symm ∧
    dartInclDeleteEdge d₀ ((Q.facePerm ^ 2) d_out) = M.facePerm d₀ ∧
    dartInclDeleteEdge d₀ ((Q.facePerm ^ 3) d_out) = (M.facePerm ^ 2) d₀ := by
  intro h3 h2_del Q d_out
  have h2_G := hM.2.1
  have hnot_symm : ¬ M.SameFace d₀ d₀.symm := not_sameFace_symm h2_G M d₀
  have htri_symm : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
    have h := facePerm_pow_minimalPeriod M d₀.symm; rwa [hM.2.2 d₀.symm] at h
  have htri_d₀ : (M.facePerm ^ 3) d₀ = d₀ := by
    have h := facePerm_pow_minimalPeriod M d₀; rwa [hM.2.2 d₀] at h
  have he₂_next : M.facePerm ((M.facePerm ^ 2) d₀.symm) = d₀.symm := by
    simpa [pow_succ', Perm.mul_apply] using htri_symm
  have hf₂_next : M.facePerm ((M.facePerm ^ 2) d₀) = d₀ := by
    simpa [pow_succ', Perm.mul_apply] using htri_d₀
  have he₁_ne : M.facePerm d₀.symm ≠ d₀ ∧ M.facePerm d₀.symm ≠ d₀.symm :=
    ⟨by rw [M.facePerm_apply, Dart.symm_symm]; exact rot_ne_self h2_G M d₀,
     fun h ↦ d₀.fst_ne_snd
       ((M.facePerm_fst d₀.symm).symm.trans (congrArg (fun x ↦ x.fst) h))⟩
  have he₂_ne : (M.facePerm ^ 2) d₀.symm ≠ d₀ ∧ (M.facePerm ^ 2) d₀.symm ≠ d₀.symm := by
    refine ⟨fun h ↦ hnot_symm (M.sameFace_symm ⟨2, by rw [zpow_two]; exact h⟩), fun h ↦ ?_⟩
    have h1 := congrArg M.facePerm h
    rw [he₂_next] at h1
    exact d₀.fst_ne_snd ((M.facePerm_fst d₀.symm).symm.trans (congrArg (fun x ↦ x.fst) h1.symm))
  have hf₁_ne : M.facePerm d₀ ≠ d₀ ∧ M.facePerm d₀ ≠ d₀.symm :=
    ⟨fun h ↦ d₀.fst_ne_snd ((M.facePerm_fst d₀).symm.trans (congrArg (fun x ↦ x.fst) h)).symm,
     by rw [M.facePerm_apply]; exact rot_ne_self h2_G M d₀.symm⟩
  have hf₂_ne : (M.facePerm ^ 2) d₀ ≠ d₀ ∧ (M.facePerm ^ 2) d₀ ≠ d₀.symm := by
    refine ⟨fun h ↦ ?_, fun h ↦ hnot_symm ⟨2, by rw [zpow_two]; exact h⟩⟩
    have h1 := congrArg M.facePerm h
    rw [hf₂_next] at h1
    exact d₀.fst_ne_snd ((M.facePerm_fst d₀).symm.trans (congrArg (fun x ↦ x.fst) h1.symm)).symm
  have hi0 : dartInclDeleteEdge d₀ d_out = M.facePerm d₀.symm := by
    obtain ⟨hsemiQ, hS_fst, _, _⟩ := isSemiMPG_deleteEdge hM hcard4 d₀
    let de₁ := dartLiftDeleteEdge d₀ (M.facePerm d₀.symm) he₁_ne.1 he₁_ne.2
    let de₂ := dartLiftDeleteEdge d₀ ((M.facePerm ^ 2) d₀.symm) he₂_ne.1 he₂_ne.2
    let df₁ := dartLiftDeleteEdge d₀ (M.facePerm d₀) hf₁_ne.1 hf₁_ne.2
    let df₂ := dartLiftDeleteEdge d₀ ((M.facePerm ^ 2) d₀) hf₂_ne.1 hf₂_ne.2
    have hinc_de₁ : dartInclDeleteEdge d₀ de₁ = M.facePerm d₀.symm :=
      dartInclDeleteEdge_dartLiftDeleteEdge _ _ _ _
    have hinc_de₂ : dartInclDeleteEdge d₀ de₂ = (M.facePerm ^ 2) d₀.symm :=
      dartInclDeleteEdge_dartLiftDeleteEdge _ _ _ _
    have hinc_df₁ : dartInclDeleteEdge d₀ df₁ = M.facePerm d₀ :=
      dartInclDeleteEdge_dartLiftDeleteEdge _ _ _ _
    have hinc_df₂ : dartInclDeleteEdge d₀ df₂ = (M.facePerm ^ 2) d₀ :=
      dartInclDeleteEdge_dartLiftDeleteEdge _ _ _ _
    have hs1 : Q.facePerm de₁ = de₂ := dartInclDeleteEdge_injective d₀ <| by
      rw [dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2_G M d₀ h2_del
        (by rw [hinc_de₁, ← Perm.mul_apply, ← pow_two]; exact he₂_ne.1)
        (by rw [hinc_de₁, ← Perm.mul_apply, ← pow_two]; exact he₂_ne.2),
        hinc_de₁, hinc_de₂, pow_two, Perm.mul_apply]
    have hs2 : Q.facePerm de₂ = df₁ := dartInclDeleteEdge_injective d₀ <| by
      rw [dartInclDeleteEdge_deleteEdge_facePerm_of_eq h2_G M d₀ h2_del
        (Or.inr (by rw [hinc_de₂, he₂_next])), hinc_de₂, he₂_next, hinc_df₁, M.facePerm_apply]
    have hs3 : Q.facePerm df₁ = df₂ := dartInclDeleteEdge_injective d₀ <| by
      rw [dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2_G M d₀ h2_del
        (by rw [hinc_df₁, ← Perm.mul_apply, ← pow_two]; exact hf₂_ne.1)
        (by rw [hinc_df₁, ← Perm.mul_apply, ← pow_two]; exact hf₂_ne.2),
        hinc_df₁, hinc_df₂, pow_two, Perm.mul_apply]
    have hpow3 : (Q.facePerm ^ 3) de₁ = df₂ := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply, Perm.mul_apply,
        hs1, hs2, hs3]
    have hne3 : Function.minimalPeriod Q.facePerm de₁ ≠ 3 := fun hp3 ↦ by
      have hfix := facePerm_pow_minimalPeriod Q de₁
      rw [hp3, hpow3] at hfix
      have hinc : (M.facePerm ^ 2) d₀ = M.facePerm d₀.symm := by
        have h := congrArg (dartInclDeleteEdge d₀) hfix
        rwa [hinc_df₂, hinc_de₁] at h
      have hsc1 : M.SameFace d₀ ((M.facePerm ^ 2) d₀) := ⟨(2 : ℕ), by rw [zpow_natCast]⟩
      have hsc2 : M.SameFace (M.facePerm d₀.symm) d₀.symm :=
        M.sameFace_symm ⟨1, by rw [zpow_one]⟩
      rw [hinc] at hsc1; exact hnot_symm (hsc1.trans hsc2)
    have hsf_de₁ : Q.SameFace de₁ d_out := by
      by_contra hnot; exact hne3 (hsemiQ.2.2.2 de₁ hnot)
    have hsf_de₂ : Q.SameFace (Q.facePerm d_out) de₂ :=
      ((Q.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hsf_de₁.symm).trans ⟨1, by rw [zpow_one, hs1]⟩
    have hde₂_fst : de₂.fst = (M.facePerm d₀.symm).snd := by
      rw [← dartInclDeleteEdge_fst d₀ de₂, hinc_de₂, pow_two, Perm.mul_apply]
      exact M.facePerm_fst _
    have hde₂_eq : Q.facePerm d_out = de₂ :=
      Q.eq_of_sameFace_of_fst_eq h2_del hsf_de₂ (hS_fst.trans hde₂_fst.symm)
    have hd_out_eq : d_out = de₁ := Q.facePerm.injective (hde₂_eq.trans hs1.symm)
    rw [hd_out_eq, hinc_de₁]
  have hi1 : dartInclDeleteEdge d₀ (Q.facePerm d_out) = (M.facePerm ^ 2) d₀.symm := by
    rw [dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2_G M d₀ h2_del
      (by rw [hi0, ← Perm.mul_apply, ← pow_two]; exact he₂_ne.1)
      (by rw [hi0, ← Perm.mul_apply, ← pow_two]; exact he₂_ne.2),
      hi0, pow_two, Perm.mul_apply]
  have hi2 : dartInclDeleteEdge d₀ ((Q.facePerm ^ 2) d_out) = M.facePerm d₀ := by
    rw [pow_two, Perm.mul_apply, dartInclDeleteEdge_deleteEdge_facePerm_of_eq h2_G M d₀ h2_del
      (Or.inr (by rw [hi1, he₂_next])), hi1, he₂_next]
    exact (M.facePerm_apply d₀).symm
  have hi3 : dartInclDeleteEdge d₀ ((Q.facePerm ^ 3) d_out) = (M.facePerm ^ 2) d₀ := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', Perm.mul_apply,
      dartInclDeleteEdge_deleteEdge_facePerm_of_ne h2_G M d₀ h2_del
      (by rw [hi2, ← Perm.mul_apply, ← pow_two]; exact hf₂_ne.1)
      (by rw [hi2, ← Perm.mul_apply, ← pow_two]; exact hf₂_ne.2),
      hi2, pow_two, Perm.mul_apply]
  exact ⟨hi0, hi1, hi2, hi3⟩

/-- Explicit outer `4`-gon edges `(0, 1, 2, 3) ↦ (aS, Sb, bN, Na)` of `deleteEdge`. -/
lemma deleteEdge_outerQuadEdge_eq [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    let h3 := isVertexConnected_three_of_isMPG hM hcard4
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hM.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hM d₀
    let S := (M.facePerm d₀.symm).snd
    let N := (M.facePerm d₀).snd
    outerQuadEdge Q d_out 0 = s(d₀.fst, S) ∧
    outerQuadEdge Q d_out 1 = s(S, d₀.snd) ∧
    outerQuadEdge Q d_out 2 = s(d₀.snd, N) ∧
    outerQuadEdge Q d_out 3 = s(N, d₀.fst) := by
  intro h3 h2_del Q d_out S N
  obtain ⟨hi0, hi1, hi2, hi3⟩ := deleteEdge_step0 hM hcard4 d₀
  have htri_symm : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
    have h := facePerm_pow_minimalPeriod M d₀.symm; rwa [hM.2.2 d₀.symm] at h
  have htri_d₀ : (M.facePerm ^ 3) d₀ = d₀ := by
    have h := facePerm_pow_minimalPeriod M d₀; rwa [hM.2.2 d₀] at h
  have hedge : ∀ (k : Fin 4) (n : ℕ), k.1 = n → outerQuadEdge Q d_out k =
      s((dartInclDeleteEdge d₀ ((Q.facePerm ^ n) d_out)).fst,
        (dartInclDeleteEdge d₀ ((Q.facePerm ^ n) d_out)).snd) := fun k n hn ↦ by
    subst hn; rw [outerQuadEdge_def, dartInclDeleteEdge_fst, dartInclDeleteEdge_snd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hedge 0 0 rfl, pow_zero, Perm.one_apply, hi0, M.facePerm_fst d₀.symm]; rfl
  · have hf : ((M.facePerm ^ 2) d₀.symm).fst = S := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hs : ((M.facePerm ^ 2) d₀.symm).snd = d₀.snd := by
      have h3s : M.facePerm (M.facePerm (M.facePerm d₀.symm)) = d₀.symm := by
        simpa only [pow_succ', pow_two, Perm.mul_apply, pow_zero, Perm.one_apply] using htri_symm
      rw [pow_two, Perm.mul_apply, ← M.facePerm_fst, h3s]; rfl
    rw [hedge 1 1 rfl, pow_one, hi1, hf, hs]
  · rw [hedge 2 2 rfl, hi2, M.facePerm_fst d₀]
  · have hf : ((M.facePerm ^ 2) d₀).fst = N := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hs : ((M.facePerm ^ 2) d₀).snd = d₀.fst := by
      have h3d : M.facePerm (M.facePerm (M.facePerm d₀)) = d₀ := by
        simpa only [pow_succ', pow_two, Perm.mul_apply, pow_zero, Perm.one_apply] using htri_d₀
      rw [pow_two, Perm.mul_apply, ← M.facePerm_fst, h3d]
    rw [hedge 3 3 rfl, hi3, hf, hs]

/-- Subtraction in the Klein four-group `ZMod 2 × ZMod 2` is symmetric. -/
lemma klein_sub_comm (x y : ZMod 2 × ZMod 2) : x - y = y - x := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  ext <;> dsimp
  · rw [sub_eq_add_neg, sub_eq_add_neg, CharTwo.neg_eq, CharTwo.neg_eq, add_comm]
  · rw [sub_eq_add_neg, sub_eq_add_neg, CharTwo.neg_eq, CharTwo.neg_eq, add_comm]

/-- Every element in `ZMod 2 × ZMod 2` has order dividing `2`. -/
lemma klein_add_self_zero (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  rcases x with ⟨x1, x2⟩
  exact Prod.ext (CharTwo.add_self_eq_zero x1) (CharTwo.add_self_eq_zero x2)

/-- Negation is the identity in `ZMod 2 × ZMod 2`. -/
lemma klein_neg_self (x : ZMod 2 × ZMod 2) : -x = x := by
  rcases x with ⟨x1, x2⟩
  exact Prod.ext (CharTwo.neg_eq x1) (CharTwo.neg_eq x2)

private lemma klein_vec_exhaust (x : ZMod 2 × ZMod 2) :
    x = 0 ∨ x = EdgeColor.red.toKlein ∨ x = EdgeColor.green.toKlein ∨
      x = EdgeColor.blue.toKlein := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  · have hc := EdgeColor.toKlein_ofKlein x h0
    rcases hcol : EdgeColor.ofKlein x h0 with _ | _ | _
    · rw [hcol] at hc; exact Or.inr (Or.inl hc.symm)
    · rw [hcol] at hc; exact Or.inr (Or.inr (Or.inl hc.symm))
    · rw [hcol] at hc; exact Or.inr (Or.inr (Or.inr hc.symm))

/-- Cyclic addition identities among `.red.toKlein`, `.green.toKlein`, `.blue.toKlein`. -/
lemma klein_add_colors :
    EdgeColor.red.toKlein + EdgeColor.green.toKlein = EdgeColor.blue.toKlein ∧
    EdgeColor.green.toKlein + EdgeColor.blue.toKlein = EdgeColor.red.toKlein ∧
    EdgeColor.blue.toKlein + EdgeColor.red.toKlein = EdgeColor.green.toKlein := by
  have hsum : EdgeColor.red.toKlein + EdgeColor.green.toKlein + EdgeColor.blue.toKlein = 0 :=
    (EdgeColor.toKlein_add_three_eq_zero_iff .red .green .blue).mpr (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (· + EdgeColor.blue.toKlein) hsum
    rwa [add_assoc, klein_add_self_zero, add_zero, zero_add] at h
  · have h := congrArg (EdgeColor.red.toKlein + ·) hsum
    rw [← add_assoc, ← add_assoc, klein_add_self_zero, zero_add, add_zero] at h
    exact h
  · have h := congrArg (· + EdgeColor.green.toKlein) hsum
    have hlhs : EdgeColor.red.toKlein + EdgeColor.green.toKlein + EdgeColor.blue.toKlein +
        EdgeColor.green.toKlein = EdgeColor.blue.toKlein + EdgeColor.red.toKlein := by
      calc EdgeColor.red.toKlein + EdgeColor.green.toKlein + EdgeColor.blue.toKlein +
          EdgeColor.green.toKlein
        _ = (EdgeColor.blue.toKlein + EdgeColor.red.toKlein) +
            (EdgeColor.green.toKlein + EdgeColor.green.toKlein) := by abel
        _ = EdgeColor.blue.toKlein + EdgeColor.red.toKlein := by
            rw [klein_add_self_zero, add_zero]
    rwa [hlhs, zero_add] at h

/-- Recolor a `Fin 4` coloring by mapping three distinct colors `c₀, c₁, c₂` to `0`, `k₁`, `k₂` in
`ZMod 2 × ZMod 2` (for distinct `k₁, k₂, k₃ : EdgeColor`) and composing with
`fin4EquivKlein.symm`. -/
lemma exists_klein_recolor_three {G : SimpleGraph V} (C₀ : G.Coloring (Fin 4))
    {c₀ c₁ c₂ : Fin 4} (h01 : c₀ ≠ c₁) (h12 : c₁ ≠ c₂) (h02 : c₀ ≠ c₂)
    {k₁ k₂ k₃ : EdgeColor} (hk12 : k₁ ≠ k₂) (hk23 : k₂ ≠ k₃) (hk13 : k₁ ≠ k₃) :
    ∃ C : G.Coloring (Fin 4), True ∧
      (∀ v, C₀ v = c₀ → fin4EquivKlein (C v) = 0) ∧
      (∀ v, C₀ v = c₁ → fin4EquivKlein (C v) = k₁.toKlein) ∧
      (∀ v, C₀ v = c₂ → fin4EquivKlein (C v) = k₂.toKlein) ∧
      (∀ v, C₀ v ≠ c₀ → C₀ v ≠ c₁ → C₀ v ≠ c₂ → fin4EquivKlein (C v) = k₃.toKlein) := by
  classical
  let s : Finset (Fin 4) := {c₀, c₁, c₂}
  have hs3 : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h12
    · simp [h01, h02]
  have hc_diff : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs3]
  obtain ⟨c₃, hc₃⟩ := Finset.card_eq_one.mp hc_diff
  have hc₃_not : c₃ ∉ s := (Finset.mem_sdiff.mp (hc₃ ▸ Finset.mem_singleton_self c₃)).2
  have hc₃_0 : c₃ ≠ c₀ := fun h ↦ hc₃_not (by simp [s, h])
  have hc₃_1 : c₃ ≠ c₁ := fun h ↦ hc₃_not (by simp [s, h])
  have hc₃_2 : c₃ ≠ c₂ := fun h ↦ hc₃_not (by simp [s, h])
  let ψ : Fin 4 → ZMod 2 × ZMod 2 := fun x ↦
    if x = c₀ then 0
    else if x = c₁ then k₁.toKlein
    else if x = c₂ then k₂.toKlein
    else k₃.toKlein
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    rcases klein_vec_exhaust y with rfl | hy | hy | hy
    · exact ⟨c₀, by simp [ψ]⟩
    · have hcov : EdgeColor.red = k₁ ∨ EdgeColor.red = k₂ ∨ EdgeColor.red = k₃ := by
        rcases k₁ <;> rcases k₂ <;> rcases k₃ <;> simp_all
      rcases hcov with rfl | rfl | rfl
      · exact ⟨c₁, by simp [ψ, h01.symm, hy]⟩
      · exact ⟨c₂, by simp [ψ, h02.symm, h12.symm, hy]⟩
      · exact ⟨c₃, by simp [ψ, hc₃_0, hc₃_1, hc₃_2, hy]⟩
    · have hcov : EdgeColor.green = k₁ ∨ EdgeColor.green = k₂ ∨ EdgeColor.green = k₃ := by
        rcases k₁ <;> rcases k₂ <;> rcases k₃ <;> simp_all
      rcases hcov with rfl | rfl | rfl
      · exact ⟨c₁, by simp [ψ, h01.symm, hy]⟩
      · exact ⟨c₂, by simp [ψ, h02.symm, h12.symm, hy]⟩
      · exact ⟨c₃, by simp [ψ, hc₃_0, hc₃_1, hc₃_2, hy]⟩
    · have hcov : EdgeColor.blue = k₁ ∨ EdgeColor.blue = k₂ ∨ EdgeColor.blue = k₃ := by
        rcases k₁ <;> rcases k₂ <;> rcases k₃ <;> simp_all
      rcases hcov with rfl | rfl | rfl
      · exact ⟨c₁, by simp [ψ, h01.symm, hy]⟩
      · exact ⟨c₂, by simp [ψ, h02.symm, h12.symm, hy]⟩
      · exact ⟨c₃, by simp [ψ, hc₃_0, hc₃_1, hc₃_2, hy]⟩
  have hψ_inj : Function.Injective ψ := by
    have hbij : Function.Bijective (fin4EquivKlein.symm ∘ ψ) := by
      have hs : Function.Surjective (fin4EquivKlein.symm ∘ ψ) :=
        fin4EquivKlein.symm.surjective.comp hψ_surj
      exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    exact fun a b hab ↦ hbij.1 (congrArg fin4EquivKlein.symm hab)
  let C : G.Coloring (Fin 4) := Coloring.mk (fun v ↦ fin4EquivKlein.symm (ψ (C₀ v)))
    fun {u v} huv heq ↦ C₀.valid huv (hψ_inj (fin4EquivKlein.symm.injective heq))
  refine ⟨C, trivial, ?_, ?_, ?_, ?_⟩
  · intro v hv; change fin4EquivKlein (fin4EquivKlein.symm (ψ (C₀ v))) = _
    rw [fin4EquivKlein.apply_symm_apply]; simp [ψ, hv]
  · intro v hv; change fin4EquivKlein (fin4EquivKlein.symm (ψ (C₀ v))) = _
    rw [fin4EquivKlein.apply_symm_apply]; simp [ψ, hv, h01.symm]
  · intro v hv; change fin4EquivKlein (fin4EquivKlein.symm (ψ (C₀ v))) = _
    rw [fin4EquivKlein.apply_symm_apply]; simp [ψ, hv, h02.symm, h12.symm]
  · intro v hv0 hv1 hv2; change fin4EquivKlein (fin4EquivKlein.symm (ψ (C₀ v))) = _
    rw [fin4EquivKlein.apply_symm_apply]; simp [ψ, hv0, hv1, hv2]

/-- Recolor a `Fin 4` coloring by mapping two distinct colors `c₀, c₁` to `0` and `k₁.toKlein`. -/
lemma exists_klein_recolor_two {G : SimpleGraph V} (C₀ : G.Coloring (Fin 4))
    {c₀ c₁ : Fin 4} (h01 : c₀ ≠ c₁) (k₁ : EdgeColor) :
    ∃ C : G.Coloring (Fin 4),
      (∀ v, C₀ v = c₀ → fin4EquivKlein (C v) = 0) ∧
      (∀ v, C₀ v = c₁ → fin4EquivKlein (C v) = k₁.toKlein) := by
  classical
  have hlt : ({c₀, c₁} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    have h2 : ({c₀, c₁} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨c₂, _, hc₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc₂
  have h21 : c₁ ≠ c₂ := fun h ↦ hc₂.2 h.symm
  have h20 : c₀ ≠ c₂ := fun h ↦ hc₂.1 h.symm
  rcases k₁ with _ | _ | _
  · obtain ⟨C, _, h0, h1, _, _⟩ :=
      exists_klein_recolor_three C₀ h01 h21 h20
        (k₁ := .red) (k₂ := .green) (k₃ := .blue) (by decide) (by decide) (by decide)
    exact ⟨C, h0, h1⟩
  · obtain ⟨C, _, h0, h1, _, _⟩ :=
      exists_klein_recolor_three C₀ h01 h21 h20
        (k₁ := .green) (k₂ := .blue) (k₃ := .red) (by decide) (by decide) (by decide)
    exact ⟨C, h0, h1⟩
  · obtain ⟨C, _, h0, h1, _, _⟩ :=
      exists_klein_recolor_three C₀ h01 h21 h20
        (k₁ := .blue) (k₂ := .red) (k₃ := .green) (by decide) (by decide) (by decide)
    exact ⟨C, h0, h1⟩

/-- Adjacencies along the `e`-diamond `(a, b, S, N)` of a dart `d₀` in an MPG `M`. -/
lemma ediamond_outer_adjs {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) :
    let a := d₀.fst
    let b := d₀.snd
    let S := (M.facePerm d₀.symm).snd
    let N := (M.facePerm d₀).snd
    G.Adj a b ∧ G.Adj a S ∧ G.Adj S b ∧ G.Adj b N ∧ G.Adj N a := by
  intro a b S N
  have htri_symm : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
    have h := facePerm_pow_minimalPeriod M d₀.symm; rwa [hM.2.2 d₀.symm] at h
  have htri_d₀ : (M.facePerm ^ 3) d₀ = d₀ := by
    have h := facePerm_pow_minimalPeriod M d₀; rwa [hM.2.2 d₀] at h
  have haS : G.Adj a S := by
    have h := (M.facePerm d₀.symm).adj
    rwa [M.facePerm_fst d₀.symm] at h
  have hSb : G.Adj S b := by
    have h := ((M.facePerm ^ 2) d₀.symm).adj
    have hf : ((M.facePerm ^ 2) d₀.symm).fst = S := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hs : ((M.facePerm ^ 2) d₀.symm).snd = b := by
      have h3s : M.facePerm (M.facePerm (M.facePerm d₀.symm)) = d₀.symm := by
        simpa only [pow_succ', pow_two, Perm.mul_apply, pow_zero, Perm.one_apply] using htri_symm
      rw [pow_two, Perm.mul_apply, ← M.facePerm_fst, h3s]; rfl
    rwa [hf, hs] at h
  have hbN : G.Adj b N := by
    have h := (M.facePerm d₀).adj
    rwa [M.facePerm_fst d₀] at h
  have hNa : G.Adj N a := by
    have h := ((M.facePerm ^ 2) d₀).adj
    have hf : ((M.facePerm ^ 2) d₀).fst = N := by
      rw [pow_two, Perm.mul_apply, M.facePerm_fst]
    have hs : ((M.facePerm ^ 2) d₀).snd = a := by
      have h3d : M.facePerm (M.facePerm (M.facePerm d₀)) = d₀ := by
        simpa only [pow_succ', pow_two, Perm.mul_apply, pow_zero, Perm.one_apply] using htri_d₀
      rw [pow_two, Perm.mul_apply, ← M.facePerm_fst, h3d]
    rwa [hf, hs] at h
  exact ⟨d₀.adj, haS, hSb, hbN, hNa⟩

/-- Lifting an adjacency from `G` to `G.deleteEdges {e}` when the edge differs from `e`. -/
lemma deleteEdge_adj_of_ne {G : SimpleGraph V} (d₀ : G.Dart) {u v : V}
    (huv : G.Adj u v) (hne : s(u, v) ≠ s(d₀.fst, d₀.snd)) :
    (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v := by
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  exact ⟨huv, hne⟩

/-- Edges incident to a common neighbor `x` of `a` and `b` differ from `s(a, b)`. -/
lemma ne_edge_of_adj_third {G : SimpleGraph V} {a b x : V}
    (hax : G.Adj a x) (hbx : G.Adj b x) :
    s(a, x) ≠ s(a, b) ∧ s(x, b) ≠ s(a, b) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx : x ∈ s(a, b) := h ▸ Sym2.mem_mk_right a x
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hax.ne rfl
    · exact hbx.ne rfl
  · have hx : x ∈ s(a, b) := h ▸ Sym2.mem_mk_left x b
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hax.ne rfl
    · exact hbx.ne rfl

/-- **The Second Fundamental Theorem v1 (`thm:4ColorableIfandOnlyIf`)**: for any finite MPG `M`
on `≥ 4` vertices and any dart `d₀ = (a → b)`, `G` is `4`-colorable if and only if
$\mathcal{GT}^{<}_{2g}(M - \{e\}) \cup \mathcal{GT}^{//}_{2g}(M - \{e\})$ is nonempty. -/
theorem colorable_four_iff_gt2g_east_or_slash_nonempty [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart) :
    let h3 := isVertexConnected_three_of_isMPG hM hcard4
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hM.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hM d₀
    G.Colorable 4 ↔ (GT2gDir Q d_out .east ∪ GT2gDir Q d_out .slash).Nonempty := by
  intro h3 h2_del Q d_out
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
  obtain ⟨hab, haS, hSb, hbN, hNa⟩ := ediamond_outer_adjs hM d₀
  have hneS := ne_edge_of_adj_third haS hSb.symm
  have hneN := ne_edge_of_adj_third hNa.symm hbN
  have hQaS : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj d₀.fst (M.facePerm d₀.symm).snd :=
    deleteEdge_adj_of_ne d₀ haS hneS.1
  have hQSb : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj (M.facePerm d₀.symm).snd d₀.snd :=
    deleteEdge_adj_of_ne d₀ hSb hneS.2
  have hQbN : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj d₀.snd (M.facePerm d₀).snd :=
    deleteEdge_adj_of_ne d₀ hbN (by simpa [Sym2.eq_swap] using hneN.2)
  have hQNa : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj (M.facePerm d₀).snd d₀.fst :=
    deleteEdge_adj_of_ne d₀ hNa (by simpa [Sym2.eq_swap] using hneN.1)
  constructor
  · intro ⟨C₀⟩
    obtain ⟨C_G, _, hCa, hCN, hCb, hCS_other⟩ :=
      exists_klein_recolor_three C₀ (C₀.valid hNa.symm) (C₀.valid hbN.symm) (C₀.valid hab)
        (k₁ := .green) (k₂ := .red) (k₃ := .blue) (by decide) (by decide) (by decide)
    let C : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4) :=
      C_G.comap (Hom.ofLE (deleteEdges_le _))
    let T_rgb := hQ.rgbTilingOfColoringFour C
    have hka : fin4EquivKlein (C d₀.fst) = 0 := hCa _ rfl
    have hkN : fin4EquivKlein (C (M.facePerm d₀).snd) = EdgeColor.green.toKlein := hCN _ rfl
    have hkb : fin4EquivKlein (C d₀.snd) = EdgeColor.red.toKlein := hCb _ rfl
    have hcol : ∀ {u v : V} (huv : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v) (c : EdgeColor),
        (T_rgb.color s(u, v) = c ↔
          fin4EquivKlein (C v) - fin4EquivKlein (C u) = c.toKlein) := by
      intro u v huv c
      rw [← hQ.rgbTilingOfColoringFour_toKlein C huv]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ EdgeColor.toKlein_injective h⟩
    have hc2 : T_rgb.color (outerQuadEdge Q d_out 2) = .blue := by
      rw [hquad.2.2.1]
      refine (hcol hQbN .blue).mpr ?_
      rw [hkN, hkb, sub_eq_add_neg, klein_neg_self, add_comm, klein_add_colors.1]
    have hc3 : T_rgb.color (outerQuadEdge Q d_out 3) = .green := by
      rw [hquad.2.2.2]
      refine (hcol hQNa .green).mpr ?_
      rw [hka, hkN, zero_sub, klein_neg_self]
    have hSa : C₀ (M.facePerm d₀.symm).snd ≠ C₀ d₀.fst := C₀.valid haS.symm
    have hSb0 : C₀ (M.facePerm d₀.symm).snd ≠ C₀ d₀.snd := C₀.valid hSb
    by_cases hSN : C₀ (M.facePerm d₀.symm).snd = C₀ (M.facePerm d₀).snd
    · have hkS : fin4EquivKlein (C (M.facePerm d₀.symm).snd) = EdgeColor.green.toKlein :=
        hCN _ hSN
      have hc0 : T_rgb.color (outerQuadEdge Q d_out 0) = .green := by
        rw [hquad.1]; refine (hcol hQaS .green).mpr ?_
        rw [hkS, hka, sub_zero]
      have hc1 : T_rgb.color (outerQuadEdge Q d_out 1) = .blue := by
        rw [hquad.2.1]; refine (hcol hQSb .blue).mpr ?_
        rw [hkb, hkS, sub_eq_add_neg, klein_neg_self, klein_add_colors.1]
      refine ⟨T_rgb.colorSet .green, Or.inl ((mem_gt2gDir_iff_exists_rgbT2Dir hQ .east _).mpr
        ⟨T_rgb, mem_rgbT2Dir_iff.mpr fun k ↦ ?_, rfl⟩)⟩
      fin_cases k <;> simp only [PairDir.memIndex_east]
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hc0⟩
      · exact ⟨fun h ↦ absurd (hc1.symm.trans h) (by decide),
          fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun h ↦ absurd (hc2.symm.trans h) (by decide),
          fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hc3⟩
    · have hkS : fin4EquivKlein (C (M.facePerm d₀.symm).snd) = EdgeColor.blue.toKlein :=
        hCS_other _ hSa hSN hSb0
      have hc0 : T_rgb.color (outerQuadEdge Q d_out 0) = .blue := by
        rw [hquad.1]; refine (hcol hQaS .blue).mpr ?_
        rw [hkS, hka, sub_zero]
      have hc1 : T_rgb.color (outerQuadEdge Q d_out 1) = .green := by
        rw [hquad.2.1]; refine (hcol hQSb .green).mpr ?_
        rw [hkb, hkS, sub_eq_add_neg, klein_neg_self, add_comm, klein_add_colors.2.2]
      refine ⟨T_rgb.colorSet .green, Or.inr ((mem_gt2gDir_iff_exists_rgbT2Dir hQ .slash _).mpr
        ⟨T_rgb, mem_rgbT2Dir_iff.mpr fun k ↦ ?_, rfl⟩)⟩
      fin_cases k <;> simp only [PairDir.memIndex_slash]
      · exact ⟨fun h ↦ absurd (hc0.symm.trans h) (by decide),
          fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hc1⟩
      · exact ⟨fun h ↦ absurd (hc2.symm.trans h) (by decide),
          fun h ↦ by rcases h with h | h <;> cases h⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hc3⟩
  · rintro ⟨T, hT⟩
    have hex_rgb : ∃ T_rgb : RGBTiling Q d_out,
        T_rgb.color (outerQuadEdge Q d_out 3) = .green ∧
        T_rgb.color (outerQuadEdge Q d_out 2) ≠ .green := by
      rcases hT with hE | hS
      · obtain ⟨T_rgb, hmem, _⟩ := (mem_gt2gDir_iff_exists_rgbT2Dir hQ .east T).mp hE
        rw [mem_rgbT2Dir_iff] at hmem
        refine ⟨T_rgb, (hmem 3).mpr (by simp only [PairDir.memIndex_east]; decide), fun h ↦ ?_⟩
        have hm := (hmem 2).mp h
        simp only [PairDir.memIndex_east] at hm; exact absurd hm (by decide)
      · obtain ⟨T_rgb, hmem, _⟩ := (mem_gt2gDir_iff_exists_rgbT2Dir hQ .slash T).mp hS
        rw [mem_rgbT2Dir_iff] at hmem
        refine ⟨T_rgb, (hmem 3).mpr (by simp only [PairDir.memIndex_slash]; decide), fun h ↦ ?_⟩
        have hm := (hmem 2).mp h
        simp only [PairDir.memIndex_slash] at hm; exact absurd hm (by decide)
    obtain ⟨T_rgb, hc3, hc2⟩ := hex_rgb
    obtain ⟨φ, hφ⟩ := hQ.exists_klein_coloring_of_rgbTiling T_rgb
    have hne_ab : φ d₀.fst ≠ φ d₀.snd := by
      intro heq
      have h3k := hφ hQNa
      have h2k := hφ hQbN
      rw [← hquad.2.2.2, hc3] at h3k
      have h2col : T_rgb.color s(d₀.snd, (M.facePerm d₀).snd) ≠ .green := fun h ↦
        hc2 (by rw [hquad.2.2.1]; exact h)
      have hsum : φ d₀.fst - φ (M.facePerm d₀).snd =
          (T_rgb.color s(d₀.snd, (M.facePerm d₀).snd)).toKlein := by
        rw [show s(d₀.snd, (M.facePerm d₀).snd) = s((M.facePerm d₀).snd, d₀.snd)
          from Sym2.eq_swap] at h2k ⊢
        rw [← h2k, ← heq, klein_sub_comm]
      rw [h3k] at hsum
      exact h2col (EdgeColor.toKlein_injective hsum.symm)
    refine ⟨Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ v)) fun {u v} huv heq ↦ ?_⟩
    have hφ_eq : φ u = φ v := fin4EquivKlein.symm.injective heq
    by_cases hed : s(u, v) = s(d₀.fst, d₀.snd)
    · rcases Sym2.eq_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne_ab hφ_eq
      · exact hne_ab hφ_eq.symm
    · have hadj : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v :=
        deleteEdge_adj_of_ne d₀ huv hed
      have hdiff := hφ hadj
      rw [hφ_eq, sub_self] at hdiff
      exact (EdgeColor.toKlein_ne_zero _) hdiff.symm

/-- **Corollary `thm:4ColorableIfandOnlyIf2`**: relative to any fixed extremum
non-`4`-colorable MPG `M₀` (fixing the extremum order $\omega := |V_0|$), an MPG `M` with
`4 ≤ |V| ≤ |V_0|` is extremum non-`4`-colorable iff
$\mathcal{GT}^{<}_{2g}(M - \{e\}) \cup \mathcal{GT}^{//}_{2g}(M - \{e\}) = \emptyset$. -/
theorem isExtremumNon4ColorableMPG_iff_gt2g_east_slash_empty [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀}
    (hEP₀ : IsExtremumNon4ColorableMPG M₀) {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (hle : Nat.card V ≤ Nat.card V₀)
    (d₀ : G.Dart) :
    let h3 := isVertexConnected_three_of_isMPG hM hcard4
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hM.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hM d₀
    IsExtremumNon4ColorableMPG M ↔
      GT2gDir Q d_out .east ∪ GT2gDir Q d_out .slash = ∅ := by
  intro h3 h2_del Q d_out
  have hcol := colorable_four_iff_gt2g_east_or_slash_nonempty hM hcard4 d₀
  rw [← Set.not_nonempty_iff_eq_empty]
  dsimp only at hcol ⊢
  rw [← hcol]
  constructor
  · intro hEP; exact hEP.not_colorable_four
  · intro hnot4
    have heq : Nat.card V = Nat.card V₀ := by
      by_contra hne
      exact hnot4 (hEP₀.colorable_four_of_lt M hM (by omega))
    refine ⟨hM, hnot4, fun n H MH hMH hlt ↦ ?_⟩
    rw [heq] at hlt
    exact hEP₀.colorable_four_of_lt MH hMH (by simpa [Nat.card_fin] using hlt)

end SecondFundamentalV1

end Papers.arxiv_2309_09999
