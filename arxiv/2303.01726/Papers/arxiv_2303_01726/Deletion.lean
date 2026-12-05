module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Yuto Nakashima, Shunsuke
   Inenaga, "Tight bounds for the sensitivity of CDAWGs with left-end edits", arXiv:2303.01726,
   https://arxiv.org/abs/2303.01726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01726.Prelims

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Insert

/-!
# Sensitivity of CDAWGs with Left-End Deletions (Section 4.1)

This module formalizes Section 4.1 of Fujimaru, Nakashima, and Inenaga,
*Tight bounds for the sensitivity of CDAWGs with left-end edits* (`arXiv:2303.01726`).

## Main definitions

- `fDel`: total out-degrees $\mathsf{f}_{\mathrm{Del}}(aS)$ of new nodes appearing in
  $\mathsf{CDAWG}(S)$ after deleting the leftmost character $a$ from $aS$.

## Main results

- `node_created_del_detail` and `node_created_del` (Lemma 7, `lem:node_created_del`):
  if $x \notin \mathsf{M}(aS)$ and $x \in \mathsf{M}(S)$, then $x \in \mathsf{Prefix}(S)$,
  $ax \in \mathsf{M}(aS)$, and $\mathsf{d}_S(x) = \mathsf{d}_{aS}(ax)$.
- `cdawgSize_tail_sub_le` and `asLeftDel_le` (Theorem 3, `main.tex:579-581`):
  for any nonempty string $T = aS$, $\mathsf{e}(S) - \mathsf{e}(aS) \le \mathsf{e}(aS) - 2$,
  hence $\mathsf{AS}_{\mathrm{LeftDel}}(\mathsf{e}, n) \le \mathsf{e} - 2$.
-/

public section

namespace Papers.arxiv_2303_01726

section Deletion

variable {α : Type*} [DecidableEq α]

/-- Total out-degrees `f_Del(aS)` of new nodes appearing in `CDAWG(S)` when deleting `a`
from `aS`. -/
def fDel (a : α) (S : List α) : ℕ :=
  ∑ x ∈ maximalSubstrings S \ maximalSubstrings (a :: S), outDegree S x

/-- Deleting the leftmost character never creates new branches from existing nodes, so
`e(S) - e(aS) ≤ f_Del(aS)`. -/
theorem cdawgSize_del_sub_le_fDel (a : α) (S : List α) :
    (cdawgSize S : ℤ) - (cdawgSize (a :: S) : ℤ) ≤ (fDel a S : ℤ) := by
  have h := cdawgSize_diff_le_new_add_existing (a :: S) S
  have hzero :
      ∑ y ∈ maximalSubstrings (a :: S) ∩ maximalSubstrings S,
        (outDegree S y - outDegree (a :: S) y) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    have hle := outDegree_le_cons y S a
    omega
  rw [hzero] at h
  simpa [fDel] using h

/-- Detailed structural characterization of a node created by left-end deletion
(`lem:node_created_del`, `main.tex:542-570`): if `x ∉ M(aS)` and `x ∈ M(S)`, then `x <+: S`,
`¬(x <+: aS)`, every occurrence of `x` in `aS` is immediately preceded by `a`
(`leftExts x (a :: S) = {a}`), `a :: x ∈ M(aS)`, and `d_S(x) = d_{aS}(a :: x)`. -/
theorem node_created_del_detail {a : α} {x S : List α}
    (hnot : x ∉ maximalSubstrings (a :: S)) (hmem : x ∈ maximalSubstrings S) :
    x <+: S ∧ ¬(x <+: a :: S) ∧ leftExts x (a :: S) = {a} ∧
      a :: x ∈ maximalSubstrings (a :: S) ∧ outDegree S x = outDegree (a :: S) (a :: x) := by
  have hxR_S : x ∈ rightMaximal S := (mem_maximalSubstrings.mp hmem).2
  have hxR_aS : x ∈ rightMaximal (a :: S) := rightMaximal_cons_of_rightMaximal hxR_S
  have hxnotL : x ∉ leftMaximal (a :: S) := fun hL ↦
    hnot (mem_maximalSubstrings.mpr ⟨hL, hxR_aS⟩)
  have hxinf_S : x <:+: S := isInfix_of_mem_maximalSubstrings hmem
  have hxinf_aS : x <:+: a :: S := isInfix_cons_iff.mpr (Or.inr hxinf_S)
  have hnpref_aS : ¬(x <+: a :: S) := fun hp ↦
    hxnotL (mem_leftMaximal_iff.mpr ⟨hxinf_aS, Or.inl hp⟩)
  have hle1L : (leftExts x (a :: S)).card ≤ 1 := by
    by_contra hgt
    exact hxnotL (mem_leftMaximal_iff.mpr ⟨hxinf_aS, Or.inr (by omega)⟩)
  have hxpref_S : x <+: S := by
    rcases (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hmem).1).2 with hp | htwoL
    · exact hp
    · exfalso
      have hsub : leftExts x S ⊆ leftExts x (a :: S) := fun c hc ↦
        mem_leftExts.mpr (isInfix_cons_iff.mpr (Or.inr (mem_leftExts.mp hc)))
      have h2 := le_trans htwoL (Finset.card_le_card hsub)
      omega
  have haxpref : a :: x <+: a :: S := by
    rcases hxpref_S with ⟨t, ht⟩
    exact ⟨t, by simpa using congrArg (a :: ·) ht⟩
  have ha_memL : a ∈ leftExts x (a :: S) := mem_leftExts.mpr haxpref.isInfix
  have hleftExts : leftExts x (a :: S) = {a} := by
    ext c
    simp only [Finset.mem_singleton]
    constructor
    · intro hc
      by_contra hne
      have hsub : ({c, a} : Finset α) ⊆ leftExts x (a :: S) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h2 : 2 ≤ (leftExts x (a :: S)).card := by
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      omega
    · rintro rfl; exact ha_memL
  -- Every occurrence of `x` in `S` is preceded by `a` in `aS`, so
  -- `rightExts (a :: x) (a :: S) = rightExts x S` and `x <:+ S → a :: x <:+ a :: S`.
  have hre_eq : rightExts (a :: x) (a :: S) = rightExts x S := by
    apply Finset.Subset.antisymm (rightExts_cons_subset a x S)
    intro c hc
    rw [mem_rightExts] at hc ⊢
    rcases hc with ⟨p, s, hS⟩
    have hp_aS : a :: S = (a :: p) ++ x ++ (c :: s) := by
      simpa [List.append_assoc] using congrArg (a :: ·) hS.symm
    obtain ⟨p', b, hp'⟩ : ∃ p' b, a :: p = p' ++ [b] :=
      ⟨(a :: p).dropLast, (a :: p).getLast (List.cons_ne_nil a p),
        (List.dropLast_append_getLast (List.cons_ne_nil a p)).symm⟩
    have hb_mem : b ∈ leftExts x (a :: S) := by
      rw [mem_leftExts]
      refine ⟨p', c :: s, ?_⟩
      rw [hp_aS, hp']
      simp [List.append_assoc]
    have hba : b = a := Finset.mem_singleton.mp (hleftExts ▸ hb_mem)
    subst hba
    refine ⟨p', s, ?_⟩
    rw [hp_aS, hp']
    simp [List.append_assoc]
  have haxM : a :: x ∈ maximalSubstrings (a :: S) := by
    rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
    refine ⟨⟨haxpref.isInfix, Or.inl haxpref⟩, ⟨haxpref.isInfix, ?_⟩⟩
    rcases (mem_rightMaximal_iff.mp hxR_S).2 with hsuf | htwo
    · left
      rcases hsuf with ⟨p, hp⟩
      have hp_aS : a :: S = (a :: p) ++ x := by
        simpa [List.append_assoc] using congrArg (a :: ·) hp.symm
      obtain ⟨p', b, hp'⟩ : ∃ p' b, a :: p = p' ++ [b] :=
        ⟨(a :: p).dropLast, (a :: p).getLast (List.cons_ne_nil a p),
          (List.dropLast_append_getLast (List.cons_ne_nil a p)).symm⟩
      have hb_mem : b ∈ leftExts x (a :: S) := by
        rw [mem_leftExts]
        refine ⟨p', [], ?_⟩
        rw [hp_aS, hp']
        simp [List.append_assoc]
      have hba : b = a := Finset.mem_singleton.mp (hleftExts ▸ hb_mem)
      subst hba
      refine ⟨p', ?_⟩
      rw [hp_aS, hp']
      simp [List.append_assoc]
    · right
      rwa [hre_eq]
  have hdeg : outDegree S x = outDegree (a :: S) (a :: x) := by
    rw [outDegree_eq_card_rightExts, outDegree_eq_card_rightExts, hre_eq]
  exact ⟨hxpref_S, hnpref_aS, hleftExts, haxM, hdeg⟩

/-- Lemma 7 (`lem:node_created_del`, `main.tex:542-549`): if `x ∉ M(aS)` and `x ∈ M(S)`,
then `x ∈ Prefix(S)`, `ax ∈ M(aS)`, and `d_S(x) = d_{aS}(ax)`. -/
theorem node_created_del {a : α} {x S : List α}
    (hnot : x ∉ maximalSubstrings (a :: S)) (hmem : x ∈ maximalSubstrings S) :
    x <+: S ∧ a :: x ∈ maximalSubstrings (a :: S) ∧
      outDegree S x = outDegree (a :: S) (a :: x) := by
  have h := node_created_del_detail hnot hmem
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Bound on `f_Del(aS)`: `f_Del(aS) ≤ e(aS) - d_{aS}(ε)`. -/
theorem fDel_le_cdawgSize_sub_outDegree_nil (a : α) (S : List α) :
    fDel a S + outDegree (a :: S) [] ≤ cdawgSize (a :: S) := by
  rw [fDel, cdawgSize_eq_sum_outDegree]
  let img := (maximalSubstrings S \ maximalSubstrings (a :: S)).image (a :: ·)
  have hsum :
      ∑ x ∈ maximalSubstrings S \ maximalSubstrings (a :: S), outDegree S x =
        ∑ w ∈ img, outDegree (a :: S) w := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hS, hnaS⟩
      exact (node_created_del hnaS hS).2.2
    · intro x₁ _ x₂ _ h
      exact (List.cons.inj h).2
  have hsub : insert ([] : List α) img ⊆ maximalSubstrings (a :: S) := by
    rw [Finset.insert_subset_iff]
    refine ⟨nil_mem_maximalSubstrings (a :: S), ?_⟩
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hS, hnaS⟩
    exact (node_created_del hnaS hS).2.1
  have hnotmem : ([] : List α) ∉ img := by
    simp [img]
  have hle := Finset.sum_le_sum_of_subset (f := outDegree (a :: S)) hsub
  rw [Finset.sum_insert hnotmem] at hle
  omega

/-- Pointwise Theorem 3 (Section 4.1, `main.tex:579-581`): for any nonempty string `T = a :: S`,
`e(S) - e(a :: S) ≤ e(a :: S) - 2`. -/
theorem cdawgSize_del_sub_le (a : α) (S : List α) :
    (cdawgSize S : ℤ) - (cdawgSize (a :: S) : ℤ) ≤ (cdawgSize (a :: S) : ℤ) - 2 := by
  by_cases h2 : 2 ≤ outDegree (a :: S) []
  · have h1 := cdawgSize_del_sub_le_fDel a S
    have h3 := fDel_le_cdawgSize_sub_outDegree_nil a S
    omega
  · -- Unary case: `outDegree (a :: S) [] ≤ 1`, so `a :: S = a^{n+1}` and `S = a^n`.
    have hrep : a :: S = List.replicate (S.length + 1) a := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, fun c hc ↦ ?_⟩
      by_contra hne
      have hsub : ({c, a} : Finset α) ⊆ (a :: S).toFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hz ⊢
        rcases hz with rfl | rfl
        · exact hc
        · exact List.mem_cons_self
      have hcard : 2 ≤ (a :: S).toFinset.card := by
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      rw [outDegree_nil] at h2
      omega
    have hSrep : S = List.replicate S.length a := by
      have h1 := congrArg List.tail hrep
      simpa [List.replicate_succ] using h1
    rw [hrep, hSrep, cdawgSize_replicate, cdawgSize_replicate, List.length_replicate]
    omega

/-- Theorem 3 (Section 4.1, `main.tex:579-581`): for any `n` and `e`,
`AS_LeftDel(e, n) ≤ e - 2`. -/
theorem asLeftDel_le [Fintype α] (n e : ℕ) :
    asLeftDel α n e ≤ (((e : ℤ) - 2 : ℤ) : WithBot ℤ) := by
  rw [asLeftDel_le_iff]
  intro T _ hTsize hne
  rcases T with _ | ⟨a, S⟩
  · exact (hne rfl).elim
  · rw [← hTsize]
    exact cdawgSize_del_sub_le a S

end Deletion

end Papers.arxiv_2303_01726
