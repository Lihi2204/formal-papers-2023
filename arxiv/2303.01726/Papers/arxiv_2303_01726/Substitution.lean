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

public import Papers.arxiv_2303_01726.Insertion
public import Papers.arxiv_2303_01726.Deletion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Insert

/-!
# Sensitivity of CDAWGs with Left-End Substitutions (Section 5.1)

This module formalizes Section 5.1 of Fujimaru, Nakashima, and Inenaga,
*Tight bounds for the sensitivity of CDAWGs with left-end edits* (`arXiv:2303.01726`).

## Main definitions

- `fSub`: total out-degrees $\mathsf{f}_{\mathrm{Sub}}(aS, b)$ of new nodes in
  $\mathsf{CDAWG}(bS)$ not present in $\mathsf{CDAWG}(aS)$.
- `gSub`: total number $\mathsf{g}_{\mathrm{Sub}}(aS, b)$ of new outgoing edges from nodes
  present in both $\mathsf{CDAWG}(aS)$ and $\mathsf{CDAWG}(bS)$.

## Main results

- `injective_ax` (Lemma 8, `lem:injective_ax`): if $x \neq S$, $x \notin \mathsf{M}(aS)$,
  $x \in \mathsf{M}(S)$, and $x \in \mathsf{M}(bS)$, then $bx \notin \mathsf{M}(bS)$.
- `injective_bax` (Lemma 9, `lem:injective_bax`): if $ax \in \mathsf{M}(aS)$,
  $x \notin \mathsf{M}(aS)$, $bax \notin \mathsf{M}(aS)$, $x \in \mathsf{M}(S)$, and
  $bax \notin \mathsf{M}(S)$, then $bax \notin \mathsf{M}(bS)$.
- `fSub_le_cdawgSize_sub_one` (Lemma 10, `lem:new_nodes_sub`): for $\mathsf{e}(aS) \ge 3$,
  $\mathsf{f}_{\mathrm{Sub}}(aS, b) \le \mathsf{e}(aS) - 1$.
- `gSub_le_one` (Lemma 11, `lem:new_branches_sub`): $\mathsf{g}_{\mathrm{Sub}}(aS, b) \le 1$.
- `cdawgSize_sub_le` and `asLeftSub_le` (Theorem 5, `main.tex:738-740`): for $n \ge 4$ and
  $\mathsf{e} \ge 3$, $\mathsf{AS}_{\mathrm{LeftSub}}(\mathsf{e}, n) \le \mathsf{e}$.
-/

public section

namespace Papers.arxiv_2303_01726

section Substitution

variable {α : Type*} [DecidableEq α]

/-- Total out-degrees `f_Sub(aS, b)` of new nodes in `CDAWG(bS)` not in `CDAWG(aS)`. -/
def fSub (a b : α) (S : List α) : ℕ :=
  ∑ u ∈ maximalSubstrings (b :: S) \ maximalSubstrings (a :: S), outDegree (b :: S) u

/-- Total number `g_Sub(aS, b)` of new outgoing edges from nodes existing in both
`CDAWG(aS)` and `CDAWG(bS)`. -/
def gSub (a b : α) (S : List α) : ℕ :=
  ∑ y ∈ maximalSubstrings (a :: S) ∩ maximalSubstrings (b :: S),
    (outDegree (b :: S) y - outDegree (a :: S) y)

/-- `e(bS) - e(aS) ≤ f_Sub(aS, b) + g_Sub(aS, b)`. -/
theorem cdawgSize_sub_le_fSub_add_gSub (a b : α) (S : List α) :
    (cdawgSize (b :: S) : ℤ) - (cdawgSize (a :: S) : ℤ) ≤
      (fSub a b S : ℤ) + (gSub a b S : ℤ) :=
  cdawgSize_diff_le_new_add_existing (a :: S) (b :: S)

/-- Strengthening of Lemma 8: for `b ≠ a`, if `x ≠ S`, `x ∉ M(aS)`, and `x ∈ M(S)`,
then `b :: x ∉ M(bS)`. -/
theorem not_mem_maximal_cons_of_del_created {a b : α} {x S : List α} (hba : b ≠ a)
    (hneS : x ≠ S) (hnot : x ∉ maximalSubstrings (a :: S)) (hmemS : x ∈ maximalSubstrings S) :
    b :: x ∉ maximalSubstrings (b :: S) := by
  have ⟨hxprefS, _, hleft, _, _⟩ := node_created_del_detail hnot hmemS
  -- Every occurrence of `b :: x` in `S` would give `b ∈ leftExts x (a :: S) = {a}`, impossible.
  have hnotinS : ¬((b :: x) <:+: S) := by
    intro hinf
    have hb_in : b ∈ leftExts x (a :: S) :=
      mem_leftExts.mpr (isInfix_cons_iff.mpr (Or.inr hinf))
    exact hba (Finset.mem_singleton.mp (hleft ▸ hb_in))
  intro hbxM
  rcases hxprefS with ⟨s, hs⟩
  have hsne : s ≠ [] := by
    intro hnil; subst hnil; exact hneS (by simpa using hs)
  rcases s with _ | ⟨c₀, s'⟩
  · exact (hsne rfl).elim
  have hbxpref : b :: x <+: b :: S := ⟨c₀ :: s', by simpa using congrArg (b :: ·) hs⟩
  rcases (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hbxM).2).2 with hsuf | htwo
  · rcases hsuf with ⟨p, hp⟩
    rcases p with _ | ⟨p₀, p'⟩
    · exact hneS (by simpa using hp : x = S)
    · exact hnotinS ⟨p', [], by simpa using (List.cons.inj (by simpa using hp)).2⟩
  · have hsub : rightExts (b :: x) (b :: S) ⊆ {c₀} := by
      intro c hc
      simp only [Finset.mem_singleton]
      rcases isInfix_cons_iff.mp (mem_rightExts.mp hc) with hpc | hinfc
      · rcases hpc with ⟨t, ht⟩
        have heq : (b :: x) ++ (c :: t) = (b :: x) ++ (c₀ :: s') := by
          simpa [List.append_assoc] using ht.trans (congrArg (b :: ·) hs).symm
        exact (List.cons.inj (List.append_cancel_left heq)).1
      · exfalso
        apply hnotinS
        rcases hinfc with ⟨p, t, hT⟩
        exact ⟨p, c :: t, by simpa [List.append_assoc] using hT⟩
    have hle1 : (rightExts (b :: x) (b :: S)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

/-- Lemma 8 (`lem:injective_ax`, `main.tex:675-677`): if `x ≠ S`, `x ∉ M(aS)`, `x ∈ M(S)`,
and `x ∈ M(bS)`, then `bx ∉ M(bS)`. -/
theorem injective_ax {a b : α} {x S : List α} (hneS : x ≠ S)
    (hnot : x ∉ maximalSubstrings (a :: S)) (hmemS : x ∈ maximalSubstrings S)
    (hmembS : x ∈ maximalSubstrings (b :: S)) :
    b :: x ∉ maximalSubstrings (b :: S) := by
  by_cases hba : b = a
  · subst hba
    exact (hnot hmembS).elim
  · exact not_mem_maximal_cons_of_del_created hba hneS hnot hmemS

/-- Lemma 9 (`lem:injective_bax`, `main.tex:699-702`): if `x ∉ M(aS)`, `x ∈ M(S)`, and
`bax ∉ M(S)`, then `bax ∉ M(bS)` (note `ax ∈ M(aS)` follows automatically from Lemma 7). -/
theorem injective_bax {a b : α} {x S : List α}
    (hnotx : x ∉ maximalSubstrings (a :: S)) (hxS : x ∈ maximalSubstrings S)
    (hnotbaxS : b :: a :: x ∉ maximalSubstrings S) :
    b :: a :: x ∉ maximalSubstrings (b :: S) := by
  intro hbax
  have hxprefS : x <+: S := (node_created_del hnotx hxS).1
  have haxprefS : a :: x <+: S := (prefix_of_node_created_ins hnotbaxS hbax).2
  have hxpref_ax : x <+: a :: x :=
    isPrefix_of_mem_begPos
      (zero_mem_begPos_iff_isPrefix.mpr hxprefS)
      (zero_mem_begPos_iff_isPrefix.mpr haxprefS) (by simp)
  have hxpref_aS : x <+: a :: S := by
    rcases hxpref_ax with ⟨s₁, hs₁⟩
    rcases hxprefS with ⟨s₂, hs₂⟩
    exact ⟨s₁ ++ s₂, by rw [← List.append_assoc, hs₁]; simpa using congrArg (a :: ·) hs₂⟩
  have hxR_aS : x ∈ rightMaximal (a :: S) :=
    rightMaximal_cons_of_rightMaximal (mem_maximalSubstrings.mp hxS).2
  have hxL_aS : x ∈ leftMaximal (a :: S) :=
    mem_leftMaximal_iff.mpr ⟨hxpref_aS.isInfix, Or.inl hxpref_aS⟩
  exact hnotx (mem_maximalSubstrings.mpr ⟨hxL_aS, hxR_aS⟩)

/-- If `S ∈ M(bS)`, then `S = b^{|S|}` (Section 5.1, `main.tex:689-690`). -/
theorem eq_replicate_of_mem_maximal_cons {b : α} {S : List α}
    (hS : S ∈ maximalSubstrings (b :: S)) : S = List.replicate S.length b := by
  have hL := (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hS).1).2
  rcases hL with hpref | htwo
  · exact eq_replicate_of_isPrefix_cons_self hpref
  · exfalso
    have hsub : leftExts S (b :: S) ⊆ {b} := by
      intro c hc
      simp only [Finset.mem_singleton]
      rcases mem_leftExts.mp hc with ⟨p, s, hT⟩
      have hlen := congrArg List.length hT
      simp at hlen
      have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp
      exact (List.cons.inj (by simpa using hT)).1
    have hle1 : (leftExts S (b :: S)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

/-- Map each new node in `U = (M(bS) \ M(aS)) \ {bS}` to an existing node in `M(aS)`:
type-1 nodes (`u ∈ M(S)`) map to `a :: u`; type-2 nodes (`u ∉ M(S)`, so `u = b :: x`) map to
`u.tail = x`. -/
private def subSourceMap (a : α) (S : List α) (u : List α) : List α :=
  if u ∈ maximalSubstrings S then a :: u else u.tail

/-- Lemma 10 (`lem:new_nodes_sub`, `main.tex:723-725`): for any string `T = a :: S` with
`e(aS) ≥ 3` and any `b ≠ a`, `f_Sub(aS, b) ≤ e(aS) - 1`. -/
theorem fSub_le_cdawgSize_sub_one {a b : α} {S : List α} (hba : b ≠ a)
    (hsize : 3 ≤ cdawgSize (a :: S)) :
    fSub a b S ≤ cdawgSize (a :: S) - 1 := by
  suffices h : fSub a b S + 1 ≤ cdawgSize (a :: S) by omega
  -- Special case: `S = b^{|S|}`.
  by_cases hSrep : S = List.replicate S.length b
  · have hlen : 2 ≤ S.length := by
      have h3 := three_le_length_of_three_le_cdawgSize hsize
      simp at h3
      omega
    rw [hSrep] at hsize ⊢
    have haS_size : cdawgSize (a :: List.replicate S.length b) = S.length + 1 :=
      cdawgSize_cons_replicate hba.symm (by omega)
    have hM1 := maximalSubstrings_cons_replicate hba.symm (m := S.length) (by omega)
    have hM2 : maximalSubstrings (b :: List.replicate S.length b) =
        (Finset.range (S.length + 2)).image (fun k ↦ List.replicate k b) := by
      rw [← List.replicate_succ, maximalSubstrings_replicate]
    have hsdiff_sub :
        maximalSubstrings (b :: List.replicate S.length b) \
          maximalSubstrings (a :: List.replicate S.length b) ⊆
        {List.replicate S.length b, List.replicate (S.length + 1) b} := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨hu2, hu1⟩
      rw [hM2, Finset.mem_image] at hu2
      rcases hu2 with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hlt : k < S.length
      · exfalso
        apply hu1
        rw [hM1]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, rfl⟩)
      · have hk' : k = S.length ∨ k = S.length + 1 := by omega
        rcases hk' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hf_le : fSub a b (List.replicate S.length b) ≤ 1 := by
      rw [fSub]
      calc
        ∑ u ∈ maximalSubstrings (b :: List.replicate S.length b) \
              maximalSubstrings (a :: List.replicate S.length b),
            outDegree (b :: List.replicate S.length b) u
            ≤ ∑ u ∈ ({List.replicate S.length b, List.replicate (S.length + 1) b} :
                  Finset (List α)),
                outDegree (b :: List.replicate S.length b) u :=
              Finset.sum_le_sum_of_subset hsdiff_sub
        _ = outDegree (b :: List.replicate S.length b) (List.replicate S.length b) +
              outDegree (b :: List.replicate S.length b) (List.replicate (S.length + 1) b) := by
              apply Finset.sum_pair
              intro heq
              have := congrArg List.length heq
              simp at this
        _ = 1 := by
              rw [← List.replicate_succ, outDegree_replicate b (by omega), outDegree_self]
    omega
  -- General case: `S ≠ b^{|S|}`, hence `S ∉ M(bS)`.
  have hSnotMbS : S ∉ maximalSubstrings (b :: S) := fun hS ↦
    hSrep (eq_replicate_of_mem_maximal_cons hS)
  let U := (maximalSubstrings (b :: S) \ maximalSubstrings (a :: S)).erase (b :: S)
  have hfSub_eq : fSub a b S = ∑ u ∈ U, outDegree (b :: S) u := by
    rw [fSub]
    by_cases hmem : b :: S ∈ maximalSubstrings (b :: S) \ maximalSubstrings (a :: S)
    · rw [← Finset.sum_erase_add _ _ hmem, outDegree_self, add_zero]
    · dsimp only [U]
      rw [Finset.erase_eq_of_notMem hmem]
  have hU_mem : ∀ u ∈ U, u ≠ b :: S ∧ u ∈ maximalSubstrings (b :: S) ∧
      u ∉ maximalSubstrings (a :: S) := by
    intro u hu
    rcases Finset.mem_erase.mp hu with ⟨hne, hs⟩
    rcases Finset.mem_sdiff.mp hs with ⟨h1, h2⟩
    exact ⟨hne, h1, h2⟩
  -- Every `u ∈ U₂` is of the form `b :: x` with `x ∈ M(S) ∩ M(aS)` and `d_{bS}(u) ≤ d_S(x) ≤
  -- d_{aS}(x)`.
  have hU₂_prop : ∀ u ∈ U, u ∉ maximalSubstrings S →
      u = b :: u.tail ∧ u.tail ∈ maximalSubstrings S ∧ u.tail ∈ maximalSubstrings (a :: S) ∧
        outDegree (b :: S) u ≤ outDegree (a :: S) u.tail := by
    intro u hu hnotS
    have ⟨hne, hubS, _⟩ := hU_mem u hu
    have hu_in_sdiff : u ∈ maximalSubstrings (b :: S) \ maximalSubstrings S :=
      Finset.mem_sdiff.mpr ⟨hubS, hnotS⟩
    have ⟨hueq, htailS, hdeg1⟩ := new_node_tail_mem_and_le hu_in_sdiff
    have htail_neS : u.tail ≠ S := by
      intro heq
      exact hne (by rw [hueq, heq])
    have htail_aS : u.tail ∈ maximalSubstrings (a :: S) := by
      by_contra hnot_aS
      have hnbx := not_mem_maximal_cons_of_del_created hba htail_neS hnot_aS htailS
      rw [← hueq] at hnbx
      exact hnbx hubS
    exact ⟨hueq, htailS, htail_aS, le_trans hdeg1 (outDegree_le_cons u.tail S a)⟩
  -- `subSourceMap a S` maps `U` injectively into `M(aS)`.
  have hmap_mem : ∀ u ∈ U, subSourceMap a S u ∈ maximalSubstrings (a :: S) := by
    intro u hu
    have ⟨_, _, hnotaS⟩ := hU_mem u hu
    unfold subSourceMap
    split_ifs with hS
    · exact (node_created_del hnotaS hS).2.1
    · exact (hU₂_prop u hu hS).2.2.1
  have hmap_inj : Set.InjOn (subSourceMap a S) (↑U : Set (List α)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : u₁ ∈ U := hu₁
    have hu₂' : u₂ ∈ U := hu₂
    have ⟨_, hu₁bS, hu₁naS⟩ := hU_mem u₁ hu₁'
    have ⟨_, hu₂bS, hu₂naS⟩ := hU_mem u₂ hu₂'
    unfold subSourceMap at heq
    split_ifs at heq with h₁ h₂ h₂
    · exact (List.cons.inj heq).2
    · exfalso
      have ⟨hu₂eq, _, _, _⟩ := hU₂_prop u₂ hu₂' h₂
      have hu₂_eq_bau₁ : u₂ = b :: a :: u₁ := by rw [hu₂eq, ← heq]
      rw [hu₂_eq_bau₁] at hu₂bS h₂
      exact injective_bax hu₁naS h₁ h₂ hu₂bS
    · exfalso
      have ⟨hu₁eq, _, _, _⟩ := hU₂_prop u₁ hu₁' h₁
      have hu₁_eq_bau₂ : u₁ = b :: a :: u₂ := by rw [hu₁eq, heq]
      rw [hu₁_eq_bau₂] at hu₁bS h₁
      exact injective_bax hu₂naS h₂ h₁ hu₁bS
    · have ⟨hu₁eq, _, _, _⟩ := hU₂_prop u₁ hu₁' h₁
      have ⟨hu₂eq, _, _, _⟩ := hU₂_prop u₂ hu₂' h₂
      rw [hu₁eq, hu₂eq, heq]
  -- Case A: some `u* ∈ U` (necessarily in `U₁`) has `outDegree (b :: S) u* > outDegree (a :: S)
  -- (subSourceMap a S u*)`.
  by_cases hinc : ∃ u ∈ U, outDegree (a :: S) (subSourceMap a S u) < outDegree (b :: S) u
  · rcases hinc with ⟨u₀, hu₀, hlt₀⟩
    have ⟨_, hu₀bS, hu₀naS⟩ := hU_mem u₀ hu₀
    have hu₀S : u₀ ∈ maximalSubstrings S := by
      by_contra hnotS
      have hle := (hU₂_prop u₀ hu₀ hnotS).2.2.2
      simp only [subSourceMap, hnotS, ↓reduceIte] at hlt₀
      omega
    have hdel₀ := node_created_del hu₀naS hu₀S
    have hdeg_eq₀ : outDegree S u₀ = outDegree (a :: S) (a :: u₀) := hdel₀.2.2
    have hinc₀ : outDegree (b :: S) u₀ = outDegree S u₀ + 1 := by
      simp only [subSourceMap, hu₀S, ↓reduceIte] at hlt₀
      rcases outDegree_cons_eq_or_succ (a := b) (isInfix_of_mem_maximalSubstrings hu₀S) with
        heq | hsucc
      · omega
      · exact hsucc.1
    -- Since `u₀ <+: S` and `u₀ <+: b :: S` and `u₀ ≠ []`, `u₀ = b^k` (`k ≥ 1`), so `S` starts with
    -- `b`.
    have hu₀_ne_nil : u₀ ≠ [] := fun hnil ↦ hu₀naS (hnil ▸ nil_mem_maximalSubstrings (a :: S))
    have hu₀pref_bS : u₀ <+: b :: S := by
      rcases outDegree_cons_eq_or_succ (a := b) (isInfix_of_mem_maximalSubstrings hu₀S) with
        heq | ⟨_, c, huc, _⟩
      · omega
      · rcases huc with ⟨t, ht⟩; exact ⟨c :: t, by simpa [List.append_assoc] using ht⟩
    have hS_starts_b : ∃ S', S = b :: S' := by
      rcases u₀ with _ | ⟨c, xs⟩
      · exact (hu₀_ne_nil rfl).elim
      · have hcb : c = b := by
          rcases hu₀pref_bS with ⟨t, ht⟩; exact (List.cons.inj ht).1
        subst c
        rcases hdel₀.1 with ⟨t, ht⟩
        exact ⟨xs ++ t, by simpa using ht.symm⟩
    -- Therefore `a` and `b` both occur in `a :: S`, so `2 ≤ outDegree (a :: S) []`.
    have hdeg_nil_ge2 : 2 ≤ outDegree (a :: S) [] := by
      rcases hS_starts_b with ⟨S', hS'⟩
      rw [outDegree_nil]
      have hsub : ({a, b} : Finset α) ⊆ (a :: S).toFinset := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hc ⊢
        rcases hc with rfl | rfl
        · exact List.mem_cons_self
        · rw [hS']; simp
      simpa [Finset.card_pair hba.symm] using Finset.card_le_card hsub
    -- Moreover `[] ∉ U.image (subSourceMap a S)`, because `[b] ∉ U₂`:
    -- if `[b] ∈ U` and `[b] ∉ M(S)`, then `[b] <+: S` forces `[b] ∉ RightM(S)`,
    -- so `[b]` has no right-extension `≠ b` and `[b]` is not a suffix of `S`;
    -- yet `[b, b]` cannot occur in `S` unless `[b] ∈ RightM(S)`,
    -- contradicting `|u₀| ≥ 2` or `u₀ = [b] ∈ M(S)`.
    have hnil_not_img : ([] : List α) ∉ U.image (subSourceMap a S) := by
      intro hmem_img
      rcases Finset.mem_image.mp hmem_img with ⟨w, hwU, hwmap⟩
      have hwS : w ∉ maximalSubstrings S := by
        intro hmemS
        simp only [subSourceMap, hmemS, ↓reduceIte] at hwmap
        exact List.cons_ne_nil a w hwmap
      simp only [subSourceMap, hwS, ↓reduceIte] at hwmap
      have ⟨hweq, _, _, _⟩ := hU₂_prop w hwU hwS
      have hw_eq_b : w = [b] := by rw [hweq, hwmap]
      subst w
      -- Now `[b] ∉ M(S)` while `u₀ = b^k` (`k ≥ 1`) is a prefix of `S` and `u₀ ∈ M(S)`.
      rcases u₀ with _ | ⟨c₀, _ | ⟨c₁, u'⟩⟩
      · exact hu₀_ne_nil rfl
      · have hc₀ : c₀ = b := by
          rcases hu₀pref_bS with ⟨t, ht⟩; exact (List.cons.inj ht).1
        subst c₀
        exact hwS hu₀S
      · have hc₀ : c₀ = b := by
          rcases hu₀pref_bS with ⟨t, ht⟩; exact (List.cons.inj ht).1
        have hc₁ : c₁ = b := by
          rcases hu₀pref_bS with ⟨t, ht⟩
          have h1 : (c₁ :: u') ++ t = S := (List.cons.inj ht).2
          rcases hdel₀.1 with ⟨t', ht'⟩
          have h2 : c₁ :: (u' ++ t) = c₀ :: ((c₁ :: u') ++ t') := by
            simpa [List.cons_append] using h1.trans ht'.symm
          exact (List.cons.inj h2).1.trans hc₀
        subst c₀; subst c₁
        have hbbS : [b, b] <:+: S := by
          rcases hdel₀.1 with ⟨t, ht⟩
          exact ⟨[], u' ++ t, by simpa [List.append_assoc] using ht⟩
        have hb_in_S : b ∈ S := by rcases hbbS with ⟨p, s, rfl⟩; simp
        have hbprefS : [b] <+: S := by
          rcases hS_starts_b with ⟨S', hS'⟩; exact ⟨S', hS'.symm⟩
        have hbM_S : [b] ∈ maximalSubstrings S := by
          rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
          refine ⟨⟨hbprefS.isInfix, Or.inl hbprefS⟩, ⟨hbprefS.isInfix, ?_⟩⟩
          rcases isSuffix_or_exists_ne_rightExt hb_in_S with hsuf | ⟨c, hcb, hbc⟩
          · exact Or.inl hsuf
          · right
            have hsub : ({b, c} : Finset α) ⊆ rightExts [b] S := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_rightExts.mpr hbbS
              · exact mem_rightExts.mpr hbc
            simpa [Finset.card_pair hcb.symm] using Finset.card_le_card hsub
        exact hwS hbM_S
    -- Every `u ∈ U \ {u₀}` has `outDegree (b :: S) u ≤ outDegree (a :: S) (subSourceMap a S u)`
    -- by uniqueness of the new branch in Lemma 5 (`new_branches_ins_unique`).
    have hother_le : ∀ u ∈ U.erase u₀,
        outDegree (b :: S) u ≤ outDegree (a :: S) (subSourceMap a S u) := by
      intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hne, huU⟩
      have ⟨_, _, hunaS⟩ := hU_mem u huU
      unfold subSourceMap
      split_ifs with huS
      · have hdel := node_created_del hunaS huS
        rcases outDegree_cons_eq_or_succ (a := b) (isInfix_of_mem_maximalSubstrings huS) with
          heq | hsucc
        · omega
        · exfalso
          exact hne (new_branches_ins_unique (isInfix_of_mem_maximalSubstrings huS)
            (isInfix_of_mem_maximalSubstrings hu₀S) hsucc.1 hinc₀)
      · exact (hU₂_prop u huU huS).2.2.2
    have hsum_le :
        ∑ u ∈ U, outDegree (b :: S) u ≤
          (∑ u ∈ U, outDegree (a :: S) (subSourceMap a S u)) + 1 := by
      rw [← Finset.sum_erase_add _ _ hu₀, ← Finset.sum_erase_add U _ hu₀]
      have hrest := Finset.sum_le_sum hother_le
      have hu₀_bound : outDegree (b :: S) u₀ ≤ outDegree (a :: S) (subSourceMap a S u₀) + 1 := by
        simp only [subSourceMap, hu₀S, ↓reduceIte]
        omega
      omega
    have himg_sum :
        ∑ u ∈ U, outDegree (a :: S) (subSourceMap a S u) =
          ∑ v ∈ U.image (subSourceMap a S), outDegree (a :: S) v :=
      (Finset.sum_image hmap_inj).symm
    have himg_sub : insert ([] : List α) (U.image (subSourceMap a S)) ⊆
        maximalSubstrings (a :: S) := by
      rw [Finset.insert_subset_iff]
      refine ⟨nil_mem_maximalSubstrings (a :: S), ?_⟩
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact hmap_mem u hu
    have htot := Finset.sum_le_sum_of_subset (f := outDegree (a :: S)) himg_sub
    rw [Finset.sum_insert hnil_not_img, ← cdawgSize_eq_sum_outDegree] at htot
    rw [hfSub_eq]
    omega
  -- Case B: for EVERY `u ∈ U`, `outDegree (b :: S) u ≤ outDegree (a :: S) (subSourceMap a S u)`!
  · push Not at hinc
    have hsum_le_img :
        ∑ u ∈ U, outDegree (b :: S) u ≤
          ∑ v ∈ U.image (subSourceMap a S), outDegree (a :: S) v := by
      rw [Finset.sum_image hmap_inj]
      exact Finset.sum_le_sum hinc
    have himg_sub : U.image (subSourceMap a S) ⊆ maximalSubstrings (a :: S) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact hmap_mem u hu
    -- Subcase B1: `[] ∉ U.image (subSourceMap a S)`.
    by_cases hnil_img : ([] : List α) ∈ U.image (subSourceMap a S)
    · -- Subcase B2: `[] ∈ U.image (subSourceMap a S)`, so `[b] ∈ M(bS) \ M(S)`.
      rcases Finset.mem_image.mp hnil_img with ⟨w, hwU, hwmap⟩
      have hw_notS : w ∉ maximalSubstrings S := by
        intro hwS
        simp only [subSourceMap, hwS, ↓reduceIte] at hwmap
        simp at hwmap
      have ⟨hweq, _, _, _⟩ := hU₂_prop w hwU hw_notS
      simp only [subSourceMap, hw_notS, ↓reduceIte] at hwmap
      have hwb : w = [b] := by rw [hweq, hwmap]
      subst w
      have ⟨_, hbMbS, hbMnaS⟩ := hU_mem [b] hwU
      -- Compare `outDegree (b :: S) [b]` with `outDegree (a :: S) []`.
      by_cases hlt_b : outDegree (b :: S) [b] < outDegree (a :: S) []
      · -- Strict drop at `[b] ↦ []`!
        have hstrict :
            ∑ u ∈ U, outDegree (b :: S) u <
              ∑ u ∈ U, outDegree (a :: S) (subSourceMap a S u) := by
          apply Finset.sum_lt_sum hinc
          refine ⟨[b], hwU, ?_⟩
          simpa [subSourceMap, hw_notS] using hlt_b
        rw [Finset.sum_image hmap_inj] at hsum_le_img
        have hle_tot : ∑ v ∈ U.image (subSourceMap a S), outDegree (a :: S) v ≤
            cdawgSize (a :: S) := by
          rw [cdawgSize_eq_sum_outDegree]
          exact Finset.sum_le_sum_of_subset himg_sub
        rw [Finset.sum_image hmap_inj] at hle_tot
        rw [hfSub_eq]
        omega
      · -- `outDegree (b :: S) [b] = outDegree (a :: S) [] = outDegree S []`.
        have hdeg_b_le_S : outDegree (b :: S) [b] ≤ outDegree S [] :=
          (node_created_ins hw_notS hbMbS).2
        have hdeg_S_le_aS : outDegree S [] ≤ outDegree (a :: S) [] :=
          outDegree_le_cons [] S a
        have hdeg_eq1 : outDegree (b :: S) [b] = outDegree S [] := by omega
        have hdeg_eq2 : outDegree S [] = outDegree (a :: S) [] := by omega
        -- Cannot have `3 ≤ outDegree S []` (by Lemma 3).
        have hle2 : outDegree S [] ≤ 2 := by
          by_contra h3
          have hlt := ternary_a_source (by omega) hw_notS hbMbS
          omega
        -- Cannot have `outDegree S [] ≤ 1`: then `outDegree (a :: S) [] ≤ 1`, so `a :: S = a^{n+1}`
        -- (`n ≥ 2`),
        -- so `b ∉ S` and `outDegree (b :: S) [b] = 1` with `[b] ∉ M(bS)`.
        have hSlen2 : 2 ≤ S.length := by
          have h3 := three_le_length_of_three_le_cdawgSize hsize
          simp at h3; omega
        have hge2 : 2 ≤ outDegree S [] := by
          by_contra hlt2
          have hle1_aS : outDegree (a :: S) [] ≤ 1 := by omega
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
            rw [outDegree_nil] at hle1_aS
            omega
          have hSrep' : S = List.replicate S.length a := by
            have h1 := congrArg List.tail hrep
            simpa [List.replicate_succ] using h1
          have hbMbS' := hbMbS
          rw [hSrep', maximalSubstrings_cons_replicate hba (by omega)] at hbMbS'
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hbMbS'
          rcases hbMbS' with heq | ⟨k, _, heq⟩
          · have hlen := congrArg List.length heq
            simp only [List.length_cons, List.length_nil, List.length_replicate] at hlen
            omega
          · rcases k with _ | k'
            · simp at heq
            · rw [List.replicate_succ] at heq
              exact hba (List.cons.inj heq).1.symm
        -- Now `outDegree S [] = 2`, `outDegree (a :: S) [] = 2`, `outDegree (b :: S) [b] = 2`.
        -- Show `[a] ∈ M(aS)`, `1 ≤ outDegree (a :: S) [a]`, and `[a] ∉ U.image (subSourceMap a S)`.
        have h2S : outDegree S [] = 2 := by omega
        have h2b : outDegree (b :: S) [b] = 2 := by omega
        have ⟨hheadS, _⟩ := head_eq_and_not_pair_of_outDegree_eq_two hw_notS h2S h2b
        rcases S with _ | ⟨s₀, sw⟩
        · simp at hheadS
        have hs₀ : s₀ = b := Option.some.inj hheadS
        subst s₀
        -- Both `a` and `b` occur in `b :: sw`.
        have ha_in_S : a ∈ b :: sw := by
          by_contra hna
          have hssub : (b :: sw).toFinset ⊂ (a :: b :: sw).toFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun c hc ↦
              List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hc)),
              fun hEq ↦ ?_⟩
            have ha_in : a ∈ (a :: b :: sw).toFinset := List.mem_toFinset.mpr List.mem_cons_self
            rw [← hEq, List.mem_toFinset] at ha_in
            exact hna ha_in
          have hlt := Finset.card_lt_card hssub
          rw [← outDegree_nil, ← outDegree_nil] at hlt
          omega
        have htoFinset : (b :: sw).toFinset = {a, b} := by
          apply Finset.eq_of_subset_of_card_le
          · intro c hc
            by_contra hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hsub : ({c, a, b} : Finset α) ⊆ (b :: sw).toFinset := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hc
              · exact List.mem_toFinset.mpr ha_in_S
              · exact List.mem_toFinset.mpr List.mem_cons_self
            have hcard3 : ({c, a, b} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]),
                Finset.card_pair hba.symm]
            have h3 : 3 ≤ (b :: sw).toFinset.card := hcard3 ▸ Finset.card_le_card hsub
            rw [outDegree_nil] at h2S
            omega
          · rw [Finset.card_pair hba.symm, ← outDegree_nil, h2S]
        -- Since `[b] <+: b :: sw` and `[b] ∉ M(b :: sw)`, `[b]` is not a suffix of `b :: sw`.
        have hb_not_suf : ¬([b] <:+ b :: sw) := fun hsuf ↦ by
          have hbpref : [b] <+: b :: sw := ⟨sw, rfl⟩
          exact hw_notS (mem_maximalSubstrings.mpr
            ⟨mem_leftMaximal_iff.mpr ⟨hbpref.isInfix, Or.inl hbpref⟩,
              mem_rightMaximal_iff.mpr ⟨hbpref.isInfix, Or.inl hsuf⟩⟩)
        -- Hence the last character of `b :: sw` is `a`, so `[a] <:+ a :: b :: sw`.
        have ha_suf : [a] <:+ a :: b :: sw := by
          let last := (b :: sw).getLast (List.cons_ne_nil b sw)
          have hgl : (b :: sw).dropLast ++ [last] = b :: sw :=
            List.dropLast_append_getLast (List.cons_ne_nil b sw)
          have hlast_mem : last ∈ (b :: sw).toFinset :=
            List.mem_toFinset.mpr (List.getLast_mem (List.cons_ne_nil b sw))
          rw [htoFinset, Finset.mem_insert, Finset.mem_singleton] at hlast_mem
          have hlast_eq : last = a := by
            rcases hlast_mem with h1 | h2
            · exact h1
            · exfalso
              apply hb_not_suf
              exact ⟨(b :: sw).dropLast, by rwa [h2] at hgl⟩
          refine ⟨a :: (b :: sw).dropLast, ?_⟩
          rw [hlast_eq] at hgl
          simpa [List.cons_append] using congrArg (a :: ·) hgl
        have haM_aS : [a] ∈ maximalSubstrings (a :: b :: sw) := by
          have hapref : [a] <+: a :: b :: sw := ⟨b :: sw, rfl⟩
          rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
          exact ⟨⟨hapref.isInfix, Or.inl hapref⟩, ⟨hapref.isInfix, Or.inl ha_suf⟩⟩
        have ha_deg_pos : 1 ≤ outDegree (a :: b :: sw) [a] := by
          rw [outDegree_eq_card_rightExts]
          exact Finset.card_pos.mpr ⟨b, mem_rightExts.mpr ⟨[], sw, rfl⟩⟩
        -- Show `[a] ∉ U.image (subSourceMap a (b :: sw))`!
        have ha_not_img : [a] ∉ U.image (subSourceMap a (b :: sw)) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨v, hvU, hvmap⟩
          have ⟨hvne, hvbS, _⟩ := hU_mem v hvU
          unfold subSourceMap at hvmap
          split_ifs at hvmap with hvS
          · have hv0 : v = [] := (List.cons.inj hvmap).2
            subst v
            exact (hU_mem [] hvU).2.2 (nil_mem_maximalSubstrings _)
          · have ⟨hveq, hvtailS, _, _⟩ := hU₂_prop v hvU hvS
            have hv_eq_ba : v = [b, a] := by rw [hveq, hvmap]
            subst v
            have ha_ne_S : [a] ≠ b :: sw := fun h ↦ hba (List.cons.inj h).1.symm
            have hlt := binary_a_source_of_outDegree_nil_eq_two h2S hw_notS hbMbS
              ⟨[a], hvtailS, by simp, ha_ne_S, hvS, hvbS⟩
            omega
        have hsub' : insert [a] (U.image (subSourceMap a (b :: sw))) ⊆
            maximalSubstrings (a :: b :: sw) :=
          Finset.insert_subset_iff.mpr ⟨haM_aS, himg_sub⟩
        have htot := Finset.sum_le_sum_of_subset (f := outDegree (a :: b :: sw)) hsub'
        rw [Finset.sum_insert ha_not_img, ← cdawgSize_eq_sum_outDegree] at htot
        rw [hfSub_eq]
        omega
    · -- Subcase B1: `[] ∉ U.image (subSourceMap a S)`, losing `outDegree (a :: S) [] ≥ 1`!
      have hnil_pos : 1 ≤ outDegree (a :: S) [] :=
        outDegree_pos_of_ne_self (nil_mem_maximalSubstrings (a :: S)) (List.cons_ne_nil a S).symm
      have hsub' : insert ([] : List α) (U.image (subSourceMap a S)) ⊆
          maximalSubstrings (a :: S) :=
        Finset.insert_subset_iff.mpr ⟨nil_mem_maximalSubstrings (a :: S), himg_sub⟩
      have htot := Finset.sum_le_sum_of_subset (f := outDegree (a :: S)) hsub'
      rw [Finset.sum_insert hnil_img, ← cdawgSize_eq_sum_outDegree] at htot
      rw [hfSub_eq]
      omega

/-- Lemma 11 (`lem:new_branches_sub`, `main.tex:730-732`): for any string `T = a :: S` and
character `b`, `g_Sub(aS, b) ≤ 1`. -/
theorem gSub_le_one (a b : α) (S : List α) : gSub a b S ≤ 1 := by
  by_cases hba : b = a
  · subst b
    rw [gSub]
    have h0 : ∑ y ∈ maximalSubstrings (a :: S) ∩ maximalSubstrings (a :: S),
        (outDegree (a :: S) y - outDegree (a :: S) y) = 0 := by
      apply Finset.sum_eq_zero; intro y _; omega
    omega
  · -- For every `y ∈ M(aS) ∩ M(bS)`, `y <:+: S` (since `y <+: aS ∧ y <+: bS → y = [] <:+: S`),
    -- so `outDegree (b :: S) y - outDegree (a :: S) y ≤ outDegree (b :: S) y - outDegree S y`.
    have hy_in_S : ∀ y ∈ maximalSubstrings (a :: S) ∩ maximalSubstrings (b :: S), y <:+: S := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases isInfix_cons_iff.mp (isInfix_of_mem_maximalSubstrings hy1) with hp1 | hinfS
      · rcases isInfix_cons_iff.mp (isInfix_of_mem_maximalSubstrings hy2) with hp2 | hinfS
        · rcases y with _ | ⟨c, xs⟩
          · exact ⟨[], S, by simp⟩
          · exfalso
            have h1 : c = a := by rcases hp1 with ⟨t, ht⟩; exact (List.cons.inj ht).1
            have h2 : c = b := by rcases hp2 with ⟨t, ht⟩; exact (List.cons.inj ht).1
            exact hba (h2.symm.trans h1)
        · exact hinfS
      · exact hinfS
    have hstep : ∀ y ∈ maximalSubstrings (a :: S) ∩ maximalSubstrings (b :: S),
        outDegree (b :: S) y - outDegree (a :: S) y = 0 ∨
          (outDegree (b :: S) y - outDegree (a :: S) y = 1 ∧
            outDegree (b :: S) y = outDegree S y + 1) := by
      intro y hy
      have hle := outDegree_le_cons y S a
      rcases outDegree_cons_eq_or_succ (a := b) (hy_in_S y hy) with heq | hsucc
      · left; omega
      · by_cases hgt : outDegree (a :: S) y < outDegree (b :: S) y
        · right; omega
        · left; omega
    rw [gSub]
    by_cases hex : ∃ y₀ ∈ maximalSubstrings (a :: S) ∩ maximalSubstrings (b :: S),
        outDegree (b :: S) y₀ - outDegree (a :: S) y₀ = 1
    · rcases hex with ⟨y₀, hy₀, hy₀1⟩
      have hy₀inc : outDegree (b :: S) y₀ = outDegree S y₀ + 1 := by
        rcases hstep y₀ hy₀ with h0 | h1
        · omega
        · exact h1.2
      have hsum :
          ∑ y ∈ maximalSubstrings (a :: S) ∩ maximalSubstrings (b :: S),
            (outDegree (b :: S) y - outDegree (a :: S) y) =
          outDegree (b :: S) y₀ - outDegree (a :: S) y₀ := by
        apply Finset.sum_eq_single y₀
        · intro y hy hyne
          rcases hstep y hy with h0 | h1
          · exact h0
          · exact (hyne (new_branches_ins_unique (hy_in_S y hy) (hy_in_S y₀ hy₀)
              h1.2 hy₀inc)).elim
        · intro hnot; exact (hnot hy₀).elim
      rw [hsum, hy₀1]
    · push Not at hex
      have hzero :
          ∑ y ∈ maximalSubstrings (a :: S) ∩ maximalSubstrings (b :: S),
            (outDegree (b :: S) y - outDegree (a :: S) y) = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        rcases hstep y hy with h0 | h1
        · exact h0
        · exact (hex y hy h1.1).elim
      omega

/-- Pointwise Theorem 5 (Section 5.1, `main.tex:738-740`): for any string `T = a :: S` with
`e(aS) ≥ 3` and any `b ≠ a`, `e(bS) - e(aS) ≤ e(aS)`. -/
theorem cdawgSize_sub_le {a b : α} {S : List α} (hba : b ≠ a)
    (hsize : 3 ≤ cdawgSize (a :: S)) :
    (cdawgSize (b :: S) : ℤ) - (cdawgSize (a :: S) : ℤ) ≤ (cdawgSize (a :: S) : ℤ) := by
  have hdiff := cdawgSize_sub_le_fSub_add_gSub a b S
  have hf := fSub_le_cdawgSize_sub_one hba hsize
  have hg := gSub_le_one a b S
  omega

/-- Theorem 5 (Section 5.1, `main.tex:738-740`): for any `n` and `e ≥ 3`,
`AS_LeftSub(e, n) ≤ e` (in particular for `n ≥ 4` and `e ≥ 3`). -/
theorem asLeftSub_le [Fintype α] {n e : ℕ} (he : 3 ≤ e) :
    asLeftSub α n e ≤ ((e : ℤ) : WithBot ℤ) := by
  rw [asLeftSub_le_iff]
  intro a S _ hTsize b hba
  rw [← hTsize]
  exact cdawgSize_sub_le hba (hTsize.symm ▸ he)

end Substitution

end Papers.arxiv_2303_01726
