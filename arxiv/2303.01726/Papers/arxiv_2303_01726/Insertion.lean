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
import Mathlib.Data.Fintype.Fin

/-!
# Sensitivity of CDAWGs with Left-End Insertions (Section 3.1)

This module formalizes Section 3.1 of Fujimaru, Nakashima, and Inenaga,
*Tight bounds for the sensitivity of CDAWGs with left-end edits* (`arXiv:2303.01726`).

## Main definitions

- `fIns`: total out-degrees $\mathsf{f}_{\mathrm{Ins}}(T, a)$ of new nodes in $\mathsf{CDAWG}(aT)$.
- `gIns`: total number $\mathsf{g}_{\mathrm{Ins}}(T, a)$ of new branches from existing nodes in
  $\mathsf{CDAWG}(aT)$.

## Main results

- `node_created_ins` (Lemma 1, `lem:node_created`): every new node $ax \in \mathsf{M}(aT) \setminus
  \mathsf{M}(T)$ satisfies $x \in \mathsf{M}(T)$ and $\mathsf{d}_{aT}(ax) \le \mathsf{d}_T(x)$.
- `binary_a_source` (Lemma 2, `lemma:binary_a_source`): binary alphabet credit
  $\mathsf{d}_{aT}(a) < \mathsf{d}_T(\varepsilon)$.
- `ternary_a_source` (Lemma 3, `lemma:ternary_a_source`, repaired with effective alphabet size
  $\mathsf{d}_T(\varepsilon) \ge 3$) and `ternary_a_source_counterexample`.
- `fIns_le_cdawgSize_sub_one` (Lemma 4, `lemmma:new_nodes`):
  $\mathsf{f}_{\mathrm{Ins}}(T, a) \le \mathsf{e}(T) - 1$ for $\mathsf{e}(T) \ge 3$.
- `new_branches_ins` and `gIns_le_one` (Lemma 5, `lemma:new_branches`):
  $\mathsf{g}_{\mathrm{Ins}}(T, a) \le 1$.
- `reduce_one_edge` and `reduce_one_edge_of_two_le_outDegree` (Lemma 6, `lemma:reduce_one_edge`,
  repaired with $x \neq T$ / non-unary $T$) and `reduce_one_edge_counterexample`.
- `cdawgSize_cons_sub_le` and `asLeftIns_le` (Theorem 1, `main.tex:467-469`):
  for $n \ge 3$ and $\mathsf{e} \ge 3$, $\mathsf{AS}_{\mathrm{LeftIns}}(\mathsf{e}, n) \le
  \mathsf{e} - 1$.
-/

public section

namespace Papers.arxiv_2303_01726

section Insertion

variable {α : Type*} [DecidableEq α]

/-- Total out-degrees `f_Ins(T, a)` of new nodes in `CDAWG(aT)`. -/
def fIns (T : List α) (a : α) : ℕ :=
  ∑ u ∈ maximalSubstrings (a :: T) \ maximalSubstrings T, outDegree (a :: T) u

/-- Total number `g_Ins(T, a)` of new outgoing edges from nodes existing in both `CDAWG(T)`
and `CDAWG(aT)`. -/
def gIns (T : List α) (a : α) : ℕ :=
  ∑ y ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
    (outDegree (a :: T) y - outDegree T y)

/-- `e(aT) - e(T) ≤ f_Ins(T, a) + g_Ins(T, a)`. -/
theorem cdawgSize_cons_sub_le_fIns_add_gIns (T : List α) (a : α) :
    (cdawgSize (a :: T) : ℤ) - (cdawgSize T : ℤ) ≤ (fIns T a : ℤ) + (gIns T a : ℤ) :=
  cdawgSize_diff_le_new_add_existing T (a :: T)

/-- Lemma 1 (`lem:node_created`, prefix part): if `a :: x ∈ M(aT) \ M(T)`, then `a :: x <+: aT`
and `x <+: T`. -/
theorem prefix_of_node_created_ins {a : α} {x T : List α}
    (hnot : a :: x ∉ maximalSubstrings T) (hmem : a :: x ∈ maximalSubstrings (a :: T)) :
    a :: x <+: a :: T ∧ x <+: T := by
  have hp : a :: x <+: a :: T := isPrefix_of_mem_maximal_cons_not_mem hmem hnot
  refine ⟨hp, ?_⟩
  rcases hp with ⟨s, hs⟩
  exact ⟨s, (List.cons.inj hs).2⟩

/-- Lemma 1 (`lem:node_created`, `main.tex:270-275`): if `a :: x ∉ M(T)` and
`a :: x ∈ M(aT)`, then `x ∈ M(T)` and `d_{aT}(a :: x) ≤ d_T(x)`. -/
theorem node_created_ins {a : α} {x T : List α}
    (hnot : a :: x ∉ maximalSubstrings T) (hmem : a :: x ∈ maximalSubstrings (a :: T)) :
    x ∈ maximalSubstrings T ∧ outDegree (a :: T) (a :: x) ≤ outDegree T x := by
  have ⟨_, hxpref⟩ := prefix_of_node_created_ins hnot hmem
  have hsub : rightExts (a :: x) (a :: T) ⊆ rightExts x T := rightExts_cons_subset a x T
  have hdeg : outDegree (a :: T) (a :: x) ≤ outDegree T x := by
    rw [outDegree_eq_card_rightExts, outDegree_eq_card_rightExts]
    exact Finset.card_le_card hsub
  refine ⟨?_, hdeg⟩
  rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
  refine ⟨⟨hxpref.isInfix, Or.inl hxpref⟩, ⟨hxpref.isInfix, ?_⟩⟩
  rcases (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hmem).2).2 with hsuf | htwo
  · exact Or.inl (isSuffix_of_cons_isSuffix_cons hsuf)
  · exact Or.inr (le_trans htwo (Finset.card_le_card hsub))

/-- Helper: if `[a] ∉ M(T)` and `outDegree (a :: T) [a] = 2` while `outDegree T [] = 2`,
then `T` starts with `a` and `[a, a]` is not a substring of `T`. -/
theorem head_eq_and_not_pair_of_outDegree_eq_two {a : α} {T : List α}
    (hnot : [a] ∉ maximalSubstrings T) (hdegT : outDegree T [] = 2)
    (hdega : outDegree (a :: T) [a] = 2) :
    T.head? = some a ∧ ¬([a, a] <:+: T) := by
  have hsub : rightExts [a] (a :: T) ⊆ rightExts [] T := rightExts_cons_subset a [] T
  have hcardEq : (rightExts [a] (a :: T)).card = (rightExts [] T).card := by
    rw [← outDegree_eq_card_rightExts, ← outDegree_eq_card_rightExts, hdega, hdegT]
  have hEq : rightExts [a] (a :: T) = rightExts [] T :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardEq.symm)
  have hTne : T ≠ [] := by
    intro hnil; subst hnil; rw [outDegree_nil] at hdegT; simp at hdegT
  rcases T with _ | ⟨t₀, tw⟩
  · exact (hTne rfl).elim
  have ha_mem_right : a ∈ rightExts [a] (a :: t₀ :: tw) := by
    -- Wait: check if `a ∈ rightExts [] (t₀ :: tw)`!
    -- If `a ∉ t₀ :: tw`, then `[a]` only has 1 right extension in `a :: t₀ :: tw` (namely `t₀`).
    by_contra hna
    have hsub1 : rightExts [a] (a :: t₀ :: tw) ⊆ {t₀} := by
      intro c hc
      simp only [Finset.mem_singleton]
      rcases isInfix_cons_iff.mp (mem_rightExts.mp hc) with hpref | hinf
      · rcases hpref with ⟨s, hs⟩
        exact (by simpa using hs : c = t₀ ∧ s = tw).1
      · exfalso
        have haT : a ∈ rightExts [] (t₀ :: tw) := by
          rw [mem_rightExts]
          rcases hinf with ⟨p, s, hT⟩
          exact ⟨p, c :: s, by simpa [List.append_assoc] using hT⟩
        exact hna (hEq.symm ▸ haT)
    have hle1 : (rightExts [a] (a :: t₀ :: tw)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub1
    rw [outDegree_eq_card_rightExts] at hdega
    omega
  have haa1 : [a, a] <:+: a :: t₀ :: tw := mem_rightExts.mp ha_mem_right
  have ht₀ : t₀ = a := by
    by_contra hne
    have haaT : [a, a] <:+: t₀ :: tw := by
      rcases isInfix_cons_iff.mp haa1 with hpref | hinf
      · rcases hpref with ⟨s, hs⟩
        exact (hne (by simpa using hs : a = t₀ ∧ s = tw).1.symm).elim
      · exact hinf
    exact hnot (mem_maximalSubstrings_singleton_of_pair haaT (by simp [hne]))
  subst t₀
  refine ⟨rfl, ?_⟩
  intro haaT
  have h1 : [a] <+: a :: tw := ⟨tw, rfl⟩
  have hnotR : [a] ∉ rightMaximal (a :: tw) := fun hR ↦
    hnot (mem_maximalSubstrings.mpr ⟨mem_leftMaximal_iff.mpr ⟨h1.isInfix, Or.inl h1⟩, hR⟩)
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ rightExts [a] (a :: a :: tw), b ≠ a := by
    rw [outDegree_eq_card_rightExts] at hdega
    obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (rightExts [a] (a :: a :: tw)).card)
    by_cases h1 : c₁ = a
    · exact ⟨c₂, hc₂, by rwa [h1] at hcne |> Ne.symm⟩
    · exact ⟨c₁, hc₁, h1⟩
  have habT : [a, b] <:+: a :: tw := by
    rcases isInfix_cons_iff.mp (mem_rightExts.mp hb) with hpref | hinf
    · rcases hpref with ⟨s, hs⟩
      exact (hba (by simpa using hs : b = a ∧ s = tw).1).elim
    · exact hinf
  have htwo : 2 ≤ (rightExts [a] (a :: tw)).card := by
    have hsub2 : ({a, b} : Finset α) ⊆ rightExts [a] (a :: tw) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact mem_rightExts.mpr haaT
      · exact mem_rightExts.mpr habT
    simpa [Finset.card_pair hba.symm] using Finset.card_le_card hsub2
  exact hnotR (mem_rightMaximal_iff.mpr ⟨h1.isInfix, Or.inr htwo⟩)

/-- Effective-alphabet form of Lemma 2 (`lemma:binary_a_source`): if `T` contains exactly two
distinct characters (`d_T(ε) = 2`), `a ∉ M(T)`, `a ∈ M(aT)`, and there is a new internal node
`ax ∈ M(aT) \ M(T)` with `x ∈ M(T) \ {ε, T}`, then `d_{aT}(a) < d_T(ε)`. -/
theorem binary_a_source_of_outDegree_nil_eq_two {a : α} {T : List α}
    (hdegT : outDegree T [] = 2)
    (h1 : [a] ∉ maximalSubstrings T) (h2 : [a] ∈ maximalSubstrings (a :: T))
    (h3 : ∃ x ∈ maximalSubstrings T, x ≠ [] ∧ x ≠ T ∧
      a :: x ∉ maximalSubstrings T ∧ a :: x ∈ maximalSubstrings (a :: T)) :
    outDegree (a :: T) [a] < outDegree T [] := by
  have hle : outDegree (a :: T) [a] ≤ outDegree T [] :=
    (node_created_ins h1 h2).2
  by_contra hlt
  have hdega : outDegree (a :: T) [a] = 2 := by omega
  have ⟨hhead, hnopair⟩ := head_eq_and_not_pair_of_outDegree_eq_two h1 hdegT hdega
  rcases h3 with ⟨x, _, hxne0, hxneT, haxnot, haxmem⟩
  have ⟨haxpref, hxpref⟩ := prefix_of_node_created_ins haxnot haxmem
  rcases T with _ | ⟨t₀, tw⟩
  · simp at hhead
  have ht₀ : t₀ = a := Option.some.inj hhead
  subst t₀
  rcases x with _ | ⟨x₀, xs⟩
  · exact hxne0 rfl
  have hx₀ : x₀ = a := by
    rcases hxpref with ⟨s, hs⟩
    exact (List.cons.inj hs).1
  subst x₀
  -- `a :: a :: xs` is a prefix of `a :: a :: tw` and cannot occur in `a :: tw`
  -- since `[a, a] ∉ Substr(a :: tw)`.
  have hnotinT : ¬((a :: a :: xs) <:+: a :: tw) := by
    intro hinf
    apply hnopair
    rcases hinf with ⟨p, s, hT⟩
    exact ⟨p, xs ++ s, by simpa [List.append_assoc] using hT⟩
  have hR := (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp haxmem).2).2
  rcases hR with hsuf | htwo
  · rcases hsuf with ⟨p, hp⟩
    rcases p with _ | ⟨p₀, p'⟩
    · exact hxneT (congrArg (a :: ·) (by simpa using hp : xs = tw))
    · exact hnotinT ⟨p', [], by simpa using (List.cons.inj (by simpa using hp)).2⟩
  · -- At most one character follows `a :: a :: xs` in `a :: a :: tw` (only at index 0).
    rcases haxpref with ⟨s, hs⟩
    rcases s with _ | ⟨c₀, s'⟩
    · exact hxneT (congrArg (a :: ·) (by simpa using hs : xs = tw))
    · have hsub : rightExts (a :: a :: xs) (a :: a :: tw) ⊆ {c₀} := by
        intro c hc
        simp only [Finset.mem_singleton]
        rcases isInfix_cons_iff.mp (mem_rightExts.mp hc) with hprefc | hinfc
        · rcases hprefc with ⟨s₁, hs₁⟩
          have heq : (a :: a :: xs) ++ (c :: s₁) = (a :: a :: xs) ++ (c₀ :: s') := by
            simpa [List.append_assoc] using hs₁.trans hs.symm
          exact (List.cons.inj (List.append_cancel_left heq)).1
        · exfalso
          apply hnotinT
          rcases hinfc with ⟨p, s₁, hT⟩
          exact ⟨p, c :: s₁, by simpa [List.append_assoc] using hT⟩
      have hle1 : (rightExts (a :: a :: xs) (a :: a :: tw)).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      omega

/-- Lemma 2 (`lemma:binary_a_source`, `main.tex:305-315`): over a binary alphabet `|α| = 2`,
if `a ∉ M(T)`, `a ∈ M(aT)`, and there exists `x ∈ M(T) \ {ε, T}` with `ax ∈ M(aT) \ M(T)`,
then `d_{aT}(a) < d_T(ε)`. -/
theorem binary_a_source [Fintype α] (hσ : Fintype.card α = 2) {a : α} {T : List α}
    (h1 : [a] ∉ maximalSubstrings T) (h2 : [a] ∈ maximalSubstrings (a :: T))
    (h3 : ∃ x ∈ maximalSubstrings T, x ≠ [] ∧ x ≠ T ∧
      a :: x ∉ maximalSubstrings T ∧ a :: x ∈ maximalSubstrings (a :: T)) :
    outDegree (a :: T) [a] < outDegree T [] := by
  have hdegle : outDegree T [] ≤ 2 := by
    rw [outDegree_nil]
    calc
      T.toFinset.card ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by simpa using hσ
  have hdegge : 2 ≤ outDegree T [] := by
    by_contra hlt
    rw [outDegree_nil] at hlt
    rcases T with _ | ⟨t₀, tw⟩
    · rcases h3 with ⟨x, hx, hx0, hxT, _, _⟩
      exact hx0 (List.eq_nil_of_length_eq_zero
        (by simpa using (isInfix_of_mem_maximalSubstrings hx).length_le))
    · have hrep : t₀ :: tw = List.replicate (t₀ :: tw).length t₀ := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun c hc ↦ ?_⟩
        by_contra hne
        have hsub : ({c, t₀} : Finset α) ⊆ (t₀ :: tw).toFinset := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hy ⊢
          rcases hy with rfl | rfl
          · exact hc
          · exact List.mem_cons_self
        have h2' : 2 ≤ (t₀ :: tw).toFinset.card := by
          simpa [Finset.card_pair hne] using Finset.card_le_card hsub
        omega
      by_cases hta : t₀ = a
      · subst hta
        apply h1
        rw [hrep, maximalSubstrings_replicate]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by simp), rfl⟩
      · rcases h3 with ⟨x, hxM, hx0, hxT, _, haxM⟩
        rw [hrep] at hxM haxM hxT
        have haxM' := haxM
        rw [maximalSubstrings_cons_replicate (Ne.symm hta) (by simp)] at haxM'
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at haxM'
        rcases haxM' with heq | ⟨k, _, heq⟩
        · exact hxT (List.cons.inj heq).2
        · rcases k with _ | k'
          · simp at heq
          · rw [List.replicate_succ] at heq
            exact hta (List.cons.inj heq).1
  exact binary_a_source_of_outDegree_nil_eq_two (by omega) h1 h2 h3

/-- Lemma 3 (`lemma:ternary_a_source`, `main.tex:356-360`, repaired with effective alphabet size
`3 ≤ d_T(ε)` matching `main.tex:365`): if `T` contains at least three distinct characters,
`a ∉ M(T)`, and `a ∈ M(aT)`, then `d_{aT}(a) < d_T(ε)`. -/
theorem ternary_a_source {a : α} {T : List α} (hσ : 3 ≤ outDegree T [])
    (h1 : [a] ∉ maximalSubstrings T) (h2 : [a] ∈ maximalSubstrings (a :: T)) :
    outDegree (a :: T) [a] < outDegree T [] := by
  have hle : outDegree (a :: T) [a] ≤ outDegree T [] := (node_created_ins h1 h2).2
  by_cases haT : a ∈ T
  · have hainf : [a] <:+: T := by
      obtain ⟨p, s, rfl⟩ := List.append_of_mem haT
      exact ⟨p, s, by simp⟩
    have hnotLR : [a] ∉ leftMaximal T ∨ [a] ∉ rightMaximal T := by
      by_contra hboth
      push Not at hboth
      exact h1 (mem_maximalSubstrings.mpr hboth)
    rcases hnotLR with hnotL | hnotR
    · -- `[a] ∉ LeftM(T)` implies `T` does not start with `a` and `[a, a] ∉ Substr(T)`,
      -- hence `[a, a] ∉ Substr(aT)`, so `a ∉ rightExts [a] (a :: T)` while `a ∈ rightExts [] T`.
      have hnotpref : ¬([a] <+: T) := fun hp ↦
        hnotL (mem_leftMaximal_iff.mpr ⟨hainf, Or.inl hp⟩)
      have hhead : T.head? ≠ some a := by
        intro h
        rcases T with _ | ⟨t₀, tw⟩
        · simp at h
        · have ht₀ : t₀ = a := Option.some.inj h
          subst t₀
          exact hnotpref ⟨tw, rfl⟩
      have hnopairT : ¬([a, a] <:+: T) := fun haa ↦
        h1 (mem_maximalSubstrings_singleton_of_pair haa hhead)
      have hnopair : ¬([a, a] <:+: a :: T) := by
        intro haa
        rcases isInfix_cons_iff.mp haa with hpref | hinf
        · rcases hpref with ⟨s, hs⟩
          exact hnotpref ⟨s, (List.cons.inj hs).2⟩
        · exact hnopairT hinf
      have hssub : rightExts [a] (a :: T) ⊂ rightExts [] T := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨rightExts_cons_subset a [] T, ?_⟩
        intro hEq
        have ha_in : a ∈ rightExts [] T := mem_rightExts.mpr (by simpa using hainf)
        rw [← hEq, mem_rightExts] at ha_in
        exact hnopair ha_in
      rw [outDegree_eq_card_rightExts, outDegree_eq_card_rightExts]
      exact Finset.card_lt_card hssub
    · -- `[a] ∉ RightM(T)` implies `|rightExts [a] T| ≤ 1`,
      -- so `|rightExts [a] (a :: T)| ≤ 2 < d_T(ε)`.
      have hle1 : (rightExts [a] T).card ≤ 1 := by
        by_contra hgt
        exact hnotR (mem_rightMaximal_iff.mpr ⟨hainf, Or.inr (by omega)⟩)
      rcases T with _ | ⟨t₀, tw⟩
      · simp at haT
      have hsub : rightExts [a] (a :: t₀ :: tw) ⊆ insert t₀ (rightExts [a] (t₀ :: tw)) := by
        intro c hc
        rw [Finset.mem_insert, mem_rightExts]
        rcases isInfix_cons_iff.mp (mem_rightExts.mp hc) with hpref | hinf
        · left
          rcases hpref with ⟨s, hs⟩
          exact (by simpa using hs : c = t₀ ∧ s = tw).1
        · exact Or.inr hinf
      have hle2 : outDegree (a :: t₀ :: tw) [a] ≤ 2 := by
        rw [outDegree_eq_card_rightExts]
        calc
          (rightExts [a] (a :: t₀ :: tw)).card
              ≤ (insert t₀ (rightExts [a] (t₀ :: tw))).card := Finset.card_le_card hsub
          _ ≤ (rightExts [a] (t₀ :: tw)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 := by omega
      omega
  · -- If `a ∉ T`, then `outDegree (a :: T) [a] ≤ 1 < 3 ≤ outDegree T []`.
    rcases T with _ | ⟨t₀, tw⟩
    · rw [outDegree_nil] at hσ; simp at hσ
    · have hsub : rightExts [a] (a :: t₀ :: tw) ⊆ {t₀} := by
        intro c hc
        simp only [Finset.mem_singleton]
        rcases isInfix_cons_iff.mp (mem_rightExts.mp hc) with hpref | hinf
        · rcases hpref with ⟨s, hs⟩
          exact (by simpa using hs : c = t₀ ∧ s = tw).1
        · exfalso
          rcases hinf with ⟨p, s, hT⟩
          exact haT (by rw [← hT]; simp)
      have hle1 : outDegree (a :: t₀ :: tw) [a] ≤ 1 := by
        rw [outDegree_eq_card_rightExts]
        simpa using Finset.card_le_card hsub
      omega

/-- Counterexample to the literal ambient-alphabet reading of Lemma 3 (`lemma:ternary_a_source`,
`main.tex:356-360`): over `α = Fin 3` (`|α| = 3 ≥ 3`), the string `T = [0, 1, 1]` has `|T| = 3`,
`e(T) = 3`, `[0] ∉ M(T)`, `[0] ∈ M(0 :: T)`, yet `d_{0 :: T}([0]) = 2 = d_T([])`, violating
`d_{0 :: T}([0]) < d_T([])`. -/
theorem ternary_a_source_counterexample :
    Fintype.card (Fin 3) = 3 ∧
      ([0, 1, 1] : List (Fin 3)).length = 3 ∧
      cdawgSize ([0, 1, 1] : List (Fin 3)) = 3 ∧
      ([0] : List (Fin 3)) ∉ maximalSubstrings ([0, 1, 1] : List (Fin 3)) ∧
      ([0] : List (Fin 3)) ∈ maximalSubstrings ((0 : Fin 3) :: [0, 1, 1]) ∧
      outDegree ((0 : Fin 3) :: [0, 1, 1]) [0] = 2 ∧
      outDegree ([0, 1, 1] : List (Fin 3)) [] = 2 ∧
      ¬(outDegree ((0 : Fin 3) :: [0, 1, 1]) [0] < outDegree ([0, 1, 1] : List (Fin 3)) []) := by
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hsize : cdawgSize ([0, 1, 1] : List (Fin 3)) = 3 := by
    simpa using cdawgSize_cons_replicate (a := (0 : Fin 3)) (b := (1 : Fin 3)) (by decide)
      (m := 2) (by omega)
  have hnotM : ([0] : List (Fin 3)) ∉ maximalSubstrings ([0, 1, 1] : List (Fin 3)) := by
    have hM := maximalSubstrings_cons_replicate (a := (0 : Fin 3)) (b := (1 : Fin 3))
      (by decide) (m := 2) (by omega)
    change ([0] : List (Fin 3)) ∉ maximalSubstrings ((0 : Fin 3) :: List.replicate 2 (1 : Fin 3))
    rw [hM]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
    refine ⟨by decide, fun k hk heq ↦ ?_⟩
    have hlen : k = 1 := by
      have h := congrArg List.length heq
      simpa only [List.length_replicate, List.length_singleton] using h
    subst k
    exact (by decide : (1 : Fin 3) ≠ 0) (List.cons.inj heq).1
  have hM2 : ([0] : List (Fin 3)) ∈ maximalSubstrings ((0 : Fin 3) :: [0, 1, 1]) := by
    rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
    have hpref : ([0] : List (Fin 3)) <+: [0, 0, 1, 1] := ⟨[0, 1, 1], rfl⟩
    refine ⟨⟨hpref.isInfix, Or.inl hpref⟩, ⟨hpref.isInfix, Or.inr ?_⟩⟩
    have hsub : ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) ⊆
        rightExts [0] [0, 0, 1, 1] := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact mem_rightExts.mpr ⟨[], [1, 1], rfl⟩
      · exact mem_rightExts.mpr ⟨[0], [1], rfl⟩
    simpa [Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)] using Finset.card_le_card hsub
  have hd1 : outDegree ([0, 1, 1] : List (Fin 3)) [] = 2 := by
    rw [outDegree_nil]
    have hto : ([0, 1, 1] : List (Fin 3)).toFinset = {0, 1} := by
      ext c; simp [Finset.mem_insert, Finset.mem_singleton]
    rw [hto, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
  have hd2 : outDegree ((0 : Fin 3) :: [0, 1, 1]) [0] = 2 := by
    rw [outDegree_eq_card_rightExts]
    have heq : rightExts ([0] : List (Fin 3)) [0, 0, 1, 1] = {0, 1} := by
      ext c
      simp only [mem_rightExts, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨p, s, hT⟩
        have hc : c ∈ ([0, 0, 1, 1] : List (Fin 3)) := by rw [← hT]; simp
        simpa using hc
      · rintro (rfl | rfl)
        · exact ⟨[], [1, 1], rfl⟩
        · exact ⟨[0], [1], rfl⟩
    rw [heq, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
  refine ⟨hcard, rfl, hsize, hnotM, hM2, hd2, hd1, by omega⟩

/-- Helper: every new node `u ∈ M(aT) \ M(T)` is of the form `a :: u.tail` with `u.tail ∈ M(T)`
and `d_{aT}(u) ≤ d_T(u.tail)`. -/
theorem new_node_tail_mem_and_le {a : α} {u T : List α}
    (hu : u ∈ maximalSubstrings (a :: T) \ maximalSubstrings T) :
    u = a :: u.tail ∧ u.tail ∈ maximalSubstrings T ∧ outDegree (a :: T) u ≤ outDegree T u.tail := by
  rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
  have hpref : u <+: a :: T := isPrefix_of_mem_maximal_cons_not_mem hu1 hu2
  rcases u with _ | ⟨c, xs⟩
  · exact (hu2 (nil_mem_maximalSubstrings T)).elim
  · have hca : c = a := by
      rcases hpref with ⟨s, hs⟩
      exact (List.cons.inj hs).1
    subst hca
    have ⟨hxM, hdeg⟩ := node_created_ins hu2 hu1
    exact ⟨rfl, hxM, hdeg⟩

/-- The preimage set `{ x ∈ M(T) | a :: x ∈ M(aT) \ M(T) }` under `x ↦ a :: x`. -/
private def insSourceNodes (T : List α) (a : α) : Finset (List α) :=
  (maximalSubstrings (a :: T) \ maximalSubstrings T).image List.tail

private theorem insSourceNodes_subset (T : List α) (a : α) :
    insSourceNodes T a ⊆ maximalSubstrings T := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  exact (new_node_tail_mem_and_le hu).2.1

private theorem mem_insSourceNodes_iff {T : List α} {a : α} {x : List α} :
    x ∈ insSourceNodes T a ↔ a :: x ∈ maximalSubstrings (a :: T) \ maximalSubstrings T := by
  simp only [insSourceNodes, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [← (new_node_tail_mem_and_le hu).1]
  · intro h
    exact ⟨a :: x, h, rfl⟩

private theorem fIns_eq_sum_insSourceNodes (T : List α) (a : α) :
    fIns T a = ∑ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x) := by
  rw [fIns, insSourceNodes, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [← (new_node_tail_mem_and_le hu).1]
  · intro u₁ hu₁ u₂ hu₂ htail
    rw [(new_node_tail_mem_and_le hu₁).1, (new_node_tail_mem_and_le hu₂).1, htail]

/-- Injectivity bound for `fIns`: `f_Ins(T, a) ≤ e(T)` always. -/
theorem fIns_le_cdawgSize (T : List α) (a : α) : fIns T a ≤ cdawgSize T := by
  rw [fIns_eq_sum_insSourceNodes, cdawgSize_eq_sum_outDegree]
  calc
    ∑ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x)
        ≤ ∑ x ∈ insSourceNodes T a, outDegree T x := by
            apply Finset.sum_le_sum
            intro x hx
            rcases Finset.mem_sdiff.mp (mem_insSourceNodes_iff.mp hx) with ⟨h1, h2⟩
            exact (node_created_ins h2 h1).2
    _ ≤ ∑ x ∈ maximalSubstrings T, outDegree T x :=
          Finset.sum_le_sum_of_subset (insSourceNodes_subset T a)

omit [DecidableEq α] in
private theorem sum_le_sub_of_missed {s t : Finset (List α)} {f : List α → ℕ}
    (hsub : s ⊆ t) {x₀ : List α} (hx₀t : x₀ ∈ t) (hx₀ns : x₀ ∉ s) :
    (∑ x ∈ s, f x) + f x₀ ≤ ∑ x ∈ t, f x := by
  classical
  have hsub' : insert x₀ s ⊆ t := Finset.insert_subset_iff.mpr ⟨hx₀t, hsub⟩
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub'
  rw [Finset.sum_insert hx₀ns, Nat.add_comm] at hle
  exact hle

omit [DecidableEq α] in
private theorem sum_lt_of_strict {s : Finset (List α)} {f g : List α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) {x₀ : List α} (hx₀ : x₀ ∈ s) (hlt : f x₀ < g x₀) :
    (∑ x ∈ s, f x) + 1 ≤ ∑ x ∈ s, g x := by
  have h1 : (∑ x ∈ s, f x) < ∑ x ∈ s, g x :=
    Finset.sum_lt_sum hle ⟨x₀, hx₀, hlt⟩
  omega

/-- Lemma 4 (`lemmma:new_nodes`, `main.tex:388-392`): for any string `T` with `e(T) ≥ 3`,
`f_Ins(T, a) ≤ e(T) - 1`. -/
theorem fIns_le_cdawgSize_sub_one {T : List α} (hsize : 3 ≤ cdawgSize T) (a : α) :
    fIns T a ≤ cdawgSize T - 1 := by
  suffices h : fIns T a + 1 ≤ cdawgSize T by omega
  have hTne : T ≠ [] := by
    intro hnil; subst hnil; rw [cdawgSize_nil] at hsize; omega
  have hnil_pos : 1 ≤ outDegree T [] := by
    have h := outDegree_pos_of_ne_self (nil_mem_maximalSubstrings T) hTne.symm
    omega
  rw [fIns_eq_sum_insSourceNodes, cdawgSize_eq_sum_outDegree]
  by_cases hnil_in : ([] : List α) ∈ insSourceNodes T a
  · -- `[a] ∈ M(aT) \ M(T)`
    have h12 := Finset.mem_sdiff.mp (mem_insSourceNodes_iff.mp hnil_in)
    have h2 : [a] ∈ maximalSubstrings (a :: T) := h12.1
    have h1 : [a] ∉ maximalSubstrings T := h12.2
    have hle_all : ∀ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x) ≤ outDegree T x := by
      intro x hx
      rcases Finset.mem_sdiff.mp (mem_insSourceNodes_iff.mp hx) with ⟨hm, hnm⟩
      exact (node_created_ins hnm hm).2
    by_cases h3 : 3 ≤ outDegree T []
    · have hlt := ternary_a_source h3 h1 h2
      exact le_trans (sum_lt_of_strict hle_all hnil_in hlt)
        (Finset.sum_le_sum_of_subset (insSourceNodes_subset T a))
    · by_cases h2deg : outDegree T [] = 2
      · by_cases hex : ∃ x ∈ insSourceNodes T a, x ≠ [] ∧ x ≠ T
        · rcases hex with ⟨x, hxS, hx0, hxT⟩
          rcases Finset.mem_sdiff.mp (mem_insSourceNodes_iff.mp hxS) with ⟨haxM, haxnM⟩
          have hlt := binary_a_source_of_outDegree_nil_eq_two h2deg h1 h2
            ⟨x, insSourceNodes_subset T a hxS, hx0, hxT, haxnM, haxM⟩
          exact le_trans (sum_lt_of_strict hle_all hnil_in hlt)
            (Finset.sum_le_sum_of_subset (insSourceNodes_subset T a))
        · -- Every `x ∈ insSourceNodes T a` is `[]` or `T`, so `fIns T a ≤ outDegree T [] = 2 < 3`.
          have hsub : insSourceNodes T a ⊆ {[], T} := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne
            push Not at hne
            exact hex ⟨x, hx, hne.1, hne.2⟩
          have hf_le : ∑ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x) ≤ 2 := by
            calc
              ∑ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x)
                  ≤ ∑ x ∈ insSourceNodes T a, outDegree T x := Finset.sum_le_sum hle_all
              _ ≤ ∑ x ∈ ({[], T} : Finset (List α)), outDegree T x :=
                    Finset.sum_le_sum_of_subset hsub
              _ = outDegree T [] + outDegree T T := Finset.sum_pair hTne.symm
              _ = 2 := by rw [outDegree_self, add_zero, h2deg]
          rw [cdawgSize_eq_sum_outDegree] at hsize
          omega
      · -- `outDegree T [] = 1` (unary `T = c^n`); `[a] ∉ M(T)` forces `a ≠ c`,
        -- contradicting `[a] ∈ M(a :: c^n)` for `n ≥ 3`.
        have h1deg : outDegree T [] = 1 := by omega
        rcases T with _ | ⟨t₀, tw⟩
        · exact (hTne rfl).elim
        have hrep : t₀ :: tw = List.replicate (t₀ :: tw).length t₀ := by
          apply List.eq_replicate_iff.mpr
          refine ⟨rfl, fun c hc ↦ ?_⟩
          by_contra hne
          have hsub : ({c, t₀} : Finset α) ⊆ (t₀ :: tw).toFinset := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hy ⊢
            rcases hy with rfl | rfl
            · exact hc
            · exact List.mem_cons_self
          have h2' : 2 ≤ (t₀ :: tw).toFinset.card := by
            simpa [Finset.card_pair hne] using Finset.card_le_card hsub
          rw [outDegree_nil] at h1deg
          omega
        by_cases hta : t₀ = a
        · subst t₀
          exfalso
          apply h1
          rw [hrep, maximalSubstrings_replicate]
          exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by simp), rfl⟩
        · exfalso
          have h2' := h2
          rw [hrep, maximalSubstrings_cons_replicate (Ne.symm hta) (by simp)] at h2'
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at h2'
          rcases h2' with heq | ⟨k, _, heq⟩
          · have hlen := congrArg List.length heq
            have h3len := three_le_length_of_three_le_cdawgSize hsize
            simp at hlen h3len
          · rcases k with _ | k'
            · simp at heq
            · rw [List.replicate_succ] at heq
              exact hta (List.cons.inj heq).1
  · -- `[] ∉ insSourceNodes T a`: we lose at least `outDegree T [] ≥ 1`.
    have hle1 :
        ∑ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x) ≤
          ∑ x ∈ insSourceNodes T a, outDegree T x := by
      apply Finset.sum_le_sum
      intro x hx
      rcases Finset.mem_sdiff.mp (mem_insSourceNodes_iff.mp hx) with ⟨hm, hnm⟩
      exact (node_created_ins hnm hm).2
    have hmiss := sum_le_sub_of_missed (f := outDegree T) (insSourceNodes_subset T a)
      (nil_mem_maximalSubstrings T) hnil_in
    omega

/-- Exact characterization of when prepending `a` increases `outDegree` of a substring `y <:+: T`:
either `d_{aT}(y) = d_T(y)`, or `y <+: aT` and the unique character `b` immediately following
the prefix occurrence of `y` in `aT` satisfies `y ++ [b] ∉ Substr(T)`, in which case
`d_{aT}(y) = d_T(y) + 1`. -/
theorem outDegree_cons_eq_or_succ {a : α} {y T : List α} (hy : y <:+: T) :
    outDegree (a :: T) y = outDegree T y ∨
      (outDegree (a :: T) y = outDegree T y + 1 ∧
        ∃ b : α, (y ++ [b]) <+: a :: T ∧ ¬((y ++ [b]) <:+: T)) := by
  by_cases hpref : y <+: a :: T
  · rcases hpref with ⟨s, hs⟩
    have hsne : s ≠ [] := by
      intro hnil; subst hnil
      have hlen1 := congrArg List.length hs
      have hlen2 := hy.length_le
      simp at hlen1
      omega
    rcases s with _ | ⟨b, s'⟩
    · exact (hsne rfl).elim
    have hyb_pref : y ++ [b] <+: a :: T := ⟨s', by simpa [List.append_assoc] using hs⟩
    have hre_eq : rightExts y (a :: T) = insert b (rightExts y T) := by
      ext c
      simp only [mem_rightExts, Finset.mem_insert]
      constructor
      · intro hc
        rcases isInfix_cons_iff.mp hc with hpc | hinfc
        · left
          rcases hpc with ⟨t, ht⟩
          have heq : y ++ (c :: t) = y ++ (b :: s') := by
            simpa [List.append_assoc] using ht.trans hs.symm
          exact (List.cons.inj (List.append_cancel_left heq)).1
        · exact Or.inr hinfc
      · rintro (rfl | hinfc)
        · exact hyb_pref.isInfix
        · exact isInfix_cons_iff.mpr (Or.inr hinfc)
    by_cases hbin : b ∈ rightExts y T
    · left
      rw [outDegree_eq_card_rightExts, outDegree_eq_card_rightExts, hre_eq,
        Finset.insert_eq_of_mem hbin]
    · right
      refine ⟨?_, b, hyb_pref, fun hinf ↦ hbin (mem_rightExts.mpr hinf)⟩
      rw [outDegree_eq_card_rightExts, outDegree_eq_card_rightExts, hre_eq,
        Finset.card_insert_of_notMem hbin]
  · left
    rw [outDegree_eq_card_rightExts, outDegree_eq_card_rightExts]
    congr 1
    ext c
    simp only [mem_rightExts]
    constructor
    · intro hc
      rcases isInfix_cons_iff.mp hc with hpc | hinfc
      · exfalso
        rcases hpc with ⟨t, ht⟩
        exact hpref ⟨c :: t, by simpa [List.append_assoc] using ht⟩
      · exact hinfc
    · intro hinfc
      exact isInfix_cons_iff.mpr (Or.inr hinfc)

/-- Lemma 5 (`lemma:new_branches`, `main.tex:398-404`, uniqueness part): there is at most one
substring `y ∈ Substr(T)` with `d_{aT}(y) = d_T(y) + 1`. -/
theorem new_branches_ins_unique {a : α} {T x y : List α}
    (hx : x <:+: T) (hy : y <:+: T)
    (hxinc : outDegree (a :: T) x = outDegree T x + 1)
    (hyinc : outDegree (a :: T) y = outDegree T y + 1) : x = y := by
  have hx' : ∃ b, (x ++ [b]) <+: a :: T ∧ ¬((x ++ [b]) <:+: T) := by
    rcases outDegree_cons_eq_or_succ (a := a) hx with h | h
    · omega
    · exact h.2
  have hy' : ∃ b, (y ++ [b]) <+: a :: T ∧ ¬((y ++ [b]) <:+: T) := by
    rcases outDegree_cons_eq_or_succ (a := a) hy with h | h
    · omega
    · exact h.2
  rcases hx' with ⟨bx, hxb_pref, hxb_not⟩
  rcases hy' with ⟨by_, hyb_pref, hyb_not⟩
  have hxpref : x <+: a :: T := by
    rcases hxb_pref with ⟨s, hs⟩; exact ⟨bx :: s, by simpa [List.append_assoc] using hs⟩
  have hypref : y <+: a :: T := by
    rcases hyb_pref with ⟨s, hs⟩; exact ⟨by_ :: s, by simpa [List.append_assoc] using hs⟩
  rcases Nat.lt_trichotomy x.length y.length with hlt | heq | hgt
  · exfalso
    have hxb_y : x ++ [bx] <+: y := by
      have h1 : 0 ∈ begPos (x ++ [bx]) (a :: T) := zero_mem_begPos_iff_isPrefix.mpr hxb_pref
      have h2 : 0 ∈ begPos y (a :: T) := zero_mem_begPos_iff_isPrefix.mpr hypref
      exact isPrefix_of_mem_begPos h1 h2 (by simp; omega)
    exact hxb_not (hxb_y.isInfix.trans hy)
  · exact eq_of_mem_begPos_of_length_eq
      (zero_mem_begPos_iff_isPrefix.mpr hxpref)
      (zero_mem_begPos_iff_isPrefix.mpr hypref) heq
  · exfalso
    have hyb_x : y ++ [by_] <+: x := by
      have h1 : 0 ∈ begPos (y ++ [by_]) (a :: T) := zero_mem_begPos_iff_isPrefix.mpr hyb_pref
      have h2 : 0 ∈ begPos x (a :: T) := zero_mem_begPos_iff_isPrefix.mpr hxpref
      exact isPrefix_of_mem_begPos h1 h2 (by simp; omega)
    exact hyb_not (hyb_x.isInfix.trans hx)

/-- Lemma 5 (`lemma:new_branches`, `main.tex:398-404`): for any `y ∈ M(T) ∩ M(aT)`,
`d_{aT}(y) ∈ {d_T(y), d_T(y) + 1}`, at most one such `y` achieves `d_T(y) + 1`, and
`g_Ins(T, a) ≤ 1`. -/
theorem new_branches_ins (T : List α) (a : α) :
    (∀ y ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
      outDegree (a :: T) y = outDegree T y ∨ outDegree (a :: T) y = outDegree T y + 1) ∧
    (∀ x ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
      ∀ y ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
        outDegree (a :: T) x = outDegree T x + 1 →
        outDegree (a :: T) y = outDegree T y + 1 → x = y) ∧
    gIns T a ≤ 1 := by
  have h1 : ∀ y ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
      outDegree (a :: T) y = outDegree T y ∨ outDegree (a :: T) y = outDegree T y + 1 := by
    intro y hy
    have hyinf : y <:+: T := isInfix_of_mem_maximalSubstrings (Finset.mem_inter.mp hy).1
    rcases outDegree_cons_eq_or_succ (a := a) hyinf with heq | hsucc
    · exact Or.inl heq
    · exact Or.inr hsucc.1
  have h2 : ∀ x ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
      ∀ y ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
        outDegree (a :: T) x = outDegree T x + 1 →
        outDegree (a :: T) y = outDegree T y + 1 → x = y := by
    intro x hx y hy hxi hyi
    exact new_branches_ins_unique
      (isInfix_of_mem_maximalSubstrings (Finset.mem_inter.mp hx).1)
      (isInfix_of_mem_maximalSubstrings (Finset.mem_inter.mp hy).1) hxi hyi
  refine ⟨h1, h2, ?_⟩
  rw [gIns]
  by_cases hex : ∃ y₀ ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
      outDegree (a :: T) y₀ = outDegree T y₀ + 1
  · rcases hex with ⟨y₀, hy₀, hy₀inc⟩
    have hsum :
        ∑ y ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
          (outDegree (a :: T) y - outDegree T y) =
        outDegree (a :: T) y₀ - outDegree T y₀ := by
      apply Finset.sum_eq_single y₀
      · intro y hy hyne
        rcases h1 y hy with heq | hsucc
        · omega
        · exact (hyne (h2 y hy y₀ hy₀ hsucc hy₀inc)).elim
      · intro hnot; exact (hnot hy₀).elim
    rw [hsum]
    omega
  · push Not at hex
    have hzero :
        ∑ y ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
          (outDegree (a :: T) y - outDegree T y) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      rcases h1 y hy with heq | hsucc
      · omega
      · exact (hex y hy hsucc).elim
    omega

/-- Corollary of Lemma 5: `g_Ins(T, a) ≤ 1`. -/
theorem gIns_le_one (T : List α) (a : α) : gIns T a ≤ 1 :=
  (new_branches_ins T a).2.2

/-- Lemma 6 (`lemma:reduce_one_edge`, `main.tex:442-445`, sharp repaired version with `x ≠ T`):
if `x ≠ T`, `a :: x ∉ M(T)`, and `a :: x ∈ M(aT)`, then `d_{aT}(x) = d_T(x)`. -/
theorem reduce_one_edge {a : α} {x T : List α} (hneT : x ≠ T)
    (hnot : a :: x ∉ maximalSubstrings T) (hmem : a :: x ∈ maximalSubstrings (a :: T)) :
    outDegree (a :: T) x = outDegree T x := by
  have ⟨haxpref, hxpref⟩ := prefix_of_node_created_ins hnot hmem
  have hxinf : x <:+: T := hxpref.isInfix
  rcases outDegree_cons_eq_or_succ (a := a) hxinf with heq | ⟨_, b, hxb_pref, hxb_not⟩
  · exact heq
  · exfalso
    have hax_eq_xb : a :: x = x ++ [b] :=
      eq_of_mem_begPos_of_length_eq
        (zero_mem_begPos_iff_isPrefix.mpr haxpref)
        (zero_mem_begPos_iff_isPrefix.mpr hxb_pref) (by simp)
    -- Since `a :: x ∈ M(aT)` and `x ≠ T`, `a :: x` occurs in `T`,
    -- contradicting `x ++ [b] ∉ Substr(T)`.
    have hnotinT : ¬((a :: x) <:+: T) := by
      rwa [hax_eq_xb]
    have hR := (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hmem).2).2
    rcases hR with hsuf | htwo
    · rcases hsuf with ⟨p, hp⟩
      rcases p with _ | ⟨p₀, p'⟩
      · exact hneT (by simpa using hp : x = T)
      · exact hnotinT ⟨p', [], by simpa using (List.cons.inj (by simpa using hp)).2⟩
    · rcases haxpref with ⟨s, hs⟩
      rcases s with _ | ⟨c₀, s'⟩
      · exact hneT (by simpa using hs : x = T)
      · have hsub : rightExts (a :: x) (a :: T) ⊆ {c₀} := by
          intro c hc
          simp only [Finset.mem_singleton]
          rcases isInfix_cons_iff.mp (mem_rightExts.mp hc) with hprefc | hinfc
          · rcases hprefc with ⟨s₁, hs₁⟩
            have heq : (a :: x) ++ (c :: s₁) = (a :: x) ++ (c₀ :: s') := by
              simpa [List.append_assoc] using hs₁.trans hs.symm
            exact (List.cons.inj (List.append_cancel_left heq)).1
          · exfalso
            apply hnotinT
            rcases hinfc with ⟨p, s₁, hT⟩
            exact ⟨p, c :: s₁, by simpa [List.append_assoc] using hT⟩
        have hle1 : (rightExts (a :: x) (a :: T)).card ≤ 1 := by
          simpa using Finset.card_le_card hsub
        omega

/-- Effective-alphabet form of Lemma 6 (`lemma:reduce_one_edge`, matching `main.tex:458`):
if `T` is non-unary (`2 ≤ d_T(ε)`), `a :: x ∉ M(T)`, and `a :: x ∈ M(aT)`, then
`d_{aT}(x) = d_T(x)`. -/
theorem reduce_one_edge_of_two_le_outDegree {a : α} {x T : List α} (hnonunary : 2 ≤ outDegree T [])
    (hnot : a :: x ∉ maximalSubstrings T) (hmem : a :: x ∈ maximalSubstrings (a :: T)) :
    outDegree (a :: T) x = outDegree T x := by
  have ⟨haxpref, hxpref⟩ := prefix_of_node_created_ins hnot hmem
  by_cases hneT : x = T
  · subst x
    rcases outDegree_cons_eq_or_succ (a := a) List.infix_rfl with heq | ⟨_, b, hxb_pref, _⟩
    · exact heq
    · exfalso
      have hax_eq_xb : a :: T = T ++ [b] :=
        eq_of_mem_begPos_of_length_eq
          (zero_mem_begPos_iff_isPrefix.mpr haxpref)
          (zero_mem_begPos_iff_isPrefix.mpr hxb_pref) (by simp)
      have hrep := (eq_replicate_and_eq_of_cons_eq_append_singleton hax_eq_xb).1
      rw [hrep, outDegree_nil] at hnonunary
      have hle1 : (List.replicate T.length a).toFinset.card ≤ 1 := by
        have hsub : (List.replicate T.length a).toFinset ⊆ {a} := by
          intro c hc
          simp only [Finset.mem_singleton]
          exact List.eq_of_mem_replicate (List.mem_toFinset.mp hc)
        simpa using Finset.card_le_card hsub
      omega
  · exact reduce_one_edge hneT hnot hmem

/-- Counterexample to the literal ambient-alphabet reading of Lemma 6 (`lemma:reduce_one_edge`,
`main.tex:442-445`): over `α = Fin 2` (`|α| = 2 ≥ 2`), the unary string `T = [0, 0, 0]` has
`|T| = 3`, `e(T) = 3`, `x = T`, `0 :: x ∉ M(T)`, `0 :: x ∈ M(0 :: T)`, yet
`d_{0 :: T}(x) = 1 ≠ 0 = d_T(x)`. -/
theorem reduce_one_edge_counterexample :
    Fintype.card (Fin 2) = 2 ∧
      ([0, 0, 0] : List (Fin 2)).length = 3 ∧
      cdawgSize ([0, 0, 0] : List (Fin 2)) = 3 ∧
      ((0 : Fin 2) :: [0, 0, 0]) ∉ maximalSubstrings ([0, 0, 0] : List (Fin 2)) ∧
      ((0 : Fin 2) :: [0, 0, 0]) ∈ maximalSubstrings ((0 : Fin 2) :: [0, 0, 0]) ∧
      outDegree ((0 : Fin 2) :: [0, 0, 0]) [0, 0, 0] = 1 ∧
      outDegree ([0, 0, 0] : List (Fin 2)) [0, 0, 0] = 0 ∧
      outDegree ((0 : Fin 2) :: [0, 0, 0]) [0, 0, 0] ≠
        outDegree ([0, 0, 0] : List (Fin 2)) [0, 0, 0] := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hsize : cdawgSize ([0, 0, 0] : List (Fin 2)) = 3 := by
    simpa using cdawgSize_replicate 3 (0 : Fin 2)
  have hnotM : ((0 : Fin 2) :: [0, 0, 0]) ∉ maximalSubstrings ([0, 0, 0] : List (Fin 2)) := by
    intro hm
    have hlen := (isInfix_of_mem_maximalSubstrings hm).length_le
    simp at hlen
  have hM : ((0 : Fin 2) :: [0, 0, 0]) ∈ maximalSubstrings ((0 : Fin 2) :: [0, 0, 0]) :=
    self_mem_maximalSubstrings _
  have hd1 : outDegree ((0 : Fin 2) :: [0, 0, 0]) [0, 0, 0] = 1 := by
    simpa using outDegree_replicate (n := 4) (k := 3) (0 : Fin 2) (by omega)
  have hd0 : outDegree ([0, 0, 0] : List (Fin 2)) [0, 0, 0] = 0 := outDegree_self _
  exact ⟨hcard, rfl, hsize, hnotM, hM, hd1, hd0, by omega⟩

/-- Pointwise Theorem 1 (Section 3.1, `main.tex:467-469`): for any string `T` with `e(T) ≥ 3`
and any character `a`, `e(aT) - e(T) ≤ e(T) - 1`. -/
theorem cdawgSize_cons_sub_le {T : List α} (hsize : 3 ≤ cdawgSize T) (a : α) :
    (cdawgSize (a :: T) : ℤ) - (cdawgSize T : ℤ) ≤ (cdawgSize T : ℤ) - 1 := by
  have hdiff := cdawgSize_cons_sub_le_fIns_add_gIns T a
  have hf := fIns_le_cdawgSize_sub_one hsize a
  have hg := gIns_le_one T a
  by_cases hg0 : gIns T a = 0
  · omega
  · -- `gIns T a = 1`, so there is a unique `y ∈ M(T) ∩ M(aT)` with `d_{aT}(y) = d_T(y) + 1`.
    have hg1 : gIns T a = 1 := by omega
    have hex_y : ∃ y ∈ maximalSubstrings T ∩ maximalSubstrings (a :: T),
        outDegree (a :: T) y = outDegree T y + 1 := by
      by_contra hnone
      push Not at hnone
      have hzero : gIns T a = 0 := by
        rw [gIns]
        apply Finset.sum_eq_zero
        intro y hy
        rcases (new_branches_ins T a).1 y hy with heq | hsucc
        · omega
        · exact (hnone y hy hsucc).elim
      omega
    rcases hex_y with ⟨y, hy, hyinc⟩
    have hyT : y ∈ maximalSubstrings T := (Finset.mem_inter.mp hy).1
    -- Split on whether `T` is unary (`d_T(ε) ≤ 1`) or non-unary (`2 ≤ d_T(ε)`).
    by_cases hnonunary : 2 ≤ outDegree T []
    · -- Non-unary case: show `fIns T a ≤ cdawgSize T - 2`!
      suffices hf2 : fIns T a + 2 ≤ cdawgSize T by omega
      have hy_not_in_S : y ∉ insSourceNodes T a := by
        intro hyS
        rcases Finset.mem_sdiff.mp (mem_insSourceNodes_iff.mp hyS) with ⟨h1, h2⟩
        have heq := reduce_one_edge_of_two_le_outDegree hnonunary h2 h1
        omega
      have hy_ne_T : y ≠ T := by
        intro hyEq
        subst y
        rcases outDegree_cons_eq_or_succ (a := a) (T := T) (y := T) List.infix_rfl with
          heq | ⟨_, b, hTb, _⟩
        · omega
        · have hpref : T <+: a :: T := by
            rcases hTb with ⟨s, hs⟩; exact ⟨b :: s, by simpa [List.append_assoc] using hs⟩
          have hrep := eq_replicate_of_isPrefix_cons_self hpref
          rw [hrep, outDegree_nil] at hnonunary
          have hle1 : (List.replicate T.length a).toFinset.card ≤ 1 := by
            have hsub : (List.replicate T.length a).toFinset ⊆ {a} := by
              intro c hc
              exact Finset.mem_singleton.mpr (List.eq_of_mem_replicate (List.mem_toFinset.mp hc))
            simpa using Finset.card_le_card hsub
          omega
      have hy_pos : 1 ≤ outDegree T y := outDegree_pos_of_ne_self hyT hy_ne_T
      have hle_all : ∀ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x) ≤ outDegree T x := by
        intro x hx
        rcases Finset.mem_sdiff.mp (mem_insSourceNodes_iff.mp hx) with ⟨hm, hnm⟩
        exact (node_created_ins hnm hm).2
      rw [fIns_eq_sum_insSourceNodes, cdawgSize_eq_sum_outDegree]
      by_cases hydeg2 : 2 ≤ outDegree T y
      · -- `y` alone contributes at least `2` missed edges!
        have hmiss := sum_le_sub_of_missed (f := outDegree T) (insSourceNodes_subset T a)
          hyT hy_not_in_S
        have hleS : ∑ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x) ≤
            ∑ x ∈ insSourceNodes T a, outDegree T x := Finset.sum_le_sum hle_all
        omega
      · -- `outDegree T y = 1`, so `y ≠ []` (since `2 ≤ outDegree T []`).
        have hy_ne_nil : y ≠ [] := by
          intro hnil; subst y; omega
        by_cases hnil_in : ([] : List α) ∈ insSourceNodes T a
        · have h12 := Finset.mem_sdiff.mp (mem_insSourceNodes_iff.mp hnil_in)
          have h2 : [a] ∈ maximalSubstrings (a :: T) := h12.1
          have h1 : [a] ∉ maximalSubstrings T := h12.2
          by_cases h3 : 3 ≤ outDegree T []
          · have hlt := ternary_a_source h3 h1 h2
            have hstrict := sum_lt_of_strict hle_all hnil_in hlt
            have hmiss := sum_le_sub_of_missed (f := outDegree T) (insSourceNodes_subset T a)
              hyT hy_not_in_S
            omega
          · have h2deg : outDegree T [] = 2 := by omega
            by_cases hlt_a : outDegree (a :: T) [a] < outDegree T []
            · have hstrict := sum_lt_of_strict hle_all hnil_in hlt_a
              have hmiss := sum_le_sub_of_missed (f := outDegree T) (insSourceNodes_subset T a)
                hyT hy_not_in_S
              omega
            · -- `outDegree (a :: T) [a] = 2`, so `T` starts with `a` and `[a, a] ∉ Substr(T)`,
              -- contradicting `y <+: a :: T` with `y ≠ []` and `y ∈ M(T)`!
              exfalso
              have hdega : outDegree (a :: T) [a] = 2 := by
                have := (node_created_ins h1 h2).2
                omega
              have ⟨hhead, hnopair⟩ := head_eq_and_not_pair_of_outDegree_eq_two h1 h2deg hdega
              have hypref : y <+: a :: T := by
                have hyinf := isInfix_of_mem_maximalSubstrings hyT
                rcases outDegree_cons_eq_or_succ (a := a) hyinf with heq | ⟨_, b, hyb, _⟩
                · omega
                · rcases hyb with ⟨s, hs⟩
                  exact ⟨b :: s, by simpa [List.append_assoc] using hs⟩
              rcases T with _ | ⟨t₀, tw⟩
              · simp at hhead
              have ht₀ : t₀ = a := Option.some.inj hhead
              subst t₀
              rcases y with _ | ⟨y₀, _ | ⟨y₁, ys⟩⟩
              · exact hy_ne_nil rfl
              · have hy₀ : y₀ = a := by
                  rcases hypref with ⟨s, hs⟩; exact (List.cons.inj hs).1
                subst y₀
                exact h1 hyT
              · have hy₀ : y₀ = a := by
                  rcases hypref with ⟨s, hs⟩; exact (List.cons.inj hs).1
                have hy₁ : y₁ = a := by
                  rcases hypref with ⟨s, hs⟩
                  exact (List.cons.inj (List.cons.inj hs).2).1
                subst y₀; subst y₁
                apply hnopair
                rcases isInfix_of_mem_maximalSubstrings hyT with ⟨p, s, hT⟩
                exact ⟨p, ys ++ s, by simpa [List.append_assoc] using hT⟩
        · -- Both `[]` and `y` are missed by `insSourceNodes T a`!
          have hsub' :
              insert ([] : List α) (insert y (insSourceNodes T a)) ⊆ maximalSubstrings T :=
            Finset.insert_subset_iff.mpr
              ⟨nil_mem_maximalSubstrings T,
                Finset.insert_subset_iff.mpr ⟨hyT, insSourceNodes_subset T a⟩⟩
          have hsum_le := Finset.sum_le_sum_of_subset (f := outDegree T) hsub'
          have hnil_not_mem : ([] : List α) ∉ insert y (insSourceNodes T a) := by
            simp [hy_ne_nil.symm, hnil_in]
          rw [Finset.sum_insert hnil_not_mem, Finset.sum_insert hy_not_in_S] at hsum_le
          have hleS : ∑ x ∈ insSourceNodes T a, outDegree (a :: T) (a :: x) ≤
              ∑ x ∈ insSourceNodes T a, outDegree T x := Finset.sum_le_sum hle_all
          omega
    · -- Unary case (`outDegree T [] ≤ 1`): `T = c^n` with `n ≥ 3`,
      -- so `e(aT) - e(T) = 1 ≤ e(T) - 1`.
      rcases T with _ | ⟨t₀, tw⟩
      · rw [cdawgSize_nil] at hsize; omega
      have hrep : t₀ :: tw = List.replicate (t₀ :: tw).length t₀ := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun c hc ↦ ?_⟩
        by_contra hne
        have hsub : ({c, t₀} : Finset α) ⊆ (t₀ :: tw).toFinset := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hz ⊢
          rcases hz with rfl | rfl
          · exact hc
          · exact List.mem_cons_self
        have h2' : 2 ≤ (t₀ :: tw).toFinset.card := by
          simpa [Finset.card_pair hne] using Finset.card_le_card hsub
        rw [outDegree_nil] at hnonunary
        omega
      rw [hrep] at hsize ⊢
      rw [cdawgSize_replicate] at hsize ⊢
      by_cases hta : a = t₀
      · subst a
        rw [← List.replicate_succ, cdawgSize_replicate]
        omega
      · rw [cdawgSize_cons_replicate hta (by omega)]
        omega

/-- Theorem 1 (Section 3.1, `main.tex:467-469`): for any `n` and `e ≥ 3`,
`AS_LeftIns(e, n) ≤ e - 1` (in particular for `n ≥ 3` and `e ≥ 3`). -/
theorem asLeftIns_le [Fintype α] {n e : ℕ} (he : 3 ≤ e) :
    asLeftIns α n e ≤ (((e : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  rw [asLeftIns_le_iff]
  intro T _ hTsize a
  rw [← hTsize]
  exact cdawgSize_cons_sub_le (hTsize.symm ▸ he) a

end Insertion

end Papers.arxiv_2303_01726

