module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, "Variations on shuffle squares",
arXiv:2308.13882 (v1), https://arxiv.org/abs/2308.13882v1. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2308_13882.CanonicalWords

import Mathlib.Tactic.FinCases

/-!
# Reduced Bipartite Graph $G'_k$, Tables 2–4, and Exact Values $m_2(2), m_3(3), m_4(4)$

This module formalizes the reduced bipartite graph $G'_k$, the rainbow-mask dynamic programming
criterion for double-occurrence words, Tables 2–4, and Proposition 2 from Section 2.4 ("Large
alphabets and canonical words", lines 228–230 and 236–310) of Jarosław Grytczuk, Bartłomiej
Pawlik, and Mariusz Pleszczyński, *Variations on shuffle squares* (`arXiv:2308.13882v1`):

1. **Reduced permutation set $S'_k$ and bipartite graph $G'_k$ (`reducedPermSet`,
   `reducedGraphAdj`, `reducedGraphNeighbors`)**: selection of one representative from each pair
   $\{\gamma, \gamma^{-1}\}$ in $S_k$ (`mem_reducedPermSet_or_inv_mem`,
   `reducedPermSet_inv_antisymm`), preservation of covering sets
   (`isPermCoveringSet_of_forall_reducedPermSet`), and reduced graph neighborhoods.
2. **Table 2 (`wordABABCC`) and Table 3 ($G'_3$ neighborhoods and vertex degrees)**: exact
   verification that `ABABCC` has neighborhood `{123, 213}` in $G'_3$
   (`reducedGraphNeighbors_wordABABCC`), that the five single-neighbor words in Table 3 exhaust
   $S'_3$ (`card_reducedPermSet_three`), and that the identity vertex `1` has degree
   $\mathrm{Cat}_3 = 5$ in $G'_3$ while `231` has degree $7 > 5$ (line 298).
3. **Proposition 2 and Table 4 (`minPermCoverSize_two_two`, `minPermCoverSize_three_three`,
   `minPermCoverSize_four_four`)**: exact covering numbers $m_2(2) = 2$, $m_3(3) = 5$, and
   $m_4(4) = 14$, proved via rainbow-mask dynamic programming, the explicit $14$-permutation
   Table 4 covering set `tableFourPerms`, and pairwise neighborhood-disjoint canonical-word
   packings of sizes $2$, $5$, and $14$.

## Main declarations

- `reducedPermSet`, `mem_reducedPermSet`, `mem_reducedPermSet_or_inv_mem`,
  `reducedPermSet_inv_antisymm`, `isPermCoveringSet_of_forall_reducedPermSet`, `reducedGraphAdj`,
  `reducedGraphNeighbors`, `mem_reducedGraphNeighbors`: reduced permutation set $S'_k$ and
  reduced bipartite graph $G'_k$.
- `wordABABCC`, `reducedGraphNeighbors_wordABABCC`, `card_reducedPermSet_three`,
  `card_canonicalWords_three_one_eq_catalan`, `card_canonicalWords_three_finRotate_gt`:
  Table 2 (`ABABCC`), Table 3 ($G'_3$), and vertex degrees in $G'_3$.
- `tableFourPerms`, `card_tableFourPerms`, `isPermCoveringSet_tableFourPerms`,
  `minPermCoverSize_two_two`, `minPermCoverSize_three_three`, `minPermCoverSize_four_four`:
  Table 4 and Proposition 2 ($m_2(2) = 2$, $m_3(3) = 5$, $m_4(4) = 14$).

## Source correspondence

- `Variations.tex`, Section 2.4 (lines 228–230, 236–310):
  - Proposition 2 (lines 228–230): `minPermCoverSize_two_two`, `minPermCoverSize_three_three`,
    `minPermCoverSize_four_four`.
  - Reduced permutation set $S'_k$ and reduced bipartite graph $G'_k$ (line 236):
    `reducedPermSet`, `mem_reducedPermSet_or_inv_mem`, `reducedPermSet_inv_antisymm`,
    `isPermCoveringSet_of_forall_reducedPermSet`, `reducedGraphAdj`, `reducedGraphNeighbors`.
  - Table 2 (`\label{Table ABABCC}`, lines 238–252): `wordABABCC`,
    `reducedGraphNeighbors_wordABABCC`.
  - Table 3 (`\label{Table G'_3}`, lines 254–266) and degree comparison (line 298):
    `card_reducedPermSet_three`, `card_canonicalWords_three_one_eq_catalan`,
    `card_canonicalWords_three_finRotate_gt`.
  - Table 4 (`\label{Table 14 permutations}`, lines 282, 299–310): `tableFourPerms`,
    `card_tableFourPerms`, `isPermCoveringSet_tableFourPerms`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13882

open List

/-! ### 1. Reduced permutation set $S'_k$ and reduced bipartite graph $G'_k$ -/

/-- The reduced permutation set $S'_k \subseteq S_k$ obtained by choosing the lexicographically
smaller representative (under one-line notation `(List.finRange k).map ⇑γ`) from each pair
$\{\gamma, \gamma^{-1}\}$ of mutually inverse permutations. -/
def reducedPermSet (k : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun γ ↦
    (List.finRange k).map (fun i ↦ γ i) ≤ (List.finRange k).map (fun i ↦ γ⁻¹ i)

lemma reducedPermSet_def (k : ℕ) :
    reducedPermSet k =
      Finset.univ.filter fun γ ↦
        (List.finRange k).map (fun i ↦ γ i) ≤ (List.finRange k).map (fun i ↦ γ⁻¹ i) := rfl

@[simp, grind =]
theorem mem_reducedPermSet {k : ℕ} {γ : Equiv.Perm (Fin k)} :
    γ ∈ reducedPermSet k ↔
      (List.finRange k).map (fun i ↦ γ i) ≤ (List.finRange k).map (fun i ↦ γ⁻¹ i) := by
  simp [reducedPermSet]

/-- Every permutation `γ : Equiv.Perm (Fin k)` or its inverse `γ⁻¹` belongs to `reducedPermSet k`.
-/
theorem mem_reducedPermSet_or_inv_mem (k : ℕ) (γ : Equiv.Perm (Fin k)) :
    γ ∈ reducedPermSet k ∨ γ⁻¹ ∈ reducedPermSet k := by
  simp only [mem_reducedPermSet, inv_inv]
  exact le_total _ _

/-- Both `γ` and `γ⁻¹` belong to `reducedPermSet k` if and only if `γ` is an involution
(`γ⁻¹ = γ`). -/
theorem reducedPermSet_inv_antisymm {k : ℕ} {γ : Equiv.Perm (Fin k)}
    (h1 : γ ∈ reducedPermSet k) (h2 : γ⁻¹ ∈ reducedPermSet k) : γ⁻¹ = γ := by
  rw [mem_reducedPermSet] at h1 h2
  rw [inv_inv] at h2
  have hmap : (List.finRange k).map (fun i ↦ γ⁻¹ i) = (List.finRange k).map (fun i ↦ γ i) :=
    le_antisymm h2 h1
  ext i
  have helem := congrArg (fun l : List (Fin k) ↦ l[i.val]?) hmap
  have hi : i.val < ((List.finRange k).map (fun i ↦ γ i)).length := by simp
  rw [getElem?_eq_getElem (by simp), getElem?_eq_getElem hi, Option.some_inj,
    getElem_map, getElem_map, getElem_finRange] at helem
  exact congrArg Fin.val helem

/-- Any subset `X ⊆ reducedPermSet k` covering `canonicalWords k` is a covering set for all even
$k$-ary words of length `2 * k` in $G_k$ (Section 2.4, line 236). -/
theorem isPermCoveringSet_of_forall_reducedPermSet {k : ℕ} {X : Finset (Equiv.Perm (Fin k))}
    (hcov : ∀ w ∈ canonicalWords k, ∃ γ ∈ X, IsShufflePermSquare γ w) :
    IsPermCoveringSet k k X :=
  (isPermCoveringSet_iff_forall_canonicalWords k X).mpr hcov

/-- Adjacency in the reduced bipartite graph $G'_k$ between `w ∈ canonicalWords k` and
`γ ∈ reducedPermSet k`. -/
def reducedGraphAdj (k : ℕ) (w : List (Fin k)) (γ : Equiv.Perm (Fin k)) : Prop :=
  w ∈ canonicalWords k ∧ γ ∈ reducedPermSet k ∧ IsShufflePermSquare γ w

lemma reducedGraphAdj_def (k : ℕ) (w : List (Fin k)) (γ : Equiv.Perm (Fin k)) :
    reducedGraphAdj k w γ =
      (w ∈ canonicalWords k ∧ γ ∈ reducedPermSet k ∧ IsShufflePermSquare γ w) := rfl

/-- The neighborhood in $S'_k$ of a word `w` in the reduced bipartite graph $G'_k$. -/
def reducedGraphNeighbors (k : ℕ) (w : List (Fin k)) : Finset (Equiv.Perm (Fin k)) :=
  (reducedPermSet k).filter fun γ ↦ IsShufflePermSquare γ w

lemma reducedGraphNeighbors_def (k : ℕ) (w : List (Fin k)) :
    reducedGraphNeighbors k w =
      (reducedPermSet k).filter fun γ ↦ IsShufflePermSquare γ w := rfl

@[simp, grind =]
theorem mem_reducedGraphNeighbors {k : ℕ} {w : List (Fin k)} {γ : Equiv.Perm (Fin k)} :
    γ ∈ reducedGraphNeighbors k w ↔ γ ∈ reducedPermSet k ∧ IsShufflePermSquare γ w :=
  Finset.mem_filter

/-! ### 2. Rainbow-mask dynamic programming for double-occurrence words -/

private def allBitMasks : (k : ℕ) → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
      let prev := allBitMasks k
      prev.map (false :: ·) ++ prev.map (true :: ·)

private lemma mem_allBitMasks {k : ℕ} {m : List Bool} :
    m ∈ allBitMasks k ↔ m.length = k := by
  induction k generalizing m with
  | zero => simp only [allBitMasks, mem_singleton, length_eq_zero_iff]
  | succ k ih =>
    simp only [allBitMasks, mem_append, mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [ih.mp ht]
    · intro hm
      rcases m with _ | ⟨b, t⟩
      · simp at hm
      · simp only [length_cons, Nat.succ_inj] at hm
        cases b
        · exact Or.inl ⟨t, ih.mpr hm, rfl⟩
        · exact Or.inr ⟨t, ih.mpr hm, rfl⟩

private def rainbowPairAux {k : ℕ} (mask : List Bool) :
    List (Fin k) → List (Fin k) → List (Fin k) × List (Fin k)
  | _, [] => ([], [])
  | seen, c :: rest =>
      let p := rainbowPairAux mask (c :: seen) rest
      if mask.getD c.val false == !(seen.contains c) then (c :: p.1, p.2) else (p.1, c :: p.2)

private lemma isShuffleOf_rainbowPairAux {k : ℕ} (mask : List Bool) :
    ∀ (seen w : List (Fin k)),
      IsShuffleOf (rainbowPairAux mask seen w).1 (rainbowPairAux mask seen w).2 w
  | _, [] => .nil
  | seen, c :: rest => by
      simp only [rainbowPairAux]; split_ifs
      · exact .left (isShuffleOf_rainbowPairAux mask (c :: seen) rest)
      · exact .right (isShuffleOf_rainbowPairAux mask (c :: seen) rest)

private lemma getD_ofFn_fin {k : ℕ} (m : Fin k → Bool) (c : Fin k) :
    (List.ofFn m).getD c.val false = m c := by
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by rw [length_ofFn]; exact c.isLt),
    Option.getD_some, List.getElem_ofFn]

private lemma exists_rainbowMask_aux {k : ℕ} :
    ∀ {u v rest : List (Fin k)}, IsShuffleOf u v rest → ∀ (seen : List (Fin k))
      (m₀ : Fin k → Bool),
      (∀ a : Fin k, a ∈ seen → rest.count a ≤ 1 ∧
        u.count a = (if m₀ a then 0 else rest.count a) ∧
        v.count a = (if m₀ a then rest.count a else 0)) →
      (∀ a : Fin k, a ∉ seen → rest.count a = 2 ∧ u.count a = 1 ∧ v.count a = 1) →
      ∃ m : Fin k → Bool,
        (∀ a ∈ seen, m a = m₀ a) ∧
        rainbowPairAux (List.ofFn m) seen rest = (u, v)
  | _, _, _, .nil, _, m₀, _, _ => ⟨m₀, fun _ _ ↦ rfl, rfl⟩
  | _, _, _, @IsShuffleOf.left _ c u' v' rest' h', seen, m₀, hseen, hnot => by
      by_cases hc : c ∈ seen
      · obtain ⟨hc_le, huc, hvc⟩ := hseen c hc
        simp only [count_cons_self] at hc_le huc hvc
        have hrc0 : rest'.count c = 0 := by omega
        have hm₀_c : m₀ c = false := by cases hm : m₀ c <;> simp [hm, hrc0] at huc ⊢
        have hseen' : ∀ a : Fin k, a ∈ c :: seen → rest'.count a ≤ 1 ∧
            u'.count a = (if m₀ a then 0 else rest'.count a) ∧
            v'.count a = (if m₀ a then rest'.count a else 0) := by
          intro a ha
          by_cases hac : a = c
          · subst hac
            have hu'0 : u'.count a = 0 := by
              simp only [hm₀_c, Bool.false_eq_true, ↓reduceIte, hrc0] at huc; omega
            have hv'0 : v'.count a = 0 := by
              simp only [hm₀_c, Bool.false_eq_true, ↓reduceIte] at hvc; exact hvc
            simp [hrc0, hu'0, hv'0]
          · have ha_s : a ∈ seen := (mem_cons.mp ha).resolve_left hac
            obtain ⟨h1, h2, h3⟩ := hseen a ha_s
            simp only [count_cons_of_ne (Ne.symm hac)] at h1 h2 h3
            exact ⟨h1, h2, h3⟩
        have hnot' : ∀ a : Fin k, a ∉ c :: seen →
            rest'.count a = 2 ∧ u'.count a = 1 ∧ v'.count a = 1 := by
          intro a ha
          have hac : a ≠ c := fun h ↦ ha (mem_cons_of_mem c (h ▸ hc))
          have ha_ns : a ∉ seen := fun h ↦ ha (mem_cons_of_mem c h)
          obtain ⟨h1, h2, h3⟩ := hnot a ha_ns
          simp only [count_cons_of_ne (Ne.symm hac)] at h1 h2 h3
          exact ⟨h1, h2, h3⟩
        obtain ⟨m, hm_ag, hm_pair⟩ := exists_rainbowMask_aux h' (c :: seen) m₀ hseen' hnot'
        refine ⟨m, fun a ha ↦ hm_ag a (mem_cons_of_mem c ha), ?_⟩
        have hgetD : (List.ofFn m).getD c.val false = false := by
          rw [getD_ofFn_fin, hm_ag c mem_cons_self, hm₀_c]
        have hcont : seen.contains c = true := contains_iff_mem.mpr hc
        simp only [rainbowPairAux, hgetD, hcont, hm_pair, Bool.not_true, BEq.rfl, ↓reduceIte]
      · obtain ⟨hrc, huc, hvc⟩ := hnot c hc
        simp only [count_cons_self] at hrc huc
        have hrc1 : rest'.count c = 1 := by omega
        have hu'0 : u'.count c = 0 := by omega
        let m₀' := Function.update m₀ c true
        have hseen' : ∀ a : Fin k, a ∈ c :: seen → rest'.count a ≤ 1 ∧
            u'.count a = (if m₀' a then 0 else rest'.count a) ∧
            v'.count a = (if m₀' a then rest'.count a else 0) := by
          intro a ha
          by_cases hac : a = c
          · subst hac; simp [m₀', hrc1, hu'0, hvc]
          · have ha_s : a ∈ seen := (mem_cons.mp ha).resolve_left hac
            obtain ⟨h1, h2, h3⟩ := hseen a ha_s
            simp only [count_cons_of_ne (Ne.symm hac)] at h1 h2 h3
            simpa [m₀', hac] using And.intro h1 (And.intro h2 h3)
        have hnot' : ∀ a : Fin k, a ∉ c :: seen →
            rest'.count a = 2 ∧ u'.count a = 1 ∧ v'.count a = 1 := by
          intro a ha
          have hac : a ≠ c := fun h ↦ ha (h ▸ mem_cons_self)
          have ha_ns : a ∉ seen := fun h ↦ ha (mem_cons_of_mem c h)
          obtain ⟨h1, h2, h3⟩ := hnot a ha_ns
          simp only [count_cons_of_ne (Ne.symm hac)] at h1 h2 h3
          exact ⟨h1, h2, h3⟩
        obtain ⟨m, hm_ag, hm_pair⟩ := exists_rainbowMask_aux h' (c :: seen) m₀' hseen' hnot'
        refine ⟨m, fun a ha ↦ ?_, ?_⟩
        · have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
          simpa [m₀', hac] using hm_ag a (mem_cons_of_mem c ha)
        · have hgetD : (List.ofFn m).getD c.val false = true := by
            rw [getD_ofFn_fin]; simpa [m₀'] using hm_ag c mem_cons_self
          have hcont : seen.contains c = false := Bool.eq_false_iff.mpr (mt contains_iff_mem.mp hc)
          simp only [rainbowPairAux, hgetD, hcont, hm_pair, Bool.not_false, BEq.rfl, ↓reduceIte]
  | _, _, _, @IsShuffleOf.right _ c u' v' rest' h', seen, m₀, hseen, hnot => by
      by_cases hc : c ∈ seen
      · obtain ⟨hc_le, huc, hvc⟩ := hseen c hc
        simp only [count_cons_self] at hc_le huc hvc
        have hrc0 : rest'.count c = 0 := by omega
        have hm₀_c : m₀ c = true := by cases hm : m₀ c <;> simp [hm, hrc0] at hvc ⊢
        have hseen' : ∀ a : Fin k, a ∈ c :: seen → rest'.count a ≤ 1 ∧
            u'.count a = (if m₀ a then 0 else rest'.count a) ∧
            v'.count a = (if m₀ a then rest'.count a else 0) := by
          intro a ha
          by_cases hac : a = c
          · subst hac
            have hu'0 : u'.count a = 0 := by
              simp only [hm₀_c, ↓reduceIte] at huc; exact huc
            have hv'0 : v'.count a = 0 := by
              simp only [hm₀_c, ↓reduceIte, hrc0] at hvc; omega
            simp [hrc0, hu'0, hv'0]
          · have ha_s : a ∈ seen := (mem_cons.mp ha).resolve_left hac
            obtain ⟨h1, h2, h3⟩ := hseen a ha_s
            simp only [count_cons_of_ne (Ne.symm hac)] at h1 h2 h3
            exact ⟨h1, h2, h3⟩
        have hnot' : ∀ a : Fin k, a ∉ c :: seen →
            rest'.count a = 2 ∧ u'.count a = 1 ∧ v'.count a = 1 := by
          intro a ha
          have hac : a ≠ c := fun h ↦ ha (mem_cons_of_mem c (h ▸ hc))
          have ha_ns : a ∉ seen := fun h ↦ ha (mem_cons_of_mem c h)
          obtain ⟨h1, h2, h3⟩ := hnot a ha_ns
          simp only [count_cons_of_ne (Ne.symm hac)] at h1 h2 h3
          exact ⟨h1, h2, h3⟩
        obtain ⟨m, hm_ag, hm_pair⟩ := exists_rainbowMask_aux h' (c :: seen) m₀ hseen' hnot'
        refine ⟨m, fun a ha ↦ hm_ag a (mem_cons_of_mem c ha), ?_⟩
        have hgetD : (List.ofFn m).getD c.val false = true := by
          rw [getD_ofFn_fin, hm_ag c mem_cons_self, hm₀_c]
        have hcont : seen.contains c = true := contains_iff_mem.mpr hc
        simp only [rainbowPairAux, hgetD, hcont, hm_pair, Bool.not_true,
          show (true == false) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      · obtain ⟨hrc, huc, hvc⟩ := hnot c hc
        simp only [count_cons_self] at hrc hvc
        have hrc1 : rest'.count c = 1 := by omega
        have hv'0 : v'.count c = 0 := by omega
        let m₀' := Function.update m₀ c false
        have hseen' : ∀ a : Fin k, a ∈ c :: seen → rest'.count a ≤ 1 ∧
            u'.count a = (if m₀' a then 0 else rest'.count a) ∧
            v'.count a = (if m₀' a then rest'.count a else 0) := by
          intro a ha
          by_cases hac : a = c
          · subst hac; simp [m₀', hrc1, huc, hv'0]
          · have ha_s : a ∈ seen := (mem_cons.mp ha).resolve_left hac
            obtain ⟨h1, h2, h3⟩ := hseen a ha_s
            simp only [count_cons_of_ne (Ne.symm hac)] at h1 h2 h3
            simpa [m₀', hac] using And.intro h1 (And.intro h2 h3)
        have hnot' : ∀ a : Fin k, a ∉ c :: seen →
            rest'.count a = 2 ∧ u'.count a = 1 ∧ v'.count a = 1 := by
          intro a ha
          have hac : a ≠ c := fun h ↦ ha (h ▸ mem_cons_self)
          have ha_ns : a ∉ seen := fun h ↦ ha (mem_cons_of_mem c h)
          obtain ⟨h1, h2, h3⟩ := hnot a ha_ns
          simp only [count_cons_of_ne (Ne.symm hac)] at h1 h2 h3
          exact ⟨h1, h2, h3⟩
        obtain ⟨m, hm_ag, hm_pair⟩ := exists_rainbowMask_aux h' (c :: seen) m₀' hseen' hnot'
        refine ⟨m, fun a ha ↦ ?_, ?_⟩
        · have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
          simpa [m₀', hac] using hm_ag a (mem_cons_of_mem c ha)
        · have hgetD : (List.ofFn m).getD c.val false = false := by
            rw [getD_ofFn_fin]; simpa [m₀'] using hm_ag c mem_cons_self
          have hcont : seen.contains c = false := Bool.eq_false_iff.mpr (mt contains_iff_mem.mp hc)
          simp only [rainbowPairAux, hgetD, hcont, hm_pair, Bool.not_false,
            show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte]

private def checkTableSimilarBool {k : ℕ} (t : List (Fin k)) (u v : List (Fin k)) : Bool :=
  u.length == k && v.length == k &&
  ((List.finRange k).all (fun i ↦ u.getD i.val i == v.getD (t.getD i.val i).val i) ||
   (List.finRange k).all (fun i ↦ v.getD i.val i == u.getD (t.getD i.val i).val i))

private lemma arePermSimilar_iff_checkTableSimilarBool {k : ℕ} (γ : Equiv.Perm (Fin k))
    {u v : List (Fin k)} :
    ArePermSimilar γ u v ↔
      checkTableSimilarBool ((List.finRange k).map (fun i ↦ γ i)) u v = true := by
  rw [arePermSimilar_iff]
  simp only [checkTableSimilarBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, mem_finRange, true_implies]
  have ht : ∀ i : Fin k, ((List.finRange k).map (fun j ↦ γ j)).getD i.val i = γ i := fun i ↦ by
    rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by simp), Option.getD_some,
      getElem_map, getElem_finRange]; rfl
  have hgetD : ∀ (l : List (Fin k)) (j d : ℕ) (h : j < l.length) (a : Fin k),
      l.getD j a = l[j]'h := fun l j _ h a ↦ by
    rw [getD_eq_getElem?_getD, getElem?_eq_getElem h, Option.getD_some]
  refine ⟨fun ⟨hu, hv, h⟩ ↦ ⟨⟨hu, hv⟩, ?_⟩, fun ⟨⟨hu, hv⟩, h⟩ ↦ ⟨hu, hv, ?_⟩⟩
  · rcases h with h1 | h2
    · refine Or.inl fun i ↦ ?_
      have hi_u : i.val < u.length := by rw [hu]; exact i.isLt
      have hi_v : (γ i).val < v.length := by rw [hv]; exact (γ i).isLt
      rw [ht i, hgetD u i.val i.val hi_u i, hgetD v (γ i).val (γ i).val hi_v i]
      simp [h1]
    · refine Or.inr fun i ↦ ?_
      have hi_v : i.val < v.length := by rw [hv]; exact i.isLt
      have hi_u : (γ i).val < u.length := by rw [hu]; exact (γ i).isLt
      rw [ht i, hgetD v i.val i.val hi_v i, hgetD u (γ i).val (γ i).val hi_u i]
      simp [h2]
  · rcases h with h1 | h2
    · refine Or.inl (ext_getElem (by simp [hu]) fun i hi₁ _ ↦ ?_)
      rw [getElem_permuteWord]
      have hi_k : i < k := by omega
      have h1i := h1 ⟨i, hi_k⟩
      rw [ht ⟨i, hi_k⟩, hgetD u i i hi₁ ⟨i, hi_k⟩,
        hgetD v (γ ⟨i, hi_k⟩).val (γ ⟨i, hi_k⟩).val (by rw [hv]; exact (γ ⟨i, hi_k⟩).isLt)
          ⟨i, hi_k⟩] at h1i
      exact h1i
    · refine Or.inr (ext_getElem (by simp [hv]) fun i hi₁ _ ↦ ?_)
      rw [getElem_permuteWord]
      have hi_k : i < k := by omega
      have h2i := h2 ⟨i, hi_k⟩
      rw [ht ⟨i, hi_k⟩, hgetD v i i hi₁ ⟨i, hi_k⟩,
        hgetD u (γ ⟨i, hi_k⟩).val (γ ⟨i, hi_k⟩).val (by rw [hu]; exact (γ ⟨i, hi_k⟩).isLt)
          ⟨i, hi_k⟩] at h2i
      exact h2i

private def isShufflePermSquareTable {k : ℕ} (t : List (Fin k)) (w : List (Fin k)) : Bool :=
  (allBitMasks k).any fun mask ↦
    let p := rainbowPairAux mask [] w
    checkTableSimilarBool t p.1 p.2

private lemma isShufflePermSquare_iff_rainbowTable {k : ℕ} {γ : Equiv.Perm (Fin k)}
    {w : List (Fin k)} (hw : ∀ a : Fin k, w.count a = 2) :
    IsShufflePermSquare γ w ↔
      isShufflePermSquareTable ((List.finRange k).map (fun i ↦ γ i)) w = true := by
  simp only [isShufflePermSquareTable, List.any_eq_true,
    ← arePermSimilar_iff_checkTableSimilarBool]
  refine ⟨fun h ↦ ?_, fun ⟨mask, _, hsim⟩ ↦ isShufflePermSquare_iff.mpr
    ⟨(rainbowPairAux mask [] w).1, (rainbowPairAux mask [] w).2,
      isShuffleOf_rainbowPairAux mask [] w, hsim⟩⟩
  obtain ⟨u, v, hshuf, hsim⟩ := isShufflePermSquare_iff.mp h
  have huv_cnt : ∀ a : Fin k, u.count a = 1 ∧ v.count a = 1 := by
    intro a
    have hsum := hshuf.count_eq a
    have heq := hsim.perm.count_eq a
    rw [hw a] at hsum; omega
  obtain ⟨m, _, hm_pair⟩ := exists_rainbowMask_aux hshuf [] (fun _ ↦ false)
    (fun _ ha ↦ absurd ha not_mem_nil) (fun a _ ↦ ⟨hw a, huv_cnt a⟩)
  refine ⟨List.ofFn m, mem_allBitMasks.mpr length_ofFn, ?_⟩
  rw [hm_pair]; exact hsim

private def canonicalWordsGenAux (k used : ℕ) (counts : List ℕ) : ℕ → List (List (Fin k))
  | 0 => [[]]
  | rem + 1 =>
      (List.finRange k).flatMap fun c ↦
        if c.val ≤ used ∧ counts.getD c.val 0 < 2 then
          (canonicalWordsGenAux k (max used (c.val + 1))
            (counts.set c.val (counts.getD c.val 0 + 1)) rem).map (c :: ·)
        else []

private def canonicalWordsList (k : ℕ) : List (List (Fin k)) :=
  canonicalWordsGenAux k 0 (List.replicate k 0) (2 * k)

private def isCanonicalBool (k : ℕ) (w : List (Fin k)) : Bool :=
  (List.finRange k).all (fun a ↦ w.count a == 2) &&
  (List.finRange k).all (fun a ↦ (List.finRange k).all (fun b ↦ !decide (a < b) ||
    decide (w.idxOf a < w.idxOf b)))

private lemma isCanonicalWord_of_isCanonicalBool {k : ℕ} {w : List (Fin k)}
    (h : isCanonicalBool k w = true) : IsCanonicalWord k w := by
  simp only [isCanonicalBool, Bool.and_eq_true, List.all_eq_true, mem_finRange, true_implies,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  refine isCanonicalWord_iff_idxOf_lt.mpr ⟨h.1, fun a b hab ↦ ?_⟩
  rcases h.2 a b with hna | hlt
  · exact absurd hab hna
  · exact hlt

private lemma card_canonicalWords_three_filter_perm (γ : Equiv.Perm (Fin 3)) :
    ((canonicalWords 3).filter (IsShufflePermSquare γ)).card =
      ((canonicalWordsList 3).filter
        (fun w ↦ isShufflePermSquareTable ((List.finRange 3).map (fun i ↦ γ i)) w)).length := by
  have hnodup : (canonicalWordsList 3).Nodup := by decide
  have hall_can : (canonicalWordsList 3).all (isCanonicalBool 3) = true := by decide
  have hsub : (canonicalWordsList 3).toFinset ⊆ canonicalWords 3 := by
    intro w hw; rw [mem_toFinset] at hw
    exact mem_canonicalWords.mpr
      (isCanonicalWord_of_isCanonicalBool ((List.all_eq_true.mp hall_can) w hw))
  have hcan3 : canonicalWords 3 = (canonicalWordsList 3).toFinset :=
    (Finset.eq_of_subset_of_card_le hsub
      (by rw [List.toFinset_card_of_nodup hnodup, card_canonicalWords_three]; decide)).symm
  rw [hcan3]
  have hfilt_eq : (canonicalWordsList 3).toFinset.filter (IsShufflePermSquare γ) =
      ((canonicalWordsList 3).filter
        (fun w ↦ isShufflePermSquareTable ((List.finRange 3).map (fun i ↦ γ i)) w)).toFinset := by
    ext w
    simp only [Finset.mem_filter, mem_toFinset, mem_filter]
    refine ⟨fun ⟨hw, hsq⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, htb⟩ ↦ ⟨hw, ?_⟩⟩
    · have hcnt := (isCanonicalWord_of_isCanonicalBool ((List.all_eq_true.mp hall_can) w hw)).1
      exact (isShufflePermSquare_iff_rainbowTable hcnt).mp hsq
    · have hcnt := (isCanonicalWord_of_isCanonicalBool ((List.all_eq_true.mp hall_can) w hw)).1
      exact (isShufflePermSquare_iff_rainbowTable hcnt).mpr htb
  rw [hfilt_eq, List.toFinset_card_of_nodup (hnodup.filter _)]

/-! ### 3. Table 2 (`ABABCC`), Table 3 ($G'_3$), Proposition 2, and Table 4 -/

/-- The canonical ternary word `ABABCC` from Table 2. -/
def wordABABCC : List (Fin 3) := [0, 1, 0, 1, 2, 2]

lemma wordABABCC_def : wordABABCC = [0, 1, 0, 1, 2, 2] := rfl

/-- In the reduced bipartite graph $G'_3$, the canonical word `ABABCC` is adjacent precisely to
`123` (`1`) and `213` (`Equiv.swap 0 1`) (Table 2, lines 238–252). -/
theorem reducedGraphNeighbors_wordABABCC :
    reducedGraphNeighbors 3 wordABABCC = {1, Equiv.swap 0 1} := by
  ext γ
  rw [mem_reducedGraphNeighbors, Finset.mem_insert, Finset.mem_singleton]
  have hcnt : ∀ a : Fin 3, wordABABCC.count a = 2 := by decide
  rw [isShufflePermSquare_iff_rainbowTable hcnt]
  revert γ
  decide

/-- The reduced permutation set $S'_3$ has cardinality $5$ (Section 2.4, line 266). -/
theorem card_reducedPermSet_three : (reducedPermSet 3).card = 5 := by decide

/-- In $G'_3$, the identity permutation `1` (`123`) has degree equal to the Catalan number
$\mathrm{Cat}_3 = 5$ (Section 2.4, line 298). -/
theorem card_canonicalWords_three_one_eq_catalan :
    ((canonicalWords 3).filter
      (IsShufflePermSquare (1 : Equiv.Perm (Fin 3)))).card = catalan 3 := by
  rw [card_canonicalWords_three_filter_perm, catalan_eq_centralBinom_div]
  decide

/-- In $G'_3$, the cyclic permutation `finRotate 3` (`231`) has degree $7 > 5$, exceeding the
degree of the identity permutation (Section 2.4, line 298). -/
theorem card_canonicalWords_three_finRotate_gt :
    ((canonicalWords 3).filter (IsShufflePermSquare (1 : Equiv.Perm (Fin 3)))).card <
      ((canonicalWords 3).filter (IsShufflePermSquare (finRotate 3))).card := by
  rw [card_canonicalWords_three_filter_perm, card_canonicalWords_three_filter_perm]; decide

private lemma le_minPermCoverSize_of_disjoint_tables {k : ℕ} (ws : List (List (Fin k)))
    (hnodup : ws.Nodup) (hsub : ∀ w ∈ ws, w ∈ evenWords k k)
    (hdisj : ∀ γ : Equiv.Perm (Fin k),
      (ws.filter fun w ↦
        isShufflePermSquareTable ((List.finRange k).map (fun i ↦ γ i)) w).length ≤ 1)
    (hcnt : ∀ w ∈ ws, ∀ a : Fin k, w.count a = 2) :
    ws.length ≤ minPermCoverSize k k := by
  rw [le_minPermCoverSize_iff]
  intro X hX
  have hchoose : ∀ w : {w : List (Fin k) // w ∈ ws},
      ∃ γ : Equiv.Perm (Fin k), γ ∈ X ∧ IsShufflePermSquare γ w.1 :=
    fun w ↦ hX w.1 (hsub w.1 w.2)
  choose φ hφX hφsq using hchoose
  have hinj : Function.Injective φ := by
    intro w₁ w₂ heq
    by_contra hne
    have hne_val : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
    let γ := φ w₁
    have h1 : isShufflePermSquareTable ((List.finRange k).map (fun i ↦ γ i)) w₁.1 = true :=
      (isShufflePermSquare_iff_rainbowTable (hcnt w₁.1 w₁.2)).mp (hφsq w₁)
    have h2 : isShufflePermSquareTable ((List.finRange k).map (fun i ↦ γ i)) w₂.1 = true :=
      (isShufflePermSquare_iff_rainbowTable (hcnt w₂.1 w₂.2)).mp (by
        have h := hφsq w₂; rwa [← heq] at h)
    let filt := ws.filter fun w ↦
      isShufflePermSquareTable ((List.finRange k).map (fun i ↦ γ i)) w
    have hnodup_filt : filt.Nodup := hnodup.filter _
    have hsub_pair : ([w₁.1, w₂.1] : List (List (Fin k))).toFinset ⊆ filt.toFinset := by
      intro a ha
      rw [mem_toFinset] at ha ⊢
      rcases mem_cons.mp ha with rfl | ha'
      · exact mem_filter.mpr ⟨w₁.2, h1⟩
      · rw [mem_singleton.mp ha']; exact mem_filter.mpr ⟨w₂.2, h2⟩
    have hcard_le := Finset.card_le_card hsub_pair
    have hpair_nodup : ([w₁.1, w₂.1] : List (List (Fin k))).Nodup :=
      nodup_cons.mpr ⟨by simpa using hne_val, nodup_singleton w₂.1⟩
    rw [List.toFinset_card_of_nodup hpair_nodup,
      List.toFinset_card_of_nodup hnodup_filt] at hcard_le
    exact absurd (le_trans hcard_le (hdisj γ)) (by simp)
  have hcard : Fintype.card {w : List (Fin k) // w ∈ ws} ≤ X.card := by
    refine (Fintype.card_le_of_injective (fun w ↦ (⟨φ w, hφX w⟩ : {γ // γ ∈ X})) ?_).trans
      (by simp)
    intro w₁ w₂ h; exact hinj (congrArg Subtype.val h)
  have hws_card : Fintype.card {w : List (Fin k) // w ∈ ws} = ws.length := by
    rw [← List.toFinset_card_of_nodup hnodup, ← Fintype.card_coe ws.toFinset]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
  omega

private lemma coveringSet_of_canonicalTables {k : ℕ} (L : List (List (Fin k)))
    (hnodup : L.Nodup) (hcan : L.all (isCanonicalBool k) = true)
    (hlen : L.length = (canonicalWords k).card)
    (X : List (Equiv.Perm (Fin k))) (T : List (List (Fin k)))
    (hT : X.map (fun γ ↦ (List.finRange k).map (fun i ↦ γ i)) = T)
    (hcov : (L.all fun w ↦ T.any fun t ↦ isShufflePermSquareTable t w) = true) :
    IsPermCoveringSet k k X.toFinset := by
  have hsub : L.toFinset ⊆ canonicalWords k := by
    intro w hw; rw [mem_toFinset] at hw
    exact mem_canonicalWords.mpr (isCanonicalWord_of_isCanonicalBool
      ((List.all_eq_true.mp hcan) w hw))
  have hfin_eq : L.toFinset = canonicalWords k :=
    Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hnodup, hlen])
  rw [isPermCoveringSet_iff_forall_canonicalWords]
  intro w hw
  rw [← hfin_eq, mem_toFinset] at hw
  have hany := (List.all_eq_true.mp hcov) w hw
  rw [List.any_eq_true] at hany
  obtain ⟨t, htT, hbool⟩ := hany
  rw [← hT, mem_map] at htT
  obtain ⟨γ, hγX, rfl⟩ := htT
  have hcan_w := isCanonicalWord_of_isCanonicalBool ((List.all_eq_true.mp hcan) w hw)
  exact ⟨γ, mem_toFinset.mpr hγX, (isShufflePermSquare_iff_rainbowTable hcan_w.1).mpr hbool⟩

/-- Exact covering number $m_2(2) = 2$ (Proposition 2). -/
theorem minPermCoverSize_two_two : minPermCoverSize 2 2 = 2 := by
  have hup : minPermCoverSize 2 2 ≤ 2 := by
    refine (minPermCoverSize_le_of_isPermCoveringSet (isPermCoveringSet_univ 2 2)).trans ?_
    simp [Fintype.card_perm]
  let ws₂ : List (List (Fin 2)) := [[0, 0, 1, 1], [0, 1, 1, 0]]
  have hlow : 2 ≤ minPermCoverSize 2 2 := by
    refine le_minPermCoverSize_of_disjoint_tables ws₂ (by decide) ?_ (by decide) ?_
    · intro w hw
      rw [mem_evenWords]
      have : w = [0, 0, 1, 1] ∨ w = [0, 1, 1, 0] := by simpa [ws₂] using hw
      rcases this with rfl | rfl <;> decide
    · intro w hw a
      have : w = [0, 0, 1, 1] ∨ w = [0, 1, 1, 0] := by simpa [ws₂] using hw
      rcases this with rfl | rfl <;> fin_cases a <;> decide
  omega

/-- Exact covering number $m_3(3) = 5$ (Proposition 2, Table 3). -/
theorem minPermCoverSize_three_three : minPermCoverSize 3 3 = 5 := by
  let X₃ : List (Equiv.Perm (Fin 3)) :=
    [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, finRotate 3]
  let T₃ : List (List (Fin 3)) :=
    [[0, 1, 2], [1, 0, 2], [2, 1, 0], [0, 2, 1], [1, 2, 0]]
  have hup : minPermCoverSize 3 3 ≤ 5 := by
    have hcov : IsPermCoveringSet 3 3 X₃.toFinset := by
      refine coveringSet_of_canonicalTables (canonicalWordsList 3) (by decide) (by decide) ?_
        X₃ T₃ (by decide) (by decide)
      rw [card_canonicalWords_three]; decide
    have hle := minPermCoverSize_le_of_isPermCoveringSet hcov
    have hcard : X₃.toFinset.card ≤ 5 := (List.toFinset_card_le X₃).trans (by decide)
    omega
  let ws₃ : List (List (Fin 3)) :=
    [[0, 0, 1, 1, 2, 2], [0, 0, 1, 2, 2, 1], [0, 1, 1, 0, 2, 2],
     [0, 1, 1, 2, 2, 0], [0, 1, 2, 2, 1, 0]]
  have hlow : 5 ≤ minPermCoverSize 3 3 := by
    refine le_minPermCoverSize_of_disjoint_tables ws₃ (by decide) ?_ (by decide) ?_
    · intro w hw
      rw [mem_evenWords]
      have : ∀ u ∈ ws₃, u.length = 6 ∧ ∀ a : Fin 3, Even (u.count a) := by decide
      exact this w hw
    · intro w hw a
      have : ∀ u ∈ ws₃, ∀ b : Fin 3, u.count b = 2 := by decide
      exact this w hw a
  omega

/-- The explicit $14$-permutation minimal covering set for $k = n = 4$ from Table 4. -/
def tableFourPerms : Finset (Equiv.Perm (Fin 4)) :=
  ([1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
    Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 1 2,
    finRotate 4] : List (Equiv.Perm (Fin 4))).toFinset

/-- `tableFourPerms` contains $14$ distinct permutations in $S_4$. -/
theorem card_tableFourPerms : tableFourPerms.card = 14 := by decide

/-- `tableFourPerms` is a covering set for all even $4$-ary words of length $8$. -/
theorem isPermCoveringSet_tableFourPerms : IsPermCoveringSet 4 4 tableFourPerms := by
  let X₄ : List (Equiv.Perm (Fin 4)) :=
    [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
     Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
     Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2,
     Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 2 3,
     Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 1 2,
     finRotate 4]
  let T₄ : List (List (Fin 4)) :=
    [[0, 1, 2, 3], [1, 0, 2, 3], [2, 1, 0, 3], [3, 1, 2, 0],
     [0, 2, 1, 3], [0, 3, 2, 1], [0, 1, 3, 2], [1, 0, 3, 2],
     [3, 2, 1, 0], [0, 2, 3, 1], [2, 1, 3, 0], [1, 3, 2, 0],
     [1, 2, 0, 3], [1, 2, 3, 0]]
  have hC₄ : (canonicalWords 4).card = 105 := by rw [card_canonicalWords]; decide
  refine coveringSet_of_canonicalTables (canonicalWordsList 4) (by decide) (by decide) ?_
    X₄ T₄ (by decide) (by decide)
  rw [hC₄]; decide

/-- Exact covering number $m_4(4) = 14$ (Proposition 2, Table 4). -/
theorem minPermCoverSize_four_four : minPermCoverSize 4 4 = 14 := by
  have hup : minPermCoverSize 4 4 ≤ 14 := by
    have hle := minPermCoverSize_le_of_isPermCoveringSet isPermCoveringSet_tableFourPerms
    rw [card_tableFourPerms] at hle
    exact hle
  let P₄ : List (List (Fin 4)) :=
    [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
     [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
     [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
     [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]
  let ws₄ : List (List (Fin 4)) :=
    [[0, 0, 1, 1, 2, 2, 3, 3], [0, 0, 1, 1, 2, 3, 3, 2], [0, 0, 1, 2, 2, 1, 3, 3],
     [0, 0, 1, 2, 2, 3, 3, 1], [0, 0, 1, 2, 3, 3, 2, 1], [0, 1, 1, 0, 2, 2, 3, 3],
     [0, 1, 1, 0, 2, 3, 3, 2], [0, 1, 1, 2, 2, 0, 3, 3], [0, 1, 1, 2, 2, 3, 3, 0],
     [0, 1, 1, 2, 3, 3, 2, 0], [0, 1, 2, 2, 1, 0, 3, 3], [0, 1, 2, 2, 1, 3, 3, 0],
     [0, 1, 2, 3, 3, 2, 1, 0], [0, 1, 2, 2, 3, 3, 0, 1]]
  have hP₄_all : (P₄.all fun t ↦
      (ws₄.filter fun w ↦ isShufflePermSquareTable t w).length ≤ 1) = true := by decide
  have hmem_P₄ : ∀ γ : Equiv.Perm (Fin 4), (List.finRange 4).map (fun i ↦ γ i) ∈ P₄ := by
    intro γ
    have hcheck : ((List.finRange 4).all fun a ↦ (List.finRange 4).all fun b ↦
        (List.finRange 4).all fun c ↦ (List.finRange 4).all fun d ↦
        !(a != b && a != c && a != d && b != c && b != d && c != d) ||
        P₄.contains [a, b, c, d]) = true := by decide
    simp only [List.all_eq_true, mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', contains_iff_mem] at hcheck
    have hmem := hcheck (γ 0) (γ 1) (γ 2) (γ 3)
    have hne : (γ 0 != γ 1 && γ 0 != γ 2 && γ 0 != γ 3 &&
        γ 1 != γ 2 && γ 1 != γ 3 && γ 2 != γ 3) = true := by
      simp [γ.injective.ne (by decide : (0 : Fin 4) ≠ 1),
        γ.injective.ne (by decide : (0 : Fin 4) ≠ 2),
        γ.injective.ne (by decide : (0 : Fin 4) ≠ 3),
        γ.injective.ne (by decide : (1 : Fin 4) ≠ 2),
        γ.injective.ne (by decide : (1 : Fin 4) ≠ 3),
        γ.injective.ne (by decide : (2 : Fin 4) ≠ 3)]
    rcases hmem with hfalse | hok
    · exact absurd hne (by rw [hfalse]; decide)
    · simpa [finRange_succ] using hok
  have hlow : 14 ≤ minPermCoverSize 4 4 := by
    refine le_minPermCoverSize_of_disjoint_tables ws₄ (by decide) ?_ ?_ ?_
    · intro w hw
      rw [mem_evenWords]
      have : ∀ u ∈ ws₄, u.length = 8 ∧ ∀ a : Fin 4, Even (u.count a) := by decide
      exact this w hw
    · intro γ
      have hall := List.all_eq_true.mp hP₄_all
        ((List.finRange 4).map (fun i ↦ γ i)) (hmem_P₄ γ)
      exact decide_eq_true_eq.mp hall
    · intro w hw a
      have : ∀ u ∈ ws₄, ∀ b : Fin 4, u.count b = 2 := by decide
      exact this w hw a
  omega

end Papers.arxiv_2308_13882
