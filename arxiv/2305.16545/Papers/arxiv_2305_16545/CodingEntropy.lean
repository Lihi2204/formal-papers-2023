module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Coleman, David Torres Ramos, Vihan
   Lakshman, Chen Luo, Anshumali Shrivastava, "CARAMEL: A Succinct Read-Only Lookup Table via
   Compressed Static Functions", arXiv:2305.16545, https://arxiv.org/abs/2305.16545. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Mathlib.InformationTheory.Coding.UniquelyDecodable
public import Papers.arxiv_2305_16545.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CARAMEL: Huffman Optimality, Empirical Entropy Coding Bounds, and 2D vs. Flat Entropy

This module formalizes:
* Theorem 3 (`\label{thm:HuffmanOptimality}`, `main.tex:723-728`): optimality of Huffman codes over
  all uniquely decodable binary codes, directly recalling
  `Cslib.Algorithms.Lean.Huffman.huffman_optimal_isUniquelyDecodable`.
* Code-tree structural bounds needed by the Bloom-threshold proof (`main.tex:758-765`): minimum leaf
  depth `≥ 1` for `≥ 2` symbols, `T.maxDepth ≤ z - 1`, and exact depth `1` for any strictly
  majority symbol (`f(v₀) > ∑_{v ≠ v₀} f(v)`).
* Shannon source coding bounds relating empirical entropy `H₀(V)` to prefix-free and uniquely
  decodable codeword lengths (`main.tex:301, 467`).
* The 2D-vs-flat column entropy inequality (`main.tex:375`) and its concrete two-column strict
  improvement witness.
* The formalization-note counterexample for the literal `1 / #(v)` entropy formula printed in
  Definition 2 (`main.tex:255`) and Definition 3 (`main.tex:530`).
-/

public section

namespace Papers.arxiv_2305_16545

open Cslib.Algorithms.Lean.Huffman
open scoped BigOperators

section HuffmanOptimality

variable {Val : Type*}

/-- Theorem 3 (`\label{thm:HuffmanOptimality}`, `main.tex:723-728`): given nonnegative frequencies
`f` on a nonempty list of distinct values `syms`, the Huffman tree `T` returned by
`Cslib.Algorithms.Lean.Huffman.huffman f syms` achieves weighted codeword length at most that of
any injective uniquely decodable binary code `code` on `syms`. -/
theorem huffman_optimality {Val : Type} {syms : List Val} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {f : Val → ℕ} {T : CodeTree Val} (hT : huffman f syms = some T)
    {code : Val → List Bool} (hinj : Set.InjOn code {v | v ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {v | v ∈ syms})) :
    T.weightedPathLength f ≤ (syms.map fun v => (code v).length * f v).sum := by
  simpa only [smul_eq_mul] using
    huffman_optimal_isUniquelyDecodable hne hnodup (fun _ _ => Nat.zero_le _) hT hinj hud

/-- Lookup of a symbol's codeword length in a `CodeTree` (returning `0` if absent). -/
def codeTreeLength [DecidableEq Val] (T : CodeTree Val) (v : Val) : ℕ :=
  match T.leafDepths.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => 0

private theorem codeTreeLength_eq_of_mem_leafDepths [DecidableEq Val] {T : CodeTree Val}
    (hnodup : T.leaves.Nodup) {v : Val} {d : ℕ} (hmem : (v, d) ∈ T.leafDepths) :
    codeTreeLength T v = d := by
  unfold codeTreeLength
  cases hfind : T.leafDepths.find? (fun p => p.1 == v) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind (v, d) hmem
    simp at hnone
  | some p =>
    have hp_mem : p ∈ T.leafDepths := List.mem_of_find?_eq_some hfind
    have hp_eq : p.1 = v := by simpa using List.find?_some hfind
    have hfst : T.leafDepths.map Prod.fst = T.leaves := T.map_fst_leafDepths
    have hnodup' : (T.leafDepths.map Prod.fst).Nodup := hfst ▸ hnodup
    have hpeq : p = (v, d) := by
      have hidx_eq : ∀ {xs : List (Val × ℕ)}, (xs.map Prod.fst).Nodup →
          ∀ {a b : Val × ℕ}, a ∈ xs → b ∈ xs → a.1 = b.1 → a = b := by
        intro xs hnd a b ha hb hab
        induction xs with
        | nil => cases ha
        | cons x xs ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
          rcases List.mem_cons.mp ha with rfl | ha' <;>
            rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; exact hnd.1 ⟨b, hb', hab.symm⟩
          · exfalso; exact hnd.1 ⟨a, ha', hab⟩
          · exact ih hnd.2 ha' hb'
      exact hidx_eq hnodup' hp_mem hmem hp_eq
    simp [hpeq]

/-- Weighted path length of a duplicate-free `CodeTree` equals the Finset sum of `f v * l_T(v)`. -/
theorem weightedPathLength_eq_finsetSum [DecidableEq Val] {s : Finset Val} {T : CodeTree Val}
    (hperm : T.leaves.Perm s.toList) (f : Val → ℕ) :
    T.weightedPathLength f = ∑ v ∈ s, f v * codeTreeLength T v := by
  have hnodup : T.leaves.Nodup := hperm.nodup_iff.mpr s.nodup_toList
  rw [CodeTree.weightedPathLength_eq_sum_leafDepths]
  have hmap_eq : (T.leafDepths.map fun p => p.2 • f p.1) =
      T.leaves.map fun v => f v * codeTreeLength T v := by
    rw [← CodeTree.map_fst_leafDepths T, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_def, smul_eq_mul]
    rw [codeTreeLength_eq_of_mem_leafDepths hnodup hp, mul_comm]
  rw [hmap_eq, (hperm.map _).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Indexed Finset form of Theorem 3 (`\label{thm:HuffmanOptimality}`, `main.tex:723-728`):
`∑ i : Fin z, f i * l_H(i) ≤ ∑ i : Fin z, f i * l'(i)` for any injective uniquely decodable
binary code on `Fin z` (`z ≥ 1`). -/
theorem huffman_optimality_fin {z : ℕ} (hz : 0 < z) (f : Fin z → ℕ)
    {T : CodeTree (Fin z)} (hT : huffman f (List.finRange z) = some T)
    {code : Fin z → List Bool} (hinj : Function.Injective code)
    (hud : InformationTheory.IsUniquelyDecodable (Set.range code)) :
    ∑ i : Fin z, f i * codeTreeLength T i ≤ ∑ i : Fin z, f i * (code i).length := by
  have hne : List.finRange z ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  obtain ⟨T', hT', _, hperm'⟩ := huffman_spec hne (fun _ _ => Nat.zero_le (f _))
  have hTeq : T' = T := Option.some.inj (hT'.symm.trans hT)
  subst hTeq
  have hperm_univ : T'.leaves.Perm (Finset.univ : Finset (Fin z)).toList :=
    hperm'.trans (List.perm_ext_iff_of_nodup (List.nodup_finRange z) Finset.univ.nodup_toList
      |>.mpr fun i => by simp)
  rw [← weightedPathLength_eq_finsetSum hperm_univ f]
  have himg : code '' {i : Fin z | i ∈ List.finRange z} = Set.range code := by
    ext w
    simp
  have hopt := huffman_optimality hne (List.nodup_finRange z) hT
    (fun a _ b _ hab => hinj hab) (himg.symm ▸ hud)
  refine hopt.trans_eq ?_
  have hperm_sum :=
    ((List.perm_ext_iff_of_nodup (List.nodup_finRange z) Finset.univ.nodup_toList).mpr
      (fun i => by simp)).map (fun i => (code i).length * f i)
  rw [hperm_sum.sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∑ i : Fin z, (code i).length * f i = ∑ i : Fin z, f i * (code i).length
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- In any full binary tree with at least `2` leaves, every leaf has depth at least `1`. -/
theorem one_le_depth_of_two_le_leaves {T : CodeTree Val} (h2 : 2 ≤ T.leaves.length)
    {p : Val × ℕ} (hp : p ∈ T.leafDepths) : 1 ≤ p.2 := by
  cases T with
  | leaf a => simp at h2
  | branch l r =>
    simp only [CodeTree.leafDepths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;> omega

/-- In any full binary tree with at least `2` distinct leaves, `codeTreeLength T v ≥ 1` for every
leaf symbol `v`. -/
theorem one_le_codeTreeLength_of_two_le [DecidableEq Val] {T : CodeTree Val}
    (hnodup : T.leaves.Nodup) (h2 : 2 ≤ T.leaves.length) {v : Val} (hv : v ∈ T.leaves) :
    1 ≤ codeTreeLength T v := by
  rw [← CodeTree.map_fst_leafDepths T, List.mem_map] at hv
  rcases hv with ⟨⟨a, d⟩, hmem, rfl⟩
  rw [codeTreeLength_eq_of_mem_leafDepths hnodup hmem]
  exact one_le_depth_of_two_le_leaves h2 hmem

/-- Every full binary tree on `z` leaves has maximum depth at most `z - 1`. -/
theorem codeTree_maxDepth_le_pred_leaves (T : CodeTree Val) :
    T.maxDepth ≤ T.leaves.length - 1 := by
  induction T with
  | leaf _ => simp [CodeTree.maxDepth]
  | branch l r ihl ihr =>
    have hl := l.one_le_length_leaves
    have hr := r.one_le_length_leaves
    simp only [CodeTree.maxDepth, CodeTree.leaves_branch, List.length_append]
    omega

/-- Auxiliary dominance lemma for Huffman builds: if a forest `F` contains a tree `t₀` whose
weight strictly exceeds the total weight of the remaining trees `F_rest` (nonempty), then any
Huffman build on `F` places `t₀` as a direct child of the root (depth `1`). -/
theorem isHuffmanBuild_dominant_child {f : Val → ℕ} {t₀ : CodeTree Val}
    {F F_rest : List (CodeTree Val)} {T : CodeTree Val}
    (hbuild : IsHuffmanBuild f F T)
    (hperm : F.Perm (t₀ :: F_rest))
    (hrest_ne : F_rest ≠ [])
    (hdom : (F_rest.map (CodeTree.weight f)).sum < t₀.weight f) :
    ∃ T_rest : CodeTree Val,
      (T = .branch t₀ T_rest ∨ T = .branch T_rest t₀) ∧
      IsHuffmanBuild f F_rest T_rest := by
  induction hbuild generalizing F_rest with
  | single t =>
    have hlen := hperm.length_eq
    cases F_rest with
    | nil => exact absurd rfl hrest_ne
    | cons _ _ => simp at hlen
  | @step F F_rem t₁ t₂ T hmin hnext ih =>
    have hpair_perm : (t₁ :: t₂ :: F_rem).Perm (t₀ :: F_rest) := hmin.perm.symm.trans hperm
    rcases F_rest with _ | ⟨u, us⟩
    · exact absurd rfl hrest_ne
    · cases us with
      | nil =>
        -- Only two trees total: `t₀` and `u`, so `{t₁, t₂} = {t₀, u}` and `F_rem = []`.
        have hlen := hpair_perm.length_eq
        simp only [List.length_cons, List.length_nil] at hlen
        have hrem_nil : F_rem = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrem_nil
        cases hnext with
        | single _ =>
          have hmem : t₀ ∈ [t₁, t₂] := hpair_perm.symm.subset List.mem_cons_self
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hu : t₂ = u :=
              List.singleton_inj.mp ((List.Perm.cons_inv hpair_perm).eq_singleton)
            subst hu
            exact ⟨t₂, Or.inl rfl, .single t₂⟩
          · have h2 : t₀ = t₂ := List.mem_singleton.mp hmem'
            subst h2
            have hu : t₁ = u := List.singleton_inj.mp
              ((List.Perm.cons_inv (List.Perm.swap t₁ t₀ [] |>.trans hpair_perm)).eq_singleton)
            subst hu
            exact ⟨t₁, Or.inr rfl, .single t₁⟩
        | step hmin' _ =>
          have hlen' := hmin'.perm.length_eq
          simp at hlen'
      | cons v vs =>
        -- At least 3 trees total: neither `t₁` nor `t₂` can be `t₀` because `t₀` is heavier than
        -- every tree in `u :: v :: vs` (and at least one of those lies in `F_rem`).
        have hlt_all : ∀ t ∈ (u :: v :: vs), t.weight f < t₀.weight f := by
          intro t ht
          have hle : t.weight f ≤ ((u :: v :: vs).map (CodeTree.weight f)).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem ht)
          exact lt_of_le_of_lt hle hdom
        have ht₁_ne : t₁ ≠ t₀ := by
          intro heq
          subst heq
          have hFrem_ne : F_rem ≠ [] := by
            intro hnil
            subst hnil
            have hlen := hpair_perm.length_eq
            simp at hlen
          obtain ⟨w, hw_rem⟩ := List.exists_mem_of_ne_nil F_rem hFrem_ne
          have hw_in : w ∈ u :: v :: vs := by
            have h1 : (t₂ :: F_rem).Perm (u :: v :: vs) := List.Perm.cons_inv hpair_perm
            exact h1.subset (List.mem_cons_of_mem t₂ hw_rem)
          have hle := (hmin.weight_le w hw_rem).1
          have hlt := hlt_all w hw_in
          omega
        have ht₂_ne : t₂ ≠ t₀ := by
          intro heq
          subst heq
          have hFrem_ne : F_rem ≠ [] := by
            intro hnil
            subst hnil
            have hlen := hpair_perm.length_eq
            simp at hlen
          obtain ⟨w, hw_rem⟩ := List.exists_mem_of_ne_nil F_rem hFrem_ne
          have hw_in : w ∈ u :: v :: vs := by
            have h1 : (t₁ :: F_rem).Perm (u :: v :: vs) :=
              List.Perm.cons_inv ((List.Perm.swap t₁ t₂ F_rem).trans hpair_perm)
            exact h1.subset (List.mem_cons_of_mem t₁ hw_rem)
          have hle := (hmin.weight_le w hw_rem).2
          have hlt := hlt_all w hw_in
          omega
        have ht₀_rem : t₀ ∈ F_rem := by
          have hmem : t₀ ∈ t₁ :: t₂ :: F_rem := hpair_perm.symm.subset List.mem_cons_self
          rcases List.mem_cons.mp hmem with h1 | h23
          · exact absurd h1.symm ht₁_ne
          · rcases List.mem_cons.mp h23 with h2 | h3
            · exact absurd h2.symm ht₂_ne
            · exact h3
        rcases List.append_of_mem ht₀_rem with ⟨p, q, hFrem_eq⟩
        subst hFrem_eq
        have hrem_perm : (p ++ t₀ :: q).Perm (t₀ :: (p ++ q)) := List.perm_middle
        have hFrest_perm : (u :: v :: vs).Perm (t₁ :: t₂ :: (p ++ q)) := by
          have h1 : (t₀ :: (t₁ :: t₂ :: (p ++ q))).Perm (t₀ :: (u :: v :: vs)) := by
            have hA : (t₁ :: t₂ :: (p ++ t₀ :: q)).Perm (t₀ :: (t₁ :: t₂ :: (p ++ q))) :=
              (hrem_perm.cons t₂ |>.cons t₁).trans
                (List.perm_middle (l₁ := [t₁, t₂]) (a := t₀) (l₂ := p ++ q))
            exact hA.symm.trans hpair_perm
          exact (List.Perm.cons_inv h1).symm
        have hnext_perm : (CodeTree.branch t₁ t₂ :: (p ++ t₀ :: q)).Perm
            (t₀ :: (CodeTree.branch t₁ t₂ :: (p ++ q))) :=
          (hrem_perm.cons _).trans (List.Perm.swap _ _ _)
        have hdom' : ((CodeTree.branch t₁ t₂ :: (p ++ q)).map (CodeTree.weight f)).sum <
            t₀.weight f := by
          have hsum_eq : ((u :: v :: vs).map (CodeTree.weight f)).sum =
              ((CodeTree.branch t₁ t₂ :: (p ++ q)).map (CodeTree.weight f)).sum := by
            rw [(hFrest_perm.map (CodeTree.weight f)).sum_eq]
            simp only [List.map_cons, List.sum_cons, CodeTree.weight_branch]
            omega
          omega
        rcases ih hnext_perm (List.cons_ne_nil _ _) hdom' with ⟨T_rest, hshape, hbuild_rest⟩
        refine ⟨T_rest, hshape, .step ?_ hbuild_rest⟩
        refine ⟨hFrest_perm, fun t ht => ?_⟩
        exact hmin.weight_le t (by
          rcases List.mem_append.mp ht with hp | hq
          · exact List.mem_append_left _ hp
          · exact List.mem_append_right _ (List.mem_cons_of_mem t₀ hq))

/-- When the dominant value `v₀` accounts for strictly more than half of the total weight
(`∑_{v ≠ v₀} f(v) < f(v₀)`, i.e. `α > 1/2`), every Huffman tree assigns `v₀` codeword length `1`
(justifying `l₀ = 1` in `main.tex:765`). -/
theorem huffman_dominant_length_one [DecidableEq Val] {syms : List Val}
    (hnodup : syms.Nodup) (h2 : 2 ≤ syms.length) {v₀ : Val} (hv₀ : v₀ ∈ syms)
    {f : Val → ℕ} (hdom : ((syms.erase v₀).map f).sum < f v₀)
    {T : CodeTree Val} (hbuild : IsHuffmanBuild f (syms.map .leaf) T) :
    codeTreeLength T v₀ = 1 := by
  have hperm_syms : syms.Perm (v₀ :: syms.erase v₀) := List.perm_cons_erase hv₀
  have herase_ne : (syms.erase v₀).map CodeTree.leaf ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    have hlen2 := hperm_syms.length_eq
    simp only [List.length_map, List.length_nil] at hlen
    simp only [List.length_cons] at hlen2
    omega
  have hdom' : (((syms.erase v₀).map CodeTree.leaf).map (CodeTree.weight f)).sum <
      (CodeTree.leaf v₀).weight f := by
    simpa [List.map_map, Function.comp_def] using hdom
  obtain ⟨T_rest, hshape, _⟩ :=
    isHuffmanBuild_dominant_child hbuild (hperm_syms.map CodeTree.leaf) herase_ne hdom'
  have hT_nodup : T.leaves.Nodup := hbuild.leaves_perm.nodup_iff.mpr hnodup
  have hmem : (v₀, 1) ∈ T.leafDepths := by
    rcases hshape with rfl | rfl <;> simp [CodeTree.leafDepths]
  exact codeTreeLength_eq_of_mem_leafDepths hT_nodup hmem

end HuffmanOptimality

section SourceCodingBounds

variable {Val : Type*}

/-- **Shannon Source Coding Lower Bound**: for any nonempty multiset `V` and any injective
uniquely decodable binary code `code` on `V.toFinset`,
`N * H₀(V) ≤ ∑ v ∈ supp(V), #(v) * |code(v)|`. -/
theorem mul_empiricalEntropy_le_sum_length_of_isUniquelyDecodable [DecidableEq Val]
    {V : Multiset Val} (hV : V ≠ 0) {code : Val → List Bool}
    (hinj : Set.InjOn code (V.toFinset : Set Val))
    (hud : InformationTheory.IsUniquelyDecodable (code '' (V.toFinset : Set Val))) :
    (V.card : ℝ) * empiricalEntropy V ≤
      ∑ v ∈ V.toFinset, (V.count v : ℝ) * ((code v).length : ℝ) := by
  have hcard_pos : (0 : ℝ) < V.card :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hV))
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Kraft-McMillan inequality for binary alphabet `Bool`.
  let S : Finset (List Bool) := V.toFinset.image code
  have hS_coe : (S : Set (List Bool)) = code '' (V.toFinset : Set Val) := Finset.coe_image
  have hkraft_S : ∑ w ∈ S, (1 / (Fintype.card Bool : ℝ)) ^ w.length ≤ 1 :=
    InformationTheory.IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one (hS_coe ▸ hud)
  have hkraft : ∑ v ∈ V.toFinset, (1 / 2 : ℝ) ^ (code v).length ≤ 1 := by
    have hsum_img : ∑ w ∈ S, (1 / (2 : ℝ)) ^ w.length =
        ∑ v ∈ V.toFinset, (1 / (2 : ℝ)) ^ (code v).length :=
      Finset.sum_image fun a ha b hb hab => hinj ha hb hab
    rw [Fintype.card_bool, Nat.cast_ofNat] at hkraft_S
    rw [← hsum_img]
    exact hkraft_S
  -- Gibbs' inequality: `∑ p_v * ln(2^{-l_v} / p_v) ≤ ∑ p_v * (2^{-l_v} / p_v - 1) ≤ 0`.
  have hgibbs : ∑ v ∈ V.toFinset, ((V.count v : ℝ) / (V.card : ℝ)) *
      Real.log (((1 / 2 : ℝ) ^ (code v).length) / ((V.count v : ℝ) / (V.card : ℝ))) ≤ 0 := by
    have hterm : ∀ v ∈ V.toFinset,
        ((V.count v : ℝ) / (V.card : ℝ)) *
            Real.log (((1 / 2 : ℝ) ^ (code v).length) / ((V.count v : ℝ) / (V.card : ℝ))) ≤
          (1 / 2 : ℝ) ^ (code v).length - (V.count v : ℝ) / (V.card : ℝ) := by
      intro v hv
      have hcnt_pos : (0 : ℝ) < V.count v :=
        Nat.cast_pos.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv))
      have hp_pos : (0 : ℝ) < (V.count v : ℝ) / (V.card : ℝ) := div_pos hcnt_pos hcard_pos
      have hratio_pos : (0 : ℝ) <
          ((1 / 2 : ℝ) ^ (code v).length) / ((V.count v : ℝ) / (V.card : ℝ)) := by
        positivity
      have hle := Real.log_le_sub_one_of_pos hratio_pos
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hp_pos)
      calc
        ((V.count v : ℝ) / (V.card : ℝ)) *
            Real.log (((1 / 2 : ℝ) ^ (code v).length) / ((V.count v : ℝ) / (V.card : ℝ)))
          ≤ ((V.count v : ℝ) / (V.card : ℝ)) *
              (((1 / 2 : ℝ) ^ (code v).length) / ((V.count v : ℝ) / (V.card : ℝ)) - 1) := hmul
        _ = (1 / 2 : ℝ) ^ (code v).length - (V.count v : ℝ) / (V.card : ℝ) := by
            field_simp [ne_of_gt hp_pos]
    calc
      ∑ v ∈ V.toFinset, ((V.count v : ℝ) / (V.card : ℝ)) *
          Real.log (((1 / 2 : ℝ) ^ (code v).length) / ((V.count v : ℝ) / (V.card : ℝ)))
        ≤ ∑ v ∈ V.toFinset, ((1 / 2 : ℝ) ^ (code v).length - (V.count v : ℝ) / (V.card : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (∑ v ∈ V.toFinset, (1 / 2 : ℝ) ^ (code v).length) -
          (∑ v ∈ V.toFinset, (V.count v : ℝ) / (V.card : ℝ)) := Finset.sum_sub_distrib _ _
      _ ≤ 1 - 1 := by
          have hsum_p : ∑ v ∈ V.toFinset, (V.count v : ℝ) / (V.card : ℝ) = 1 := by
            rw [← Finset.sum_div]
            have hnat : ∑ v ∈ V.toFinset, V.count v = V.card := Multiset.toFinset_sum_count_eq V
            have hreal : (∑ v ∈ V.toFinset, (V.count v : ℝ)) = (V.card : ℝ) := by
              exact_mod_cast hnat
            rw [hreal, div_self (ne_of_gt hcard_pos)]
          linarith
      _ = 0 := sub_self 1
  -- Expand `log((1/2)^l / p_v) = log(N / #(v)) - l * log 2` and scale by `N / log 2`.
  have hexpand : ∑ v ∈ V.toFinset, ((V.count v : ℝ) / (V.card : ℝ)) *
      Real.log (((1 / 2 : ℝ) ^ (code v).length) / ((V.count v : ℝ) / (V.card : ℝ))) =
      Real.log 2 * (empiricalEntropy V -
        (∑ v ∈ V.toFinset, (V.count v : ℝ) * ((code v).length : ℝ)) / (V.card : ℝ)) := by
    rw [empiricalEntropy_eq_sum hV, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hcnt_pos : (0 : ℝ) < V.count v :=
      Nat.cast_pos.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv))
    have hp_pos : (0 : ℝ) < (V.count v : ℝ) / (V.card : ℝ) := div_pos hcnt_pos hcard_pos
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (code v).length := by positivity
    rw [Real.log_div (ne_of_gt hpow_pos) (ne_of_gt hp_pos), Real.log_pow, one_div, Real.log_inv,
      Real.log_div (ne_of_gt hcnt_pos) (ne_of_gt hcard_pos), Real.logb,
      Real.log_div (ne_of_gt hcard_pos) (ne_of_gt hcnt_pos)]
    field_simp [ne_of_gt hlog2_pos, ne_of_gt hcard_pos]
    ring
  rw [hexpand] at hgibbs
  have hsub : empiricalEntropy V -
      (∑ v ∈ V.toFinset, (V.count v : ℝ) * ((code v).length : ℝ)) / (V.card : ℝ) ≤ 0 :=
    nonpos_of_mul_nonpos_right hgibbs hlog2_pos
  have hdiv : empiricalEntropy V ≤
      (∑ v ∈ V.toFinset, (V.count v : ℝ) * ((code v).length : ℝ)) / (V.card : ℝ) := by linarith
  exact (le_div_iff₀' hcard_pos).mp hdiv

/-- **Shannon–Huffman Upper Bound**: for any nonempty multiset `V`, the Huffman tree `T` built for
the symbol counts `V.count` on `V.toFinset.toList` satisfies
`T.weightedPathLength (V.count ·) < N * (H₀(V) + 1)` (`main.tex:301`). -/
theorem huffman_weightedPathLength_lt_entropy_add_one {Val : Type} [DecidableEq Val]
    {V : Multiset Val} (hV : V ≠ 0) {T : CodeTree Val}
    (hT : huffman (fun v => V.count v) V.toFinset.toList = some T) :
    ((T.weightedPathLength (fun v => V.count v) : ℕ) : ℝ) <
      (V.card : ℝ) * (empiricalEntropy V + 1) := by
  have hcard_pos : (0 : ℝ) < V.card :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hV))
  have hne : V.toFinset.toList ≠ [] := by
    intro hnil
    have hemp : V.toFinset = ∅ := Finset.toList_eq_nil.mp hnil
    have h0 : V = 0 := Multiset.toFinset_eq_empty.mp hemp
    exact hV h0
  let ℓ : Val → ℕ := fun v => Nat.ceil (Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)))
  -- Verify Kraft's inequality for Shannon-Fano lengths `ℓ`.
  have hkraft : ∑ v ∈ V.toFinset, (1 / 2 : ℝ) ^ ℓ v ≤ 1 := by
    have hterm : ∀ v ∈ V.toFinset, (1 / 2 : ℝ) ^ ℓ v ≤ (V.count v : ℝ) / (V.card : ℝ) := by
      intro v hv
      have hcnt_pos : (0 : ℝ) < V.count v :=
        Nat.cast_pos.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv))
      have hratio_pos : (0 : ℝ) < (V.card : ℝ) / (V.count v : ℝ) := div_pos hcard_pos hcnt_pos
      have hle_ceil : Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)) ≤ (ℓ v : ℝ) := Nat.le_ceil _
      have hrpow : (V.card : ℝ) / (V.count v : ℝ) ≤ (2 : ℝ) ^ (ℓ v) := by
        rw [← Real.rpow_natCast (2 : ℝ) (ℓ v)]
        exact (Real.logb_le_iff_le_rpow (by norm_num) hratio_pos).mp hle_ceil
      have hinv : ((2 : ℝ) ^ (ℓ v))⁻¹ ≤ ((V.card : ℝ) / (V.count v : ℝ))⁻¹ :=
        inv_anti₀ hratio_pos hrpow
      simpa only [one_div, inv_pow, inv_div] using hinv
    calc
      ∑ v ∈ V.toFinset, (1 / 2 : ℝ) ^ ℓ v
        ≤ ∑ v ∈ V.toFinset, (V.count v : ℝ) / (V.card : ℝ) := Finset.sum_le_sum hterm
      _ = 1 := by
          rw [← Finset.sum_div]
          have hnat : ∑ v ∈ V.toFinset, V.count v = V.card := Multiset.toFinset_sum_count_eq V
          have hreal : (∑ v ∈ V.toFinset, (V.count v : ℝ)) = (V.card : ℝ) := by exact_mod_cast hnat
          rw [hreal, div_self (ne_of_gt hcard_pos)]
  -- Construct an injective prefix-free binary code of lengths `ℓ` via the Kraft converse.
  obtain ⟨code, hinj, hpf, hlen⟩ :=
    (exists_isPrefixFree_iff_kraft_le_one V.toFinset ℓ).mpr hkraft
  have hset_eq : {v : Val | v ∈ V.toFinset.toList} = (V.toFinset : Set Val) := by
    ext v; simp
  have hopt_nat : T.weightedPathLength (fun v => V.count v) ≤
      (V.toFinset.toList.map fun v => (code v).length • V.count v).sum :=
    huffman_optimal_isPrefixFree hne V.toFinset.nodup_toList (fun _ _ => Nat.zero_le _) hT
      (hset_eq.symm ▸ hinj) (hset_eq.symm ▸ hpf)
  have hopt_sum : ((T.weightedPathLength (fun v => V.count v) : ℕ) : ℝ) ≤
      ∑ v ∈ V.toFinset, (V.count v : ℝ) * (ℓ v : ℝ) := by
    have hnat_eq : (V.toFinset.toList.map fun v => (code v).length • V.count v).sum =
        ∑ v ∈ V.toFinset, V.count v * ℓ v := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      change ∑ v ∈ V.toFinset, (code v).length • V.count v = ∑ v ∈ V.toFinset, V.count v * ℓ v
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [smul_eq_mul, hlen v hv, mul_comm]
    rw [hnat_eq] at hopt_nat
    exact_mod_cast hopt_nat
  have hstrict : ∑ v ∈ V.toFinset, (V.count v : ℝ) * (ℓ v : ℝ) <
      ∑ v ∈ V.toFinset, (V.count v : ℝ) * (Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)) + 1) := by
    have hnonempty : V.toFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hV (Multiset.toFinset_eq_empty.mp hemp)
    refine Finset.sum_lt_sum_of_nonempty hnonempty fun v hv => ?_
    have hcnt_pos : (0 : ℝ) < V.count v :=
      Nat.cast_pos.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv))
    have hcnt_le : (V.count v : ℝ) ≤ V.card := Nat.cast_le.mpr (Multiset.count_le_card v V)
    have hlog_nonneg : 0 ≤ Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hcnt_pos).mpr hcnt_le)
    have hceil_lt : (ℓ v : ℝ) < Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)) + 1 :=
      Nat.ceil_lt_add_one hlog_nonneg
    exact mul_lt_mul_of_pos_left hceil_lt hcnt_pos
  have hrhs : ∑ v ∈ V.toFinset,
        (V.count v : ℝ) * (Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ)) + 1) =
      (V.card : ℝ) * (empiricalEntropy V + 1) := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_logb_inv_freq_eq_mul_empiricalEntropy]
    have hnat : ∑ v ∈ V.toFinset, V.count v = V.card := Multiset.toFinset_sum_count_eq V
    have hreal : (∑ v ∈ V.toFinset, (V.count v : ℝ)) = (V.card : ℝ) := by exact_mod_cast hnat
    rw [hreal]
  exact lt_of_le_of_lt hopt_sum (hrhs ▸ hstrict)

/-- Exact matching case from `main.tex:301`: if codeword lengths match `log₂(N / #(v))` for every
symbol in the support, then the sum of codeword lengths equals `N * H₀(V)`. -/
theorem sum_codeword_length_eq_mul_empiricalEntropy_of_dyadic [DecidableEq Val]
    (V : Multiset Val) (code : Val → List Bool)
    (hmatch : ∀ v ∈ V.toFinset,
      ((code v).length : ℝ) = Real.logb 2 ((V.card : ℝ) / (V.count v : ℝ))) :
    ∑ v ∈ V.toFinset, (V.count v : ℝ) * ((code v).length : ℝ) =
      (V.card : ℝ) * empiricalEntropy V := by
  rw [← sum_logb_inv_freq_eq_mul_empiricalEntropy]
  exact Finset.sum_congr rfl fun v hv => by rw [hmatch v hv]

end SourceCodingBounds

section TwoDVsFlatEntropy

variable {N m : ℕ} {Val : Type*}

private theorem count_flatMultiset_eq_sum_columns [DecidableEq Val]
    (A : Matrix (Fin N) (Fin m) Val) (v : Val) :
    (flatMultiset A).count v = ∑ j : Fin m, (columnMultiset A j).count v := by
  have hflat : (flatMultiset A).count v =
      ∑ p : Fin N × Fin m, if A p.1 p.2 = v then 1 else 0 := by
    rw [flatMultiset_eq_map, Multiset.count_map]
    change ((Finset.univ : Finset (Fin N × Fin m)).filter fun p => v = A p.1 p.2).card = _
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun _ _ => by simp [eq_comm]
  have hcol : ∀ j : Fin m, (columnMultiset A j).count v =
      ∑ i : Fin N, if A i j = v then 1 else 0 := by
    intro j
    rw [columnMultiset_eq_map, Multiset.count_map]
    change ((Finset.univ : Finset (Fin N)).filter fun i => v = A i j).card = _
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun _ _ => by simp [eq_comm]
  rw [hflat]
  simp_rw [hcol]
  exact Fintype.sum_prod_type_right _

/-- Expressing `empiricalEntropy V` over any superset `S ⊇ V.toFinset` via `Real.negMulLog`. -/
private theorem empiricalEntropy_eq_negMulLog_sum [DecidableEq Val]
    {V : Multiset Val} (hV : V ≠ 0) {S : Finset Val} (hS : V.toFinset ⊆ S) :
    empiricalEntropy V =
      (∑ v ∈ S, Real.negMulLog ((V.count v : ℝ) / (V.card : ℝ))) / Real.log 2 := by
  rw [empiricalEntropy_eq_sum hV, Finset.sum_div]
  rw [← Finset.sum_subset hS]
  · refine Finset.sum_congr rfl fun v hv => ?_
    have hcnt_pos : (0 : ℝ) < V.count v :=
      Nat.cast_pos.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv))
    have hcard_pos : (0 : ℝ) < V.card :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Multiset.card_eq_zero.mp hV))
    rw [Real.negMulLog, Real.logb, Real.log_div (ne_of_gt hcnt_pos) (ne_of_gt hcard_pos),
      Real.log_div (ne_of_gt hcard_pos) (ne_of_gt hcnt_pos)]
    ring
  · intro v _ hv_not
    have hzero : V.count v = 0 :=
      Multiset.count_eq_zero.mpr (fun hm => hv_not (Multiset.mem_toFinset.mpr hm))
    simp [hzero]

/-- **2D Column Entropy Beats a Single Flat CSF** (`main.tex:375`): for any `N × m` matrix `A`,
the sum of per-column empirical entropies is at most `m` times the empirical entropy of the
flattened matrix: `∑_{j=1}^m H₀(A_j) ≤ m * H₀(A_flat)`. -/
theorem totalColumnEntropy_le_mul_flat [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) :
    totalColumnEntropy A ≤ (m : ℝ) * empiricalEntropy (flatMultiset A) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [totalColumnEntropy_eq_sum]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hcol0 : ∀ j : Fin m, columnMultiset A j = 0 := fun j =>
      Multiset.card_eq_zero.mp (card_columnMultiset A j)
    have hflat0 : flatMultiset A = 0 :=
      Multiset.card_eq_zero.mp (by simp [card_flatMultiset])
    simp [totalColumnEntropy_eq_sum, hcol0, hflat0]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hflat_ne : flatMultiset A ≠ 0 := by
    intro h0
    have hc := congrArg Multiset.card h0
    simp only [card_flatMultiset, Multiset.card_zero, mul_eq_zero] at hc
    omega
  have hcol_ne : ∀ j : Fin m, columnMultiset A j ≠ 0 := by
    intro j h0
    have hc := congrArg Multiset.card h0
    simp only [card_columnMultiset, Multiset.card_zero] at hc
    omega
  let S : Finset Val := (flatMultiset A).toFinset
  have hcol_sub : ∀ j : Fin m, (columnMultiset A j).toFinset ⊆ S := by
    intro j v hv
    rw [Multiset.mem_toFinset] at hv ⊢
    rcases mem_columnMultiset.mp hv with ⟨i, rfl⟩
    exact mem_flatMultiset.mpr ⟨i, j, rfl⟩
  -- Rewrite both sides via `Real.negMulLog` over the common support `S`.
  have hlhs : totalColumnEntropy A =
      (∑ v ∈ S, ∑ j : Fin m,
        Real.negMulLog (((columnMultiset A j).count v : ℝ) / (N : ℝ))) / Real.log 2 := by
    rw [totalColumnEntropy_eq_sum]
    have hstep : ∀ j : Fin m, empiricalEntropy (columnMultiset A j) =
        (∑ v ∈ S, Real.negMulLog (((columnMultiset A j).count v : ℝ) / (N : ℝ))) / Real.log 2 :=
      fun j => by simpa [card_columnMultiset] using
        empiricalEntropy_eq_negMulLog_sum (hcol_ne j) (hcol_sub j)
    simp_rw [hstep, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hrhs : (m : ℝ) * empiricalEntropy (flatMultiset A) =
      (∑ v ∈ S, (m : ℝ) *
        Real.negMulLog (((flatMultiset A).count v : ℝ) / ((N * m : ℕ) : ℝ))) / Real.log 2 := by
    rw [empiricalEntropy_eq_negMulLog_sum hflat_ne Finset.Subset.rfl, card_flatMultiset,
      mul_div_assoc', Finset.mul_sum]
  rw [hlhs, hrhs]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (le_of_lt hlog2_pos)
  -- Pointwise Jensen inequality on `Real.negMulLog` (concave on `[0, ∞)`).
  have havg := Real.concaveOn_negMulLog.le_map_sum
    (t := (Finset.univ : Finset (Fin m)))
    (w := fun _ : Fin m => (m : ℝ)⁻¹)
    (p := fun j : Fin m => ((columnMultiset A j).count v : ℝ) / (N : ℝ))
    (fun _ _ => by positivity)
    (by simp [ne_of_gt hm_pos])
    (fun _ _ => Set.mem_Ici.mpr (by positivity))
  have hsum_p : (∑ j : Fin m, (m : ℝ)⁻¹ • (((columnMultiset A j).count v : ℝ) / (N : ℝ))) =
      ((flatMultiset A).count v : ℝ) / ((N * m : ℕ) : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    have hcnt : ((flatMultiset A).count v : ℝ) =
        ∑ j : Fin m, ((columnMultiset A j).count v : ℝ) := by
      exact_mod_cast count_flatMultiset_eq_sum_columns A v
    rw [hcnt, Nat.cast_mul]
    field_simp [ne_of_gt hm_pos, ne_of_gt hN_pos]
  rw [hsum_p] at havg
  simp only [smul_eq_mul, ← Finset.mul_sum] at havg
  have hmul := mul_le_mul_of_nonneg_left havg (le_of_lt hm_pos)
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_pos), one_mul] at hmul

/-- Total entropy-bit form of `totalColumnEntropy_le_mul_flat`:
`N * ∑_{j=1}^m H₀(A_j) ≤ (N * m) * H₀(A_flat)`. -/
theorem mul_totalColumnEntropy_le_mul_flat [DecidableEq Val] (A : Matrix (Fin N) (Fin m) Val) :
    (N : ℝ) * totalColumnEntropy A ≤ ((N * m : ℕ) : ℝ) * empiricalEntropy (flatMultiset A) := by
  have h := mul_le_mul_of_nonneg_left (totalColumnEntropy_le_mul_flat A) (Nat.cast_nonneg N)
  simpa [Nat.cast_mul, mul_assoc] using h

/-- Concrete witness verifying the two-column example in `main.tex:375`:
Column 0 has values `(0, 0, 1, 2)` with frequencies `(0.5, 0.25, 0.25)` (`H₀ = 3/2` bits),
Column 1 has values `(3, 3, 4, 5)` with frequencies `(0.5, 0.25, 0.25)` (`H₀ = 3/2` bits),
so the 2D sum of column entropies is `3` bits while `2 * H₀(flat) = 5` bits. -/
theorem two_col_strictly_better_witness :
    let A : Matrix (Fin 4) (Fin 2) ℤ := Matrix.of fun i j =>
      match j.1, i.1 with
      | 0, 0 => 0
      | 0, 1 => 0
      | 0, 2 => 1
      | 0, 3 => 2
      | _, 0 => 3
      | _, 1 => 3
      | _, 2 => 4
      | _, _ => 5
    totalColumnEntropy A = 3 ∧
      (2 : ℝ) * empiricalEntropy (flatMultiset A) = 5 ∧
      totalColumnEntropy A < (2 : ℝ) * empiricalEntropy (flatMultiset A) := by
  intro A
  have hcol0_eq : columnMultiset A 0 = ({0, 0, 1, 2} : Multiset ℤ) := by decide
  have hcol1_eq : columnMultiset A 1 = ({3, 3, 4, 5} : Multiset ℤ) := by decide
  have hflat_eq : flatMultiset A = ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ) := by decide
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, hlog2]; norm_num
  have hlog8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, hlog2]; norm_num
  have hH0 : empiricalEntropy (columnMultiset A 0) = 3 / 2 := by
    rw [hcol0_eq, empiricalEntropy_eq_sum (by decide)]
    have hsupp : ({0, 0, 1, 2} : Multiset ℤ).toFinset = {0, 1, 2} := by decide
    have hcard : ({0, 0, 1, 2} : Multiset ℤ).card = 4 := by decide
    have hc0 : Multiset.count (0 : ℤ) ({0, 0, 1, 2} : Multiset ℤ) = 2 := by decide
    have hc1 : Multiset.count (1 : ℤ) ({0, 0, 1, 2} : Multiset ℤ) = 1 := by decide
    have hc2 : Multiset.count (2 : ℤ) ({0, 0, 1, 2} : Multiset ℤ) = 1 := by decide
    rw [hsupp, hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hc0, hc1, hc2]
    norm_num [hlog2, hlog4]
  have hH1 : empiricalEntropy (columnMultiset A 1) = 3 / 2 := by
    rw [hcol1_eq, empiricalEntropy_eq_sum (by decide)]
    have hsupp : ({3, 3, 4, 5} : Multiset ℤ).toFinset = {3, 4, 5} := by decide
    have hcard : ({3, 3, 4, 5} : Multiset ℤ).card = 4 := by decide
    have hc3 : Multiset.count (3 : ℤ) ({3, 3, 4, 5} : Multiset ℤ) = 2 := by decide
    have hc4 : Multiset.count (4 : ℤ) ({3, 3, 4, 5} : Multiset ℤ) = 1 := by decide
    have hc5 : Multiset.count (5 : ℤ) ({3, 3, 4, 5} : Multiset ℤ) = 1 := by decide
    rw [hsupp, hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hc3, hc4, hc5]
    norm_num [hlog2, hlog4]
  have hHflat : empiricalEntropy (flatMultiset A) = 5 / 2 := by
    rw [hflat_eq, empiricalEntropy_eq_sum (by decide)]
    have hsupp : ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ).toFinset = {0, 1, 2, 3, 4, 5} := by decide
    have hcard : ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ).card = 8 := by decide
    have hc0 : Multiset.count (0 : ℤ) ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ) = 2 := by decide
    have hc1 : Multiset.count (1 : ℤ) ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ) = 1 := by decide
    have hc2 : Multiset.count (2 : ℤ) ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ) = 1 := by decide
    have hc3 : Multiset.count (3 : ℤ) ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ) = 2 := by decide
    have hc4 : Multiset.count (4 : ℤ) ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ) = 1 := by decide
    have hc5 : Multiset.count (5 : ℤ) ({0, 0, 1, 2, 3, 3, 4, 5} : Multiset ℤ) = 1 := by decide
    rw [hsupp, hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hc0, hc1, hc2, hc3, hc4, hc5]
    norm_num [hlog4, hlog8]
  have htot : totalColumnEntropy A = 3 := by
    rw [totalColumnEntropy_eq_sum, Fin.sum_univ_two, hH0, hH1]
    norm_num
  refine ⟨htot, by rw [hHflat]; norm_num, by rw [htot, hHflat]; norm_num⟩

end TwoDVsFlatEntropy

section LiteralEntropyNote

/-- Balanced two-value multiset consisting of `k` copies of `0` and `k` copies of `1`. -/
def balancedTwoMultiset (k : ℕ) : Multiset ℤ :=
  Multiset.replicate k 0 + Multiset.replicate k 1

theorem balancedTwoMultiset_one : balancedTwoMultiset 1 = ({0, 1} : Multiset ℤ) := by
  simp [balancedTwoMultiset]

/-- Formalization Note (Definition 2, `main.tex:255`, and Definition 3, `main.tex:530`):
on the balanced two-symbol multiset `V_k` of size `2 * k` (`k ≥ 1`), the literal formula
`literalPaperH0` with weight `1 / #(v)` evaluates to `2 / k` (so `N * literalPaperH0 V_k = 4`,
independent of `k`), whereas standard empirical entropy satisfies `empiricalEntropy V_k = 1`
(so `N * empiricalEntropy V_k = 2 * k`, matching `main.tex:301`). -/
theorem literalPaperH0_balanced_two_eq {k : ℕ} (hk : 1 ≤ k) :
    literalPaperH0 (balancedTwoMultiset k) = 2 / (k : ℝ) ∧
      ((balancedTwoMultiset k).card : ℝ) * literalPaperH0 (balancedTwoMultiset k) = 4 ∧
      empiricalEntropy (balancedTwoMultiset k) = 1 ∧
      ((balancedTwoMultiset k).card : ℝ) * empiricalEntropy (balancedTwoMultiset k) = 2 * k := by
  have hk_ne : k ≠ 0 := by omega
  have hk_neR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
  have hcard : (balancedTwoMultiset k).card = 2 * k := by
    simp [balancedTwoMultiset, two_mul]
  have hne : balancedTwoMultiset k ≠ 0 := by
    intro h0
    have := congrArg Multiset.card h0
    rw [hcard] at this
    simp at this
    omega
  have hsupp : (balancedTwoMultiset k).toFinset = ({0, 1} : Finset ℤ) := by
    ext x
    simp [balancedTwoMultiset, hk_ne]
  have hc0 : (balancedTwoMultiset k).count 0 = k := by
    simp [balancedTwoMultiset, Multiset.count_replicate]
  have hc1 : (balancedTwoMultiset k).count 1 = k := by
    simp [balancedTwoMultiset, Multiset.count_replicate]
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hratio : ((2 * k : ℕ) : ℝ) / (k : ℝ) = 2 := by
    push_cast
    field_simp [hk_neR]
  have hlit : literalPaperH0 (balancedTwoMultiset k) = 2 / (k : ℝ) := by
    rw [literalPaperH0_eq_sum hne, hsupp, hcard, Finset.sum_pair (by decide), hc0, hc1, hratio,
      hlog2]
    ring
  have hstd : empiricalEntropy (balancedTwoMultiset k) = 1 := by
    rw [empiricalEntropy_eq_sum hne, hsupp, hcard, Finset.sum_pair (by decide), hc0, hc1, hratio,
      hlog2]
    push_cast
    field_simp [hk_neR]
    ring
  refine ⟨hlit, ?_, hstd, ?_⟩
  · rw [hcard, hlit]
    push_cast
    field_simp [hk_neR]
    ring
  · rw [hcard, hstd]
    push_cast
    ring

/-- Formalization Note (Definition 2, `main.tex:255`, & Corollary 1, `main.tex:467`):
under the literal `1 / #(v)` formula `literalPaperH0`, there is no constant `C : ℝ` bounding the
total encoded length of prefix-free codes by `C * (N * literalPaperH0 V)` across balanced
two-symbol multisets of size `2 * k`. -/
theorem literalPaperH0_no_bigO_prefix_bound :
    ¬ ∃ C : ℝ, ∀ (k : ℕ), 1 ≤ k →
      ∀ (code : ℤ → List Bool),
        Set.InjOn code ((balancedTwoMultiset k).toFinset : Set ℤ) →
        InformationTheory.IsPrefixFree (code '' ((balancedTwoMultiset k).toFinset : Set ℤ)) →
        ∑ v ∈ (balancedTwoMultiset k).toFinset,
            ((balancedTwoMultiset k).count v : ℝ) * ((code v).length : ℝ) ≤
          C * (((balancedTwoMultiset k).card : ℝ) * literalPaperH0 (balancedTwoMultiset k)) := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 * C) 1)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
    exact_mod_cast le_of_lt this
  have h2C : 2 * C < k := lt_of_le_of_lt (le_max_left _ _) hk
  let code : ℤ → List Bool := fun x => if x = 0 then [false] else [true]
  have hsupp : (balancedTwoMultiset k).toFinset = ({0, 1} : Finset ℤ) := by
    ext x; simp [balancedTwoMultiset, show k ≠ 0 by omega]
  have hinj : Set.InjOn code ((balancedTwoMultiset k).toFinset : Set ℤ) := by
    intro a ha b hb hab
    rw [hsupp] at ha hb
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [code] at hab ⊢
  have hpf :
      InformationTheory.IsPrefixFree (code '' ((balancedTwoMultiset k).toFinset : Set ℤ)) := by
    intro w₁ hw₁ w₂ hw₂ hpref
    rw [hsupp] at hw₁ hw₂
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw₁ hw₂
    rcases hw₁ with ⟨a, rfl | rfl, rfl⟩ <;> rcases hw₂ with ⟨b, rfl | rfl, rfl⟩
    · rfl
    · simp [code] at hpref
    · simp [code] at hpref
    · rfl
  have hbound := hC k hk1 code hinj hpf
  have hlit := (literalPaperH0_balanced_two_eq hk1).2.1
  rw [hlit, hsupp, Finset.sum_pair (by decide)] at hbound
  have hc0 : (balancedTwoMultiset k).count 0 = k := by
    simp [balancedTwoMultiset, Multiset.count_replicate]
  have hc1 : (balancedTwoMultiset k).count 1 = k := by
    simp [balancedTwoMultiset, Multiset.count_replicate]
  rw [hc0, hc1] at hbound
  simp only [code, ↓reduceIte, show (1 : ℤ) ≠ 0 by decide, List.length_singleton, Nat.cast_one,
    mul_one] at hbound
  linarith

end LiteralEntropyNote

end Papers.arxiv_2305_16545
