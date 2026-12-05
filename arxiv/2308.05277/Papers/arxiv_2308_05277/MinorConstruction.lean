module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cooper McDonald, "A note on
   Hadwiger's conjecture: Another proof that every 4-chromatic graph has a $K_4$ minor",
   arXiv:2308.05277, https://arxiv.org/abs/2308.05277. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05277.CycleBridge
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Construction of the $K_4$ Minor and Hadwiger's Conjecture for $k = 4$

Third part of the formalization of Daniel Cooper McDonald, *A note on Hadwiger's conjecture:
Another proof that every 4-chromatic graph has a $K_4$ minor* (`arXiv:2308.05277`).

## Main declarations

- `Papers.arxiv_2308_05277.hasCliqueMinor_four_of_branchSets`: exhibits a `K_4`-minor model from
  four pairwise disjoint connected sets joined pairwise by edges.
- `Papers.arxiv_2308_05277.exists_cycle_branchSets`: constructs the two cycle branch sets `H₃`
  and `H₄` from `C₂ - {e, u}` in both cases (`w, z` in different components of `C₂ - {xy, u}` and
  `w, z` in the same component).
- `Papers.arxiv_2308_05277.hadwiger_four_of_not_colorable_three_finite`: every finite simple
  graph that is not 3-colorable has a `K_4` minor.
- `Papers.arxiv_2308_05277.hadwiger_four_of_not_colorable_three`,
  `Papers.arxiv_2308_05277.hadwiger_four`: every simple graph `G` (on an arbitrary vertex type
  `V : Type*`) satisfying `4 ≤ G.chromaticNumber` (equivalently `¬ G.Colorable 3`) has a `K_4`
  minor (`G.HasCliqueMinor 4`).

## Source correspondence

Corresponds to `main.tex`, Section , Theorem 1
(lines 74–76) and proof paragraph 5 + Figure `\ref{subgraphs}` (, ,
lines 87–155):
- Two-case construction of `H₃, H₄` (`Figure 1(a)`, `Figure 1(b)`): `exists_cycle_branchSets`.
- Verification of the `K_4`-minor model `{H₁, H₂, H₃, H₄}`:
  `hasCliqueMinor_four_of_branchSets`.
- Main theorem `If G satisfies χ(G) ≥ 4, then G has a K_4 minor`:
  `hadwiger_four_of_not_colorable_three_finite`, `hadwiger_four_of_not_colorable_three`,
  `hadwiger_four`.

## Formalization Notes

None (theorem statement unaffected; see `README.md#formalization-notes` for minor proof-text
notation notes).
-/

public section

namespace Papers.arxiv_2308_05277

open SimpleGraph

section MinorModelBranchSets

variable {V : Type*}

/-- Four pairwise disjoint connected vertex subsets of `H` with edges between all six pairs
witness a `K_4` minor in `H`. -/
theorem hasCliqueMinor_four_of_branchSets {H : SimpleGraph V} {H₁ H₂ H₃ H₄ : Set V}
    (hc₁ : (H.induce H₁).Connected) (hc₂ : (H.induce H₂).Connected)
    (hc₃ : (H.induce H₃).Connected) (hc₄ : (H.induce H₄).Connected)
    (hd₁₂ : Disjoint H₁ H₂) (hd₁₃ : Disjoint H₁ H₃) (hd₁₄ : Disjoint H₁ H₄)
    (hd₂₃ : Disjoint H₂ H₃) (hd₂₄ : Disjoint H₂ H₄) (hd₃₄ : Disjoint H₃ H₄)
    (he₁₂ : ∃ a ∈ H₁, ∃ b ∈ H₂, H.Adj a b)
    (he₁₃ : ∃ a ∈ H₁, ∃ b ∈ H₃, H.Adj a b)
    (he₁₄ : ∃ a ∈ H₁, ∃ b ∈ H₄, H.Adj a b)
    (he₂₃ : ∃ a ∈ H₂, ∃ b ∈ H₃, H.Adj a b)
    (he₂₄ : ∃ a ∈ H₂, ∃ b ∈ H₄, H.Adj a b)
    (he₃₄ : ∃ a ∈ H₃, ∃ b ∈ H₄, H.Adj a b) :
    H.HasCliqueMinor 4 := by
  let B : Fin 4 → Set V := fun
    | 0 => H₁
    | 1 => H₂
    | 2 => H₃
    | 3 => H₄
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨_, hc₁.nonempty.some.2⟩
    · exact ⟨_, hc₂.nonempty.some.2⟩
    · exact ⟨_, hc₃.nonempty.some.2⟩
    · exact ⟨_, hc₄.nonempty.some.2⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | assumption | exact Disjoint.symm (by assumption)
  · intro i j hij
    have swap_edge : ∀ {A C : Set V}, (∃ a ∈ A, ∃ b ∈ C, H.Adj a b) →
        ∃ b ∈ C, ∃ a ∈ A, H.Adj b a :=
      fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, a, ha, hab.symm⟩
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact he₁₂ | exact he₁₃ | exact he₁₄ | exact he₂₃ | exact he₂₄ | exact he₃₄
        | exact swap_edge he₁₂ | exact swap_edge he₁₃ | exact swap_edge he₁₄
        | exact swap_edge he₂₃ | exact swap_edge he₂₄ | exact swap_edge he₃₄

private lemma exists_same_side_split {H : SimpleGraph V} {x y u ux uy w z : V}
    (hxy : H.Adj x y)
    (Ax : H.Walk x u) (Ay : H.Walk u y) (hS : (Ax.append Ay).IsPath)
    (hux_adj : H.Adj u ux) (Ax' : H.Walk ux x) (hAx : Ax.reverse = Walk.cons hux_adj Ax')
    (huy_adj : H.Adj u uy) (Ay' : H.Walk uy y) (hAy : Ay = Walk.cons huy_adj Ay')
    (hwz : w ≠ z) (hw : w ∈ Ax'.support) (hz : z ∈ Ax'.support) :
    ∃ H₃ H₄ : Set V,
      H₃ ⊆ {t : V | t ∈ (Ax.append Ay).support} ∧
      H₄ ⊆ {t : V | t ∈ (Ax.append Ay).support} ∧
      u ∉ H₃ ∧ u ∉ H₄ ∧ Disjoint H₃ H₄ ∧
      (H.induce H₃).Connected ∧ (H.induce H₄).Connected ∧
      (∃ a ∈ H₃, ∃ b ∈ H₄, H.Adj a b) ∧
      (∃ a ∈ H₃, H.Adj u a) ∧ (∃ b ∈ H₄, H.Adj u b) ∧
      ((w ∈ H₃ ∧ z ∈ H₄) ∨ (z ∈ H₃ ∧ w ∈ H₄)) := by
  classical
  let F : Finset V := {w, z}
  have hwF : w ∈ F := Finset.mem_insert_self w {z}
  have hzF : z ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  obtain ⟨a, W_xa, W_aux, hAx'_eq, haF, hWxa_noF, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support F Ax'.reverse
      ⟨w, by rw [Walk.support_reverse, List.mem_reverse]; exact hw, hwF⟩
  let b : V := if a = w then z else w
  have hbF : b ∈ F := by dsimp [b]; split_ifs <;> assumption
  have hab : b ≠ a := by
    dsimp [b]
    split_ifs with haw
    · rw [haw]; exact hwz.symm
    · exact Ne.symm haw
  have hab_set : (a = w ∧ b = z) ∨ (a = z ∧ b = w) := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at haF
    rcases haF with rfl | rfl
    · left; simp [b]
    · right; simp [b, hwz.symm]
  have hb_Ax' : b ∈ Ax'.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    rcases hab_set with ⟨_, hb_eq⟩ | ⟨_, hb_eq⟩ <;> rw [hb_eq] <;> assumption
  have hb_aux : b ∈ W_aux.support := by
    rw [hAx'_eq, Walk.mem_support_append_iff] at hb_Ax'
    rcases hb_Ax' with hb_xa | hb_aux
    · exact absurd hbF (hWxa_noF b hb_xa hab)
    · exact hb_aux
  cases hWaux : W_aux with
  | nil =>
    exfalso
    rw [hWaux, Walk.support_nil, List.mem_singleton] at hb_aux
    exact hab hb_aux
  | @cons _ a' _ haa' W_bux =>
    have hb_Wbux : b ∈ W_bux.support := by
      rw [hWaux, Walk.support_cons, List.mem_cons] at hb_aux
      exact hb_aux.resolve_left hab
    let P₃ : H.Walk a uy := W_xa.reverse.append (Walk.cons hxy Ay'.reverse)
    let H₃ : Set V := {t : V | t ∈ P₃.support}
    let H₄ : Set V := {t : V | t ∈ W_bux.support}
    have hAx_path : Ax.IsPath := hS.of_append_left
    have hAy_path : Ay.IsPath := hS.of_append_right
    have hAx'_path : Ax'.IsPath := by
      have hrev : Ax.reverse.IsPath := hAx_path.reverse
      rw [hAx] at hrev
      exact hrev.of_cons
    have hu_not_Ax' : u ∉ Ax'.support := by
      have hrev : Ax.reverse.IsPath := hAx_path.reverse
      rw [hAx] at hrev
      simpa using hrev.start_notMem_tail_support
    have hu_not_Ay' : u ∉ Ay'.support := by
      have hpy := hAy_path
      rw [hAy] at hpy
      simpa using hpy.start_notMem_tail_support
    have hdisj_Ax'_Ay' : ∀ t : V, t ∈ Ax'.support → t ∈ Ay'.support → False := by
      intro t htAx' htAy'
      have htAx : t ∈ Ax.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hAx, Walk.support_cons]
        exact List.mem_cons_of_mem _ htAx'
      have htAy : t ∈ Ay.support := by
        rw [hAy, Walk.support_cons]
        exact List.mem_cons_of_mem _ htAy'
      have hnd := hS.support_nodup
      rw [Walk.support_append] at hnd
      have ht_tail : t ∈ Ay.support.tail := by
        rw [hAy, Walk.support_cons, List.tail_cons]
        exact htAy'
      exact List.disjoint_of_nodup_append hnd htAx ht_tail
    have hAx'_split : Ax'.reverse = W_xa.append (Walk.cons haa' W_bux) := by
      rw [hAx'_eq, hWaux]
    have hWxa_sub_Ax' : ∀ t ∈ W_xa.support, t ∈ Ax'.support := by
      intro t ht
      rw [← List.mem_reverse, ← Walk.support_reverse, hAx'_eq]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inl ht)
    have hWbux_sub_Ax' : ∀ t ∈ W_bux.support, t ∈ Ax'.support := by
      intro t ht
      rw [← List.mem_reverse, ← Walk.support_reverse, hAx'_split]
      exact (Walk.mem_support_append_iff _ _).mpr
        (Or.inr (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ ht))
    have hdisj_Wxa_Wbux : ∀ t : V, t ∈ W_xa.support → t ∈ W_bux.support → False := by
      intro t ht1 ht2
      have hnd : Ax'.reverse.IsPath := hAx'_path.reverse
      rw [hAx'_split] at hnd
      have hnd_s := hnd.support_nodup
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hnd_s
      exact List.disjoint_of_nodup_append hnd_s ht1 ht2
    have hH₃_sub_S : H₃ ⊆ {t : V | t ∈ (Ax.append Ay).support} := by
      intro t ht
      change t ∈ P₃.support at ht
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
        List.mem_cons, Walk.support_reverse, List.mem_reverse] at ht
      change t ∈ (Ax.append Ay).support
      rw [Walk.mem_support_append_iff]
      rcases ht with ht1 | rfl | ht2
      · left
        rw [← List.mem_reverse, ← Walk.support_reverse, hAx, Walk.support_cons]
        exact List.mem_cons_of_mem _ (hWxa_sub_Ax' t ht1)
      · left
        exact Ax.start_mem_support
      · right
        rw [hAy, Walk.support_cons]
        exact List.mem_cons_of_mem _ ht2
    have hH₄_sub_S : H₄ ⊆ {t : V | t ∈ (Ax.append Ay).support} := by
      intro t ht
      change t ∈ W_bux.support at ht
      change t ∈ (Ax.append Ay).support
      rw [Walk.mem_support_append_iff]
      left
      rw [← List.mem_reverse, ← Walk.support_reverse, hAx, Walk.support_cons]
      exact List.mem_cons_of_mem _ (hWbux_sub_Ax' t ht)
    have hu_not_H₃ : u ∉ H₃ := by
      intro hu
      change u ∈ P₃.support at hu
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
        List.mem_cons, Walk.support_reverse, List.mem_reverse] at hu
      rcases hu with hu1 | rfl | hu2
      · exact hu_not_Ax' (hWxa_sub_Ax' u hu1)
      · exact hu_not_Ax' Ax'.end_mem_support
      · exact hu_not_Ay' hu2
    have hu_not_H₄ : u ∉ H₄ := fun hu ↦ hu_not_Ax' (hWbux_sub_Ax' u hu)
    have hdisj_H₃_H₄ : Disjoint H₃ H₄ := by
      rw [Set.disjoint_left]
      intro t ht3 ht4
      change t ∈ P₃.support at ht3
      change t ∈ W_bux.support at ht4
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, Walk.support_cons,
        List.mem_cons, Walk.support_reverse, List.mem_reverse] at ht3
      rcases ht3 with ht1 | htx | ht2
      · exact hdisj_Wxa_Wbux t ht1 ht4
      · exact hdisj_Wxa_Wbux t (htx ▸ W_xa.start_mem_support) ht4
      · exact hdisj_Ax'_Ay' t (hWbux_sub_Ax' t ht4) ht2
    refine ⟨H₃, H₄, hH₃_sub_S, hH₄_sub_S, hu_not_H₃, hu_not_H₄, hdisj_H₃_H₄,
      connected_induce_support P₃, connected_induce_support W_bux, ?_, ?_, ?_, ?_⟩
    · refine ⟨a, P₃.start_mem_support, a', W_bux.start_mem_support, haa'⟩
    · refine ⟨uy, P₃.end_mem_support, huy_adj⟩
    · refine ⟨ux, W_bux.end_mem_support, hux_adj⟩
    · rcases hab_set with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
      · left; exact ⟨ha_eq ▸ P₃.start_mem_support, hb_eq ▸ hb_Wbux⟩
      · right; exact ⟨ha_eq ▸ P₃.start_mem_support, hb_eq ▸ hb_Wbux⟩

/-- Splits the odd cycle `C₂` at `u` and at either `e = s(x, y)` (when `w, z` lie in opposite
components of `C₂ - {xy, u}`) or at an edge `e` between `w` and `z` (when `w, z` lie in the same
component), yielding the two connected disjoint branch sets `H₃` and `H₄`. -/
theorem exists_cycle_branchSets {H : SimpleGraph V} {x y u w z : V}
    (hxy : H.Adj x y) (hux : u ≠ x) (huy : u ≠ y) (hwz : w ≠ z) (hwu : w ≠ u) (hzu : z ≠ u)
    {ρ : (H.deleteEdges {s(x, y)}).Coloring (Fin 3)} (hx : ρ x = 0) (hy : ρ y = 0)
    {u₂ : {a | ρ a ≠ 2}} {C₂ : (H.induce {a | ρ a ≠ 2}).Walk u₂ u₂}
    (hC₂ : C₂.IsCycle) (hC₂odd : Odd C₂.length)
    (hu_C₂ : ∃ hu2 : ρ u ≠ 2, ⟨u, hu2⟩ ∈ C₂.support)
    (hw_C₂ : ∃ hw2 : ρ w ≠ 2, ⟨w, hw2⟩ ∈ C₂.support)
    (hz_C₂ : ∃ hz2 : ρ z ≠ 2, ⟨z, hz2⟩ ∈ C₂.support) :
    ∃ H₃ H₄ : Set V,
      (∀ t ∈ H₃, ∃ ht2 : ρ t ≠ 2, ⟨t, ht2⟩ ∈ C₂.support) ∧
      (∀ t ∈ H₄, ∃ ht2 : ρ t ≠ 2, ⟨t, ht2⟩ ∈ C₂.support) ∧
      u ∉ H₃ ∧ u ∉ H₄ ∧ Disjoint H₃ H₄ ∧
      (H.induce H₃).Connected ∧ (H.induce H₄).Connected ∧
      (∃ a ∈ H₃, ∃ b ∈ H₄, H.Adj a b) ∧
      (∃ a ∈ H₃, H.Adj u a) ∧ (∃ b ∈ H₄, H.Adj u b) ∧
      ((w ∈ H₃ ∧ z ∈ H₄) ∨ (z ∈ H₃ ∧ w ∈ H₄)) := by
  classical
  have hx2 : ρ x ≠ 2 := by rw [hx]; decide
  have hy2 : ρ y ≠ 2 := by rw [hy]; decide
  have he₂ : s(⟨x, hx2⟩, ⟨y, hy2⟩) ∈ C₂.edges :=
    edge_mem_edges_of_odd_walk_induce ρ hx hy (Or.inr rfl) hx2 hy2 hC₂odd
  obtain ⟨R₂, hR₂_path, _, hR₂_supp⟩ := exists_isPath_of_isCycle_mem_edges hC₂ he₂
  let S₂ : H.Walk x y := R₂.map (Embedding.induce {a | ρ a ≠ 2}).toHom
  have hS₂_supp : S₂.support = R₂.support.map Subtype.val := Walk.support_map _ R₂
  have hS₂_path : S₂.IsPath := hR₂_path.map Subtype.coe_injective
  have hS₂_C₂ : ∀ t ∈ S₂.support, ∃ ht2 : ρ t ≠ 2, ⟨t, ht2⟩ ∈ C₂.support := by
    intro t ht
    rw [hS₂_supp, List.mem_map] at ht
    obtain ⟨b, hb, rfl⟩ := ht
    exact ⟨b.2, (hR₂_supp b).mp hb⟩
  have hC₂_S₂ : ∀ t : V, (∃ ht2 : ρ t ≠ 2, ⟨t, ht2⟩ ∈ C₂.support) → t ∈ S₂.support := by
    rintro t ⟨ht2, ht⟩
    rw [hS₂_supp, List.mem_map]
    exact ⟨⟨t, ht2⟩, (hR₂_supp ⟨t, ht2⟩).mpr ht, rfl⟩
  have hu_S₂ : u ∈ S₂.support := hC₂_S₂ u hu_C₂
  have hw_S₂ : w ∈ S₂.support := hC₂_S₂ w hw_C₂
  have hz_S₂ : z ∈ S₂.support := hC₂_S₂ z hz_C₂
  let Ax : H.Walk x u := S₂.takeUntil u hu_S₂
  let Ay : H.Walk u y := S₂.dropUntil u hu_S₂
  have hS₂_eq : S₂ = Ax.append Ay := (S₂.take_spec hu_S₂).symm
  have hS_path : (Ax.append Ay).IsPath := hS₂_eq ▸ hS₂_path
  cases hAx_rev : Ax.reverse with
  | nil =>
    exact False.elim (hux rfl)
  | @cons _ ux _ hux_adj Ax' =>
    cases hAy_eq : Ay with
    | nil =>
      exact False.elim (huy rfl)
    | @cons _ uy _ huy_adj Ay' =>
      have hw_cases : w ∈ Ax'.support ∨ w ∈ Ay'.support := by
        rw [hS₂_eq, Walk.mem_support_append_iff] at hw_S₂
        rcases hw_S₂ with hw1 | hw2
        · left
          rw [← List.mem_reverse, ← Walk.support_reverse, hAx_rev, Walk.support_cons,
            List.mem_cons] at hw1
          exact hw1.resolve_left hwu
        · right
          rw [hAy_eq, Walk.support_cons, List.mem_cons] at hw2
          exact hw2.resolve_left hwu
      have hz_cases : z ∈ Ax'.support ∨ z ∈ Ay'.support := by
        rw [hS₂_eq, Walk.mem_support_append_iff] at hz_S₂
        rcases hz_S₂ with hz1 | hz2
        · left
          rw [← List.mem_reverse, ← Walk.support_reverse, hAx_rev, Walk.support_cons,
            List.mem_cons] at hz1
          exact hz1.resolve_left hzu
        · right
          rw [hAy_eq, Walk.support_cons, List.mem_cons] at hz2
          exact hz2.resolve_left hzu
      have hAx_path : Ax.IsPath := hS_path.of_append_left
      have hAy_path : Ay.IsPath := hS_path.of_append_right
      have hu_not_Ax' : u ∉ Ax'.support := by
        have hrev : Ax.reverse.IsPath := hAx_path.reverse
        rw [hAx_rev] at hrev
        simpa using hrev.start_notMem_tail_support
      have hu_not_Ay' : u ∉ Ay'.support := by
        have hpy := hAy_path
        rw [hAy_eq] at hpy
        simpa using hpy.start_notMem_tail_support
      have hdisj_Ax'_Ay' : Disjoint {t : V | t ∈ Ax'.support} {t : V | t ∈ Ay'.support} := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        have htAx : t ∈ Ax.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hAx_rev, Walk.support_cons]
          exact List.mem_cons_of_mem _ ht1
        have htAy_tail : t ∈ Ay.support.tail := by
          rw [hAy_eq, Walk.support_cons, List.tail_cons]
          exact ht2
        have hnd := hS_path.support_nodup
        rw [Walk.support_append] at hnd
        exact List.disjoint_of_nodup_append hnd htAx htAy_tail
      rcases hw_cases with hw1 | hw2 <;> rcases hz_cases with hz1 | hz2
      · -- Both `w, z` lie in `Ax'` (Figure 1(b)).
        obtain ⟨H₃, H₄, h3S, h4S, hu3, hu4, hd34, hc3, hc4, he34, huH3, huH4, hwz_mem⟩ :=
          exists_same_side_split hxy Ax Ay hS_path hux_adj Ax' hAx_rev huy_adj Ay' hAy_eq
            hwz hw1 hz1
        refine ⟨H₃, H₄, fun t ht ↦ hS₂_C₂ t (hS₂_eq ▸ h3S ht),
          fun t ht ↦ hS₂_C₂ t (hS₂_eq ▸ h4S ht), hu3, hu4, hd34, hc3, hc4, he34, huH3, huH4,
          hwz_mem⟩
      · -- `w ∈ Ax'` and `z ∈ Ay'` (Figure 1(a)).
        refine ⟨{t | t ∈ Ax'.support}, {t | t ∈ Ay'.support}, ?_, ?_,
          hu_not_Ax', hu_not_Ay', hdisj_Ax'_Ay',
          connected_induce_support Ax', connected_induce_support Ay',
          ⟨x, Ax'.end_mem_support, y, Ay'.end_mem_support, hxy⟩,
          ⟨ux, Ax'.start_mem_support, hux_adj⟩,
          ⟨uy, Ay'.start_mem_support, huy_adj⟩, Or.inl ⟨hw1, hz2⟩⟩
        · intro t ht
          refine hS₂_C₂ t ?_
          rw [hS₂_eq, Walk.mem_support_append_iff]
          left
          rw [← List.mem_reverse, ← Walk.support_reverse, hAx_rev, Walk.support_cons]
          exact List.mem_cons_of_mem _ ht
        · intro t ht
          refine hS₂_C₂ t ?_
          rw [hS₂_eq, Walk.mem_support_append_iff]
          right
          rw [hAy_eq, Walk.support_cons]
          exact List.mem_cons_of_mem _ ht
      · -- `w ∈ Ay'` and `z ∈ Ax'` (Figure 1(a)).
        refine ⟨{t | t ∈ Ax'.support}, {t | t ∈ Ay'.support}, ?_, ?_,
          hu_not_Ax', hu_not_Ay', hdisj_Ax'_Ay',
          connected_induce_support Ax', connected_induce_support Ay',
          ⟨x, Ax'.end_mem_support, y, Ay'.end_mem_support, hxy⟩,
          ⟨ux, Ax'.start_mem_support, hux_adj⟩,
          ⟨uy, Ay'.start_mem_support, huy_adj⟩, Or.inr ⟨hz1, hw2⟩⟩
        · intro t ht
          refine hS₂_C₂ t ?_
          rw [hS₂_eq, Walk.mem_support_append_iff]
          left
          rw [← List.mem_reverse, ← Walk.support_reverse, hAx_rev, Walk.support_cons]
          exact List.mem_cons_of_mem _ ht
        · intro t ht
          refine hS₂_C₂ t ?_
          rw [hS₂_eq, Walk.mem_support_append_iff]
          right
          rw [hAy_eq, Walk.support_cons]
          exact List.mem_cons_of_mem _ ht
      · -- Both `w, z` lie in `Ay'` (Figure 1(b), reversed).
        have hS_rev : (Ay.reverse.append Ax.reverse).IsPath := by
          rw [← Walk.reverse_append]
          exact hS_path.reverse
        have hAy_rev_rev : (Ay.reverse).reverse = Walk.cons huy_adj Ay' := by
          simp [hAy_eq]
        obtain ⟨H₃, H₄, h3S, h4S, hu3, hu4, hd34, hc3, hc4, he34, huH3, huH4, hwz_mem⟩ :=
          exists_same_side_split hxy.symm Ay.reverse Ax.reverse hS_rev
            huy_adj Ay' hAy_rev_rev hux_adj Ax' hAx_rev hwz hw2 hz2
        have hSrev_sub : ∀ t ∈ (Ay.reverse.append Ax.reverse).support,
            ∃ ht2 : ρ t ≠ 2, ⟨t, ht2⟩ ∈ C₂.support := by
          intro t ht
          rw [← Walk.reverse_append, Walk.support_reverse, List.mem_reverse, ← hS₂_eq] at ht
          exact hS₂_C₂ t ht
        refine ⟨H₃, H₄, fun t ht ↦ hSrev_sub t (h3S ht), fun t ht ↦ hSrev_sub t (h4S ht),
          hu3, hu4, hd34, hc3, hc4, he34, huH3, huH4, hwz_mem⟩

end MinorModelBranchSets

section HadwigerFour

variable {V : Type*}

/-- Every finite simple graph that is not 3-colorable has a `K_4` minor. -/
theorem hadwiger_four_of_not_colorable_three_finite [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.Colorable 3) : G.HasCliqueMinor 4 := by
  obtain ⟨H, hHG, hHcrit⟩ := exists_edgeCritical_four_le_subgraph hG
  have hH_nc : ¬ H.Colorable 3 := (isEdgeChromaticCritical_succ_iff_colorable.mp hHcrit).1
  obtain ⟨x, y, hxy, π, _, hxπ, hyπ⟩ := exists_almost_threeColoring hHcrit
  obtain ⟨hrx, hry, u₂, C₂, u₃, C₃, u₀, v₀, hC₂, hC₂odd, hC₃, hC₃odd,
    hu₂, hv₃, hu₀, hv₀, hu₀_C₂, hv₀_C₃, _, _, hreach⟩ :=
    exists_shared_component_odd_cycles hH_nc π hxπ hyπ
  let ρ := recolorComponents H π
  obtain ⟨u, v, v', H₂, hu_C₂, hv_C₃, _, _, hux, huy, _, _, hv_not_C₂, hu_not_C₃,
    hu_H₂, hv'_H₂, hv_not_H₂, hv'v, hcH₂, hH₂_C₂, hH₂_C₃⟩ :=
    exists_closest_odd_cycle_path ρ hrx hry hu₀_C₂ hv₀_C₃ hreach
  obtain ⟨hv1, hv_C₃'⟩ := hv_C₃
  obtain ⟨w, z, w', z', H₁, hwz, hw_C₂, hz_C₂, hw_C₃, hz_C₃,
    hv_H₁, hw'_H₁, hz'_H₁, hww', hzz', hcH₁, hH₁_C₂, hH₁_C₃⟩ :=
    exists_bridge_path_in_C3 ρ hrx hry hC₂odd hC₃ hC₃odd hv_C₃' hv_not_C₂
  have hwu : w ≠ u := by
    intro h
    rw [h] at hw_C₃
    exact hu_not_C₃ hw_C₃
  have hzu : z ≠ u := by
    intro h
    rw [h] at hz_C₃
    exact hu_not_C₃ hz_C₃
  obtain ⟨H₃, H₄, hH₃_C₂, hH₄_C₂, hu_not_H₃, hu_not_H₄, hd₃₄, hcH₃, hcH₄,
    he₃₄, ⟨a₂₃, ha₂₃, hua₂₃⟩, ⟨a₂₄, ha₂₄, hua₂₄⟩, hwz_mem⟩ :=
    exists_cycle_branchSets hxy hux huy hwz hwu hzu hrx hry hC₂ hC₂odd hu_C₂ hw_C₂ hz_C₂
  have hd₁₂ : Disjoint H₁ H₂ :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ hH₂_C₃ t ht2 (hH₁_C₃ t ht1)
  have hd₁₃ : Disjoint H₁ H₃ :=
    Set.disjoint_left.mpr fun t ht1 ht3 ↦ hH₁_C₂ t ht1 (hH₃_C₂ t ht3)
  have hd₁₄ : Disjoint H₁ H₄ :=
    Set.disjoint_left.mpr fun t ht1 ht4 ↦ hH₁_C₂ t ht1 (hH₄_C₂ t ht4)
  have hd₂₃ : Disjoint H₂ H₃ :=
    Set.disjoint_left.mpr fun t ht2 ht3 ↦ hu_not_H₃ (hH₂_C₂ t ht2 (hH₃_C₂ t ht3) ▸ ht3)
  have hd₂₄ : Disjoint H₂ H₄ :=
    Set.disjoint_left.mpr fun t ht2 ht4 ↦ hu_not_H₄ (hH₂_C₂ t ht2 (hH₄_C₂ t ht4) ▸ ht4)
  have he₁₃_and_he₁₄ :
      (∃ a ∈ H₁, ∃ b ∈ H₃, H.Adj a b) ∧ (∃ a ∈ H₁, ∃ b ∈ H₄, H.Adj a b) := by
    rcases hwz_mem with ⟨hw3, hz4⟩ | ⟨hz3, hw4⟩
    · exact ⟨⟨w', hw'_H₁, w, hw3, hww'.symm⟩, ⟨z', hz'_H₁, z, hz4, hzz'.symm⟩⟩
    · exact ⟨⟨z', hz'_H₁, z, hz3, hzz'.symm⟩, ⟨w', hw'_H₁, w, hw4, hww'.symm⟩⟩
  have hK4_H : H.HasCliqueMinor 4 :=
    hasCliqueMinor_four_of_branchSets hcH₁ hcH₂ hcH₃ hcH₄
      hd₁₂ hd₁₃ hd₁₄ hd₂₃ hd₂₄ hd₃₄
      ⟨v, hv_H₁, v', hv'_H₂, hv'v.symm⟩
      he₁₃_and_he₁₄.1 he₁₃_and_he₁₄.2
      ⟨u, hu_H₂, a₂₃, ha₂₃, hua₂₃⟩
      ⟨u, hu_H₂, a₂₄, ha₂₄, hua₂₄⟩
      he₃₄
  exact hK4_H.trans (IsMinor.of_le hHG)

/-- Every simple graph on an arbitrary (possibly infinite) vertex type `V` that is not
3-colorable has a `K_4` minor. -/
theorem hadwiger_four_of_not_colorable_three {V : Type*} {G : SimpleGraph V}
    (hG : ¬ G.Colorable 3) : G.HasCliqueMinor 4 := by
  have hex : ∃ F : Finset V, ¬ (G.induce (F : Set V)).Colorable 3 := by
    by_contra hfin
    push Not at hfin
    exact hG ((G.colorable_iff_forall_induce_finset 3).mpr hfin)
  obtain ⟨F, hF⟩ := hex
  have hK4_F : (G.induce (F : Set V)).HasCliqueMinor 4 :=
    hadwiger_four_of_not_colorable_three_finite hF
  exact hK4_F.trans (isMinor_induce G (F : Set V))

/-- **Hadwiger's conjecture for $k = 4$** (Theorem 1 of `arXiv:2308.05277`): every simple graph
`G` satisfying `4 ≤ G.chromaticNumber` (on an arbitrary vertex type `V : Type*`) has a `K_4`
minor. -/
theorem hadwiger_four {V : Type*} {G : SimpleGraph V} (hG : 4 ≤ G.chromaticNumber) :
    G.HasCliqueMinor 4 := by
  have hnc : ¬ G.Colorable 3 := fun hc ↦ by
    have hle := (le_chromaticNumber_iff_colorable (n := 4)).mp hG 3 hc
    omega
  exact hadwiger_four_of_not_colorable_three hnc

/-- Intended-domain inhabitation witness: `K_4` satisfies the hypothesis `4 ≤ chromaticNumber`
and exhibits `HasCliqueMinor 4`. -/
theorem completeGraph_fin4_hadwiger_four_witness :
    (4 : ℕ∞) ≤ (completeGraph (Fin 4)).chromaticNumber ∧
      (completeGraph (Fin 4)).HasCliqueMinor 4 := by
  have hchi : (4 : ℕ∞) ≤ (completeGraph (Fin 4)).chromaticNumber := by
    simp
  exact ⟨hchi, hadwiger_four hchi⟩

end HadwigerFour

end Papers.arxiv_2308_05277
