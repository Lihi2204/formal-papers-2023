module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v2,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03762.DegreeSumClaims

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 2 (`|\tilde{S}| ∈ {2, 3}`) of the Section 3 Degree-Sum Proof

Full formalization of Case 2 (`|\tilde{S}| ∈ {2, 3}`) under `(G2)` in the common proof of
Theorems 2+ and 3:

1. **Large small-degree clique (`exists_isSpanningStemFreeTree_of_case2_large_smallDegSet`)**:
   when `|S| ≥ (k - 1)|\tilde{S}| + 2`, partitions `S \ \tilde{S}` into sets `S_i` along a core
   path on `\tilde{S}` and constructs spanning `(k, {v_Q})`-good trees on all components `Q` of
   `G - S` via `(N'1)` and `exists_isSpanningGoodTree`.
2. **Small small-degree clique (`exists_isSpanningStemFreeTree_of_case2_small_smallDegSet`)**:
   when `|S| ≤ (k - 1)|\tilde{S}| + 1`, forces `|\mathcal{Q}| = |\tilde{S}| = 2` via Claim 3.1
   (iii), delegates the bounded-degree case `∀ u ∈ S, d_G(u) ≤ 2k - 1` to Claim 3.3, and in the
   remaining case (`max_{u ∈ S} d_G(u) ≥ 2k`) uses Claim 3.2 and `(S3)` to obtain
   `d_G(\tilde{u}_{i₀}) ≥ 2k` and `d_G(\tilde{u}_{3 - i₀}) ≥ k + 1`, building `Z₁, Z₂` and
   spanning good forests via `(N'2)` and `exists_spanningGoodForest`.

## Main declarations

- `Papers.arxiv_2303_03762.exists_isSpanningStemFreeTree_of_case2_large_smallDegSet`
- `Papers.arxiv_2303_03762.exists_isSpanningStemFreeTree_of_case2_small_smallDegSet`

## Source correspondence

Corresponds to `arXiv:2303.03762v2` (`Part2_202412.tex`, lines 905–1048): Case 2 (`|\tilde{S}| ∈
{2, 3}`), inequalities
`(\ref{cond-case2-1})`–`(\ref{cond-case2-2})`, Claim 3.3 reduction, and construction of `Z_{i₀}`
and `Z_{3 - i₀}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Shared Component and Clique Helpers -/

section Helpers

private lemma reachable_induce_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : ∀ {a b : W} (ha : a ∈ C.supp) (hb : b ∈ C.supp),
      H.Walk a b → (H.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil => Reachable.rfl
  | a, _, ha, hb, .cons (v := w) hadj q => by
    let hw : w ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hadj
    exact (Adj.reachable (G := H.induce C.supp) (u := ⟨a, ha⟩) (v := ⟨w, hw⟩) hadj).trans
      (reachable_induce_supp C hw hb q)

private lemma connected_induce_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : (H.induce C.supp).Connected := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((ConnectedComponent.mem_supp_iff C x.1).mp x.2).trans
      ((ConnectedComponent.mem_supp_iff C y.1).mp y.2).symm)
  exact reachable_induce_supp C x.2 y.2 p

private lemma ncard_neighborSet_compl_add_of_isClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hcl : G.IsClique S) {u : V} (huS : u ∈ S) :
    (S.ncard - 1) + (G.neighborSet u ∩ Sᶜ).ncard = (G.neighborSet u).ncard := by
  have hnb_S : G.neighborSet u ∩ S = S \ {u} := by
    ext x; simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hadj, hxS⟩ ↦ ⟨hxS, hadj.ne'⟩,
      fun ⟨hxS, hne⟩ ↦ ⟨hcl huS hxS (Ne.symm hne), hxS⟩⟩
  have hunion : (G.neighborSet u ∩ S) ∪ (G.neighborSet u ∩ Sᶜ) = G.neighborSet u := by
    ext x; simp
  have hdisj : Disjoint (G.neighborSet u ∩ S) (G.neighborSet u ∩ Sᶜ) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
  conv_rhs => rw [← hunion]
  rw [Set.ncard_union_eq hdisj, hnb_S, Set.ncard_sdiff_singleton_of_mem huS]

private lemma pair_sdiff_left {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a, b} : Set α) \ {a} = {b} := by
  ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hab.symm⟩⟩

private lemma pair_sdiff_right {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a, b} : Set α) \ {b} = {a} := by
  ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ hab⟩⟩

private lemma component_minDegree_case2_ge {k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG2 : DegSumCase2 k G)
    (Q : (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent)
    [Fintype Q.supp]
    [DecidableRel ((G.induce (smallDegSet G (degSumThreshold k G))ᶜ).induce Q.supp).Adj] :
    ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 4 -
        ((smallDegSet G (degSumThreshold k G)).ncard : ℝ) ≤
      (((G.induce (smallDegSet G (degSumThreshold k G))ᶜ).induce Q.supp).minDegree : ℝ) := by
  have hmd_Q := minDegree_induce_component_ge (degSumThreshold k G) Q
  have h_eq := degSumThreshold_eq_of_case2 hG2
  linarith only [hmd_Q, show degSumThreshold k G / 2 =
    ((Fintype.card V : ℝ) + 2 * (k : ℝ) - 2) / 4 by rw [h_eq]; ring]

end Helpers

/-! ### 2. Case 2 with Large `S` (`|S| ≥ (k - 1)|S_tilde| + 2`) -/

section CaseTwoLarge

/-- **Case 2 (`|S| ≥ (k - 1)|S_tilde| + 2`)**: under `(G2)` with `2 ≤ k`, `δ(G) < c_k √n`,
an optimal dominating set `S_tilde` with `|S_tilde| ∈ {2, 3}`, and `(k - 1)|S_tilde| + 2 ≤ |S|`,
`G` admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_case2_large_smallDegSet {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG2 : DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    {S_tilde : Set V}
    (htil : IsOptimalDomSet G (smallDegSet G (degSumThreshold k G)) S_tilde)
    (hs_bounds : S_tilde.ncard = 2 ∨ S_tilde.ncard = 3)
    (hS_large : (k - 1) * S_tilde.ncard + 2 ≤ (smallDegSet G (degSumThreshold k G)).ncard) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  let s := S_tilde.ncard
  let S := smallDegSet G (degSumThreshold k G)
  let H := G.induce Sᶜ
  have hs23 : s = 2 ∨ s = 3 := hs_bounds
  have hS_large' : (k - 1) * s + 2 ≤ S.ncard := hS_large
  have hcl : G.IsClique S := isClique_smallDegSet (degSumThreshold_le_sigmaTwo (Or.inr hG2))
  let _ : Fintype S_tilde := Fintype.ofFinite S_tilde
  let eS : ↥S_tilde ≃ Fin s := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let u : Fin s → V := fun i ↦ (eS.symm i).1
  let uS : Fin s → S := fun i ↦ ⟨u i, htil.isMinDomSet.subset (eS.symm i).2⟩
  have huS_inj : Function.Injective uS := fun i j h ↦
    eS.symm.injective (Subtype.ext (congrArg (Subtype.val : S → V) h))
  have hu_mem : ∀ i : Fin s, u i ∈ S_tilde := fun i ↦ (eS.symm i).2
  let S_rem : Set V := S \ S_tilde
  have hS_rem_nc : S_rem.ncard = S.ncard - s := Set.ncard_sdiff htil.isMinDomSet.subset
  let S_rem_fin : Finset V := (Set.toFinite S_rem).toFinset
  have hS_rem_fin_card : S_rem_fin.card = S_rem.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hk1_le : k - 1 ≤ S_rem_fin.card := by
    rw [hS_rem_fin_card, hS_rem_nc]
    rcases hs23 with hs2 | hs3 <;> [rw [hs2] at hS_large'; rw [hs3] at hS_large'] <;> omega
  obtain ⟨S₀fin, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hk1_le
  have htgt1_le : (if s = 3 then k - 2 else 0) ≤ (S_rem_fin \ S₀fin).card := by
    rw [Finset.card_sdiff_of_subset hS₀_sub, hS₀_card, hS_rem_fin_card, hS_rem_nc]
    split_ifs with hs3
    · rw [hs3] at hS_large'; omega
    · omega
  obtain ⟨S₁fin, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq htgt1_le
  have hS₀_rem : (S₀fin : Set V) ⊆ S_rem := fun _ h ↦
    (Set.Finite.mem_toFinset _).mp (hS₀_sub h)
  have hS₁_rem : (S₁fin : Set V) ⊆ S_rem := fun _ h ↦
    (Set.Finite.mem_toFinset _).mp (Finset.sdiff_subset (hS₁_sub h))
  have h01_disj : Disjoint (S₀fin : Set V) (S₁fin : Set V) :=
    Set.disjoint_left.mpr fun _ h0 h1 ↦ (Finset.mem_sdiff.mp (hS₁_sub h1)).2 h0
  let S_sub : Fin s → Set V := fun i ↦
    if i.val = 0 then (S₀fin : Set V)
    else if i.val = 1 then if s = 2 then S_rem \ (S₀fin : Set V) else (S₁fin : Set V)
    else S_rem \ ((S₀fin : Set V) ∪ (S₁fin : Set V))
  have hS_sub_rem : ∀ i : Fin s, S_sub i ⊆ S_rem := fun i x hx ↦ by
    dsimp only [S_sub] at hx; split_ifs at hx
    exacts [hS₀_rem hx, hx.1, hS₁_rem hx, hx.1]
  have hS_sub_disj : ∀ i j : Fin s, i ≠ j → Disjoint (S_sub i) (S_sub j) := fun i j hij ↦ by
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hij_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    dsimp only [S_sub] at hxi hxj
    rcases hs23 with hs2 | hs3 <;> split_ifs at hxi hxj <;> first
      | exact hij_val (by omega) | exact h01_disj.le_bot ⟨hxi, hxj⟩
      | exact h01_disj.le_bot ⟨hxj, hxi⟩ | exact hxj.2 hxi | exact hxi.2 hxj
      | exact hxj.2 (Or.inl hxi) | exact hxj.2 (Or.inr hxi)
      | exact hxi.2 (Or.inl hxj) | exact hxi.2 (Or.inr hxj)
  have hS_rem_cov : ∀ x ∈ S_rem, ∃ i : Fin s, x ∈ S_sub i := fun x hx ↦ by
    by_cases hx0 : x ∈ (S₀fin : Set V)
    · exact ⟨⟨0, by omega⟩, by simp [S_sub, hx0]⟩
    · rcases hs23 with hs2 | hs3
      · exact ⟨⟨1, by omega⟩, by simp [S_sub, hs2, hx, hx0]⟩
      · by_cases hx1 : x ∈ (S₁fin : Set V)
        · exact ⟨⟨1, by omega⟩, by simp [S_sub, hs3, hx1]⟩
        · exact ⟨⟨2, by omega⟩, by simp [S_sub, hx, hx0, hx1]⟩
  have hS_sub_card : ∀ i : Fin s,
      (if i.val = 0 then k - 1 else if s = 3 ∧ i.val = 1 then k - 2 else k - 1) ≤
        (S_sub i).ncard := fun i ↦ by
    have hi := i.isLt; dsimp only [S_sub]
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi0 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hi0 h, Set.ncard_coe_finset, hS₀_card]
    · by_cases hi1 : i.val = 1
      · rcases hs23 with hs2 | hs3
        · have hn31 : ¬ (s = 3 ∧ i.val = 1) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn31,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_left_iff.mpr fun h ↦ absurd hi1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hs2 h,
            Set.ncard_sdiff hS₀_rem, Set.ncard_coe_finset, hS₀_card, hS_rem_nc, hs2]
          rw [hs2] at hS_large'; omega
        · have h31 : s = 3 ∧ i.val = 1 := ⟨hs3, hi1⟩
          have hn2 : s ≠ 2 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_left_iff.mpr fun h ↦ absurd h31 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_left_iff.mpr fun h ↦ absurd hi1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn2,
            Set.ncard_coe_finset, hS₁_card, ite_eq_left_iff.mpr fun h ↦ absurd hs3 h]
      · have hs3 : s = 3 := by rcases hs23 with hs2 | hs3 <;> omega
        have hn31 : ¬ (s = 3 ∧ i.val = 1) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn31,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi1,
          Set.ncard_sdiff (Set.union_subset hS₀_rem hS₁_rem), Set.ncard_union_eq h01_disj,
          Set.ncard_coe_finset, Set.ncard_coe_finset, hS₀_card, hS₁_card,
          ite_eq_left_iff.mpr fun h ↦ absurd hs3 h, hS_rem_nc, hs3]
        rw [hs3] at hS_large'; omega
  let r₀ : S := uS ⟨0, by omega⟩
  let p_S : S → S := fun x ↦
    if hx : ∃ i : Fin s, uS i = x then
      if h0 : hx.choose.val = 0 then r₀ else uS ⟨hx.choose.val - 1, by omega⟩
    else
      have hrem : x.1 ∈ S_rem :=
        ⟨x.2, fun hmem ↦ hx ⟨eS ⟨x.1, hmem⟩, Subtype.ext (by simp [uS, u])⟩⟩
      uS (hS_rem_cov x.1 hrem).choose
  let ρ_S : S → ℕ := fun x ↦
    if hx : ∃ i : Fin s, uS i = x then hx.choose.val else s
  have hρ_uS : ∀ i : Fin s, ρ_S (uS i) = i.val := fun i ↦ by
    have hx : ∃ j : Fin s, uS j = uS i := ⟨i, rfl⟩
    simp only [ρ_S, hx, ↓reduceDIte]
    exact congrArg Fin.val (huS_inj hx.choose_spec)
  have hρ_not_uS : ∀ x : S, (¬ ∃ i : Fin s, uS i = x) → ρ_S x = s := fun x hx ↦ by
    simp only [ρ_S, hx, ↓reduceDIte]
  have hp_uS_succ : ∀ {i : Fin s} (hi : i.val ≠ 0),
      p_S (uS i) = uS ⟨i.val - 1, by omega⟩ := fun {i} hi ↦ by
    have hx : ∃ j : Fin s, uS j = uS i := ⟨i, rfl⟩
    have hch : hx.choose = i := huS_inj hx.choose_spec
    dsimp only [p_S]; simp only [hx, ↓reduceDIte, hch]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hi
  have hp_mem_range : ∀ x : S, ∃ j : Fin s, uS j = p_S x := fun x ↦ by
    dsimp only [p_S]; split_ifs
    exacts [⟨⟨0, by omega⟩, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  have hρ_S : ∀ x ≠ r₀, ρ_S (p_S x) < ρ_S x := fun x hxr ↦ by
    by_cases hx : ∃ i : Fin s, uS i = x
    · obtain ⟨i, rfl⟩ := hx
      have hi0 : i.val ≠ 0 := fun h0 ↦ hxr (congrArg uS (Fin.ext h0))
      rw [hp_uS_succ hi0, hρ_uS, hρ_uS]; dsimp; omega
    · rw [hρ_not_uS x hx]
      obtain ⟨j, hj⟩ := hp_mem_range x
      rw [← hj, hρ_uS]; exact j.isLt
  let H_S : SimpleGraph S := parentTree r₀ p_S
  have hHS_tree : H_S.IsTree := isTree_parentTree_of_lt hρ_S
  have hHS_le : H_S ≤ G.induce S := parentTree_le fun x hxr ↦ by
    have hne : x ≠ p_S x := fun h ↦ by
      have hlt := hρ_S x hxr; rw [← h] at hlt; exact lt_irrefl _ hlt
    exact hcl x.2 (p_S x).2 (fun h ↦ hne (Subtype.ext h))
  have hex_dom : ∀ Q : H.ConnectedComponent, ∃ u_dom : S_tilde, ∃ v : Q.supp,
      G.Adj u_dom.1 v.1.1 := fun Q ↦ by
    obtain ⟨w, hw, v, hvQ, hadj⟩ := (dominatesComps_iff.mp htil.isMinDomSet.dominates).2 Q
    exact ⟨⟨w, hw⟩, ⟨v, hvQ⟩, hadj⟩
  let attach : H.ConnectedComponent → S := fun Q ↦
    ⟨(hex_dom Q).choose.1, htil.isMinDomSet.subset (hex_dom Q).choose.2⟩
  let v_Q : ∀ Q : H.ConnectedComponent, Q.supp := fun Q ↦ (hex_dom Q).choose_spec.choose
  have hadj_Q : ∀ Q : H.ConnectedComponent, G.Adj (v_Q Q).1.1 (attach Q).1 := fun Q ↦
    (hex_dom Q).choose_spec.choose_spec.symm
  have hTQ_ex : ∀ Q : H.ConnectedComponent,
      ∃ T_Q : SimpleGraph Q.supp, IsSpanningGoodTree k {v_Q Q} (H.induce Q.supp) T_Q := fun Q ↦ by
    let _ : Fintype Q.supp := Fintype.ofFinite _
    let _ : DecidableRel (H.induce Q.supp).Adj := Classical.decRel _
    have hmd_Q' := component_minDegree_case2_ge hG2 Q
    have hS_lt := ncard_smallDegSet_lt (Or.inr hG2) hδ
    have hN1 := sub_ge_zero_of_degSumOrderThreshold1_le (degSumCase2_iff.mp hG2).2.1
    have hinj_Q : Function.Injective (fun z : Q.supp ↦ z.1.1) := fun _ _ h ↦
      Subtype.ext (Subtype.ext h)
    have hsqrt_le : Real.sqrt (Fintype.card Q.supp) ≤ Real.sqrt (Fintype.card V) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hinj_Q))
    have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le (stemFreeConst_nonneg k)
    have hdeg_Q : stemFreeConst k * Real.sqrt (Fintype.card Q.supp) +
        (k : ℝ) * (({v_Q Q} : Set Q.supp).ncard : ℝ) - 1 ≤ ((H.induce Q.supp).minDegree : ℝ) := by
      rw [Set.ncard_singleton, Nat.cast_one]
      linarith only [hmd_Q', hS_lt, hN1, hmul_le, sq_nonneg (k : ℝ),
        show (0 : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) + 1 by positivity]
    exact exists_isSpanningGoodTree hk (connected_induce_supp Q) (Set.singleton_nonempty _) hdeg_Q
  let T_Q : ∀ Q : H.ConnectedComponent, SimpleGraph Q.supp := fun Q ↦ (hTQ_ex Q).choose
  refine exists_isSpanningStemFreeTree_of_coreTree_and_componentGoodTrees
    ⟨uS ⟨0, by omega⟩ |>.1, (uS ⟨0, by omega⟩).2⟩ hHS_le hHS_tree v_Q T_Q
    (fun Q ↦ (hTQ_ex Q).choose_spec) attach hadj_Q fun x ↦ ?_
  by_cases hx : ∃ i : Fin s, uS i = x
  · obtain ⟨i, rfl⟩ := hx
    have hQ_priv : 1 ≤ {Q : H.ConnectedComponent | attach Q = uS i}.ncard := by
      obtain ⟨Q_i, _, hQ_excl⟩ := htil.isMinDomSet.exists_private_component (hu_mem i)
      refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨Q_i, Subtype.ext ?_⟩
      by_contra hne
      exact hQ_excl (attach Q_i).1 (hex_dom Q_i).choose.2 hne (v_Q Q_i) (v_Q Q_i).2
        (hadj_Q Q_i).symm
    let sub_S : Set S := {w : S | w.1 ∈ S_sub i}
    have hsub_ch : sub_S ⊆ {w : S | w ≠ r₀ ∧ p_S w = uS i} := fun w hw ↦ by
      have hw_rem : w.1 ∈ S_rem := hS_sub_rem i hw
      have hw_not_uS : ¬ ∃ j : Fin s, uS j = w := by
        rintro ⟨j, rfl⟩; exact hw_rem.2 (hu_mem j)
      refine ⟨fun h ↦ hw_not_uS ⟨⟨0, by omega⟩, h.symm⟩, ?_⟩
      dsimp only [p_S]; simp only [hw_not_uS, ↓reduceDIte]
      have hji : (hS_rem_cov w.1 hw_rem).choose = i := by
        by_contra hne
        exact (hS_sub_disj _ i hne).le_bot ⟨(hS_rem_cov w.1 hw_rem).choose_spec, hw⟩
      exact congrArg uS hji
    have himg_sub : Subtype.val '' sub_S = S_sub i := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred, sub_S]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, (hS_sub_rem i hz).1⟩, hz, rfl⟩⟩
    have hsub_nc : (S_sub i).ncard = sub_S.ncard := by
      rw [← himg_sub, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hHS_ge : k ≤ (H_S.neighborSet (uS i)).ncard := by
      by_cases hi0 : i.val = 0
      · have hir : uS i = r₀ := congrArg uS (Fin.ext hi0)
        let u1 : S := uS ⟨1, by omega⟩
        have hu1_mem : u1 ∈ {w : S | w ≠ r₀ ∧ p_S w = uS i} := by
          refine ⟨fun h ↦ by have := congrArg Fin.val (huS_inj h); dsimp at this; omega, ?_⟩
          rw [hp_uS_succ (by dsimp; omega)]
          exact congrArg uS (Fin.ext (by dsimp; exact hi0.symm))
        have hu1_not : u1 ∉ sub_S := fun h ↦ (hS_sub_rem i h).2 (hu_mem ⟨1, by omega⟩)
        have hle := Set.ncard_le_ncard (Set.insert_subset hu1_mem hsub_ch) (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem hu1_not (Set.toFinite _), hir] at hle
        rw [hir, ncard_neighborSet_parentTree_root]
        have hcard_i := hS_sub_card i
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h), hsub_nc] at hcard_i
        omega
      · have hir : uS i ≠ r₀ := fun h ↦ hi0 (congrArg Fin.val (huS_inj h))
        rw [ncard_neighborSet_parentTree_of_ne hρ_S hir]
        by_cases hnext : i.val + 1 < s
        · have hs3 : s = 3 := by rcases hs23 with hs2 | hs3 <;> omega
          have hi1 : i.val = 1 := by omega
          let u2 : S := uS ⟨2, by omega⟩
          have hu2_mem : u2 ∈ {w : S | w ≠ r₀ ∧ p_S w = uS i} := by
            refine ⟨fun h ↦ by have := congrArg Fin.val (huS_inj h); dsimp at this; omega, ?_⟩
            rw [hp_uS_succ (by dsimp; omega)]
            exact congrArg uS (Fin.ext (by dsimp; exact hi1.symm))
          have hu2_not : u2 ∉ sub_S := fun h ↦ (hS_sub_rem i h).2 (hu_mem ⟨2, by omega⟩)
          have hle := Set.ncard_le_ncard (Set.insert_subset hu2_mem hsub_ch) (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem hu2_not (Set.toFinite _)] at hle
          have hcard_i := hS_sub_card i
          have h31 : s = 3 ∧ i.val = 1 := ⟨hs3, hi1⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_left_iff.mpr fun h ↦ absurd h31 h, hsub_nc] at hcard_i
          omega
        · have hle := Set.ncard_le_ncard hsub_ch (Set.toFinite _)
          have hcard_i := hS_sub_card i
          have hn1 : ¬ (s = 3 ∧ i.val = 1) := fun ⟨_, hi1⟩ ↦ hnext (by omega)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn1, hsub_nc] at hcard_i
          omega
    exact Or.inr (Nat.add_le_add hHS_ge hQ_priv)
  · have hxr : x ≠ r₀ := fun h ↦ hx ⟨⟨0, by omega⟩, h.symm⟩
    have hemp_H : {w : S | w ≠ r₀ ∧ p_S w = x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w ⟨_, hpw⟩ ↦
        hx (let ⟨j, hj⟩ := hp_mem_range w; ⟨j, hj.trans hpw⟩)
    have hemp_Q : {Q : H.ConnectedComponent | attach Q = x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun Q hQ ↦ hx ⟨eS (hex_dom Q).choose,
        Subtype.ext (by dsimp [uS, u]; rw [eS.symm_apply_apply]; exact congrArg Subtype.val hQ)⟩
    rw [ncard_neighborSet_parentTree_of_ne hρ_S hxr, hemp_H, hemp_Q, Set.ncard_empty,
      Set.ncard_empty]
    exact Or.inl rfl

end CaseTwoLarge

/-! ### 3. Case 2 with Small `S` (`|S| ≤ (k - 1)|S_tilde| + 1`) -/

section CaseTwoSmall

private lemma two_comps_construct_of_degrees {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG2 : DegSumCase2 k G)
    (Q_hi Q_lo : (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent)
    (hQ_ne : Q_hi ≠ Q_lo)
    (hQ_univ : ∀ Q : (G.induce (smallDegSet G (degSumThreshold k G))ᶜ).ConnectedComponent,
      Q = Q_hi ∨ Q = Q_lo)
    {u_hi u_lo : V} (hu_hi : u_hi ∈ smallDegSet G (degSumThreshold k G))
    (hu_lo : u_lo ∈ smallDegSet G (degSumThreshold k G)) (hu_ne : u_hi ≠ u_lo)
    (hdisj_adj : (∀ v ∈ Q_lo.supp, ¬ G.Adj u_hi v.1) ∧ (∀ v ∈ Q_hi.supp, ¬ G.Adj u_lo v.1))
    (hdom_hi : ∃ v ∈ Q_hi.supp, G.Adj u_hi v.1) (hdom_lo : ∃ v ∈ Q_lo.supp, G.Adj u_lo v.1)
    (hS_le : (smallDegSet G (degSumThreshold k G)).ncard ≤ 2 * k - 1)
    (hd_hi : 2 * k ≤ (G.neighborSet u_hi).ncard) (hd_lo : k + 1 ≤ (G.neighborSet u_lo).ncard) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  let S := smallDegSet G (degSumThreshold k G)
  let H := G.induce Sᶜ
  have hG2_iff := degSumCase2_iff.mp hG2
  have hcl : G.IsClique S := isClique_smallDegSet (degSumThreshold_le_sigmaTwo (Or.inr hG2))
  let V_hi : Set V := (fun z : ↥(Sᶜ : Set V) ↦ z.1) '' Q_hi.supp
  let V_lo : Set V := (fun z : ↥(Sᶜ : Set V) ↦ z.1) '' Q_lo.supp
  have hV_hi_sub : V_hi ⊆ Sᶜ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hV_lo_sub : V_lo ⊆ Sᶜ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hV_disj : Disjoint V_hi V_lo := by
    refine Set.disjoint_left.mpr fun _ ⟨z₀, hz₀, hzx⟩ ⟨z₁, hz₁, hzy⟩ ↦ hQ_ne ?_
    have hz_eq : z₀ = z₁ := Subtype.ext (hzx.trans hzy.symm)
    exact ((ConnectedComponent.mem_supp_iff Q_hi z₀).mp hz₀).symm.trans
      (hz_eq ▸ (ConnectedComponent.mem_supp_iff Q_lo z₁).mp hz₁)
  have hV_union : V_hi ∪ V_lo = Sᶜ := by
    refine Set.Subset.antisymm (Set.union_subset hV_hi_sub hV_lo_sub) fun x hx ↦ ?_
    let z : ↥(Sᶜ : Set V) := ⟨x, hx⟩
    rcases hQ_univ (H.connectedComponentMk z) with h0 | h1
    · exact Or.inl ⟨z, (ConnectedComponent.mem_supp_iff Q_hi z).mpr h0, rfl⟩
    · exact Or.inr ⟨z, (ConnectedComponent.mem_supp_iff Q_lo z).mpr h1, rfl⟩
  obtain ⟨v_lo, hv_lo_Q, hv_lo_adj⟩ := hdom_lo
  have hv_lo_mem : v_lo.1 ∈ G.neighborSet u_lo \ {u_hi} :=
    ⟨hv_lo_adj, fun h ↦ v_lo.2 (h ▸ hu_hi)⟩
  have hnb_lo_card : k - 1 ≤ (G.neighborSet u_lo \ {u_hi, v_lo.1}).ncard := by
    have hu_hi_mem : u_hi ∈ G.neighborSet u_lo := hcl hu_lo hu_hi hu_ne.symm
    have hsub : (G.neighborSet u_lo \ {u_hi}) \ {v_lo.1} = G.neighborSet u_lo \ {u_hi, v_lo.1} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← hsub, Set.ncard_sdiff_singleton_of_mem hv_lo_mem,
      Set.ncard_sdiff_singleton_of_mem hu_hi_mem]
    omega
  have hk1_lo_le : k - 1 ≤ (Set.toFinite (G.neighborSet u_lo \ {u_hi, v_lo.1})).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hnb_lo_card
  obtain ⟨Z_lo'fin, hZ_lo'_sub, hZ_lo'_card⟩ := Finset.exists_subset_card_eq hk1_lo_le
  let Z_lo : Set V := insert v_lo.1 (Z_lo'fin : Set V)
  have hZ_lo'_sub_set : (Z_lo'fin : Set V) ⊆ G.neighborSet u_lo \ {u_hi, v_lo.1} := fun _ hx ↦
    (Set.Finite.mem_toFinset _).mp (hZ_lo'_sub hx)
  have hZ_lo_sub : Z_lo ⊆ G.neighborSet u_lo \ {u_hi} := Set.insert_subset hv_lo_mem
    (hZ_lo'_sub_set.trans fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, fun h ↦ hx2 (Or.inl h)⟩)
  have hv_lo_not_Z_lo' : v_lo.1 ∉ (Z_lo'fin : Set V) := fun h ↦
    (hZ_lo'_sub_set h).2 (Or.inr rfl)
  have hZ_lo_nc : Z_lo.ncard = k := by
    rw [Set.ncard_insert_of_notMem hv_lo_not_Z_lo', Set.ncard_coe_finset, hZ_lo'_card]; omega
  have hZ_lo_disj_V_hi : Disjoint Z_lo V_hi := Set.disjoint_left.mpr fun x hxZ ⟨v, hvQ, hvx⟩ ↦
    hdisj_adj.2 v hvQ (have hvx' : v.1 = x := hvx; hvx'.symm ▸ (hZ_lo_sub hxZ).1)
  have hZ_lo_inter_hi_le : (G.neighborSet u_hi ∩ Z_lo).ncard ≤ k - 1 := by
    have hsub : G.neighborSet u_hi ∩ Z_lo ⊆ Z_lo \ {v_lo.1} := fun _ ⟨hx1, hx2⟩ ↦
      ⟨hx2, fun h ↦ hdisj_adj.1 v_lo hv_lo_Q (h ▸ hx1)⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_sdiff_singleton_of_mem (Set.mem_insert v_lo.1 _), hZ_lo_nc] at hle
  let B : Set V := S \ (Z_lo ∪ {u_hi, u_lo})
  let C_pool : Set V := G.neighborSet u_hi ∩ V_hi
  have hB_sub : B ⊆ G.neighborSet u_hi \ (Z_lo ∪ {u_lo}) := fun _ ⟨hxS, hxnot⟩ ↦
    ⟨hcl hu_hi hxS (fun h ↦ hxnot (Or.inr (Or.inl h.symm))),
      fun h ↦ h.elim (fun h1 ↦ hxnot (Or.inl h1)) (fun h2 ↦ hxnot (Or.inr (Or.inr h2)))⟩
  have hC_sub : C_pool ⊆ G.neighborSet u_hi \ (Z_lo ∪ {u_lo}) := fun _ ⟨hxnb, hxV⟩ ↦
    ⟨hxnb, fun h ↦ h.elim (fun hz ↦ hZ_lo_disj_V_hi.le_bot ⟨hz, hxV⟩)
      fun hu ↦ (hV_hi_sub hxV) (hu ▸ hu_lo)⟩
  have hBC_union : B ∪ C_pool = G.neighborSet u_hi \ (Z_lo ∪ {u_lo}) := by
    refine Set.Subset.antisymm (Set.union_subset hB_sub hC_sub) fun x ⟨hxnb, hxnot⟩ ↦ ?_
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hxS, fun h ↦ h.elim (fun hz ↦ hxnot (Or.inl hz))
        (fun h ↦ h.elim (fun hhi ↦ hxnb.ne' hhi) (fun hlo ↦ hxnot (Or.inr hlo)))⟩
    · rcases (hV_union.symm ▸ hxS : x ∈ V_hi ∪ V_lo) with hxhi | ⟨v, hvQ, rfl⟩
      · exact Or.inr ⟨hxnb, hxhi⟩
      · exact absurd hxnb (hdisj_adj.1 v hvQ)
  have hBC_disj : Disjoint B C_pool := Set.disjoint_left.mpr fun _ hxB hxC ↦
    (hV_hi_sub hxC.2) hxB.1
  have hrem_hi_ge : k ≤ B.ncard + C_pool.ncard := by
    rw [← Set.ncard_union_eq hBC_disj (Set.toFinite _) (Set.toFinite _), hBC_union]
    have hsub_eq : (G.neighborSet u_hi \ (G.neighborSet u_hi ∩ Z_lo)) \ {u_lo} =
        G.neighborSet u_hi \ (Z_lo ∪ {u_lo}) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
      tauto
    have hu_lo_mem : u_lo ∈ G.neighborSet u_hi \ (G.neighborSet u_hi ∩ Z_lo) :=
      ⟨hcl hu_hi hu_lo hu_ne, fun ⟨_, h⟩ ↦ (hZ_lo_sub h).1.ne' rfl⟩
    have hnc := Set.ncard_sdiff_singleton_of_mem hu_lo_mem
      (s := G.neighborSet u_hi \ (G.neighborSet u_hi ∩ Z_lo))
    rw [hsub_eq, Set.ncard_sdiff Set.inter_subset_left] at hnc; omega
  have hC_pos : 1 ≤ C_pool.ncard := by
    obtain ⟨v, hvQ, hadj⟩ := hdom_hi
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v.1, hadj, ⟨v, hvQ, rfl⟩⟩
  let m : ℕ := max 1 (k - B.ncard)
  have hm_ge1 : 1 ≤ m := le_max_left _ _
  have hm_lek : m ≤ k := max_le (by omega) (Nat.sub_le _ _)
  have hm_le_C : m ≤ (Set.toFinite C_pool).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact max_le hC_pos (by omega)
  obtain ⟨Cfin, hC_sub_fin, hC_card⟩ := Finset.exists_subset_card_eq hm_le_C
  let C : Set V := Cfin
  have hC_sub_pool : C ⊆ C_pool := fun _ hx ↦ (Set.Finite.mem_toFinset _).mp (hC_sub_fin hx)
  have hC_nc : C.ncard = m := by rw [Set.ncard_coe_finset, hC_card]
  let Z_hi : Set V := B ∪ C
  have hB_disj_C : Disjoint B C := hBC_disj.mono_right hC_sub_pool
  have hZ_hi_nc : k ≤ Z_hi.ncard := by
    rw [Set.ncard_union_eq hB_disj_C (Set.toFinite _) (Set.toFinite _), hC_nc]; omega
  let S'₀ : Set V := Z_hi ∩ S
  let S'₁ : Set V := Z_lo ∩ S
  have hS'₀_eq : S'₀ = B := by
    ext x; simp only [S'₀, Z_hi, Set.mem_inter_iff, Set.mem_union]
    exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim id (fun hxC ↦ absurd hxS (hV_hi_sub (hC_sub_pool hxC).2)),
      fun hxB ↦ ⟨Or.inl hxB, hxB.1⟩⟩
  have hS'₁_sub : S'₁ ⊆ S \ {u_hi, u_lo} := fun _ ⟨hxZ, hxS⟩ ↦
    ⟨hxS, fun h ↦ h.elim (fun hhi ↦ (hZ_lo_sub hxZ).2 hhi)
      (fun hlo ↦ (hZ_lo_sub hxZ).1.ne' hlo)⟩
  have hS'₀_sub : S'₀ ⊆ S \ {u_hi, u_lo} := by
    rw [hS'₀_eq]; exact fun _ ⟨hxS, hxnot⟩ ↦ ⟨hxS, fun h ↦ hxnot (Or.inr h)⟩
  have hS'_disj : Disjoint S'₀ S'₁ := Set.disjoint_left.mpr fun _ hx0 hx1 ↦ by
    rw [hS'₀_eq] at hx0; exact hx0.2 (Or.inl hx1.1)
  have hS'_union : S'₀ ∪ S'₁ = S \ {u_hi, u_lo} := by
    refine Set.Subset.antisymm (Set.union_subset hS'₀_sub hS'₁_sub) fun x ⟨hxS, hne⟩ ↦ ?_
    by_cases hxZ : x ∈ Z_lo
    · exact Or.inr ⟨hxZ, hxS⟩
    · exact Or.inl (hS'₀_eq.symm ▸ ⟨hxS, fun h ↦ h.elim hxZ hne⟩)
  let r₀ : S := ⟨u_hi, hu_hi⟩
  let r₁ : S := ⟨u_lo, hu_lo⟩
  let p_S : S → S := fun s ↦
    if s.1 = u_hi then r₀ else if s.1 = u_lo then r₀ else if s.1 ∈ S'₀ then r₀ else r₁
  let ρ_S : S → ℕ := fun s ↦
    if s.1 = u_hi then 0 else if s.1 = u_lo ∨ s.1 ∈ S'₀ then 1 else 2
  have hu_lo_not_S'₀ : u_lo ∉ S'₀ := fun h ↦ (hS'₀_sub h).2 (Or.inr rfl)
  have hu_hi_not_S'₀ : u_hi ∉ S'₀ := fun h ↦ (hS'₀_sub h).2 (Or.inl rfl)
  have hu_hi_not_S'₁ : u_hi ∉ S'₁ := fun h ↦ (hS'₁_sub h).2 (Or.inl rfl)
  have hu_lo_not_S'₁ : u_lo ∉ S'₁ := fun h ↦ (hS'₁_sub h).2 (Or.inr rfl)
  have hp_r₁ : p_S r₁ = r₀ := by
    dsimp only [p_S, r₁]; split_ifs with h0 h1 <;> first | rfl | exact absurd rfl h1
  have hp_S0 : ∀ {w : S}, w.1 ∈ S'₀ → p_S w = r₀ := fun hw ↦ by
    dsimp only [p_S]; split_ifs <;> rfl
  have hp_S1 : ∀ {w : S}, w.1 ∈ S'₁ → p_S w = r₁ := fun {w} hw ↦ by
    dsimp only [p_S]; split_ifs with h0 h1 h2
    · exact absurd (h0 ▸ hw) hu_hi_not_S'₁
    · exact absurd (h1 ▸ hw) hu_lo_not_S'₁
    · exact absurd hw (fun h1' ↦ hS'_disj.le_bot ⟨h2, h1'⟩)
    · rfl
  have hρ_r₀ : ρ_S r₀ = 0 := by dsimp only [ρ_S, r₀]; simp
  have hρ_r₁ : ρ_S r₁ = 1 := by
    dsimp only [ρ_S, r₁]; split_ifs with h0 h1
    exacts [absurd h0 hu_ne.symm, rfl, absurd (Or.inl rfl) h1]
  have hρ_S0 : ∀ {w : S}, w.1 ∈ S'₀ → ρ_S w = 1 := fun {w} hw ↦ by
    dsimp only [ρ_S]; split_ifs with h0 h1
    exacts [absurd (h0 ▸ hw) hu_hi_not_S'₀, rfl, absurd (Or.inr hw) h1]
  have hρ_S1 : ∀ {w : S}, w.1 ∈ S'₁ → ρ_S w = 2 := fun {w} hw ↦ by
    dsimp only [ρ_S]; split_ifs with h0 h1
    · exact absurd (h0 ▸ hw) hu_hi_not_S'₁
    · exact absurd h1 (fun hor ↦ hor.elim (fun h ↦ hu_lo_not_S'₁ (h ▸ hw))
        fun h0' ↦ hS'_disj.le_bot ⟨h0', hw⟩)
    · rfl
  have hs_cases : ∀ s : S, s = r₀ ∨ s = r₁ ∨ s.1 ∈ S'₀ ∨ s.1 ∈ S'₁ := fun s ↦ by
    by_cases hs0 : s.1 = u_hi
    · exact Or.inl (Subtype.ext hs0)
    · by_cases hs1 : s.1 = u_lo
      · exact Or.inr (Or.inl (Subtype.ext hs1))
      · by_cases hs'0 : s.1 ∈ S'₀
        · exact Or.inr (Or.inr (Or.inl hs'0))
        · exact Or.inr (Or.inr (Or.inr
            ((hS'_union.symm.subset ⟨s.2, fun h ↦ h.elim hs0 hs1⟩).resolve_left hs'0)))
  have hρ_S : ∀ s : S, s ≠ r₀ → ρ_S (p_S s) < ρ_S s := fun s hs ↦ by
    rcases hs_cases s with rfl | rfl | hs'0 | hs'1
    · exact absurd rfl hs
    · rw [hp_r₁, hρ_r₀, hρ_r₁]; omega
    · rw [hp_S0 hs'0, hρ_r₀, hρ_S0 hs'0]; omega
    · rw [hp_S1 hs'1, hρ_r₁, hρ_S1 hs'1]; omega
  let H_S : SimpleGraph S := parentTree r₀ p_S
  have hHS_tree : H_S.IsTree := isTree_parentTree_of_lt hρ_S
  have hHS_le : H_S ≤ G.induce S := parentTree_le fun s hs ↦ by
    rcases hs_cases s with rfl | rfl | hs'0 | hs'1
    · exact absurd rfl hs
    · rw [hp_r₁]; exact hcl hu_lo hu_hi hu_ne.symm
    · rw [hp_S0 hs'0]
      exact hcl s.2 hu_hi (fun h ↦ hu_hi_not_S'₀ (have h' : s.1 = u_hi := h; h' ▸ hs'0))
    · rw [hp_S1 hs'1]
      exact hcl s.2 hu_lo (fun h ↦ hu_lo_not_S'₁ (have h' : s.1 = u_lo := h; h' ▸ hs'1))
  have hHS_deg_r₀ : (H_S.neighborSet r₀).ncard = 1 + S'₀.ncard := by
    rw [ncard_neighborSet_parentTree_root]
    have heq : {w : S | w ≠ r₀ ∧ p_S w = r₀} = insert r₁ {w : S | w.1 ∈ S'₀} := by
      ext w; simp only [Set.mem_ofPred, Set.mem_insert_iff]
      refine ⟨fun ⟨hwr, hpw⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hs_cases w with rfl | rfl | hw'0 | hw'1
        · exact absurd rfl hwr
        · exact Or.inl rfl
        · exact Or.inr hw'0
        · rw [hp_S1 hw'1] at hpw; exact absurd (congrArg Subtype.val hpw) hu_ne.symm
      · rcases h with rfl | hw'0
        · exact ⟨fun h ↦ hu_ne.symm (congrArg Subtype.val h), hp_r₁⟩
        · exact ⟨fun h ↦ hu_hi_not_S'₀
            (have h' : w.1 = u_hi := congrArg Subtype.val h; h' ▸ hw'0), hp_S0 hw'0⟩
    have hr₁_not : r₁ ∉ {w : S | w.1 ∈ S'₀} := hu_lo_not_S'₀
    have himg : Subtype.val '' {w : S | w.1 ∈ S'₀} = S'₀ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred]
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ⟨⟨x, (hS'₀_sub hx).1⟩, hx, rfl⟩⟩
    rw [heq, Set.ncard_insert_of_notMem hr₁_not,
      ← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Nat.add_comm]
  have hHS_deg_r₁ : (H_S.neighborSet r₁).ncard = 1 + S'₁.ncard := by
    rw [ncard_neighborSet_parentTree_of_ne hρ_S (fun h ↦ hu_ne.symm (congrArg Subtype.val h))]
    have heq : {w : S | w ≠ r₀ ∧ p_S w = r₁} = {w : S | w.1 ∈ S'₁} := by
      ext w; simp only [Set.mem_ofPred]
      refine ⟨fun ⟨hwr, hpw⟩ ↦ ?_, fun hw'1 ↦
        ⟨fun h ↦ hu_hi_not_S'₁ (have h' : w.1 = u_hi := congrArg Subtype.val h; h' ▸ hw'1),
          hp_S1 hw'1⟩⟩
      rcases hs_cases w with rfl | rfl | hw'0 | hw'1
      · exact absurd rfl hwr
      · rw [hp_r₁] at hpw; exact absurd (congrArg Subtype.val hpw) hu_ne
      · rw [hp_S0 hw'0] at hpw; exact absurd (congrArg Subtype.val hpw) hu_ne
      · exact hw'1
    have himg : Subtype.val '' {w : S | w.1 ∈ S'₁} = S'₁ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred]
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ⟨⟨x, (hS'₁_sub hx).1⟩, hx, rfl⟩⟩
    rw [heq, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  have hHS_deg_other : ∀ s : S, s ≠ r₀ → s ≠ r₁ → (H_S.neighborSet s).ncard = 1 := by
    intro s hs0 hs1
    rw [ncard_neighborSet_parentTree_of_ne hρ_S hs0]
    have hemp : {w : S | w ≠ r₀ ∧ p_S w = s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w ⟨_, hpw⟩ ↦ by
        dsimp only [p_S] at hpw
        split_ifs at hpw <;> [exact hs0 hpw.symm; exact hs0 hpw.symm;
          exact hs0 hpw.symm; exact hs1 hpw.symm]
    rw [hemp, Set.ncard_empty]
  let U₀ : Set V := C
  let U₁ : Set V := Z_lo ∩ V_lo
  let U : Set V := U₀ ∪ U₁
  have hU₀_sub_hi : U₀ ⊆ V_hi := fun _ hx ↦ (hC_sub_pool hx).2
  have hU₁_sub_lo : U₁ ⊆ V_lo := Set.inter_subset_right
  have hU_disj : Disjoint U₀ U₁ := hV_disj.mono hU₀_sub_hi hU₁_sub_lo
  have hUS : U ⊆ Sᶜ := Set.union_subset (hU₀_sub_hi.trans hV_hi_sub)
    (hU₁_sub_lo.trans hV_lo_sub)
  have hZ_lo_split : Z_lo = S'₁ ∪ U₁ := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hx, hxS⟩
    · rcases (hV_union.symm ▸ hxS : x ∈ V_hi ∪ V_lo) with hxhi | hxlo
      · exact absurd hxhi (Set.disjoint_left.mp hZ_lo_disj_V_hi hx)
      · exact Or.inr ⟨hx, hxlo⟩
  have hZ_lo_disj_split : Disjoint S'₁ U₁ :=
    Set.disjoint_left.mpr fun _ ⟨_, hxS⟩ ⟨_, hxlo⟩ ↦ hV_lo_sub hxlo hxS
  have hS1_U1_sum : S'₁.ncard + U₁.ncard = k := by
    rw [← Set.ncard_union_eq hZ_lo_disj_split, ← hZ_lo_split, hZ_lo_nc]
  have hU₁_pos : 1 ≤ U₁.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v_lo.1, Set.mem_insert _ _, ⟨v_lo, hv_lo_Q, rfl⟩⟩
  have hU₁_lek : U₁.ncard ≤ k := by omega
  have hU₀_bounds : 1 ≤ U₀.ncard ∧ U₀.ncard ≤ k := by rw [hC_nc]; exact ⟨hm_ge1, hm_lek⟩
  let attach : U → S := fun x ↦ if x.1 ∈ U₀ then r₀ else r₁
  have hadj_att : ∀ x : U, G.Adj x.1 (attach x).1 := fun x ↦ by
    dsimp only [attach]; split_ifs with hx0
    · exact (hC_sub_pool hx0).1.symm
    · exact (hZ_lo_sub (x.2.resolve_left hx0).1).1.symm
  have hinj_supp : ∀ Q : H.ConnectedComponent,
      Function.Injective (fun z : Q.supp ↦ z.1.1) := fun _ _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hFQ_ex : ∀ Q : H.ConnectedComponent, ∃ F_Q : SimpleGraph Q.supp,
      F_Q ≤ H.induce Q.supp ∧ F_Q.IsAcyclic ∧ Nat.card F_Q.ConnectedComponent =
        {z : Q.supp | z.1.1 ∈ U}.ncard ∧
      ∀ C : F_Q.ConnectedComponent, (C.supp ∩ {z : Q.supp | z.1.1 ∈ U}).ncard = 1 ∧
        IsGoodTree k {x : C.supp | x.1.1.1 ∈ U} (F_Q.induce C.supp) := fun Q ↦ by
    let U_Q : Set Q.supp := {z : Q.supp | z.1.1 ∈ U}
    have hUQ_bounds : U_Q.Nonempty ∧ U_Q.ncard ≤ k := by
      rcases hQ_univ Q with hQ | hQ
      · have himg : (fun z : Q.supp ↦ z.1.1) '' U_Q = U₀ := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred, U_Q, U, Set.mem_union]
          refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz.elim id (fun hx1 ↦ False.elim ?_), fun hx ↦ ?_⟩
          · exact hV_disj.le_bot ⟨⟨z.1, hQ ▸ z.2, rfl⟩, hU₁_sub_lo hx1⟩
          · obtain ⟨z, hzQ, hzx⟩ := hU₀_sub_hi hx
            exact ⟨⟨z, hQ ▸ hzQ⟩, Or.inl (by simpa [hzx] using hx), hzx⟩
        have hnc : U_Q.ncard = U₀.ncard := by
          rw [← Set.ncard_image_of_injective _ (hinj_supp Q), himg]
        obtain ⟨x, hx⟩ := (Set.ncard_pos).mp (hnc ▸ hU₀_bounds.1)
        exact ⟨⟨x, hx⟩, hnc ▸ hU₀_bounds.2⟩
      · have himg : (fun z : Q.supp ↦ z.1.1) '' U_Q = U₁ := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred, U_Q, U, Set.mem_union]
          refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz.elim (fun hx0 ↦ False.elim ?_) id, fun hx ↦ ?_⟩
          · exact hV_disj.le_bot ⟨hU₀_sub_hi hx0, ⟨z.1, hQ ▸ z.2, rfl⟩⟩
          · obtain ⟨z, hzQ, hzx⟩ := hU₁_sub_lo hx
            exact ⟨⟨z, hQ ▸ hzQ⟩, Or.inr (by simpa [hzx] using hx), hzx⟩
        have hnc : U_Q.ncard = U₁.ncard := by
          rw [← Set.ncard_image_of_injective _ (hinj_supp Q), himg]
        obtain ⟨x, hx⟩ := (Set.ncard_pos).mp (hnc ▸ hU₁_pos)
        exact ⟨⟨x, hx⟩, hnc ▸ hU₁_lek⟩
    have hmd_Q' := component_minDegree_case2_ge hG2 Q
    have hsqrt_le : Real.sqrt (Fintype.card Q.supp) ≤ Real.sqrt (Fintype.card V) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (hinj_supp Q)))
    have hmul_le := mul_le_mul_of_nonneg_left hsqrt_le (stemFreeConst_nonneg k)
    have hN2 := add_lt_div_four_of_degSumOrderThreshold1_le hk hG2_iff.2.1
    have hS_r : (S.ncard : ℝ) ≤ 2 * (k : ℝ) - 1 := by
      have hc : (S.ncard : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hS_le
      rw [Nat.cast_sub (by omega)] at hc; push_cast at hc; exact hc
    have hUQ_r : (U_Q.ncard : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hUQ_bounds.2
    have hmul_U : ((k : ℝ) + 1) * (U_Q.ncard : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hUQ_r (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    have hk_sq : (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith only [hk_r]
    have hdeg_Q : stemFreeConst k * Real.sqrt (Fintype.card Q.supp) +
        ((k : ℝ) + 1) * (U_Q.ncard : ℝ) - 1 ≤ ((H.induce Q.supp).minDegree : ℝ) := by
      linarith only [hmd_Q', hmul_le, hN2, hS_r, hmul_U, hk_sq]
    exact exists_spanningGoodForest hk (connected_induce_supp Q) hUQ_bounds.1 hdeg_Q
  let F_Q : ∀ Q : H.ConnectedComponent, SimpleGraph Q.supp := fun Q ↦ (hFQ_ex Q).choose
  refine exists_isSpanningStemFreeTree_of_coreTree_and_componentForests ⟨u_hi, hu_hi⟩ hHS_le
    hHS_tree hUS attach hadj_att F_Q (fun Q ↦ (hFQ_ex Q).choose_spec.1)
    (fun Q ↦ (hFQ_ex Q).choose_spec.2.2.2) fun s ↦ ?_
  have hfib_r₀ : {u : U | attach u = r₀}.ncard = U₀.ncard := by
    have himg : Subtype.val '' {u : U | attach u = r₀} = U₀ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred, attach]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun hx ↦ ⟨⟨x, Or.inl hx⟩, by simp [hx], rfl⟩⟩
      subst hux; by_contra hx0; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)] at hu
      exact absurd (congrArg Subtype.val hu) hu_ne.symm
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  have hfib_r₁ : {u : U | attach u = r₁}.ncard = U₁.ncard := by
    have himg : Subtype.val '' {u : U | attach u = r₁} = U₁ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred, attach]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_,
        fun hx ↦ ⟨⟨x, Or.inr hx⟩, by simp [show x ∉ U₀ from fun h ↦ hU_disj.le_bot ⟨h, hx⟩], rfl⟩⟩
      subst hux; by_cases hx0 : u.1 ∈ U₀
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)] at hu
        exact absurd (congrArg Subtype.val hu) hu_ne
      · exact u.2.resolve_left hx0
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  by_cases hs0 : s = r₀
  · subst hs0
    rw [hHS_deg_r₀, hfib_r₀, add_assoc, show S'₀.ncard + U₀.ncard = Z_hi.ncard by
      rw [hS'₀_eq, Set.ncard_union_eq hB_disj_C (Set.toFinite _) (Set.toFinite _)]]
    exact Or.inr (by omega)
  · by_cases hs1 : s = r₁
    · subst hs1; rw [hHS_deg_r₁, hfib_r₁]; exact Or.inr (by omega)
    · have hemp : {u : U | attach u = s} = ∅ :=
        Set.eq_empty_of_forall_notMem fun u hu ↦ by
          change (if u.1 ∈ U₀ then r₀ else r₁) = s at hu
          split_ifs at hu <;> [exact hs0 hu.symm; exact hs1 hu.symm]
      rw [hHS_deg_other s hs0 hs1, hemp, Set.ncard_empty]
      exact Or.inl rfl

/-- **Case 2 (`|S| ≤ (k - 1)|S_tilde| + 1`)**: under `(G2)` with `2 ≤ k`, `G` connected,
`δ(G) < c_k √n`, an optimal dominating set `S_tilde` with `|S_tilde| ∈ {2, 3}`,
`|S| ≤ (k - 1)|S_tilde| + 1`, and `d_G(u) ≤ k` for every singleton dominating vertex `u ∈ S`, `G`
admits a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_case2_small_smallDegSet {k : ℕ} (hk : 2 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hG2 : DegSumCase2 k G)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    {S_tilde : Set V}
    (htil : IsOptimalDomSet G (smallDegSet G (degSumThreshold k G)) S_tilde)
    (hs_bounds : S_tilde.ncard = 2 ∨ S_tilde.ncard = 3)
    (hS_small : (smallDegSet G (degSumThreshold k G)).ncard ≤ (k - 1) * S_tilde.ncard + 1)
    (hsmall : ∀ u ∈ smallDegSet G (degSumThreshold k G),
      DominatesComps G (smallDegSet G (degSumThreshold k G)) {u} →
      (G.neighborSet u).ncard ≤ k) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  let S := smallDegSet G (degSumThreshold k G)
  let H := G.induce Sᶜ
  have hcl : G.IsClique S := isClique_smallDegSet (degSumThreshold_le_sigmaTwo (Or.inr hG2))
  have hq_le3 : Nat.card H.ConnectedComponent ≤ 3 := card_component_le_three_of_case2 hk hG2 hδ
  have hq_ge : S_tilde.ncard ≤ Nat.card H.ConnectedComponent :=
    htil.isMinDomSet.ncard_le_card_component
  have hS_small' : S.ncard ≤ (k - 1) * S_tilde.ncard + 1 := hS_small
  have hq_ne3 : Nat.card H.ConnectedComponent ≠ 3 := fun hq3 ↦ by
    have hS_le : S.ncard ≤ 3 * k - 2 := by
      rcases hs_bounds with h2 | h3 <;> [rw [h2] at hS_small'; rw [h3] at hS_small'] <;> omega
    have hq_le2 : Nat.card H.ConnectedComponent ≤ 2 :=
      card_component_le_two_of_case2_of_ncard_le hk hG2 hδ hS_le
    omega
  have hq2 : Nat.card H.ConnectedComponent = 2 := by rcases hs_bounds with h2 | h3 <;> omega
  have hs2 : S_tilde.ncard = 2 := by rcases hs_bounds with h2 | h3 <;> omega
  have hS_le : S.ncard ≤ 2 * k - 1 := by rw [hs2] at hS_small'; omega
  obtain ⟨u_a, u_b, hu_ab_ne, hS_tilde_eq⟩ := Set.ncard_eq_two.mp hs2
  have hu_a_S : u_a ∈ S := htil.isMinDomSet.subset (by simp [hS_tilde_eq])
  have hu_b_S : u_b ∈ S := htil.isMinDomSet.subset (by simp [hS_tilde_eq])
  obtain ⟨Q_a, hQ_a_ex, hQ_a_excl⟩ :=
    htil.isMinDomSet.exists_private_component (show u_a ∈ S_tilde by simp [hS_tilde_eq])
  obtain ⟨Q_b, hQ_b_ex, hQ_b_excl⟩ :=
    htil.isMinDomSet.exists_private_component (show u_b ∈ S_tilde by simp [hS_tilde_eq])
  have hQ_ab_ne : Q_a ≠ Q_b := fun h ↦ by
    obtain ⟨v, hvQ, hadj⟩ := hQ_a_ex
    exact hQ_b_excl u_a (by simp [hS_tilde_eq]) hu_ab_ne v (h ▸ hvQ) hadj
  have hQ_ab_univ : ∀ Q : H.ConnectedComponent, Q = Q_a ∨ Q = Q_b := fun Q ↦ by
    by_contra! hne
    have hsub : ({Q_a, Q_b, Q} : Set H.ConnectedComponent) ⊆ Set.univ := Set.subset_univ _
    have h3 : ({Q_a, Q_b, Q} : Set H.ConnectedComponent).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hQ_ab_ne, hne.1.symm]) (Set.toFinite _),
        Set.ncard_pair hne.2.symm]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [h3, Set.ncard_univ, hq2] at hle; omega
  have hdisj_b : ∀ v ∈ Q_a.supp, ¬ G.Adj u_b v.1 := fun v hv hadj ↦
    hQ_a_excl u_b (by simp [hS_tilde_eq]) hu_ab_ne.symm v hv hadj
  have hdisj_a : ∀ v ∈ Q_b.supp, ¬ G.Adj u_a v.1 := fun v hv hadj ↦
    hQ_b_excl u_a (by simp [hS_tilde_eq]) hu_ab_ne v hv hadj
  by_cases h_all_le : ∀ u ∈ S, (G.neighborSet u).ncard ≤ 2 * k - 1
  · by_cases hord : Q_a.supp.ncard ≤ Q_b.supp.ncard
    · exact exists_isSpanningStemFreeTree_of_two_comps_all_le hk hG2 Q_a Q_b hQ_ab_ne hQ_ab_univ
        hord hu_a_S hu_b_S hu_ab_ne ⟨hdisj_b, hdisj_a⟩ hQ_a_ex hQ_b_ex hS_le h_all_le
    · exact exists_isSpanningStemFreeTree_of_two_comps_all_le hk hG2 Q_b Q_a hQ_ab_ne.symm
        (fun Q ↦ (hQ_ab_univ Q).symm) (by omega) hu_b_S hu_a_S hu_ab_ne.symm
        ⟨hdisj_a, hdisj_b⟩ hQ_b_ex hQ_a_ex hS_le h_all_le
  · push Not at h_all_le
    obtain ⟨u', hu'S, hu'_deg⟩ := h_all_le
    have hsp' := ncard_neighborSet_compl_add_of_isClique hcl hu'S
    have hsc_pos : 1 ≤ (G.neighborSet u' ∩ Sᶜ).ncard := by omega
    obtain ⟨v', hv'_nb, hv'_Sc⟩ := (Set.ncard_pos (Set.toFinite _)).mp hsc_pos
    let Q' : H.ConnectedComponent := H.connectedComponentMk ⟨v', hv'_Sc⟩
    have hv'Q' : ⟨v', hv'_Sc⟩ ∈ Q'.supp := ConnectedComponent.connectedComponentMk_mem
    have horient : ∃ (Q_hi Q_lo : H.ConnectedComponent) (u_hi u_lo : V),
        Q_hi ≠ Q_lo ∧ (∀ Q : H.ConnectedComponent, Q = Q_hi ∨ Q = Q_lo) ∧
        u_hi ∈ S ∧ u_lo ∈ S ∧ u_hi ≠ u_lo ∧ S_tilde = {u_hi, u_lo} ∧
        (∀ v ∈ Q_lo.supp, ¬ G.Adj u_hi v.1) ∧ (∀ v ∈ Q_hi.supp, ¬ G.Adj u_lo v.1) ∧
        (∃ v ∈ Q_hi.supp, G.Adj u_hi v.1) ∧ (∃ v ∈ Q_lo.supp, G.Adj u_lo v.1) ∧
        ∃ v_hi ∈ Q_hi.supp, G.Adj u' v_hi.1 := by
      rcases hQ_ab_univ Q' with hQa | hQb
      · refine ⟨Q_a, Q_b, u_a, u_b, hQ_ab_ne, hQ_ab_univ, hu_a_S, hu_b_S, hu_ab_ne,
          hS_tilde_eq, hdisj_a, hdisj_b, hQ_a_ex, hQ_b_ex, ⟨⟨v', hv'_Sc⟩, hQa ▸ hv'Q', hv'_nb⟩⟩
      · refine ⟨Q_b, Q_a, u_b, u_a, hQ_ab_ne.symm, fun Q ↦ (hQ_ab_univ Q).symm, hu_b_S, hu_a_S,
          hu_ab_ne.symm, by rw [hS_tilde_eq, Set.pair_comm], hdisj_b, hdisj_a, hQ_b_ex, hQ_a_ex,
          ⟨⟨v', hv'_Sc⟩, hQb ▸ hv'Q', hv'_nb⟩⟩
    obtain ⟨Q_hi, Q_lo, u_hi, u_lo, hQ_ne, hQ_univ, hu_hi, hu_lo, hu_ne, hSt_eq,
      hdisj_hi, hdisj_lo, hdom_hi, hdom_lo, v_hi, hv_hi_Q, hv_hi_adj⟩ := horient
    have hmin_pair : ∀ x ∈ S, (∃ v ∈ Q_hi.supp, G.Adj x v.1) → k + 1 ≤ (G.neighborSet x).ncard →
        IsMinDomSet G S {x, u_lo} ∧ x ≠ u_lo := fun x hxS ⟨vx, hvxQ, hadjx⟩ hxdeg ↦ by
      have hx_ne : x ≠ u_lo := fun h ↦ hdisj_lo vx hvxQ (h ▸ hadjx)
      have hdom : DominatesComps G S {x, u_lo} := dominatesComps_iff.mpr ⟨by
        rintro z (rfl | rfl) <;> assumption, fun Q ↦ by
          rcases hQ_univ Q with rfl | rfl
          · exact ⟨x, Or.inl rfl, vx, hvxQ, hadjx⟩
          · obtain ⟨v, hvQ, hadj⟩ := hdom_lo; exact ⟨u_lo, Or.inr rfl, v, hvQ, hadj⟩⟩
      refine ⟨isMinDomSet_iff.mpr ⟨hdom, fun y hy hdom' ↦ ?_⟩, hx_ne⟩
      rcases hy with rfl | rfl
      · rw [pair_sdiff_left hx_ne] at hdom'
        obtain ⟨w, hw, v, hvQ, hadj⟩ := (dominatesComps_iff.mp hdom').2 Q_hi
        rw [Set.mem_singleton_iff.mp hw] at hadj; exact hdisj_lo v hvQ hadj
      · rw [pair_sdiff_right hx_ne] at hdom'
        have := hsmall x hxS hdom'; omega
    obtain ⟨hmin_u', hu'_ne⟩ := hmin_pair u' hu'S ⟨v_hi, hv_hi_Q, hv_hi_adj⟩ (by omega)
    have hsum_hi : degSum G {u', u_lo} ≤ degSum G S_tilde :=
      htil.degSum_le hmin_u' (by rw [Set.ncard_pair hu'_ne, hs2])
    rw [hSt_eq, degSum_pair G hu'_ne, degSum_pair G hu_ne] at hsum_hi
    have hd_hi : 2 * k ≤ (G.neighborSet u_hi).ncard := by omega
    have hex_w : ∃ w ∈ compNeighbors G S Q_lo, k + 1 ≤ (G.neighborSet w).ncard := by
      by_contra! hle_w
      have hq1 : Nat.card H.ConnectedComponent = 1 :=
        (card_component_eq_one_and_compNeighbors_eq_of_case2 hk hconn hG2 hδ Q_lo
          fun w hw ↦ Nat.lt_succ_iff.mp (hle_w w hw)).1
      omega
    obtain ⟨w, hwA, hw_deg⟩ := hex_w
    obtain ⟨hwS, v_lo, hv_lo_Q, hv_lo_adj⟩ := mem_compNeighbors_iff.mp hwA
    have hw_ne_hi : w ≠ u_hi := fun h ↦ hdisj_hi v_lo hv_lo_Q (h ▸ hv_lo_adj)
    have hmin_w : IsMinDomSet G S {u_hi, w} := by
      have hdom : DominatesComps G S {u_hi, w} := dominatesComps_iff.mpr ⟨by
        rintro z (rfl | rfl) <;> assumption, fun Q ↦ by
          rcases hQ_univ Q with rfl | rfl
          · obtain ⟨v, hvQ, hadj⟩ := hdom_hi; exact ⟨u_hi, Or.inl rfl, v, hvQ, hadj⟩
          · exact ⟨w, Or.inr rfl, v_lo, hv_lo_Q, hv_lo_adj⟩⟩
      refine isMinDomSet_iff.mpr ⟨hdom, fun y hy hdom' ↦ ?_⟩
      rcases hy with rfl | rfl
      · rw [pair_sdiff_left hw_ne_hi.symm] at hdom'
        have := hsmall w hwS hdom'; omega
      · rw [pair_sdiff_right hw_ne_hi.symm] at hdom'
        obtain ⟨z, hz, v, hvQ, hadj⟩ := (dominatesComps_iff.mp hdom').2 Q_lo
        rw [Set.mem_singleton_iff.mp hz] at hadj; exact hdisj_hi v hvQ hadj
    have hsum_lo : degSum G {u_hi, w} ≤ degSum G S_tilde :=
      htil.degSum_le hmin_w (by rw [Set.ncard_pair hw_ne_hi.symm, hs2])
    rw [hSt_eq, degSum_pair G hw_ne_hi.symm, degSum_pair G hu_ne] at hsum_lo
    have hd_lo : k + 1 ≤ (G.neighborSet u_lo).ncard := by omega
    exact two_comps_construct_of_degrees hk hG2 Q_hi Q_lo hQ_ne hQ_univ hu_hi hu_lo hu_ne
      ⟨hdisj_hi, hdisj_lo⟩ hdom_hi hdom_lo hS_le hd_hi hd_lo

end CaseTwoSmall

end Papers.arxiv_2303_03762
