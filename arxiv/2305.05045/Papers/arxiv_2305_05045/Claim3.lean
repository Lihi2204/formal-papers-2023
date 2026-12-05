module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H.A. Kierstead, E.R. Ren, "Improved upper
   bounds on longest-path and maximal-subdivision transversals", arXiv:2305.05045,
   https://arxiv.org/abs/2305.05045, DOI: https://doi.org/10.1016/j.disc.2023.113514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05045/README.md.
-/

public import Papers.arxiv_2305_05045.ClaimsBase
public import Papers.arxiv_2305_05045.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_05045.CycleLemmas
import Papers.arxiv_2305_05045.Surgery

/-!
# Non-Transversal Cycle Bounds in the Reduced Graph

This module proves Claim 3 (`nottr` (i) and (ii)) from Section 2 of Kierstead and Ren,
"Improved upper bounds on longest-path and maximal-subdivision transversals".

## Main declarations

* `Papers.arxiv_2305_05045.claim_nottr_one`: any cycle in `H = G - X` of length strictly
  greater than `|E(M)| * |V|^(1/3)` that fails to be an `H`-transversal can be enlarged to a
  strictly longer cycle in `H` under the contradiction hypothesis `|E(M)|^2 * |V|^(1/3) < τ(M, H)`.
* `Papers.arxiv_2305_05045.claim_nottr_two`: under `|E(M)|^3 < |V|` and
  `4 * |V|^(2/3) < τ(M, H)`, any cycle in `H = G - X` that is not an `H`-transversal has length at
  most `2 * |V|^(2/3)`.
* `Papers.arxiv_2305_05045.claim_nottr`: combined statement of Claim 3 under the full
  contradiction hypothesis.

## Source correspondence

* `claim_nottr_one`: Section 2, Claim 3(i) (`nottr`).
* `claim_nottr_two`: Section 2, Claim 3(ii) (`nottr`).
* `claim_nottr`: Section 2, Claim 3 (`nottr`).
-/

public section

open SimpleGraph Graph Set

namespace Papers.arxiv_2305_05045

section Helpers

private lemma exists_disjoint_maxSubdivision_of_not_isTransversal {W F V : Type*}
    {M : Graph W F} {H : SimpleGraph V} {S : Set V}
    (hnot : ¬ IsTransversal (maxSubdivisionSet M H) S) :
    ∃ Q ∈ maxSubdivisionSet M H, Disjoint Q.verts S := by
  by_contra hnone
  push Not at hnone
  apply hnot
  intro Q hQ
  by_contra hdisj
  exact hnone Q hQ (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hdisj))

private lemma isPath_reverse_append_append {V : Type*} {G : SimpleGraph V}
    {x₁ y₁ x₂ y₂ : V} {T₁ : G.Walk x₁ y₁} {P : G.Walk x₁ x₂} {T₂ : G.Walk x₂ y₂}
    (hT₁ : T₁.IsPath) (hP : P.IsPath) (hT₂ : T₂.IsPath)
    (hdisj : T₁.support.Disjoint T₂.support)
    (S : Set V) (hPS : ∀ z ∈ P.support, z ∈ S)
    (hy₁ : y₁ ∉ S) (hy₂ : y₂ ∉ S)
    (hT₁_int : ∀ z ∈ T₁.support, z ≠ x₁ → z ≠ y₁ → z ∉ S)
    (hT₂_int : ∀ z ∈ T₂.support, z ≠ x₂ → z ≠ y₂ → z ∉ S) :
    (T₁.reverse.append (P.append T₂)).IsPath := by
  have hP_nodup := hP.support_nodup
  rw [← P.cons_tail_support, List.nodup_cons] at hP_nodup
  have hT₂_nodup := hT₂.support_nodup
  rw [← T₂.cons_tail_support, List.nodup_cons] at hT₂_nodup
  have hP_disj_T₂ : P.support.tail.Disjoint T₂.support.tail := by
    rw [List.disjoint_left]
    intro z hzP hzT₂
    have hzS : z ∈ S := hPS z (List.mem_of_mem_tail hzP)
    have hzx₂ : z ≠ x₂ := fun h => hT₂_nodup.1 (h ▸ hzT₂)
    have hzy₂ : z ≠ y₂ := fun h => hy₂ (h ▸ hzS)
    exact hT₂_int z (List.mem_of_mem_tail hzT₂) hzx₂ hzy₂ hzS
  have hT₁_disj_PT₂ :
      T₁.reverse.support.Disjoint (P.support.tail ++ T₂.support.tail) := by
    rw [List.disjoint_left]
    intro z hzT₁ hzPT₂
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzT₁
    rcases List.mem_append.mp hzPT₂ with hzP | hzT₂
    · have hzS : z ∈ S := hPS z (List.mem_of_mem_tail hzP)
      have hzx₁ : z ≠ x₁ := fun h => hP_nodup.1 (h ▸ hzP)
      have hzy₁ : z ≠ y₁ := fun h => hy₁ (h ▸ hzS)
      exact hT₁_int z hzT₁ hzx₁ hzy₁ hzS
    · exact List.disjoint_left.mp hdisj hzT₁ (List.mem_of_mem_tail hzT₂)
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.tail_support_append]
  exact List.nodup_append'.mpr ⟨hT₁.reverse.support_nodup,
    List.nodup_append'.mpr ⟨hP_nodup.2, hT₂_nodup.2, hP_disj_T₂⟩, hT₁_disj_PT₂⟩

private lemma avoid_reverse_append_append {V : Type*} {G : SimpleGraph V}
    {x₁ y₁ x₂ y₂ : V} {T₁ : G.Walk x₁ y₁} {P : G.Walk x₁ x₂} {T₂ : G.Walk x₂ y₂}
    {Qverts : Set V}
    (hP_avoid : ∀ z ∈ P.support, z ∉ Qverts)
    (hT₁_int : ∀ z ∈ T₁.support, z ≠ x₁ → z ≠ y₁ → z ∉ Qverts)
    (hT₂_int : ∀ z ∈ T₂.support, z ≠ x₂ → z ≠ y₂ → z ∉ Qverts) :
    ∀ z ∈ (T₁.reverse.append (P.append T₂)).support, z ≠ y₁ → z ≠ y₂ → z ∉ Qverts := by
  intro z hz hzy₁ hzy₂
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with hzT₁ | hzP | hzT₂
  · by_cases hzx₁ : z = x₁
    · exact hzx₁ ▸ hP_avoid x₁ P.start_mem_support
    · exact hT₁_int z hzT₁ hzx₁ hzy₁
  · exact hP_avoid z hzP
  · by_cases hzx₂ : z = x₂
    · exact hzx₂ ▸ hP_avoid x₂ P.end_mem_support
    · exact hT₂_int z hzT₂ hzx₂ hzy₂

private lemma support_subset_verts_of_toSubgraph_le {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} {S : G.Subgraph} (hle : p.toSubgraph ≤ S) :
    ∀ z ∈ p.support, z ∈ S.verts :=
  fun _ hz => hle.1 (p.mem_verts_toSubgraph.mpr hz)

private lemma mem_edgeWalk_support_of_eq {W F V : Type*} {M : Graph W F} {G : SimpleGraph V}
    {Q : G.Subgraph} (w : SubdivisionWitness M G Q) {e₁ e₂ : F} {h₁ : e₁ ∈ E(M)}
    {h₂ : e₂ ∈ E(M)} (heq : e₁ = e₂) {z : V} (hz : z ∈ (w.edgeWalk e₁ h₁).support) :
    z ∈ (w.edgeWalk e₂ h₂).support := by
  subst heq
  exact hz

end Helpers

section ClaimNottr

/-- If a cycle `c` in `H = G - X` fails to be an `H`-transversal and has length strictly
exceeding `|E(M)| * |V|^(1/3)`, then under `|E(M)|^2 * |V|^(1/3) < τ(M, H)` there exists a
strictly longer cycle `c'` in `H`. -/
theorem claim_nottr_one {W F V : Type*} [Fintype V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hE : E(M).Nonempty) (hEfin : E(M).Finite)
    (hn : 1 ≤ Fintype.card V) (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    {X Y : Finset V} (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ)
    (hcontra : (E(M).ncard : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) <
      (transversalNum M (G.induce (X : Set V)ᶜ) : ℝ))
    {u : ↥((X : Set V)ᶜ)} {c : (G.induce (X : Set V)ᶜ).Walk u u} (hc : c.IsCycle)
    (hnot : ¬ IsTransversal (maxSubdivisionSet M (G.induce (X : Set V)ᶜ)) c.toSubgraph.verts)
    (hc_len : (E(M).ncard : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) < (c.length : ℝ)) :
    ∃ (v : ↥((X : Set V)ᶜ)) (c' : (G.induce (X : Set V)ᶜ).Walk v v),
      c'.IsCycle ∧ c.length < c'.length := by
  classical
  let H := G.induce (X : Set V)ᶜ
  let n := Fintype.card V
  let m := E(M).ncard
  obtain ⟨Q, hQ, hdisjQC⟩ := exists_disjoint_maxSubdivision_of_not_isTransversal hnot
  obtain ⟨w⟩ := hQ.1
  let A : Finset ↥((X : Set V)ᶜ) := (Set.toFinite c.toSubgraph.verts).toFinset
  let B : Finset ↥((X : Set V)ᶜ) := (Set.toFinite Q.verts).toFinset
  have hA_eq : (A : Set ↥((X : Set V)ᶜ)) = c.toSubgraph.verts := by simp [A]
  have hB_eq : (B : Set ↥((X : Set V)ᶜ)) = Q.verts := by simp [B]
  have hAB : Disjoint A B := by
    rw [← Finset.disjoint_coe, hA_eq, hB_eq]
    exact hdisjQC.symm
  obtain ⟨t, a, b, T, ha, hb, hT_path, hT_len, hT_int, hT_disj, _, hstrict⟩ :=
    claim_sep hM hinter hmax hX A B hAB
  have hA_card : A.card = c.length := by
    rw [← Set.ncard_coe_finset, hA_eq, IsCycle.verts_ncard_eq_length hc]
  have hinterH : IsPairwiseIntersecting (maxSubdivisionSet M H) :=
    hmax.isPairwiseIntersecting_induce hM hinter
  have htau_le_B : transversalNum M H ≤ B.card := by
    rw [← Set.ncard_coe_finset, hB_eq]
    exact transversalNum_le_verts_ncard hinterH hQ
  have hm_pos : 1 ≤ m := (Set.ncard_pos hEfin).mpr hE
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnr13 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hm_le_sq : (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hm_le hnr13.le
  have hB_gt : (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) < (B.card : ℝ) :=
    lt_of_le_of_lt hm_le_sq (lt_of_lt_of_le hcontra (Nat.cast_le.mpr htau_le_B))
  have hA_gt : (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) < (A.card : ℝ) := by
    simpa [hA_card] using hc_len
  have hmin_gt : (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) < ((min A.card B.card : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact lt_min hA_gt hB_gt
  have hmn_ge1 : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    nlinarith
  have hmin_pos : 1 ≤ min A.card B.card := by
    have h1 : (1 : ℝ) < ((min A.card B.card : ℕ) : ℝ) := lt_of_le_of_lt hmn_ge1 hmin_gt
    exact_mod_cast h1.le
  have ht_gt : (m : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) < (t : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
    lt_trans hmin_gt (hstrict hmin_pos)
  have hm_lt_t : m < t := by
    have hr : (m : ℝ) < (t : ℝ) := (mul_lt_mul_iff_left₀ hnr13).mp ht_gt
    exact_mod_cast hr
  let Efin : Finset F := hEfin.toFinset
  have hEfin_card : Efin.card = m := by
    rw [← Set.ncard_coe_finset]
    simp [Efin, m]
  have hb_Q : ∀ i : Fin t, b i ∈ Q.verts := fun i => by
    simpa [B] using hb i
  let edgeOf : Fin t → Efin := fun i =>
    ⟨(w.exists_edge_mem_support hM hE (hb_Q i)).choose,
      hEfin.mem_toFinset.mpr (w.exists_edge_mem_support hM hE (hb_Q i)).choose_spec.1⟩
  have hcard_lt : Fintype.card Efin < Fintype.card (Fin t) := by
    rw [Fintype.card_coe, Fintype.card_fin, hEfin_card]
    exact hm_lt_t
  obtain ⟨i₁, i₂, hi₁₂, hedge_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt edgeOf hcard_lt
  let e : F := (edgeOf i₁).1
  have he : e ∈ E(M) := hEfin.mem_toFinset.mp (edgeOf i₁).2
  have hb₁ : b i₁ ∈ (w.edgeWalk e he).support :=
    (w.exists_edge_mem_support hM hE (hb_Q i₁)).choose_spec.2
  have hb₂ : b i₂ ∈ (w.edgeWalk e he).support :=
    mem_edgeWalk_support_of_eq w (congrArg Subtype.val hedge_eq.symm)
      (w.exists_edge_mem_support hM hE (hb_Q i₂)).choose_spec.2
  have ha₁ : a i₁ ∈ c.support := by
    rw [← c.mem_verts_toSubgraph, ← hA_eq]
    exact Finset.mem_coe.mpr (ha i₁)
  have ha₂ : a i₂ ∈ c.support := by
    rw [← c.mem_verts_toSubgraph, ← hA_eq]
    exact Finset.mem_coe.mpr (ha i₂)
  have ha₁₂ : a i₁ ≠ a i₂ := fun heq =>
    List.disjoint_left.mp (hT_disj hi₁₂) (T i₁).start_mem_support
      (by rw [heq]; exact (T i₂).start_mem_support)
  have hb₁₂ : b i₁ ≠ b i₂ := fun heq =>
    List.disjoint_left.mp (hT_disj hi₁₂) (T i₁).end_mem_support
      (by rw [heq]; exact (T i₂).end_mem_support)
  obtain ⟨c_long, _, hc_long_path, _, _, hc_long_sub, _, _, hc_2long, _, _, _⟩ :=
    IsCycle.exists_long_short_paths hc ha₁ ha₂ ha₁₂
  have hc_long_le : c_long.toSubgraph ≤ c.toSubgraph := hc_long_sub ▸ le_sup_left
  obtain ⟨I, hI_path, hI_len, hI_sub, hI_rep⟩ :=
    w.exists_replaceable_subpath he hb₁ hb₂ hb₁₂
  let P_new : H.Walk (b i₁) (b i₂) := (T i₁).reverse.append (c_long.append (T i₂))
  have hc_long_verts : ∀ z ∈ c_long.support, z ∈ (A : Set ↥((X : Set V)ᶜ)) := by
    intro z hz
    rw [hA_eq]
    exact support_subset_verts_of_toSubgraph_le hc_long_le z hz
  have hP_new_path : P_new.IsPath :=
    isPath_reverse_append_append (hT_path i₁) hc_long_path (hT_path i₂) (hT_disj hi₁₂)
      (A : Set ↥((X : Set V)ᶜ)) hc_long_verts
      (Finset.disjoint_left.mp hAB.symm (hb i₁))
      (Finset.disjoint_left.mp hAB.symm (hb i₂))
      (fun z hz hza hzb => (hT_int i₁ z hz hza hzb).1)
      (fun z hz hza hzb => (hT_int i₂ z hz hza hzb).1)
  have hP_new_avoid : ∀ z ∈ P_new.support, z ≠ b i₁ → z ≠ b i₂ → z ∉ Q.verts :=
    avoid_reverse_append_append
      (fun z hz => Set.disjoint_left.mp hdisjQC.symm
        (support_subset_verts_of_toSubgraph_le hc_long_le z hz))
      (fun z hz hza hzb => by
        rw [← hB_eq]
        exact (hT_int i₁ z hz hza hzb).2)
      (fun z hz hza hzb => by
        rw [← hB_eq]
        exact (hT_int i₂ z hz hza hzb).2)
  have hP_new_le_I : P_new.length ≤ I.length := by
    by_contra hlt
    push Not at hlt
    obtain ⟨Q', hQ', hQ'_lt⟩ := hI_rep P_new hP_new_path hP_new_avoid hlt
    have hle := hQ.2 Q' hQ'
    omega
  have hP_new_len : P_new.length = (T i₁).length + c_long.length + (T i₂).length := by
    dsimp [P_new]
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  have hcon := conpath_walk (p₁ := I) (p₂ := (T i₂).reverse) (p₃ := c_long.reverse) (p₄ := T i₁)
    (by simpa using hT_len i₂) (hT_len i₁)
  have hc_long_lt : c_long.length < (T i₁).length + I.length + (T i₂).length := by
    rcases hcon with h1 | h2
    · simp only [SimpleGraph.Walk.length_reverse] at h1
      omega
    · simpa [SimpleGraph.Walk.length_reverse] using h2
  let P_top : H.Walk (a i₁) (a i₂) := (T i₁).append (I.append (T i₂).reverse)
  have hI_le_Q : I.toSubgraph ≤ Q := le_trans hI_sub (w.edgeWalk_toSubgraph_le he)
  have hI_verts : ∀ z ∈ I.support, z ∈ (B : Set ↥((X : Set V)ᶜ)) := by
    intro z hz
    rw [hB_eq]
    exact support_subset_verts_of_toSubgraph_le hI_le_Q z hz
  have hT_disj_rev : (T i₁).reverse.support.Disjoint (T i₂).reverse.support := by
    rw [List.disjoint_left]
    intro z hz₁ hz₂
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁ hz₂
    exact List.disjoint_left.mp (hT_disj hi₁₂) hz₁ hz₂
  have hP_top_path : P_top.IsPath := by
    have hP_top_eq : ((T i₁).reverse.reverse.append (I.append (T i₂).reverse)).IsPath :=
      isPath_reverse_append_append (hT_path i₁).reverse hI_path (hT_path i₂).reverse
        hT_disj_rev (B : Set ↥((X : Set V)ᶜ)) hI_verts
        (Finset.disjoint_left.mp hAB (ha i₁))
        (Finset.disjoint_left.mp hAB (ha i₂))
        (fun z hz hzb hza => by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          exact (hT_int i₁ z hz hza hzb).2)
        (fun z hz hzb hza => by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          exact (hT_int i₂ z hz hza hzb).2)
    simpa [P_top] using hP_top_eq
  have hP_top_disj : P_top.InternallyDisjoint c_long := by
    rw [SimpleGraph.Walk.internallyDisjoint_def]
    intro z hzP hzc
    have hzA : z ∈ A := by
      rw [Finset.mem_coe.symm, hA_eq]
      exact support_subset_verts_of_toSubgraph_le hc_long_le z hzc
    dsimp [P_top] at hzP
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzP
    rcases hzP with hzT₁ | hzI | hzT₂
    · by_cases hza : z = a i₁
      · exact Or.inl hza
      · have hzb : z ≠ b i₁ := fun heq => Finset.disjoint_left.mp hAB hzA (heq ▸ hb i₁)
        exact ((hT_int i₁ z hzT₁ hza hzb).1 hzA).elim
    · have hzB : z ∈ B := by
        rw [← Finset.mem_coe, hB_eq]
        exact support_subset_verts_of_toSubgraph_le hI_le_Q z hzI
      exact (Finset.disjoint_left.mp hAB hzA hzB).elim
    · by_cases hza : z = a i₂
      · exact Or.inr hza
      · have hzb : z ≠ b i₂ := fun heq => Finset.disjoint_left.mp hAB hzA (heq ▸ hb i₂)
        exact ((hT_int i₂ z hzT₂ hza hzb).1 hzA).elim
  have hP_top_ne : P_top ≠ c_long := by
    intro heq
    have hb_supp : b i₁ ∈ P_top.support := by
      dsimp [P_top]
      rw [SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (T i₁).end_mem_support
    have hb_c : b i₁ ∈ c_long.support := heq ▸ hb_supp
    have hb_A : b i₁ ∈ A := by
      rw [← Finset.mem_coe, hA_eq]
      exact support_subset_verts_of_toSubgraph_le hc_long_le (b i₁) hb_c
    exact Finset.disjoint_left.mp hAB hb_A (hb i₁)
  let c' : H.Walk (a i₁) (a i₁) := P_top.append c_long.reverse
  have hc' : c'.IsCycle := hP_top_disj.isCycle_append_reverse hP_top_path hc_long_path hP_top_ne
  have hc'_len : c'.length = (T i₁).length + I.length + (T i₂).length + c_long.length := by
    dsimp [c', P_top]
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  refine ⟨a i₁, c', hc', ?_⟩
  omega

/-- Under `|E(M)|^3 < |V|` and `4 * |V|^(2/3) < τ(M, H)`, any cycle `c` in `H = G - X` that is
not an `H`-transversal has length at most `2 * |V|^(2/3)`. -/
theorem claim_nottr_two {W F V : Type*} [Fintype V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hE : E(M).Nonempty) (hEfin : E(M).Finite)
    (hn : 1 ≤ Fintype.card V) (hm_lt : E(M).ncard ^ 3 < Fintype.card V)
    (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    {X Y : Finset V} (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ)
    (hcontra : (4 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) <
      (transversalNum M (G.induce (X : Set V)ᶜ) : ℝ))
    {u : ↥((X : Set V)ᶜ)} {c : (G.induce (X : Set V)ᶜ).Walk u u} (hc : c.IsCycle)
    (hnot : ¬ IsTransversal (maxSubdivisionSet M (G.induce (X : Set V)ᶜ)) c.toSubgraph.verts) :
    (c.length : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  by_contra hc_le
  push Not at hc_le
  let H := G.induce (X : Set V)ᶜ
  let n := Fintype.card V
  let m := E(M).ncard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnr13 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hnr23 : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hnr_mul2 : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hnr_mul3 : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  obtain ⟨Q, hQ, hdisjQC⟩ := exists_disjoint_maxSubdivision_of_not_isTransversal hnot
  obtain ⟨w⟩ := hQ.1
  let A : Finset ↥((X : Set V)ᶜ) := (Set.toFinite c.toSubgraph.verts).toFinset
  let B : Finset ↥((X : Set V)ᶜ) := (Set.toFinite Q.verts).toFinset
  have hA_eq : (A : Set ↥((X : Set V)ᶜ)) = c.toSubgraph.verts := by simp [A]
  have hB_eq : (B : Set ↥((X : Set V)ᶜ)) = Q.verts := by simp [B]
  have hAB : Disjoint A B := by
    rw [← Finset.disjoint_coe, hA_eq, hB_eq]
    exact hdisjQC.symm
  obtain ⟨t, a, b, T, ha, hb, hT_path, hT_len, hT_int, hT_disj, _, hstrict⟩ :=
    claim_sep hM hinter hmax hX A B hAB
  have hA_card : A.card = c.length := by
    rw [← Set.ncard_coe_finset, hA_eq, IsCycle.verts_ncard_eq_length hc]
  have hinterH : IsPairwiseIntersecting (maxSubdivisionSet M H) :=
    hmax.isPairwiseIntersecting_induce hM hinter
  have htau_le_B : transversalNum M H ≤ B.card := by
    rw [← Set.ncard_coe_finset, hB_eq]
    exact transversalNum_le_verts_ncard hinterH hQ
  have hA_gt : 2 * (n : ℝ) ^ (2 / 3 : ℝ) < (A.card : ℝ) := by
    simpa [hA_card] using hc_le
  have hB_gt : 2 * (n : ℝ) ^ (2 / 3 : ℝ) < (B.card : ℝ) := by
    have h4 : (4 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) < (B.card : ℝ) :=
      lt_of_lt_of_le hcontra (Nat.cast_le.mpr htau_le_B)
    linarith
  have hmin_gt : 2 * (n : ℝ) ^ (2 / 3 : ℝ) < ((min A.card B.card : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact lt_min hA_gt hB_gt
  have hn23_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hmin_pos : 1 ≤ min A.card B.card := by
    have h1 : (1 : ℝ) < ((min A.card B.card : ℕ) : ℝ) := by linarith
    exact_mod_cast h1.le
  have ht_mul : 2 * (n : ℝ) ^ (2 / 3 : ℝ) < (t : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
    lt_trans hmin_gt (hstrict hmin_pos)
  have ht_gt : 2 * (n : ℝ) ^ (1 / 3 : ℝ) < (t : ℝ) := by
    have hmul : 2 * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) <
        (t : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        2 * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
          = 2 * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← hnr_mul2]
        _ < (t : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := ht_mul
    exact (mul_lt_mul_iff_left₀ hnr13).mp hmul
  have hb_inj : Function.Injective b := by
    intro i₁ i₂ heq
    by_contra hne
    exact List.disjoint_left.mp (hT_disj hne) (T i₁).end_mem_support
      (by rw [heq]; exact (T i₂).end_mem_support)
  let Efin : Finset F := hEfin.toFinset
  have hEfin_card : Efin.card = m := by
    rw [← Set.ncard_coe_finset]
    simp [Efin, m]
  have hb_Q : ∀ i : Fin t, b i ∈ Q.verts := fun i => by
    simpa [B] using hb i
  let edgeOf : Fin t → Efin := fun i =>
    ⟨(w.exists_edge_mem_support hM hE (hb_Q i)).choose,
      hEfin.mem_toFinset.mpr (w.exists_edge_mem_support hM hE (hb_Q i)).choose_spec.1⟩
  let I_idx : Efin → Finset (Fin t) := fun e => Finset.univ.filter fun i => edgeOf i = e
  let Z : Efin → Finset ↥((X : Set V)ᶜ) := fun e => (I_idx e).image b
  have hZ_card : ∀ e : Efin, (Z e).card = (I_idx e).card := fun e =>
    Finset.card_image_of_injective (I_idx e) fun _ _ h => hb_inj h
  have hsum_Z : ∑ e : Efin, (Z e).card = t := by
    simp_rw [hZ_card]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := edgeOf)
      (s := (Finset.univ : Finset (Fin t))) (t := (Finset.univ : Finset Efin))
      (fun i _ => Finset.mem_univ _)
    simpa [I_idx] using hsum.symm
  have hsubpath_bound : ∀ e : Efin,
      (((Z e).card - 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        ((w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).ncard : ℝ) := by
    intro e
    have he : e.1 ∈ E(M) := hEfin.mem_toFinset.mp e.2
    have hZ_supp : ∀ z ∈ Z e, z ∈ (w.edgeWalk e.1 he).support := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hfi : edgeOf i = e := (Finset.mem_filter.mp hi).2
      exact mem_edgeWalk_support_of_eq w (congrArg Subtype.val hfi)
        (w.exists_edge_mem_support hM hE (hb_Q i)).choose_spec.2
    obtain ⟨a_sub, b_sub, I_sub, hprops, hdisj_sub⟩ :=
      w.exists_inner_subpaths_of_edge he (Z e) hZ_supp
    let innerSet (r : Fin ((Z e).card - 1)) : Set ↥((X : Set V)ᶜ) :=
      {z : ↥((X : Set V)ᶜ) | z ∈ (I_sub r).support ∧ z ≠ a_sub r ∧ z ≠ b_sub r}
    have hlen_gt : ∀ r : Fin ((Z e).card - 1),
        (n : ℝ) ^ (2 / 3 : ℝ) < ((innerSet r).ncard : ℝ) := by
      intro r
      obtain ⟨ha_Z, hb_Z, hab_ne, _, _, _, _, hcard_eq, hrep⟩ := hprops r
      obtain ⟨i₁, _, hbi₁⟩ := Finset.mem_image.mp ha_Z
      obtain ⟨i₂, _, hbi₂⟩ := Finset.mem_image.mp hb_Z
      have hi₁₂ : i₁ ≠ i₂ := fun heq => hab_ne (hbi₁.symm.trans (congrArg b heq |>.trans hbi₂))
      have ha₁ : a i₁ ∈ c.support := by
        rw [← c.mem_verts_toSubgraph, ← hA_eq]
        exact Finset.mem_coe.mpr (ha i₁)
      have ha₂ : a i₂ ∈ c.support := by
        rw [← c.mem_verts_toSubgraph, ← hA_eq]
        exact Finset.mem_coe.mpr (ha i₂)
      have ha₁₂ : a i₁ ≠ a i₂ := fun heq =>
        List.disjoint_left.mp (hT_disj hi₁₂) (T i₁).start_mem_support
          (by rw [heq]; exact (T i₂).start_mem_support)
      obtain ⟨c_long, _, hc_long_path, _, _, hc_long_sub, _, _, hc_2long, _, _, _⟩ :=
        IsCycle.exists_long_short_paths hc ha₁ ha₂ ha₁₂
      have hc_long_le : c_long.toSubgraph ≤ c.toSubgraph := hc_long_sub ▸ le_sup_left
      let P_new' : H.Walk (b i₁) (b i₂) := (T i₁).reverse.append (c_long.append (T i₂))
      let P_new : H.Walk (a_sub r) (b_sub r) := P_new'.copy hbi₁ hbi₂
      have hc_long_verts : ∀ z ∈ c_long.support, z ∈ (A : Set ↥((X : Set V)ᶜ)) := by
        intro z hz
        rw [hA_eq]
        exact support_subset_verts_of_toSubgraph_le hc_long_le z hz
      have hP_new'_path : P_new'.IsPath :=
        isPath_reverse_append_append (hT_path i₁) hc_long_path (hT_path i₂) (hT_disj hi₁₂)
          (A : Set ↥((X : Set V)ᶜ)) hc_long_verts
          (Finset.disjoint_left.mp hAB.symm (hb i₁))
          (Finset.disjoint_left.mp hAB.symm (hb i₂))
          (fun z hz hza hzb => (hT_int i₁ z hz hza hzb).1)
          (fun z hz hza hzb => (hT_int i₂ z hz hza hzb).1)
      have hP_new_path : P_new.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr hP_new'_path
      have hP_new'_avoid : ∀ z ∈ P_new'.support, z ≠ b i₁ → z ≠ b i₂ → z ∉ Q.verts :=
        avoid_reverse_append_append
          (fun z hz => Set.disjoint_left.mp hdisjQC.symm
            (support_subset_verts_of_toSubgraph_le hc_long_le z hz))
          (fun z hz hza hzb => by
            rw [← hB_eq]
            exact (hT_int i₁ z hz hza hzb).2)
          (fun z hz hza hzb => by
            rw [← hB_eq]
            exact (hT_int i₂ z hz hza hzb).2)
      have hP_new_avoid : ∀ z ∈ P_new.support, z ≠ a_sub r → z ≠ b_sub r → z ∉ Q.verts := by
        intro z hz hza hzb
        rw [SimpleGraph.Walk.support_copy] at hz
        exact hP_new'_avoid z hz (hbi₁.symm ▸ hza) (hbi₂.symm ▸ hzb)
      have hP_new_le : P_new.length ≤ (I_sub r).length := by
        by_contra hlt
        push Not at hlt
        obtain ⟨Q', hQ', hQ'_lt⟩ := hrep P_new hP_new_path hP_new_avoid hlt
        have hle := hQ.2 Q' hQ'
        omega
      have hP_new_len : P_new.length = (T i₁).length + c_long.length + (T i₂).length := by
        dsimp [P_new, P_new']
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
          SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
        omega
      have hclong_le_inner : c_long.length < (innerSet r).ncard := by
        have h1 := hT_len i₁
        have h2 := hT_len i₂
        have hc_eq : (innerSet r).ncard = (I_sub r).length - 1 := hcard_eq
        omega
      have hclong_gt : (n : ℝ) ^ (2 / 3 : ℝ) < (c_long.length : ℝ) := by
        have h2c : (c.length : ℝ) ≤ 2 * (c_long.length : ℝ) := by exact_mod_cast hc_2long
        linarith
      exact lt_trans hclong_gt (Nat.cast_lt.mpr hclong_le_inner)
    have hfin_inner : ∀ r : Fin ((Z e).card - 1), (innerSet r).Finite := fun r =>
      (w.finite_internalVerts he).subset (hprops r).2.2.2.2.2.2.1
    have hsub_union : (⋃ r : Fin ((Z e).card - 1), innerSet r) ⊆ w.internalVerts e.1 he :=
      Set.iUnion_subset fun r => (hprops r).2.2.2.2.2.2.1
    have hncard_le : ∑ r : Fin ((Z e).card - 1), (innerSet r).ncard ≤
        (w.internalVerts e.1 he).ncard := by
      calc
        ∑ r : Fin ((Z e).card - 1), (innerSet r).ncard
          = ∑ᶠ r : Fin ((Z e).card - 1), (innerSet r).ncard :=
            (finsum_eq_sum_of_fintype _).symm
        _ = (⋃ r : Fin ((Z e).card - 1), innerSet r).ncard :=
            (Set.ncard_iUnion_of_finite hfin_inner hdisj_sub).symm
        _ ≤ (w.internalVerts e.1 he).ncard :=
            Set.ncard_le_ncard hsub_union (w.finite_internalVerts he)
    have hsum_const : (((Z e).card - 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) =
        ∑ _r : Fin ((Z e).card - 1), (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (((Z e).card - 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)
        = ∑ _r : Fin ((Z e).card - 1), (n : ℝ) ^ (2 / 3 : ℝ) := hsum_const
      _ ≤ ∑ r : Fin ((Z e).card - 1), ((innerSet r).ncard : ℝ) :=
          Finset.sum_le_sum fun r _ => (hlen_gt r).le
      _ ≤ ((w.internalVerts e.1 he).ncard : ℝ) := by exact_mod_cast hncard_le
  have hm_lt_n13 : (m : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hpow3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have hcast : (m : ℝ) ^ 3 < ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [hpow3]
      exact_mod_cast hm_lt
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcast
  have htm_gt : (n : ℝ) ^ (1 / 3 : ℝ) < (t : ℝ) - (m : ℝ) := by linarith
  have hsum_sub_ge : (t : ℝ) - (m : ℝ) ≤ ∑ e : Efin, (((Z e).card - 1 : ℕ) : ℝ) := by
    have hterm : ∀ e : Efin, ((Z e).card : ℝ) - 1 ≤ (((Z e).card - 1 : ℕ) : ℝ) := fun e => by
      by_cases h0 : (Z e).card = 0
      · simp [h0]
      · have h1 : 1 ≤ (Z e).card := Nat.pos_of_ne_zero h0
        rw [Nat.cast_sub h1, Nat.cast_one]
    have hsum_lhs : ∑ e : Efin, (((Z e).card : ℝ) - 1) = (t : ℝ) - (m : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        hEfin_card, nsmul_eq_mul, mul_one]
      have hsum_r : ∑ e : Efin, ((Z e).card : ℝ) = (t : ℝ) := by exact_mod_cast hsum_Z
      rw [hsum_r]
    calc
      (t : ℝ) - (m : ℝ) = ∑ e : Efin, (((Z e).card : ℝ) - 1) := hsum_lhs.symm
      _ ≤ ∑ e : Efin, (((Z e).card - 1 : ℕ) : ℝ) := Finset.sum_le_sum fun e _ => hterm e
  have hsum_internal_gt : (n : ℝ) <
      ∑ e : Efin, ((w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).ncard : ℝ) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := hnr_mul3
      _ < ((t : ℝ) - (m : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) := mul_lt_mul_of_pos_right htm_gt hnr23
      _ ≤ (∑ e : Efin, (((Z e).card - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_sub_ge hnr23.le
      _ = ∑ e : Efin, (((Z e).card - 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := Finset.sum_mul ..
      _ ≤ ∑ e : Efin, ((w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).ncard : ℝ) :=
          Finset.sum_le_sum fun e _ => hsubpath_bound e
  have hsum_internal_le_n :
      ∑ e : Efin, (w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).ncard ≤ n := by
    have hfin_int : ∀ e : Efin, (w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).Finite :=
      fun e => w.finite_internalVerts (hEfin.mem_toFinset.mp e.2)
    have hdisj_int : Pairwise fun e₁ e₂ : Efin =>
        Disjoint (w.internalVerts e₁.1 (hEfin.mem_toFinset.mp e₁.2))
          (w.internalVerts e₂.1 (hEfin.mem_toFinset.mp e₂.2)) := fun e₁ e₂ hne => by
      have hne' : (⟨e₁.1, hEfin.mem_toFinset.mp e₁.2⟩ : E(M)) ≠
          ⟨e₂.1, hEfin.mem_toFinset.mp e₂.2⟩ := fun heq =>
        hne (Subtype.ext (congrArg (fun x : E(M) => x.1) heq))
      exact w.pairwiseDisjoint_internalVerts hne'
    have hsub_Q :
        (⋃ e : Efin, w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)) ⊆ Q.verts :=
      Set.iUnion_subset fun e => w.internalVerts_subset_verts (hEfin.mem_toFinset.mp e.2)
    have hQ_le_n : Q.verts.ncard ≤ n := by
      calc
        Q.verts.ncard = B.card := by rw [← Set.ncard_coe_finset, hB_eq]
        _ ≤ Fintype.card ↥((X : Set V)ᶜ) := Finset.card_le_univ B
        _ ≤ Fintype.card V := Fintype.card_subtype_le _
    calc
      ∑ e : Efin, (w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).ncard
        = ∑ᶠ e : Efin, (w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).ncard :=
          (finsum_eq_sum_of_fintype _).symm
      _ = (⋃ e : Efin, w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).ncard :=
          (Set.ncard_iUnion_of_finite hfin_int hdisj_int).symm
      _ ≤ Q.verts.ncard := Set.ncard_le_ncard hsub_Q (Set.toFinite Q.verts)
      _ ≤ n := hQ_le_n
  have hsum_internal_le_nr :
      ∑ e : Efin, ((w.internalVerts e.1 (hEfin.mem_toFinset.mp e.2)).ncard : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hsum_internal_le_n
  linarith

/-- Combined non-transversal cycle enlargement and length-bound property: under
`|E(M)|^3 < |V|` and `max (|E(M)|^2 * |V|^(1/3)) (4 * |V|^(2/3)) < τ(M, H)`, any cycle `c` in
`H = G - X` that is not an `H`-transversal has length at most `2 * |V|^(2/3)` and, if its
length exceeds `|E(M)| * |V|^(1/3)`, can be extended to a strictly longer cycle in `H`. -/
theorem claim_nottr {W F V : Type*} [Fintype V] {M : Graph W F} {G : SimpleGraph V}
    (hM : M.Connected) (hE : E(M).Nonempty) (hEfin : E(M).Finite)
    (hn : 1 ≤ Fintype.card V) (hm_lt : E(M).ncard ^ 3 < Fintype.card V)
    (hinter : IsPairwiseIntersecting (maxSubdivisionSet M G))
    {X Y : Finset V} (hmax : IsMaxPretransversal M G X Y) (hX : X ≠ Finset.univ)
    (hcontra : max ((E(M).ncard : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ))
        ((4 : ℝ) * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ)) <
      (transversalNum M (G.induce (X : Set V)ᶜ) : ℝ))
    {u : ↥((X : Set V)ᶜ)} {c : (G.induce (X : Set V)ᶜ).Walk u u} (hc : c.IsCycle)
    (hnot : ¬ IsTransversal (maxSubdivisionSet M (G.induce (X : Set V)ᶜ)) c.toSubgraph.verts) :
    ((E(M).ncard : ℝ) * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) < (c.length : ℝ) →
      ∃ (v : ↥((X : Set V)ᶜ)) (c' : (G.induce (X : Set V)ᶜ).Walk v v),
        c'.IsCycle ∧ c.length < c'.length) ∧
    (c.length : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) :=
  ⟨fun hc_len => claim_nottr_one hM hE hEfin hn hinter hmax hX
      (lt_of_le_of_lt (le_max_left _ _) hcontra) hc hnot hc_len,
   claim_nottr_two hM hE hEfin hn hm_lt hinter hmax hX
      (lt_of_le_of_lt (le_max_right _ _) hcontra) hc hnot⟩

end ClaimNottr

end Papers.arxiv_2305_05045
