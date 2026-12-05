module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Abhishek Methuku, David
   Munhá Correia, Benny Sudakov, "Cycles with many chords", arXiv:2306.09157,
   https://arxiv.org/abs/2306.09157, DOI: https://doi.org/10.1002/rsa.21207. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09157.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2306_09157.AlmostRegularSubgraph

/-!
# Almost-Regular Expanding Subgraphs (Claim 2.5 and Lemma 2.4, Section 2.1)

This module formalizes Claim 2.5 and Lemma 2.4 of Draganić–Methuku–Munhá Correia–Sudakov (2024),
*Cycles with many chords* (`arXiv:2306.09157`), building on Lemma 2.3 (`lemma_almostregsubgraph` in
`Papers.arxiv_2306_09157.AlmostRegularSubgraph`):

* `claim_expcleaning` (Claim 2.5): density-increment dichotomy for sparse cuts.
* `lemma_findingalmostregexpander` (Lemma 2.4): every sufficiently large graph with average
  degree at least `(log n)^2` contains a bipartite `100`-almost-regular `1 / (10 log n)`-expander
  subgraph with average degree at least `d(G) / (600 log n)`.
-/

public section

namespace Papers.arxiv_2306_09157

open Finset SimpleGraph

variable {V : Type*}

private lemma exists_bipartite_subgraph_avgDegree_ge_half [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (G₀ : SimpleGraph V) (_ : DecidableRel G₀.Adj) (X Y : Finset V),
      (∀ u v, G₀.Adj u v → G.Adj u v) ∧
      G₀.IsBipartiteWith (X : Set V) (Y : Set V) ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
      avgDegree G / 2 ≤ avgDegree G₀ := by
  classical
  obtain ⟨X, _, hXmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun A => edgeCut G A Aᶜ) ⟨∅, Finset.mem_univ _⟩
  let Y : Finset V := Xᶜ
  let G₀ : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
      symm := ⟨fun _ _ ⟨h, hxy⟩ => ⟨h.symm, hxy.elim (fun p => Or.inr ⟨p.2, p.1⟩)
        (fun p => Or.inl ⟨p.2, p.1⟩)⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩ }
  refine ⟨G₀, inferInstance, X, Y, fun _ _ h => h.1,
    ⟨Finset.disjoint_coe.mpr disjoint_compl_right, fun _ _ h => h.2⟩,
    disjoint_compl_right, Finset.union_compl X, ?_⟩
  have hflip : ∀ (A : Finset V) (v : V), v ∈ A →
      edgeCut G (A.erase v) (A.erase v)ᶜ + (Aᶜ.filter (G.Adj v)).card =
        edgeCut G A Aᶜ + (A.filter (G.Adj v)).card := by
    intro A v hv
    have hc_eq : (A.erase v)ᶜ = insert v Aᶜ := by ext w; simp [Finset.mem_insert, eq_comm]
    rw [edgeCut_eq_sum_card_filter, edgeCut_eq_sum_card_filter, hc_eq]
    have hvAc : v ∉ Aᶜ := by simp [hv]
    have hsumA := (Finset.add_sum_erase A (fun x => (Aᶜ.filter (G.Adj x)).card) hv).symm
    have hsum_ins : ∑ x ∈ A.erase v, ((insert v Aᶜ).filter (G.Adj x)).card =
        ∑ x ∈ A.erase v, (Aᶜ.filter (G.Adj x)).card +
          ∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.filter_insert]
      split_ifs with hadj
      · rw [Finset.card_insert_of_notMem (fun h => hvAc (Finset.mem_filter.mp h).1)]
      · simp
    have hxv : ∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0) = (A.filter (G.Adj v)).card := by
      rw [← Finset.card_filter]; congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hw⟩, h⟩ => ⟨hw, h.symm⟩, fun ⟨hw, h⟩ => ⟨⟨G.ne_of_adj h.symm, hw⟩, h.symm⟩⟩
    omega
  have hdeg : ∀ v : V, G.degree v ≤ 2 * G₀.degree v := by
    intro v
    have hsplit : G.degree v = (X.filter (G.Adj v)).card + (Y.filter (G.Adj v)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint (disjoint_compl_right.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1; ext w
      simp only [Y, SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_compl]; tauto
    by_cases hv : v ∈ X
    · have hG0 : G₀.degree v = (Y.filter (G.Adj v)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w
        simp only [G₀, Y, hv, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
          Finset.mem_compl]; tauto
      have h1 := hflip X v hv
      have hle : edgeCut G (X.erase v) (X.erase v)ᶜ ≤ edgeCut G X Xᶜ := hXmax _ (Finset.mem_univ _)
      change _ + (Y.filter (G.Adj v)).card = _ at h1
      omega
    · have hvY : v ∈ Y := Finset.mem_compl.mpr hv
      have hG0 : G₀.degree v = (X.filter (G.Adj v)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w
        simp only [G₀, Y, hv, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
          Finset.mem_compl]; tauto
      have h1 := hflip Y v hvY
      rw [show Yᶜ = X from compl_compl X, edgeCut_comm G Y X] at h1
      have hle : edgeCut G (Y.erase v) (Y.erase v)ᶜ ≤ edgeCut G X Y := hXmax _ (Finset.mem_univ _)
      omega
  rw [avgDegree_eq_sum_degrees, avgDegree_eq_sum_degrees]
  have hsum : (∑ v : V, (G.degree v : ℝ)) ≤ 2 * (∑ v : V, (G₀.degree v : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => by exact_mod_cast hdeg v
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    rw [div_div, div_le_div_iff₀ (by positivity) hpos]; nlinarith

/-- **Claim 2.5**: If a subset `U ⊆ V(H)` of size at most `|V(H)| / 2` has fewer than
`(λ / 3) · d(H) · |U|` crossing edges to `Uᶜ`, then both `U` and `Uᶜ` are nonempty and either
`d(H[Uᶜ]) ≥ d(H)` or `d(H[U]) ≥ (1 - λ) · d(H)`. -/
theorem claim_expcleaning {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {lam : ℝ} (hlam : 0 < lam)
    (hd : 0 < avgDegree H) {U : Finset V} (hU_half : (U.card : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    (hcut : (edgeCut H U Uᶜ : ℝ) < (lam / 3) * avgDegree H * (U.card : ℝ)) :
    U.Nonempty ∧ Uᶜ.Nonempty ∧
    (avgDegree H ≤ avgDegree (H.induce (Uᶜ : Set V)) ∨
      (1 - lam) * avgDegree H ≤ avgDegree (H.induce (U : Set V))) := by
  have hUne : U.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.card_empty, Nat.cast_zero, mul_zero] at hcut
    linarith [Nat.cast_nonneg (α := ℝ) (edgeCut H ∅ ∅ᶜ)]
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hUne)
  have hsum_card : (U.card : ℝ) + (Uᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl U
  have hUc_pos : (0 : ℝ) < (Uᶜ.card : ℝ) := by linarith
  have hUcne : Uᶜ.Nonempty := Finset.card_pos.mp (by exact_mod_cast hUc_pos)
  refine ⟨hUne, hUcne, ?_⟩
  have hdeg_split : ∀ (S : Finset V) (v : S),
      H.degree v.1 = (H.induce (S : Set V)).degree v + (Sᶜ.filter (H.Adj v.1)).card := by
    intro S v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_neighborFinset_induce,
      ← Finset.card_union_of_disjoint (disjoint_compl_right.mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_compl]
    tauto
  have hsum_part : ∀ S : Finset V,
      ∑ v ∈ S, H.degree v =
        2 * (H.induce (S : Set V)).edgeFinset.card + edgeCut H S Sᶜ := by
    intro S
    rw [edgeCut_eq_sum_card_filter, ← (H.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_attach S (fun v => H.degree v),
      ← Finset.sum_attach S (fun v => (Sᶜ.filter (H.Adj v)).card)]
    have h1 : (∑ v : S, (H.induce (S : Set V)).degree v) =
        ∑ v ∈ S.attach, (H.induce (S : Set V)).degree v := rfl
    change ∑ x ∈ S.attach, H.degree x.1 =
      (∑ v : S, (H.induce (S : Set V)).degree v) + ∑ x ∈ S.attach, (Sᶜ.filter (H.Adj x.1)).card
    rw [h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hdeg_split S v
  have h2e : 2 * H.edgeFinset.card =
      2 * (H.induce (U : Set V)).edgeFinset.card +
      2 * (H.induce ((Uᶜ : Finset V) : Set V)).edgeFinset.card +
      2 * edgeCut H U Uᶜ := by
    have htot := H.sum_degrees_eq_twice_card_edges
    have hpart : ∑ v : V, H.degree v = (∑ v ∈ U, H.degree v) + ∑ v ∈ Uᶜ, H.degree v := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsum_part U, hsum_part Uᶜ, compl_compl, edgeCut_comm H Uᶜ U] at hpart
    omega
  have h2eR : avgDegree H * (Fintype.card V : ℝ) =
      avgDegree (H.induce (U : Set V)) * (U.card : ℝ) +
      avgDegree (H.induce ((Uᶜ : Finset V) : Set V)) * (Uᶜ.card : ℝ) +
      2 * (edgeCut H U Uᶜ : ℝ) := by
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    have hA : avgDegree H * (Fintype.card V : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
      rw [avgDegree_def, div_mul_cancel₀ _ hVpos.ne']
    have hB : avgDegree (H.induce (U : Set V)) * (U.card : ℝ) =
        2 * ((H.induce (U : Set V)).edgeFinset.card : ℝ) := by
      rw [avgDegree_def]
      have hc : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
      rw [hc, div_mul_cancel₀ _ hUpos.ne']
    have hC : avgDegree (H.induce ((Uᶜ : Finset V) : Set V)) * (Uᶜ.card : ℝ) =
        2 * ((H.induce ((Uᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) := by
      rw [avgDegree_def]
      have hc : Fintype.card ((Uᶜ : Finset V) : Set V) = Uᶜ.card := Fintype.card_coe Uᶜ
      rw [hc, div_mul_cancel₀ _ hUc_pos.ne']
    rw [hA, hB, hC]
    exact_mod_cast h2e
  have hUc_iso : H.induce ((Uᶜ : Finset V) : Set V) ≃g H.induce ((U : Set V)ᶜ) :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.coe_compl U) ▸ hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.coe_compl U).symm ▸ hx⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := Iff.rfl }
  have hUc_avg : avgDegree (H.induce ((Uᶜ : Finset V) : Set V)) =
      avgDegree (H.induce ((U : Set V)ᶜ)) := avgDegree_congr_iso hUc_iso
  by_contra hnot
  push Not at hnot
  have h1 : avgDegree (H.induce ((Uᶜ : Finset V) : Set V)) * (Uᶜ.card : ℝ) <
      avgDegree H * (Uᶜ.card : ℝ) :=
    mul_lt_mul_of_pos_right (hUc_avg.symm ▸ hnot.1) hUc_pos
  have h2 : avgDegree (H.induce (U : Set V)) * (U.card : ℝ) <
      (1 - lam) * avgDegree H * (U.card : ℝ) :=
    mul_lt_mul_of_pos_right hnot.2 hUpos
  have hpos3 : 0 < (lam / 3) * avgDegree H * (U.card : ℝ) := by positivity
  nlinarith

private lemma isExpander_congr_iso {W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {lam : ℝ} (e : G ≃g H) (hH : IsExpander H lam) : IsExpander G lam := by
  rw [isExpander_iff] at hH ⊢
  intro X hX
  let Y : Finset W := X.map e.toEquiv.toEmbedding
  have hYcard : Y.card = X.card := Finset.card_map _
  have hVcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hYhalf : (Y.card : ℝ) ≤ (Fintype.card W : ℝ) / 2 := by rw [hYcard, ← hVcard]; exact hX
  have hcut : edgeCut G X Xᶜ = edgeCut H Y Yᶜ := by
    rw [edgeCut_def, edgeCut_def]
    refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      obtain ⟨huv, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨huX, hvXc⟩ := Finset.mem_product.mp huv
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_map_of_mem _ huX, ?_⟩,
        e.map_rel_iff.mpr hadj⟩
      rw [Finset.mem_compl] at hvXc ⊢
      intro hmem; obtain ⟨v', hv'X, hev⟩ := Finset.mem_map.mp hmem
      exact hvXc ((e.injective hev) ▸ hv'X)
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
      exact Prod.ext (e.injective (congrArg Prod.fst heq)) (e.injective (congrArg Prod.snd heq))
    · intro ⟨a, b⟩ hp
      obtain ⟨hab, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨haY, hbYc⟩ := Finset.mem_product.mp hab
      obtain ⟨u, huX, rfl⟩ := Finset.mem_map.mp haY
      refine ⟨(u, e.symm b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huX, ?_⟩, ?_⟩,
        Prod.ext rfl (e.apply_symm_apply b)⟩
      · rw [Finset.mem_compl] at hbYc ⊢
        intro hmem; exact hbYc (by simpa [Y] using Finset.mem_map_of_mem e.toEquiv.toEmbedding hmem)
      · exact e.map_rel_iff.mp (by simpa using hadj)
  rw [avgDegree_congr_iso e, ← hYcard, hcut]
  exact hH Y hYhalf

private noncomputable def induce_induce_iso (H : SimpleGraph V) (T : Finset V) (A : Finset T) :
    (H.induce (T : Set V)).induce (A : Set T) ≃g
      H.induce ((A.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
  { toEquiv := Equiv.ofBijective (fun w => ⟨w.1.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩)
      ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
       fun ⟨_, hv⟩ => let ⟨w, hw, h⟩ := Finset.mem_map.mp hv; ⟨⟨w, hw⟩, Subtype.ext h⟩⟩
    map_rel_iff' := Iff.rfl }

private lemma expander_cleaning_step [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ (m : ℕ) (T : Finset V), T.card = m → T.Nonempty →
      0 < avgDegree (H.induce (T : Set V)) →
      ∃ T' ⊆ T, T'.Nonempty ∧
        (∀ v : T', avgDegree (H.induce (T' : Set V)) / 2 ≤
          ((H.induce (T' : Set V)).degree v : ℝ)) ∧
        IsExpander (H.induce (T' : Set V)) (lam / 3) ∧
        (1 - lam) ^ (Nat.log 2 T.card - Nat.log 2 T'.card) * avgDegree (H.induce (T : Set V)) ≤
          avgDegree (H.induce (T' : Set V)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro T hTcard hTne hpos
    by_cases hdeg : ∀ v : T, avgDegree (H.induce (T : Set V)) / 2 ≤
        ((H.induce (T : Set V)).degree v : ℝ)
    · by_cases hexp : IsExpander (H.induce (T : Set V)) (lam / 3)
      · exact ⟨T, Finset.Subset.rfl, hTne, hdeg, hexp, by simp⟩
      · rw [isExpander_iff] at hexp; push Not at hexp
        obtain ⟨U, hU_half, hcut⟩ := hexp
        obtain ⟨hUne, hUcne, h_or⟩ :=
          claim_expcleaning (H.induce (T : Set V)) hlam0 hpos hU_half hcut
        have hTcard_coe : Fintype.card (T : Set V) = T.card := Fintype.card_coe T
        have hcard_sum : U.card + Uᶜ.card = T.card := by
          rw [Finset.card_add_card_compl, hTcard_coe]
        rcases h_or with hUc_avg | hU_avg
        · let T₁ : Finset V := Uᶜ.map ⟨Subtype.val, Subtype.val_injective⟩
          have hT₁sub : T₁ ⊆ T := fun x hx => by
            obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx; exact w.2
          have hT₁card : T₁.card = Uᶜ.card := Finset.card_map _
          have hT₁lt : T₁.card < m := by
            have := Finset.card_pos.mpr hUne; omega
          have hUc_iso1 : (H.induce (T : Set V)).induce ((U : Set T)ᶜ) ≃g
              (H.induce (T : Set V)).induce ((Uᶜ : Finset T) : Set T) :=
            { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.coe_compl U).symm ▸ hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.coe_compl U) ▸ hx⟩
              left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl
              map_rel_iff' := Iff.rfl }
          have hT₁avg : avgDegree (H.induce (T : Set V)) ≤ avgDegree (H.induce (T₁ : Set V)) :=
            hUc_avg.trans_eq (avgDegree_congr_iso (hUc_iso1.trans (induce_induce_iso H T Uᶜ)))
          obtain ⟨T', hT'sub, hT'ne, hT'deg, hT'exp, hT'avg⟩ :=
            ih T₁.card hT₁lt T₁ rfl hUcne.map (lt_of_lt_of_le hpos hT₁avg)
          have hlog_le : Nat.log 2 T₁.card - Nat.log 2 T'.card ≤
              Nat.log 2 T.card - Nat.log 2 T'.card :=
            Nat.sub_le_sub_right (Nat.log_mono_right (Finset.card_le_card hT₁sub)) _
          have hpow : (1 - lam) ^ (Nat.log 2 T.card - Nat.log 2 T'.card) ≤
              (1 - lam) ^ (Nat.log 2 T₁.card - Nat.log 2 T'.card) :=
            pow_le_pow_of_le_one (by linarith) (by linarith) hlog_le
          exact ⟨T', hT'sub.trans hT₁sub, hT'ne, hT'deg, hT'exp,
            (mul_le_mul hpow hT₁avg hpos.le (by positivity)).trans hT'avg⟩
        · let T₁ : Finset V := U.map ⟨Subtype.val, Subtype.val_injective⟩
          have hT₁sub : T₁ ⊆ T := fun x hx => by
            obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx; exact w.2
          have hT₁card : T₁.card = U.card := Finset.card_map _
          have h2U : 2 * U.card ≤ T.card := by
            rw [hTcard_coe] at hU_half
            exact_mod_cast (by linarith : (2 : ℝ) * (U.card : ℝ) ≤ (T.card : ℝ))
          have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
          have hT₁lt : T₁.card < m := by omega
          have hT₁avg : (1 - lam) * avgDegree (H.induce (T : Set V)) ≤
              avgDegree (H.induce (T₁ : Set V)) :=
            hU_avg.trans_eq (avgDegree_congr_iso (induce_induce_iso H T U))
          have hT₁pos : 0 < avgDegree (H.induce (T₁ : Set V)) :=
            lt_of_lt_of_le (mul_pos (by linarith) hpos) hT₁avg
          obtain ⟨T', hT'sub, hT'ne, hT'deg, hT'exp, hT'avg⟩ :=
            ih T₁.card hT₁lt T₁ rfl hUne.map hT₁pos
          have hlog_step : Nat.log 2 T₁.card + 1 ≤ Nat.log 2 T.card := by
            rw [hT₁card]
            refine Nat.le_log_of_pow_le (by omega) ?_
            calc 2 ^ (Nat.log 2 U.card + 1) = 2 * 2 ^ (Nat.log 2 U.card) := by
                  rw [pow_succ, mul_comm]
              _ ≤ 2 * U.card := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hUpos.ne')
              _ ≤ T.card := h2U
          have hlog_T' : Nat.log 2 T'.card ≤ Nat.log 2 T₁.card :=
            Nat.log_mono_right (Finset.card_le_card hT'sub)
          have hexp_le : (Nat.log 2 T₁.card - Nat.log 2 T'.card) + 1 ≤
              Nat.log 2 T.card - Nat.log 2 T'.card := by omega
          have hpow : (1 - lam) ^ (Nat.log 2 T.card - Nat.log 2 T'.card) ≤
              (1 - lam) ^ (Nat.log 2 T₁.card - Nat.log 2 T'.card) * (1 - lam) := by
            rw [← pow_succ]
            exact pow_le_pow_of_le_one (by linarith) (by linarith) hexp_le
          refine ⟨T', hT'sub.trans hT₁sub, hT'ne, hT'deg, hT'exp, ?_⟩
          calc (1 - lam) ^ (Nat.log 2 T.card - Nat.log 2 T'.card) *
                avgDegree (H.induce (T : Set V))
              ≤ (1 - lam) ^ (Nat.log 2 T₁.card - Nat.log 2 T'.card) * (1 - lam) *
                avgDegree (H.induce (T : Set V)) :=
                mul_le_mul_of_nonneg_right hpow hpos.le
            _ = (1 - lam) ^ (Nat.log 2 T₁.card - Nat.log 2 T'.card) *
                ((1 - lam) * avgDegree (H.induce (T : Set V))) := by ring
            _ ≤ (1 - lam) ^ (Nat.log 2 T₁.card - Nat.log 2 T'.card) *
                avgDegree (H.induce (T₁ : Set V)) :=
                mul_le_mul_of_nonneg_left hT₁avg (by positivity)
            _ ≤ avgDegree (H.induce (T' : Set V)) := hT'avg
    · push Not at hdeg
      obtain ⟨⟨v, hv⟩, hlt⟩ := hdeg
      obtain ⟨hne', havg'⟩ := avgDegree_induce_erase_ge H T hv hpos hlt
      have hcard' : (T.erase v).card < m := by
        rw [Finset.card_erase_of_mem hv, hTcard]
        exact Nat.sub_lt (hTcard ▸ Finset.card_pos.mpr hTne) Nat.zero_lt_one
      obtain ⟨T', hT'sub, hT'ne, hT'deg, hT'exp, hT'avg⟩ :=
        ih (T.erase v).card hcard' (T.erase v) rfl hne' (lt_of_lt_of_le hpos havg')
      have hlog_le : Nat.log 2 (T.erase v).card - Nat.log 2 T'.card ≤
          Nat.log 2 T.card - Nat.log 2 T'.card :=
        Nat.sub_le_sub_right (Nat.log_mono_right (Finset.card_le_card (Finset.erase_subset v T))) _
      have hpow : (1 - lam) ^ (Nat.log 2 T.card - Nat.log 2 T'.card) ≤
          (1 - lam) ^ (Nat.log 2 (T.erase v).card - Nat.log 2 T'.card) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hlog_le
      exact ⟨T', hT'sub.trans (Finset.erase_subset v T), hT'ne, hT'deg, hT'exp,
        (mul_le_mul hpow havg' hpos.le (by positivity)).trans hT'avg⟩

/-- **Lemma 2.4**: Every sufficiently large graph `G` on `n` vertices with `d(G) ≥ (log n)²`
contains a bipartite `100`-almost-regular `1 / (10 log n)`-expander subgraph `G'` with average
degree at least `d(G) / (600 log n)`. -/
theorem lemma_findingalmostregexpander :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (Real.log (Fintype.card V : ℝ)) ^ 2 ≤ avgDegree G →
      ∃ (S : Finset V) (G' : SimpleGraph S) (_ : DecidableRel G'.Adj) (X Y : Finset S),
        S.Nonempty ∧
        (∀ u v : S, G'.Adj u v → G.Adj u.1 v.1) ∧
        G'.IsBipartiteWith (X : Set S) (Y : Set S) ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
        avgDegree G / (600 * Real.log (Fintype.card V : ℝ)) ≤ avgDegree G' ∧
        IsKAlmostRegular G' 100 ∧
        IsExpander G' (1 / (10 * Real.log (Fintype.card V : ℝ))) := by
  refine ⟨4, ?_⟩
  intro V _ _ G _ hn4 hdG
  classical
  set n : ℕ := Fintype.card V
  have hlog2 : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (by exact_mod_cast hn4 : (2 : ℝ) ^ 2 ≤ (n : ℝ))
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hdG_pos : 0 < avgDegree G := lt_of_lt_of_le (by positivity) hdG
  obtain ⟨G₀, _, A₀, B₀, hG₀sub, hG₀bip, hdisjAB, hunionAB, hG₀avg⟩ :=
    exists_bipartite_subgraph_avgDegree_ge_half G
  obtain ⟨S₁, G₁, _, hS₁ne, hG₁sub, hG₁ar, hG₁avg⟩ :=
    lemma_almostregsubgraph G₀ (by omega : 2 ≤ Fintype.card V)
  have hG₁_avg_G : avgDegree G / (200 * Real.log (n : ℝ)) ≤ avgDegree G₁ := by
    have h1 :=
      div_le_div_of_nonneg_right hG₀avg (by positivity : (0 : ℝ) ≤ 100 * Real.log (n : ℝ))
    rw [div_div] at h1
    have h2 : 2 * (100 * Real.log (n : ℝ)) = 200 * Real.log (n : ℝ) := by ring
    rw [h2] at h1
    exact h1.trans hG₁avg
  have hG₁pos : 0 < avgDegree G₁ := lt_of_lt_of_le (by positivity) hG₁_avg_G
  have : Nonempty S₁ := hS₁ne.to_subtype
  have hG₁max : (G₁.maxDegree : ℝ) ≤ 6 * avgDegree G₁ := by
    rw [isKAlmostRegular_iff] at hG₁ar
    exact hG₁ar.trans (mul_le_mul_of_nonneg_left (minDegree_le_avgDegree G₁) (by norm_num))
  let lam : ℝ := 3 / (10 * Real.log (n : ℝ))
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := by
    dsimp only [lam]; rw [div_lt_one (by positivity)]; linarith
  let eU : G₁.induce ((Finset.univ : Finset S₁) : Set S₁) ≃g G₁ :=
    { toFun := Subtype.val, invFun := fun v => ⟨v, Finset.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
  have hUavg : avgDegree (G₁.induce ((Finset.univ : Finset S₁) : Set S₁)) = avgDegree G₁ :=
    avgDegree_congr_iso eU
  obtain ⟨T', _, hT'ne, hT'deg, hT'exp, hT'avg⟩ :=
    expander_cleaning_step G₁ hlam0 hlam1 (Finset.univ : Finset S₁).card Finset.univ rfl
      Finset.univ_nonempty (by rwa [hUavg])
  rw [hUavg] at hT'avg
  let r : ℕ := Nat.log 2 (Finset.univ : Finset S₁).card - Nat.log 2 T'.card
  have hr_le : r ≤ Nat.log 2 n := by
    have hcard_le : (Finset.univ : Finset S₁).card ≤ n := by
      rw [Finset.card_univ, Fintype.card_coe]; exact Finset.card_le_univ S₁
    exact (Nat.sub_le _ _).trans (Nat.log_mono_right hcard_le)
  have hpow_ge : (1 : ℝ) / 2 ≤ (1 - lam) ^ r := by
    have hbern : ∀ k : ℕ, 1 - (k : ℝ) * lam ≤ (1 - lam) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ]
        have : 0 ≤ (k : ℝ) * lam ^ 2 := by positivity
        nlinarith
    have hr_log : (r : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h2pow : (2 : ℝ) ^ r ≤ (n : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr_le).trans
          (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
      have h := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at h
    have hrlam : (r : ℝ) * lam ≤ 1 / 2 := by
      dsimp only [lam]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith [hbern r]
  have hH'_avg1 : avgDegree G₁ / 2 ≤ avgDegree (G₁.induce (T' : Set S₁)) := by
    calc avgDegree G₁ / 2 = (1 / 2) * avgDegree G₁ := by ring
      _ ≤ (1 - lam) ^ r * avgDegree G₁ := mul_le_mul_of_nonneg_right hpow_ge hG₁pos.le
      _ ≤ avgDegree (G₁.induce (T' : Set S₁)) := hT'avg
  let S : Finset V := T'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSne : S.Nonempty := hT'ne.map
  let e : T' ≃ S := Equiv.ofBijective (fun w => ⟨w.1.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
     fun ⟨_, hv⟩ => let ⟨w, hw, h⟩ := Finset.mem_map.mp hv; ⟨⟨w, hw⟩, Subtype.ext h⟩⟩
  let G' : SimpleGraph S := SimpleGraph.comap e.symm (G₁.induce (T' : Set S₁))
  let iso : G' ≃g G₁.induce (T' : Set S₁) := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  let X : Finset S := Finset.univ.filter (fun u => u.1 ∈ A₀)
  let Y : Finset S := Finset.univ.filter (fun u => u.1 ∈ B₀)
  have hdisjXY : Disjoint X Y := Finset.disjoint_left.mpr fun u huX huY =>
    Finset.disjoint_left.mp hdisjAB (Finset.mem_filter.mp huX).2 (Finset.mem_filter.mp huY).2
  have hunionXY : X ∪ Y = Finset.univ := by
    ext u
    simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hmem : u.1 ∈ A₀ ∪ B₀ := by rw [hunionAB]; exact Finset.mem_univ u.1
    exact Finset.mem_union.mp hmem
  have hG'subG0 : ∀ u v : S, G'.Adj u v → G₀.Adj u.1 v.1 := fun u v huv => by
    have h1 : G₀.Adj (e.symm u).1.1 (e.symm v).1.1 := hG₁sub (e.symm u).1 (e.symm v).1 huv
    rwa [show (e.symm u).1.1 = u.1 from congrArg Subtype.val (e.apply_symm_apply u),
      show (e.symm v).1.1 = v.1 from congrArg Subtype.val (e.apply_symm_apply v)] at h1
  refine ⟨S, G', inferInstance, X, Y, hSne, fun u v huv => hG₀sub u.1 v.1 (hG'subG0 u v huv),
    ⟨Finset.disjoint_coe.mpr hdisjXY, fun u v huv => by
      rcases hG₀bip.2 (hG'subG0 u v huv) with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huA⟩),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvB⟩)⟩
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huB⟩),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvA⟩)⟩⟩,
    hdisjXY, hunionXY, ?_, ?_, ?_⟩
  · rw [avgDegree_congr_iso iso]
    have h400 : avgDegree G / (600 * Real.log (n : ℝ)) ≤
        avgDegree G / (200 * Real.log (n : ℝ)) / 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  · rw [isKAlmostRegular_iff]
    have : Nonempty S := hSne.to_subtype
    have : Nonempty T' := hT'ne.to_subtype
    have hmaxG' : (G'.maxDegree : ℝ) ≤ (G₁.maxDegree : ℝ) := by
      obtain ⟨u, hu⟩ := G'.exists_maximal_degree_vertex
      rw [hu, ← iso.degree_eq u]
      have hdeg_le : (G₁.induce (T' : Set S₁)).degree (iso u) ≤ G₁.degree (iso u).1 := by
        rw [card_neighborFinset_induce, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun z hz => by
          simpa [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp hz).2
      exact_mod_cast hdeg_le.trans (G₁.degree_le_maxDegree (iso u).1)
    have hminG' : avgDegree (G₁.induce (T' : Set S₁)) / 2 ≤ (G'.minDegree : ℝ) := by
      obtain ⟨u, hu⟩ := G'.exists_minimal_degree_vertex
      rw [hu, ← iso.degree_eq u]
      exact hT'deg (iso u)
    linarith
  · have hlam3 : lam / 3 = 1 / (10 * Real.log (n : ℝ)) := by
      dsimp only [lam]; field_simp [hlogn_pos.ne']
    rw [← hlam3]
    exact isExpander_congr_iso iso hT'exp

end Papers.arxiv_2306_09157
