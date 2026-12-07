module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v2),
   https://arxiv.org/abs/2309.07964v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2309_07964.WeightedDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Combinatorics.Hall.Finite

/-!
# Weighted Restoration & Multiplicative Upper Bound (`arXiv:2309.07964v2`, Section 1.2 & 5)

Formalization of Afek et al.'s Weighted Restoration Lemma (`weighted_baseline_restoration`,
`weighted_additive_restoration`) and Bodwin–Wang's weighted `(8k + 1, f / k)` multiplicative
upper bound: weighted shortcuts, base faults, FS-pairs, Hall
reduction and matching, the weighted `4`-FS-pair bound (`weighted_card_right_fsPairs_le_four`,
`weighted_card_left_fsPairs_le_four`), `weighted_chain_upper_bound`,
`weighted_upper_bound_restoration`, and `weighted_upper_bound_restoration_pos`.

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section WeightedRestorationLemma

private lemma exists_nonempty_even_subset {α : Type*} [DecidableEq α] (F : Finset α) (m : ℕ)
    (B : ℕ → Finset α) (hm : F.card < m) :
    ∃ I : Finset ℕ, I ⊆ Finset.range m ∧ I.Nonempty ∧
      ∀ e ∈ F, ∑ i ∈ I, (if e ∈ B i then (1 : ZMod 2) else 0) = 0 := by
  classical
  let φ : Finset ℕ → Finset α :=
    fun I ↦ F.filter fun e ↦ ∑ i ∈ I, (if e ∈ B i then (1 : ZMod 2) else 0) = 1
  have hcard : F.powerset.card < (Finset.range m).powerset.card := by
    rw [Finset.card_powerset, Finset.card_powerset, Finset.card_range]
    exact Nat.pow_lt_pow_right one_lt_two hm
  obtain ⟨I₁, hI1, I₂, hI2, hne, hφ⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (fun I _ ↦ Finset.mem_powerset.mpr
      (Finset.filter_subset (fun e ↦ ∑ i ∈ I, (if e ∈ B i then (1 : ZMod 2) else 0) = 1) F))
  let I := (I₁ \ I₂) ∪ (I₂ \ I₁)
  have hI_ne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro heq
    have hs : ∀ {A B : Finset ℕ}, A \ B ⊆ I → A ⊆ B := fun hsub x hx ↦ by
      by_contra hnx; have := hsub (Finset.mem_sdiff.mpr ⟨hx, hnx⟩); rw [heq] at this; simp at this
    exact hne (Finset.Subset.antisymm (hs Finset.subset_union_left) (hs Finset.subset_union_right))
  refine ⟨I, Finset.union_subset (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hI1))
    (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hI2)), hI_ne, fun e heF ↦ ?_⟩
  let g : ℕ → ZMod 2 := fun i ↦ if e ∈ B i then 1 else 0
  have hd12 : Disjoint (I₁ \ I₂) (I₂ \ I₁) := Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hd1 : Disjoint (I₁ \ I₂) (I₁ ∩ I₂) := Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (I₂ \ I₁) (I₁ ∩ I₂) := Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hs1 : ∑ i ∈ I₁, g i = (∑ i ∈ I₁ \ I₂, g i) + (∑ i ∈ I₁ ∩ I₂, g i) := by
    rw [← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have hs2 : ∑ i ∈ I₂, g i = (∑ i ∈ I₂ \ I₁, g i) + (∑ i ∈ I₁ ∩ I₂, g i) := by
    rw [← Finset.sum_union hd2, Finset.inter_comm I₁ I₂, Finset.sdiff_union_inter]
  have hmem : e ∈ φ I₁ ↔ e ∈ φ I₂ := by dsimp only [φ]; rw [hφ]
  simp only [φ, Finset.mem_filter, heF, true_and] at hmem
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 :=
    fun x ↦ by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have heq : ∑ i ∈ I₁, g i = ∑ i ∈ I₂, g i := by
    rcases h2 (∑ i ∈ I₁, g i) with h | h <;> rcases h2 (∑ i ∈ I₂, g i) with k | k <;> simp_all [g]
  rw [Finset.sum_union hd12]
  have ha := zmod2_add_self (∑ i ∈ I₂, g i); have hb := zmod2_add_self (∑ i ∈ I₁ ∩ I₂, g i)
  linear_combination -hs1 - hs2 + heq + ha - hb
private lemma exists_walk_avoids_of_even_faults {V : Type*} [DecidableEq (Sym2 V)]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hw_symm : ∀ x y, w x y = w y x) (F : Finset (Sym2 V)) {s t : V} (W : G.Walk s t)
    (heven : ∀ e ∈ F, Even (W.edges.count e)) :
    ∃ r : G.Walk s t, (∀ e ∈ r.edges, e ∉ F) ∧ r.weight w ≤ W.weight w := by
  classical
  by_cases hst : s = t
  · subst hst; exact ⟨Walk.nil, fun _ h ↦ by simp at h, W.weight_nonneg hw_nonneg⟩
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ Odd (W.edges.count s(x, y)) ∧ G.Adj x y
      symm := ⟨fun _ _ ⟨ho, ha⟩ ↦ ⟨by simpa [Sym2.eq_swap] using ho, ha.symm⟩⟩
      loopless := ⟨fun _ ⟨_, ha⟩ ↦ ha.ne rfl⟩ }
  let C : Finset V := W.support.toFinset.filter (fun z ↦ H.Reachable s z)
  have hsC : s ∈ C := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr W.start_mem_support, .rfl⟩
  have h_eq1 : ∑ z ∈ C, (W.edges.map (fun e ↦ if z ∈ e then (1 : ZMod 2) else 0)).sum =
      1 + (if t ∈ C then (1 : ZMod 2) else 0) := by
    simp [walk_edges_zmod2_parity, Finset.sum_add_distrib, hsC]
  have h_eq2 : ∑ z ∈ C, (W.edges.map (fun e ↦ if z ∈ e then (1 : ZMod 2) else 0)).sum = 0 := by
    rw [sum_list_map_finset]
    refine list_map_zmod2_eq_zero _ W.edges.length W.edges le_rfl fun e ↦ ?_
    by_cases hev : Even (W.edges.count e)
    · exact Or.inl hev
    · right
      have hodd : Odd (W.edges.count e) := Nat.not_even_iff_odd.mp hev
      have he_mem : e ∈ W.edges := List.count_pos_iff.mp hodd.pos
      induction e using Sym2.ind with | _ x y =>
      have hadjG : G.Adj x y := G.mem_edgeSet.mp (W.edges_subset_edgeSet he_mem)
      have hsup := mem_support_of_mem_edges he_mem; have hadjH : H.Adj x y := ⟨hodd, hadjG⟩
      have hiff : x ∈ C ↔ y ∈ C := by
        simp only [C, Finset.mem_filter, List.mem_toFinset, hsup.1, hsup.2, true_and]
        exact ⟨fun h ↦ h.trans hadjH.reachable, fun h ↦ h.trans hadjH.symm.reachable⟩
      have hfun : ∀ z : V, (if z ∈ s(x, y) then (1 : ZMod 2) else 0) =
          (if z = x then 1 else 0) + (if z = y then 1 else 0) := fun z ↦ by
        by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy, hadjG.ne, hadjG.ne.symm]
      simp_rw [hfun, Finset.sum_add_distrib, Finset.sum_ite_eq']
      by_cases hxC : x ∈ C
      · simp [hxC, hiff.mp hxC, zmod2_add_self]
      · simp [hxC, mt hiff.mpr hxC]
  have htC : t ∈ C := by
    by_contra ht
    exact absurd (by simpa [ht, h_eq2] using h_eq1.symm : (1 : ZMod 2) = 0) (by decide)
  obtain ⟨r₀⟩ := (Finset.mem_filter.mp htC).2
  let r₁ := r₀.bypass; let r : G.Walk s t := r₁.map (Hom.ofLE (fun _ _ h ↦ h.2 : H ≤ G))
  have hed_eq : r.edges = r₁.edges := by
    rw [Walk.edges_map]
    exact (List.map_congr_left fun e' _ ↦ by induction e' using Sym2.ind; rfl).trans (List.map_id _)
  refine ⟨r, fun e he heF ↦ ?_, ?_⟩
  · rw [hed_eq] at he; induction e using Sym2.ind with | _ x y =>
    exact absurd (H.mem_edgeSet.mp (r₁.edges_subset_edgeSet he)).1
      (Nat.not_odd_iff_even.mpr (heven s(x, y) heF))
  · rw [walk_weight_eq_edges_sum hw_symm r, walk_weight_eq_edges_sum hw_symm W]
    exact list_map_sum_le_of_nodup (edgeWeight w hw_symm) r.edges W.edges
      (hed_eq ▸ r₀.bypass_isPath.isTrail.edges_nodup) (fun e he ↦ by
        rw [hed_eq] at he; induction e using Sym2.ind with | _ x y =>
        exact List.count_pos_iff.mp (H.mem_edgeSet.mp (r₁.edges_subset_edgeSet he)).1.pos)
      fun e he ↦ edgeWeight_nonneg_of_edgeSet hw_nonneg hw_symm (W.edges_subset_edgeSet he)

private lemma inter_range_insert (I : Finset ℕ) (n : ℕ) :
    (n ∈ I → I ∩ Finset.range (n + 1) = insert n (I ∩ Finset.range n)) ∧
    (n ∉ I → I ∩ Finset.range (n + 1) = I ∩ Finset.range n) := by
  rw [Finset.range_add_one]
  exact ⟨Finset.inter_insert_of_mem, Finset.inter_insert_of_notMem⟩

private def combWalkAux {V : Type*} [DecidableEq (Sym2 V)] {G : SimpleGraph V}
    (w : V → V → ℝ) (F : Finset (Sym2 V)) {s t : V} (π : G.Walk s t)
    (havoid : ∀ e ∈ π.edges, e ∉ F) (m : ℕ) (c : ℕ → ℕ)
    (hmono : ∀ i < m, c i ≤ c (i + 1)) (I : Finset ℕ)
    (q : ∀ i, G.Walk (π.getVert (c i)) (π.getVert (c i + (c (i + 1) - c i))))
    (hnodup : ∀ i ∈ I, (q i).edges.Nodup) :
    ∀ (n : ℕ), n ≤ m →
      Σ' (W : G.Walk (π.getVert (c 0)) (π.getVert (c n))),
        (W.weight w + ∑ i ∈ I ∩ Finset.range n, (walkSlice π (c i) (c (i + 1))).weight w =
          (walkSlice π (c 0) (c n)).weight w + ∑ i ∈ I ∩ Finset.range n, (q i).weight w) ∧
        ∀ e ∈ F, (W.edges.count e : ZMod 2) =
          ∑ i ∈ I ∩ Finset.range n, (if e ∈ (q i).edges.toFinset ∩ F then (1 : ZMod 2) else 0)
  | 0, _ => ⟨Walk.nil, by simp [← WalkPartition.walkSlice_self π (c 0)], fun _ _ ↦ by simp⟩
  | n + 1, hn =>
    let ⟨W, hwt, hcnt⟩ := combWalkAux w F π havoid m c hmono I q hnodup n (Nat.le_of_succ_le hn)
    let seg := if n ∈ I then q n else walkSlice π (c n) (c (n + 1))
    ⟨W.append (seg.copy rfl (congrArg π.getVert (Nat.add_sub_cancel' (hmono n hn)))),
      by
        have hslice := weight_walkSlice_add π w
          (WalkPartition.chain_mono_le c hmono (Nat.zero_le n) (Nat.le_of_succ_le hn)) (hmono n hn)
        dsimp only [seg]; rw [Walk.weight_append, weight_copy]
        by_cases hnI : n ∈ I
        · simp only [hnI, ↓reduceIte, (inter_range_insert I n).1 hnI,
            Finset.sum_insert (by simp : n ∉ I ∩ Finset.range n)] at hwt ⊢; linarith
        · simp only [hnI, ↓reduceIte, (inter_range_insert I n).2 hnI]; linarith,
      fun e heF ↦ by
        have hce : ∀ {a b b' : V} (hs : a = a) (ht : b = b') (r : G.Walk a b),
            (r.copy hs ht).edges = r.edges := fun _ ht _ ↦ by subst ht; rfl
        dsimp only [seg]; rw [Walk.edges_append, List.count_append, Nat.cast_add, hcnt e heF]
        by_cases hnI : n ∈ I
        · simp only [hnI, ↓reduceIte, hce, (inter_range_insert I n).1 hnI,
            Finset.sum_insert (by simp : n ∉ I ∩ Finset.range n)]
          by_cases heq : e ∈ (q n).edges
          · have h1 : (q n).edges.count e = 1 := by simpa [heq] using (hnodup n hnI).count (a := e)
            simp [h1, heq, heF, add_comm]
          · simp [List.count_eq_zero.mpr heq, heq]
        · have hcnt0 : (walkSlice π (c n) (c (n + 1))).edges.count e = 0 := List.count_eq_zero.mpr
            fun he ↦ havoid e ((walkSlice_isSubwalk π (c n) (c (n + 1))).edges_subset he) heF
          simp only [hnI, ↓reduceIte, hce, hcnt0, Nat.cast_zero, add_zero,
            (inter_range_insert I n).2 hnI]⟩

private lemma weighted_baseline_restoration_zero {V : Type*} (G : SimpleGraph V) {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    (F : Finset (Sym2 V)) {s t : V} (π : G.Walk s t)
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π) :
    ∃ ipart : InterleavedWalkPartition G π,
      ipart.numSubpaths ≤ F.card + 1 ∧ ipart.numSingleEdges ≤ F.card ∧
        ipart.AllSubpaths (fun {_ _} sub ↦ IsWeightedShortestWalk G w sub) := by
  classical
  obtain ⟨m, c, hc0, hcm, hstrict, hmid, hnot, hlast⟩ := greedyChain_of_pred π
    (IsWeightedShortestWalk G w) (isWeightedShortestWalk_nil hw_nonneg)
    (fun ha hb _ ↦ isWeightedShortestWalk_copy ha hb _)
  have hm_le : m ≤ F.card := by
    by_contra hm
    choose q hq_nd hq_lt using fun i : ℕ ↦ (by
      by_cases him : i < m
      · obtain ⟨q₀, hq₀⟩ := not_forall.mp (mt (isWeightedShortestWalk_iff G w _).mpr (hnot i him))
        exact ⟨q₀.bypass, q₀.bypass_isPath.isTrail.edges_nodup,
          fun _ ↦ (q₀.weight_bypass_le hw_nonneg).trans_lt (not_le.mp hq₀)⟩
      · let sl := walkSlice π (c i) (c (i + 1))
        exact ⟨sl.bypass, sl.bypass_isPath.isTrail.edges_nodup, fun h ↦ absurd h him⟩ :
      ∃ q : G.Walk (π.getVert (c i)) (π.getVert (c i + (c (i + 1) - c i))),
        q.edges.Nodup ∧ (i < m → q.weight w < (walkSlice π (c i) (c (i + 1))).weight w))
    obtain ⟨I, hIsub, hI_ne, hI_even⟩ :=
      exists_nonempty_even_subset F m (fun i ↦ (q i).edges.toFinset ∩ F) (by omega)
    have hmono : ∀ i < m, c i ≤ c (i + 1) := fun i hi ↦ (hstrict i hi).le
    obtain ⟨W₀, hwt₀, hcnt₀⟩ := combWalkAux w F π hrep.1 m c hmono I q (fun i _ ↦ hq_nd i) m le_rfl
    let W : G.Walk s t := (W₀.append ((walkSlice π (c m) π.length).copy rfl
      (congrArg π.getVert (Nat.add_sub_cancel' hcm)))).copy
      (by rw [hc0, Walk.getVert_zero]) (Walk.getVert_length π)
    have hI_inter : I ∩ Finset.range m = I := Finset.inter_eq_left.mpr hIsub
    have hW_wt : W.weight w < π.weight w := by
      rw [hI_inter] at hwt₀
      have hs : π.getVert (c 0) = s := by rw [hc0, Walk.getVert_zero]
      have ht : π.getVert (c 0 + (π.length - c 0)) = t := by
        rw [hc0, Nat.sub_zero, Nat.zero_add, Walk.getVert_length]
      have hfull : (walkSlice π (c 0) (c m)).weight w +
          (walkSlice π (c m) π.length).weight w = π.weight w := by
        rw [← weight_walkSlice_add π w
          (WalkPartition.chain_mono_le c hmono (Nat.zero_le m) le_rfl) hcm]
        conv_rhs => rw [← WalkPartition.walkSlice_full π (c 0) π.length hc0 rfl hs ht]
        exact (weight_copy hs ht _).symm
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hI_ne fun i hi ↦
        hq_lt i (Finset.mem_range.mp (hIsub hi))
      have hW_eq : W.weight w = W₀.weight w + (walkSlice π (c m) π.length).weight w := by
        dsimp only [W]; rw [weight_copy, Walk.weight_append, weight_copy]
      linarith
    have hW_even : ∀ e ∈ F, Even (W.edges.count e) := fun e heF ↦ by
      have hmod := hcnt₀ e heF; rw [hI_inter, hI_even e heF] at hmod
      have hcnt0 : (walkSlice π (c m) π.length).edges.count e = 0 := List.count_eq_zero.mpr
        fun he ↦ hrep.1 e ((walkSlice_isSubwalk π (c m) π.length).edges_subset he) heF
      have hce : ∀ {a b a' b' : V} (hs : a = a') (ht : b = b') (r : G.Walk a b),
          (r.copy hs ht).edges = r.edges := fun hs ht _ ↦ by subst hs ht; rfl
      refine even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff (W.edges.count e) 2).mp ?_)
      dsimp only [W]; rw [hce, Walk.edges_append, hce, List.count_append, hcnt0, add_zero, hmod]
    obtain ⟨r, hr_avoid, hr_le⟩ := exists_walk_avoids_of_even_faults hw_nonneg hw_symm F W hW_even
    linarith [((isWeightedReplacementPathFor_iff_forall_le π).mp hrep).2 r hr_avoid]
  exact ⟨InterleavedWalkPartition.ofChain π m c hc0 hcm hstrict,
    by rw [InterleavedWalkPartition.numSubpaths_ofChain]; omega,
    by rw [InterleavedWalkPartition.numSingleEdges_ofChain]; exact hm_le,
    InterleavedWalkPartition.allSubpaths_ofChain π m c hc0 hcm hstrict _
      (fun ha hb _ ↦ isWeightedShortestWalk_copy ha hb _) hmid hlast⟩

/-- **Weighted Restoration Lemma (`arXiv:2309.07964v2`, Section 1.2)**: Every `f`-fault weighted
replacement walk `π` admits an alternating interleaved partition into at most `f + 1` subpaths and
`f` single edges where every subpath is a weighted shortest walk in `G`. -/
theorem weighted_baseline_restoration {V : Type*} (G : SimpleGraph V) {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    (f : ℕ) {s t : V} (π : G.Walk s t) (hπ : IsWeightedFaultReplacementPath G w f π) :
    ∃ ipart : InterleavedWalkPartition G π,
      ipart.numSubpaths ≤ f + 1 ∧ ipart.numSingleEdges ≤ f ∧
        ipart.AllSubpaths (fun {_ _} sub ↦ IsWeightedFaultReplacementPath G w 0 sub) := by
  obtain ⟨F, hF_card, hrep⟩ := hπ
  obtain ⟨ipart, hsub, hedge, hall⟩ :=
    weighted_baseline_restoration_zero G hw_nonneg hw_symm F π hrep
  exact ⟨ipart, hsub.trans (by omega), hedge.trans hF_card,
    hall.mono fun sub hsub ↦ (isWeightedFaultReplacementPath_zero_iff sub).mpr hsub⟩

/-- **Additive Weighted Restoration Lemma (`arXiv:2309.07964v2`, Section 1.2)**: For `k ≤ f`,
every `f`-fault weighted replacement walk `π` admits an alternating interleaved partition into at
most `k + 1` subpaths and `k` single edges where every subpath is an `(f - k)`-fault weighted
replacement walk in `G`. -/
theorem weighted_additive_restoration {V : Type*} (G : SimpleGraph V) {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {f k : ℕ} (hkf : k ≤ f) {s t : V} (π : G.Walk s t)
    (hπ : IsWeightedFaultReplacementPath G w f π) :
    ∃ ipart : InterleavedWalkPartition G π,
      ipart.numSubpaths ≤ k + 1 ∧ ipart.numSingleEdges ≤ k ∧
        ipart.AllSubpaths (fun {_ _} sub ↦ IsWeightedFaultReplacementPath G w (f - k) sub) := by
  classical
  obtain ⟨F, hF_card, hrep⟩ := hπ
  obtain ⟨F₁, hF₁_sub, hF₁_card⟩ := Finset.exists_subset_card_eq (min_le_left F.card (f - k))
  let F₂ : Finset (Sym2 V) := F \ F₁
  have hF₁_le : F₁.card ≤ f - k := hF₁_card.trans_le (min_le_right _ _)
  have hF₂_le : F₂.card ≤ k := by rw [Finset.card_sdiff_of_subset hF₁_sub, hF₁_card]; omega
  let G₁ := G.deleteEdges (F₁ : Set (Sym2 V))
  have havoid1 : ∀ e ∈ π.edges, e ∉ (F₁ : Set (Sym2 V)) := fun e he he1 ↦ hrep.1 e he (hF₁_sub he1)
  let π₁ : G₁.Walk s t := walkToDeleteEdges (F₁ : Set (Sym2 V)) π havoid1
  have hrep₁ : IsWeightedReplacementPathFor G₁ w (F₂ : Set (Sym2 V)) π₁ := by
    rw [isWeightedReplacementPathFor_iff_forall_le]
    refine ⟨fun e he he2 ↦ ?_, fun r₁ hr₁ ↦ ?_⟩
    · rw [edges_walkToDeleteEdges] at he; exact hrep.1 e he (Finset.sdiff_subset he2)
    · let r := walkOfDeleteEdges (F₁ : Set (Sym2 V)) r₁
      have hr_avoid : ∀ e ∈ r.edges, e ∉ (F : Set (Sym2 V)) := fun e he heF ↦ by
        by_cases he1 : e ∈ F₁
        · exact walkOfDeleteEdges_avoids (F₁ : Set (Sym2 V)) r₁ e he he1
        · exact hr₁ e (by simpa [r] using he) (Finset.mem_sdiff.mpr ⟨heF, he1⟩)
      simpa [π₁, r] using (isWeightedReplacementPathFor_iff_forall_le π).mp hrep |>.2 r hr_avoid
  obtain ⟨ipart₁, hsub₁, hedge₁, hall₁⟩ := weighted_baseline_restoration_zero G₁
    (fun _ _ h ↦ hw_nonneg (G.deleteEdges_le _ h)) hw_symm F₂ π₁ hrep₁
  let fHom : G₁ →g G := Hom.ofLE (G.deleteEdges_le (F₁ : Set (Sym2 V)))
  have hmap_eq : π₁.map fHom = π := map_walkToDeleteEdges (F₁ : Set (Sym2 V)) π havoid1
  refine ⟨(ipart₁.map fHom).cast hmap_eq, by simpa using hsub₁.trans (by omega),
    by simpa using hedge₁.trans hF₂_le, ?_⟩
  rw [InterleavedWalkPartition.allSubpaths_cast]
  refine hall₁.map fHom fun sub hsub ↦ ⟨F₁, hF₁_le, (isWeightedReplacementPathFor_iff_forall_le _)
    |>.mpr ⟨walkOfDeleteEdges_avoids (F₁ : Set (Sym2 V)) sub, fun r hr ↦ by
      have hle := hsub (walkToDeleteEdges (F₁ : Set (Sym2 V)) r hr)
      rw [weight_walkToDeleteEdges] at hle; dsimp only [fHom]
      rw [← walkOfDeleteEdges_def, weight_walkOfDeleteEdges]; exact hle⟩⟩
end WeightedRestorationLemma
section WeightedFSPairs

variable {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)

/-- Walk `q` is a weighted shortcut of `p'` if `q.weight w < p'.weight w`. -/
def IsWeightedShortcut {u v : V} (p' q : G.Walk u v) : Prop := q.weight w < p'.weight w
@[simp, grind =] lemma isWeightedShortcut_iff {u v : V} (p' q : G.Walk u v) :
    IsWeightedShortcut G w p' q ↔ q.weight w < p'.weight w := Iff.rfl

/-- `e_b` is a weighted left base fault of `e` for `π'` if a weighted shortcut `q` of `π'`
contains `e` and hits `e_b` as its first fault in `F`. -/
def IsWeightedLeftBaseFault (F : Finset (Sym2 V)) {u v : V} (π' : G.Walk u v)
    (e_b e : Sym2 V) : Prop :=
  ∃ q : G.Walk u v, IsWeightedShortcut G w π' q ∧ e ∈ q.edges ∧
    ∃ hne : (∃ e' ∈ q.edges, e' ∈ F),
      (@weightedFirstFaultWalk V G F (Classical.decPred _) u v q hne).1 = e_b

/-- `e_b` is a weighted right base fault of `e` for `π'` if it is a weighted left base fault
of `e` for `π'.reverse`. -/
def IsWeightedRightBaseFault (F : Finset (Sym2 V)) {u v : V} (π' : G.Walk u v)
    (e_b e : Sym2 V) : Prop := IsWeightedLeftBaseFault G w F π'.reverse e_b e
variable {G w}
lemma isWeightedLeftBaseFault_iff_dec (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)]
    {u v : V} (π' : G.Walk u v) (e_b e : Sym2 V) :
    IsWeightedLeftBaseFault G w F π' e_b e ↔
      ∃ q : G.Walk u v, q.weight w < π'.weight w ∧ e ∈ q.edges ∧
        ∃ hne : (∃ e' ∈ q.edges, e' ∈ F), (weightedFirstFaultWalk F q hne).1 = e_b := by
  simp only [IsWeightedLeftBaseFault, isWeightedShortcut_iff]
  constructor <;>
  · rintro ⟨q, hlt, he, hne, hfst⟩
    exact ⟨q, hlt, he, hne, by rw [weightedFirstFaultWalk_fst_irrel]; exact hfst⟩
lemma isWeightedRightBaseFault_iff_dec (hw_symm : ∀ x y, w x y = w y x)
    (F : Finset (Sym2 V)) [DecidablePred (· ∈ F)] {u v : V} (π' : G.Walk u v) (e_b e : Sym2 V) :
    IsWeightedRightBaseFault G w F π' e_b e ↔
      ∃ q : G.Walk v u, q.weight w < π'.weight w ∧ e ∈ q.edges ∧
        ∃ hne : (∃ e' ∈ q.edges, e' ∈ F), (weightedFirstFaultWalk F q hne).1 = e_b := by
  rw [IsWeightedRightBaseFault, isWeightedLeftBaseFault_iff_dec, Walk.weight_reverse hw_symm]

/-- `(e_b, π')` is a weighted **left FS-pair** if `e_b ∈ F ∩ G.edgeSet` and some walk `p` in
`G \ F` from `u` to `z ∈ e_b` satisfies `p.weight w + edgeWeight w hw_symm e_b < π'.weight w`. -/
def IsWeightedLeftFSPair (G : SimpleGraph V) (w : V → V → ℝ) (hw_symm : ∀ x y, w x y = w y x)
    (F : Finset (Sym2 V)) {u v : V} (π' : G.Walk u v) (e_b : Sym2 V) : Prop :=
  e_b ∈ F ∧ e_b ∈ G.edgeSet ∧ ∃ z ∈ e_b,
    ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk u z,
      p.weight w + edgeWeight w hw_symm e_b < π'.weight w

/-- `(e_b, π')` is a weighted **right FS-pair** if `e_b ∈ F ∩ G.edgeSet` and some walk `p` in
`G \ F` from `v` to `z ∈ e_b` satisfies `p.weight w + edgeWeight w hw_symm e_b < π'.weight w`. -/
def IsWeightedRightFSPair (G : SimpleGraph V) (w : V → V → ℝ) (hw_symm : ∀ x y, w x y = w y x)
    (F : Finset (Sym2 V)) {u v : V} (π' : G.Walk u v) (e_b : Sym2 V) : Prop :=
  e_b ∈ F ∧ e_b ∈ G.edgeSet ∧ ∃ z ∈ e_b,
    ∃ p : (G.deleteEdges (F : Set (Sym2 V))).Walk v z,
      p.weight w + edgeWeight w hw_symm e_b < π'.weight w

lemma isWeightedRightFSPair_iff_isWeightedLeftFSPair_reverse
    (hw_symm : ∀ x y, w x y = w y x) (F : Finset (Sym2 V)) {u v : V} (π' : G.Walk u v)
    (e_b : Sym2 V) :
    IsWeightedRightFSPair G w hw_symm F π' e_b ↔
      IsWeightedLeftFSPair G w hw_symm F π'.reverse e_b := by
  simp [IsWeightedRightFSPair, IsWeightedLeftFSPair, Walk.weight_reverse hw_symm]

theorem isWeightedLeftFSPair_of_isWeightedLeftBaseFault
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {F : Finset (Sym2 V)} {u v : V} {π' : G.Walk u v} {e_b e : Sym2 V}
    (h : IsWeightedLeftBaseFault G w F π' e_b e) :
    IsWeightedLeftFSPair G w hw_symm F π' e_b := by
  classical
  obtain ⟨q, hlt, _, hne, hfst⟩ := (isWeightedLeftBaseFault_iff_dec F π' e_b e).mp h
  have hwt := weightedFirstFaultWalk_weight_le hw_nonneg hw_symm F q hne
  rcases hres : weightedFirstFaultWalk F q hne with
    ⟨e0, a, b, pref, hadj, suff, hab, he0F, havoid, heq⟩
  rw [hres] at hfst hwt; dsimp only at hfst hwt; subst hfst
  refine ⟨he0F, hab ▸ G.mem_edgeSet.mpr hadj, a, hab ▸ Sym2.mem_mk_left a b,
    walkToDeleteEdges (F : Set (Sym2 V)) pref (fun e' he' hmem ↦ havoid e' he' hmem), ?_⟩
  rw [weight_walkToDeleteEdges]; linarith

theorem isWeightedRightFSPair_of_isWeightedRightBaseFault
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {F : Finset (Sym2 V)} {u v : V} {π' : G.Walk u v} {e_b e : Sym2 V}
    (h : IsWeightedRightBaseFault G w F π' e_b e) :
    IsWeightedRightFSPair G w hw_symm F π' e_b :=
  (isWeightedRightFSPair_iff_isWeightedLeftFSPair_reverse hw_symm F π' e_b).mpr
    (isWeightedLeftFSPair_of_isWeightedLeftBaseFault hw_nonneg hw_symm h)

end WeightedFSPairs
section WeightedHallReduction

/-- **Weighted Hall Reduction (Left, Section 5)**: Replacing `A` by `B ⊆ F` containing all
weighted left base faults of `A` preserves `IsWeightedReplacementPathFor`. -/
theorem weighted_hall_reduce_valid_left {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    [DecidableEq (Sym2 V)] (F F_i A B : Finset (Sym2 V)) (hFiF : F_i ⊆ F) (hBF : B ⊆ F)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F)
    (hrep : IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V)) π')
    (hN : ∀ e ∈ A, ∀ e_b ∈ F, IsWeightedLeftBaseFault G w F π' e_b e → e_b ∈ B) :
    IsWeightedReplacementPathFor G w (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V)) π' := by
  classical
  rw [isWeightedReplacementPathFor_iff_forall_le] at hrep ⊢
  refine ⟨fun e he hmem ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff,
      Finset.mem_coe] at hmem
    exact hmem.elim (fun h1 ↦ hrep.1 e he h1.1) (fun h2 ↦ havoid e he (hBF h2))
  · by_contra hlt
    have hshort : q.weight w < π'.weight w := lt_of_not_ge hlt
    have hnot_avoid : ¬ ∀ e ∈ q.edges, e ∉ (F_i : Set (Sym2 V)) :=
      fun hok ↦ not_lt_of_ge (hrep.2 q hok) hshort
    push Not at hnot_avoid; obtain ⟨e, heq, heFi⟩ := hnot_avoid
    have heA : e ∈ A := by_contra fun hnotA ↦
      (by simpa using hq e heq : e ∉ ((F_i \ A) ∪ B : Finset (Sym2 V)))
        (Finset.mem_union_left B (Finset.mem_sdiff.mpr ⟨heFi, hnotA⟩))
    have hne : ∃ e' ∈ q.edges, e' ∈ F := ⟨e, heq, hFiF heFi⟩
    let res := weightedFirstFaultWalk F q hne
    have heb_w : res.1 ∈ q.edges := by
      have heq_w := res.2.2.2.2.2.2.2.2.2
      simp [heq_w, Walk.edges_append, Walk.edges_cons, res.2.2.2.2.2.2.1]
    exact hq res.1 heb_w (Finset.mem_coe.mpr (Finset.mem_union_right _
      (hN e heA res.1 res.2.2.2.2.2.2.2.1
        ((isWeightedLeftBaseFault_iff_dec F π' res.1 e).mpr ⟨q, hshort, heq, hne, rfl⟩))))

/-- **Weighted Hall Reduction (Right, Section 5)**: Replacing `A` by `B ⊆ F` containing all
weighted right base faults of `A` preserves `IsWeightedReplacementPathFor`. -/
theorem weighted_hall_reduce_valid_right {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (hw_symm : ∀ x y, w x y = w y x) [DecidableEq (Sym2 V)]
    (F F_i A B : Finset (Sym2 V)) (hFiF : F_i ⊆ F) (hBF : B ⊆ F)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F)
    (hrep : IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V)) π')
    (hN : ∀ e ∈ A, ∀ e_b ∈ F, IsWeightedRightBaseFault G w F π' e_b e → e_b ∈ B) :
    IsWeightedReplacementPathFor G w (((F_i \ A) ∪ B : Finset (Sym2 V)) : Set (Sym2 V)) π' := by
  rw [← isWeightedReplacementPathFor_reverse hw_symm] at hrep ⊢
  exact weighted_hall_reduce_valid_left G w F F_i A B hFiF hBF π'.reverse
    (fun e he ↦ havoid e (by simpa using he)) hrep hN

/-- **Weighted Hall Matching (Left, Section 5)**: Any minimal valid fault set `F_i ⊆ F` for `π'`
admits an injection `φ_L : F_i → F` into weighted left base faults of `π'`. -/
theorem weighted_hall_matching_left {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (F F_i : Finset (Sym2 V)) (hFiF : F_i ⊆ F) {u v : V} (π' : G.Walk u v)
    (havoid : ∀ e ∈ π'.edges, e ∉ F)
    (hrep : IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V)) π')
    (hmin : ∀ F' ⊆ F,
      IsWeightedReplacementPathFor G w (F' : Set (Sym2 V)) π' → F_i.card ≤ F'.card) :
    ∃ φ_L : F_i → F, Function.Injective φ_L ∧
      ∀ e : F_i, IsWeightedLeftBaseFault G w F π' (φ_L e).1 e.1 := by
  classical
  let t : F_i → Finset F :=
    fun e ↦ F.attach.filter (fun e_b ↦ IsWeightedLeftBaseFault G w F π' e_b.1 e.1)
  obtain ⟨φ_L, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp fun s ↦ by
      let A := s.image Subtype.val; let B := (s.biUnion t).image Subtype.val
      have hAFi : A ⊆ F_i := fun _ he ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he; exact x.2
      have hBF : B ⊆ F := fun _ he ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he; exact y.2
      have hrep' := weighted_hall_reduce_valid_left G w F F_i A B hFiF hBF π' havoid hrep
        fun e heA e_b hebF hbase ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp heA
          exact Finset.mem_image.mpr ⟨⟨e_b, hebF⟩, Finset.mem_biUnion.mpr ⟨x, hx,
            Finset.mem_filter.mpr ⟨Finset.mem_attach F ⟨e_b, hebF⟩, hbase⟩⟩, rfl⟩
      have hcard_min := hmin ((F_i \ A) ∪ B)
        (Finset.union_subset (Finset.sdiff_subset.trans hFiF) hBF) hrep'
      have hcard_union := (Finset.card_union_le (F_i \ A) B).trans_eq
        (congrArg (· + B.card) (Finset.card_sdiff_of_subset hAFi))
      have hA_le_Fi : A.card ≤ F_i.card := Finset.card_le_card hAFi
      have hA_card : A.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
      have hB_card : B.card = (s.biUnion t).card :=
        Finset.card_image_of_injective (s.biUnion t) Subtype.coe_injective
      omega
  exact ⟨φ_L, hφ_inj, fun e ↦ (Finset.mem_filter.mp (hφ_mem e)).2⟩

/-- **Weighted Hall Matching (Right, Section 5)**: Any minimal valid fault set `F_i ⊆ F` for `π'`
admits an injection `φ_R : F_i → F` into weighted right base faults of `π'`. -/
theorem weighted_hall_matching_right {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (hw_symm : ∀ x y, w x y = w y x) (F F_i : Finset (Sym2 V)) (hFiF : F_i ⊆ F)
    {u v : V} (π' : G.Walk u v) (havoid : ∀ e ∈ π'.edges, e ∉ F)
    (hrep : IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V)) π')
    (hmin : ∀ F' ⊆ F,
      IsWeightedReplacementPathFor G w (F' : Set (Sym2 V)) π' → F_i.card ≤ F'.card) :
    ∃ φ_R : F_i → F, Function.Injective φ_R ∧
      ∀ e : F_i, IsWeightedRightBaseFault G w F π' (φ_R e).1 e.1 :=
  weighted_hall_matching_left G w F F_i hFiF π'.reverse (fun e he ↦ havoid e (by simpa using he))
    ((isWeightedReplacementPathFor_reverse hw_symm π').mpr hrep)
    (fun F' hF'F h ↦ hmin F' hF'F ((isWeightedReplacementPathFor_reverse hw_symm π').mp h))

/-- Every shortest walk `π'` in `G \ F` admits a minimum-cardinality valid fault subset `F_i ⊆ F`
with saturating left and right base-fault injections into `F`. -/
theorem exists_weighted_minimal_faultSet_and_injections {V : Type*} (G : SimpleGraph V)
    (w : V → V → ℝ) (hw_symm : ∀ x y, w x y = w y x) (F : Finset (Sym2 V))
    {u v : V} (π' : G.Walk u v) (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π') :
    ∃ F_i : Finset (Sym2 V), F_i ⊆ F ∧
      IsWeightedReplacementPathFor G w (F_i : Set (Sym2 V)) π' ∧
      (∀ F' ⊆ F, IsWeightedReplacementPathFor G w (F' : Set (Sym2 V)) π' → F_i.card ≤ F'.card) ∧
      (∃ φ_L : F_i → F, Function.Injective φ_L ∧
        ∀ e : F_i, IsWeightedLeftBaseFault G w F π' (φ_L e).1 e.1) ∧
      (∃ φ_R : F_i → F, Function.Injective φ_R ∧
        ∀ e : F_i, IsWeightedRightBaseFault G w F π' (φ_R e).1 e.1) := by
  classical
  let S : Finset (Finset (Sym2 V)) :=
    F.powerset.filter (fun F' ↦ IsWeightedReplacementPathFor G w (F' : Set (Sym2 V)) π')
  obtain ⟨F_i, hFi_mem, hFi_min⟩ := Finset.exists_min_image S Finset.card
    ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hrep⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hFi_mem
  have hmin : ∀ F' ⊆ F, IsWeightedReplacementPathFor G w (F' : Set (Sym2 V)) π' →
      F_i.card ≤ F'.card := fun F' hF'F hF'rep ↦
    hFi_min F' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF'F, hF'rep⟩)
  exact ⟨F_i, hFi_mem.1, hFi_mem.2, hmin,
    weighted_hall_matching_left G w F F_i hFi_mem.1 π' hrep.1 hFi_mem.2 hmin,
    weighted_hall_matching_right G w hw_symm F F_i hFi_mem.1 π' hrep.1 hFi_mem.2 hmin⟩
end WeightedHallReduction
section WeightedLightAndCounting
/-- Indices `i < m` whose successor satisfies `L i ≤ L (i + 1)` in ℝ. -/
noncomputable def weightedPostLightIndices (L : ℕ → ℝ) (m : ℕ) : Finset ℕ := by
  classical exact (Finset.range m).filter (fun i ↦ i + 1 < m ∧ L i ≤ L (i + 1))
/-- Indices `0 < i < m` whose predecessor satisfies `L i ≤ L (i - 1)` in ℝ. -/
noncomputable def weightedPreLightIndices (L : ℕ → ℝ) (m : ℕ) : Finset ℕ := by
  classical exact (Finset.range m).filter (fun i ↦ 0 < i ∧ L i ≤ L (i - 1))
@[simp] lemma mem_weightedPostLightIndices {L : ℕ → ℝ} {m i : ℕ} :
    i ∈ weightedPostLightIndices L m ↔ i + 1 < m ∧ L i ≤ L (i + 1) := by
  classical simp only [weightedPostLightIndices, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
@[simp] lemma mem_weightedPreLightIndices {L : ℕ → ℝ} {m i : ℕ} :
    i ∈ weightedPreLightIndices L m ↔ i < m ∧ 0 < i ∧ L i ≤ L (i - 1) := by
  classical simp only [weightedPreLightIndices, Finset.mem_filter, Finset.mem_range]
theorem weightedPreLight_or_postLight_half (L : ℕ → ℝ) (m : ℕ) :
    m - 1 ≤ 2 * (weightedPostLightIndices L m).card ∨
      m - 1 ≤ 2 * (weightedPreLightIndices L m).card := by
  have hsub : Finset.range (m - 1) ⊆
      weightedPostLightIndices L m ∪ (weightedPreLightIndices L m).image (· - 1) := by
    intro j hj; rw [Finset.mem_range] at hj
    by_cases hle : L j ≤ L (j + 1)
    · exact Finset.mem_union_left _ (mem_weightedPostLightIndices.mpr ⟨by omega, hle⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1,
        mem_weightedPreLightIndices.mpr ⟨by omega, Nat.succ_pos j, by simpa using le_of_not_ge hle⟩,
        by omega⟩)
  have hcard : m - 1 ≤ (weightedPostLightIndices L m).card + (weightedPreLightIndices L m).card :=
    (Finset.card_range (m - 1)).symm.le.trans ((Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)))
  omega

private lemma weighted_card_fsPairs_le_four_of_contra {V : Type*} (e : Sym2 V)
    (P : ℕ → V → Prop) (S : Finset ℕ) (hP : ∀ i ∈ S, ∃ z ∈ e, P i z)
    (hcontra : ∀ {z : V} {i₁ i₂ i₃ : ℕ},
      i₁ ∈ S → i₂ ∈ S → i₃ ∈ S → i₁ < i₂ → i₂ < i₃ → P i₁ z → P i₂ z → P i₃ z → False) :
    S.card ≤ 4 := by
  classical
  have three : ∀ T : Finset ℕ, 3 ≤ T.card →
      ∃ a b c : ℕ, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ a < b ∧ b < c := fun T hT ↦ by
    have h1 : T.Nonempty := Finset.card_pos.mp (by omega)
    let a := T.min' h1; have ha := Finset.min'_mem T h1; let T1 := T.erase a
    have h2 : T1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
    let b := T1.min' h2; have hb1 := Finset.min'_mem T1 h2; have hb := Finset.erase_subset _ _ hb1
    have h3 : (T1.erase b).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha]; omega)
    let c := (T1.erase b).min' h3; have hc2 := Finset.min'_mem (T1.erase b) h3
    have hc1 := Finset.erase_subset _ _ hc2
    exact ⟨a, b, c, ha, hb, Finset.erase_subset _ _ hc1,
      lt_of_le_of_ne (Finset.min'_le T b hb) (Ne.symm (Finset.mem_erase.mp hb1).1),
      lt_of_le_of_ne (Finset.min'_le T1 c hc1) (Ne.symm (Finset.mem_erase.mp hc2).1)⟩
  by_contra hlt; change ¬ S.card ≤ 4 at hlt
  induction e using Sym2.ind with | _ u v =>
  let Su := S.filter (fun i ↦ P i u); let Sv := S.filter (fun i ↦ P i v)
  have hcard : S.card ≤ Su.card + Sv.card := (Finset.card_le_card fun i hi ↦ by
    obtain ⟨z, hz, hPz⟩ := hP i hi; rw [Sym2.mem_iff] at hz
    exact hz.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h ▸ hPz⟩))
      (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h ▸ hPz⟩))).trans
    (Finset.card_union_le Su Sv)
  have h3 : ∀ T : Finset ℕ, 3 ≤ T.card → (∃ z, ∀ x ∈ T, x ∈ S ∧ P x z) → False := by
    rintro T hT ⟨z, hz⟩
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := three T hT
    exact hcontra (hz a ha).1 (hz b hb).1 (hz c hc).1 hab hbc (hz a ha).2 (hz b hb).2 (hz c hc).2
  by_cases hSu : 3 ≤ Su.card
  · exact h3 Su hSu ⟨u, fun _ hx ↦ Finset.mem_filter.mp hx⟩
  · exact h3 Sv (by omega) ⟨v, fun _ hx ↦ Finset.mem_filter.mp hx⟩
private lemma weighted_fs_shortcut_contradiction {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {F : Finset (Sym2 V)} {s t z : V} {π : G.Walk s t}
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π) {a b : ℕ} (hab : a ≤ b)
    {e : Sym2 V} (heG : e ∈ G.edgeSet)
    (p₁ : (G.deleteEdges (F : Set (Sym2 V))).Walk (π.getVert a) z)
    (p₃ : (G.deleteEdges (F : Set (Sym2 V))).Walk (π.getVert b) z)
    (hlt : p₁.weight w + p₃.weight w + 2 * edgeWeight w hw_symm e < (walkSlice π a b).weight w) :
    False := by
  have he_nn := edgeWeight_nonneg_of_edgeSet hw_nonneg hw_symm heG
  have hs : π.getVert b = π.getVert (a + (b - a)) := congrArg π.getVert (by omega)
  let wG := walkOfDeleteEdges (F : Set (Sym2 V)) (p₁.append (p₃.reverse.copy rfl hs))
  have hwG_le := ((isWeightedReplacementPathFor_iff_forall_le _).mp
    (hrep.of_isSubwalk hw_nonneg (walkSlice_isSubwalk π a b))).2 wG (walkOfDeleteEdges_avoids _ _)
  have hwG_wt : wG.weight w = p₁.weight w + p₃.weight w := by
    simp [wG, Walk.weight_append, Walk.weight_reverse hw_symm]
  linarith
/-- **Weighted 4-FS-Pair Bound (Right, Section 5)**: Every edge `e` belongs to at most `4`
post-light weighted right FS-pairs among `walkSlice π (c i) (c (i + 1))`. -/
theorem weighted_card_right_fsPairs_le_four {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {F : Finset (Sym2 V)} {s t : V} {π : G.Walk s t}
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π)
    {m : ℕ} {c : ℕ → ℕ} (hstrict : ∀ j < m, c j < c (j + 1)) (e : Sym2 V)
    [DecidablePred fun i ↦
      IsWeightedRightFSPair G w hw_symm F (walkSlice π (c i) (c (i + 1))) e] :
    let L := fun i ↦ (walkSlice π (c i) (c (i + 1))).weight w
    ((weightedPostLightIndices L m).filter
      (fun i ↦
        IsWeightedRightFSPair G w hw_symm F (walkSlice π (c i) (c (i + 1))) e)).card ≤ 4 := by
  intro L; refine weighted_card_fsPairs_le_four_of_contra e _ _
    (fun i hi ↦ (Finset.mem_filter.mp hi).2.2.2) ?_
  rintro z i₁ _ i₃ hi₁ _ hi₃ hi₁₂ hi₂₃ ⟨p₁, hp₁⟩ _ ⟨p₃, hp₃⟩
  rw [Finset.mem_filter, mem_weightedPostLightIndices] at hi₁ hi₃
  have hc_i1_1 := hstrict (i₁ + 1) hi₁.1.1; have hc_i3 := hstrict i₃ (by omega)
  have hc_i1_i3 : c (i₁ + 2) ≤ c i₃ :=
    WalkPartition.chain_mono_le c (fun j hj ↦ (hstrict j hj).le) (by omega) (by omega)
  have hsplit : (walkSlice π (c (i₁ + 1)) (c (i₃ + 1))).weight w =
      L (i₁ + 1) + (walkSlice π (c (i₁ + 2)) (c i₃)).weight w + L i₃ := by
    dsimp only [L]; rw [weight_walkSlice_add π w hc_i1_1.le (hc_i1_i3.trans hc_i3.le),
      weight_walkSlice_add π w hc_i1_i3 hc_i3.le]; ring
  have hmid_nn := (walkSlice π (c (i₁ + 2)) (c i₃)).weight_nonneg hw_nonneg; have hpost := hi₁.1.2
  exact weighted_fs_shortcut_contradiction hw_nonneg hw_symm hrep
    (hc_i1_1.le.trans (hc_i1_i3.trans hc_i3.le)) hi₁.2.2.1
    (p₁.copy (congrArg π.getVert (Nat.add_sub_cancel' (hstrict i₁ (by omega)).le)) rfl)
    (p₃.copy (congrArg π.getVert (Nat.add_sub_cancel' hc_i3.le)) rfl)
    (by simp only [weight_copy]; linarith)
/-- **Weighted 4-FS-Pair Bound (Left, Section 5)**: Every edge `e` belongs to at most `4`
pre-light weighted left FS-pairs among `walkSlice π (c i) (c (i + 1))`. -/
theorem weighted_card_left_fsPairs_le_four {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {F : Finset (Sym2 V)} {s t : V} {π : G.Walk s t}
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π)
    {m : ℕ} {c : ℕ → ℕ} (hstrict : ∀ j < m, c j < c (j + 1)) (e : Sym2 V)
    [DecidablePred fun i ↦
      IsWeightedLeftFSPair G w hw_symm F (walkSlice π (c i) (c (i + 1))) e] :
    let L := fun i ↦ (walkSlice π (c i) (c (i + 1))).weight w
    ((weightedPreLightIndices L m).filter
      (fun i ↦
        IsWeightedLeftFSPair G w hw_symm F (walkSlice π (c i) (c (i + 1))) e)).card ≤ 4 := by
  intro L; refine weighted_card_fsPairs_le_four_of_contra e _ _
    (fun i hi ↦ (Finset.mem_filter.mp hi).2.2.2) ?_
  rintro z i₁ _ i₃ hi₁ _ hi₃ hi₁₂ hi₂₃ ⟨p₁, hp₁⟩ _ ⟨p₃, hp₃⟩
  rw [Finset.mem_filter, mem_weightedPreLightIndices] at hi₁ hi₃
  have hc_i1 := hstrict i₁ (by omega)
  have hc_mid : c (i₁ + 1) ≤ c (i₃ - 1) :=
    WalkPartition.chain_mono_le c (fun j hj ↦ (hstrict j hj).le) (by omega) (by omega)
  have hc_prev : c (i₃ - 1) < c i₃ := by
    simpa [show i₃ - 1 + 1 = i₃ by omega] using hstrict (i₃ - 1) (by omega)
  have hsplit : (walkSlice π (c i₁) (c i₃)).weight w =
      L i₁ + (walkSlice π (c (i₁ + 1)) (c (i₃ - 1))).weight w + L (i₃ - 1) := by
    have heq3 : (walkSlice π (c (i₃ - 1)) (c i₃)).weight w = L (i₃ - 1) := by
      dsimp only [L]; rw [show i₃ - 1 + 1 = i₃ by omega]
    rw [weight_walkSlice_add π w hc_i1.le (hc_mid.trans hc_prev.le),
      weight_walkSlice_add π w hc_mid hc_prev.le, heq3]; dsimp only [L]; ring
  have hmid_nn := (walkSlice π (c (i₁ + 1)) (c (i₃ - 1))).weight_nonneg hw_nonneg
  have hpre := hi₃.1.2.2
  exact weighted_fs_shortcut_contradiction hw_nonneg hw_symm hrep
    (hc_i1.le.trans (hc_mid.trans hc_prev.le)) hi₁.2.2.1 p₁ p₃ (by linarith)

private lemma weighted_total_fsPairs_le_of_four {V : Type*} (F : Finset (Sym2 V))
    (I : Finset ℕ) (P : ℕ → Sym2 V → Prop) [∀ e, DecidablePred (fun i ↦ P i e)]
    (hcard : ∀ e, (I.filter (fun i ↦ P i e)).card ≤ 4) :
    ∑ i ∈ I, (F.filter (fun e ↦ P i e)).card ≤ 4 * F.card := by
  calc ∑ i ∈ I, (F.filter (fun e ↦ P i e)).card
      = ∑ i ∈ I, ∑ e ∈ F, (if P i e then 1 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _
    _ = ∑ e ∈ F, (I.filter (fun i ↦ P i e)).card := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
    _ ≤ ∑ _ ∈ F, 4 := Finset.sum_le_sum fun e _ ↦ hcard e
    _ = 4 * F.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

theorem weighted_total_right_fsPairs_le {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {F : Finset (Sym2 V)} {s t : V} {π : G.Walk s t}
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π)
    {m : ℕ} {c : ℕ → ℕ} (hstrict : ∀ j < m, c j < c (j + 1))
    [∀ i, DecidablePred fun e ↦
      IsWeightedRightFSPair G w hw_symm F (walkSlice π (c i) (c (i + 1))) e] :
    let L := fun i ↦ (walkSlice π (c i) (c (i + 1))).weight w
    ∑ i ∈ weightedPostLightIndices L m,
      (F.filter (fun e ↦ IsWeightedRightFSPair G w hw_symm F
        (walkSlice π (c i) (c (i + 1))) e)).card ≤ 4 * F.card := by
  classical
  exact weighted_total_fsPairs_le_of_four F _ _
    (fun e ↦ weighted_card_right_fsPairs_le_four hw_nonneg hw_symm hrep hstrict e)

theorem weighted_total_left_fsPairs_le {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {F : Finset (Sym2 V)} {s t : V} {π : G.Walk s t}
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π)
    {m : ℕ} {c : ℕ → ℕ} (hstrict : ∀ j < m, c j < c (j + 1))
    [∀ i, DecidablePred fun e ↦
      IsWeightedLeftFSPair G w hw_symm F (walkSlice π (c i) (c (i + 1))) e] :
    let L := fun i ↦ (walkSlice π (c i) (c (i + 1))).weight w
    ∑ i ∈ weightedPreLightIndices L m,
      (F.filter (fun e ↦ IsWeightedLeftFSPair G w hw_symm F
        (walkSlice π (c i) (c (i + 1))) e)).card ≤ 4 * F.card := by
  classical
  exact weighted_total_fsPairs_le_of_four F _ _
    (fun e ↦ weighted_card_left_fsPairs_le_four hw_nonneg hw_symm hrep hstrict e)
end WeightedLightAndCounting
section WeightedChainAndMainTheorem
/-- **Reusable Weighted Chain Upper Bound (Section 5 & Section 6)**: For `1 ≤ k`, `π` a shortest
walk in `G \ F`, and any strict index chain `c 0 < c 1 < ... < c m` where each non-overlapping
augmented subpath `walkSlice π (c i) (c (i + 1))` (`i < m`) admits `F_i ⊆ F` of size at least
`F.card / k + 1` with injective left/right base-fault maps into `F`, we have `m ≤ 8 * k`. -/
theorem weighted_chain_upper_bound {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {F : Finset (Sym2 V)} {s t : V} {π : G.Walk s t} {k : ℕ} (hk : 1 ≤ k)
    (hrep : IsWeightedReplacementPathFor G w (F : Set (Sym2 V)) π)
    {m : ℕ} {c : ℕ → ℕ} (hstrict : ∀ j < m, c j < c (j + 1))
    (hbase : ∀ i < m,
      ∃ F_i : Finset (Sym2 V), F_i ⊆ F ∧ F.card / k + 1 ≤ F_i.card ∧
        (∃ φ_L : F_i → F, Function.Injective φ_L ∧
          ∀ e : F_i, IsWeightedLeftBaseFault G w F
            (walkSlice π (c i) (c (i + 1))) (φ_L e).1 e.1) ∧
        (∃ φ_R : F_i → F, Function.Injective φ_R ∧
          ∀ e : F_i, IsWeightedRightBaseFault G w F
            (walkSlice π (c i) (c (i + 1))) (φ_R e).1 e.1)) :
    m ≤ 8 * k := by
  classical
  let L := fun i ↦ (walkSlice π (c i) (c (i + 1))).weight w
  have hFlt : F.card < k * (F.card / k + 1) := by
    have hdiv := Nat.div_add_mod F.card k; have hmod := Nat.mod_lt F.card (by omega : 0 < k)
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hbound : ∀ (I : Finset ℕ) (Pfs : ℕ → Sym2 V → Prop),
      (∀ i ∈ I, ∃ F_i : Finset (Sym2 V), F.card / k + 1 ≤ F_i.card ∧
        ∃ φ : F_i → F, Function.Injective φ ∧ ∀ e : F_i, Pfs i (φ e).1) →
      (∑ i ∈ I, (F.filter (Pfs i)).card ≤ 4 * F.card) → I.card < 4 * k := fun I Pfs hge hle ↦ by
    have hsum_ge : I.card * (F.card / k + 1) ≤ ∑ i ∈ I, (F.filter (Pfs i)).card := by
      calc I.card * (F.card / k + 1) = ∑ _ ∈ I, (F.card / k + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ I, (F.filter (Pfs i)).card := Finset.sum_le_sum fun i hi ↦ by
          obtain ⟨F_i, hFi_card, φ, hφ_inj, hφ⟩ := hge i hi
          have hsub : F_i.attach.image (fun e ↦ (φ e).1) ⊆ F.filter (Pfs i) :=
            Finset.image_subset_iff.mpr fun e _ ↦ Finset.mem_filter.mpr ⟨(φ e).2, hφ e⟩
          have himg : (F_i.attach.image (fun e ↦ (φ e).1)).card = F_i.card :=
            (Finset.card_image_of_injective _ (fun _ _ h ↦ hφ_inj (Subtype.ext h))).trans
              Finset.card_attach
          exact hFi_card.trans (himg ▸ Finset.card_le_card hsub)
    by_contra h4k
    have hmul := Nat.mul_le_mul_right (F.card / k + 1) (by omega : 4 * k ≤ I.card)
    have hstep := Nat.mul_lt_mul_of_pos_left hFlt (by omega : 0 < 4)
    rw [← Nat.mul_assoc] at hstep; omega
  rcases weightedPreLight_or_postLight_half L m with hpost | hpre
  · have hI_lt := hbound (weightedPostLightIndices L m)
      (fun i e ↦ IsWeightedRightFSPair G w hw_symm F (walkSlice π (c i) (c (i + 1))) e)
      (fun i hi ↦ by
        rw [mem_weightedPostLightIndices] at hi
        obtain ⟨F_i, _, hFi_card, _, φ_R, hφ_inj, hφ_base⟩ := hbase i (by omega)
        exact ⟨F_i, hFi_card, φ_R, hφ_inj, fun e ↦
          isWeightedRightFSPair_of_isWeightedRightBaseFault hw_nonneg hw_symm (hφ_base e)⟩)
      (weighted_total_right_fsPairs_le hw_nonneg hw_symm hrep hstrict)
    omega
  · have hI_lt := hbound (weightedPreLightIndices L m)
      (fun i e ↦ IsWeightedLeftFSPair G w hw_symm F (walkSlice π (c i) (c (i + 1))) e)
      (fun i hi ↦ by
        rw [mem_weightedPreLightIndices] at hi
        obtain ⟨F_i, _, hFi_card, ⟨φ_L, hφ_inj, hφ_base⟩, _⟩ := hbase i hi.1
        exact ⟨F_i, hFi_card, φ_L, hφ_inj, fun e ↦
          isWeightedLeftFSPair_of_isWeightedLeftBaseFault hw_nonneg hw_symm (hφ_base e)⟩)
      (weighted_total_left_fsPairs_le hw_nonneg hw_symm hrep hstrict)
    omega
/-- **Main Weighted Result**: For any graph `G` with nonnegative
symmetric edge weights `w` and any `k ≥ 1`, every `f`-fault weighted replacement walk `π` admits
an alternating interleaved partition into at most `8 * k + 1` subpaths and `8 * k` individual edges
where every subpath is an `(f / k)`-fault weighted replacement walk in `G`. -/
theorem weighted_upper_bound_restoration {V : Type*} (G : SimpleGraph V) {w : V → V → ℝ}
    (hw_nonneg : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (hw_symm : ∀ x y, w x y = w y x)
    {f k : ℕ} (hk : 1 ≤ k) {s t : V} (π : G.Walk s t)
    (hπ : IsWeightedFaultReplacementPath G w f π) :
    ∃ ipart : InterleavedWalkPartition G π,
      ipart.numSubpaths ≤ 8 * k + 1 ∧ ipart.numSingleEdges ≤ 8 * k ∧
        ipart.AllSubpaths (fun {_ _} sub ↦ IsWeightedFaultReplacementPath G w (f / k) sub) := by
  obtain ⟨F, hF_card, hrep⟩ := hπ
  obtain ⟨m, c, hc0, hcm, hstrict, hmid, hnot, hlast⟩ := greedyChain_of_pred π
    (IsWeightedFaultReplacementPath G w (f / k))
    (isWeightedFaultReplacementPath_nil G hw_nonneg (f / k))
    (fun ha hb _ ↦ isWeightedFaultReplacementPath_copy (f / k) ha hb _)
  have hm := weighted_chain_upper_bound hw_nonneg hw_symm hk hrep hstrict fun i hi ↦ by
    obtain ⟨F_i, hFiF, hFi_rep, _, hL, hR⟩ := exists_weighted_minimal_faultSet_and_injections G w
      hw_symm F (walkSlice π (c i) (c (i + 1)))
      (hrep.of_isSubwalk hw_nonneg (walkSlice_isSubwalk π (c i) (c (i + 1))))
    have hcard_gt : f / k < F_i.card := by by_contra hle; exact hnot i hi ⟨F_i, by omega, hFi_rep⟩
    have hdiv : F.card / k ≤ f / k := Nat.div_le_div_right hF_card
    exact ⟨F_i, hFiF, by omega, hL, hR⟩
  exact ⟨InterleavedWalkPartition.ofChain π m c hc0 hcm hstrict,
    by rw [InterleavedWalkPartition.numSubpaths_ofChain]; omega,
    by rw [InterleavedWalkPartition.numSingleEdges_ofChain]; exact hm,
    InterleavedWalkPartition.allSubpaths_ofChain π m c hc0 hcm hstrict _
      (fun ha hb _ ↦ isWeightedFaultReplacementPath_copy (f / k) ha hb _) hmid hlast⟩
/-- **Main Weighted Result for Positive Edge Weights**: Specialization
of `weighted_upper_bound_restoration` to `G.IsPosEdgeWeight w`. -/
theorem weighted_upper_bound_restoration_pos {V : Type*} (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {f k : ℕ} (hk : 1 ≤ k) {s t : V} (π : G.Walk s t)
    (hπ : IsWeightedFaultReplacementPath G w f π) :
    ∃ ipart : InterleavedWalkPartition G π,
      ipart.numSubpaths ≤ 8 * k + 1 ∧ ipart.numSingleEdges ≤ 8 * k ∧
        ipart.AllSubpaths (fun {_ _} sub ↦ IsWeightedFaultReplacementPath G w (f / k) sub) :=
  weighted_upper_bound_restoration G (fun _ _ h ↦ hw.nonneg h) hw.symm hk π hπ
end WeightedChainAndMainTheorem
end
end Papers.arxiv_2309_07964
