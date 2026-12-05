module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.LowDegreeSolverAux
public import Papers.arxiv_2311_17010.PolyTimeLocalSolver
public import Papers.arxiv_2311_17010.PolyTimeReductionEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Papers.arxiv_2311_17010.Obstructions


/-!
# Exact Correspondence for Table-Level Small Chain-Component Solver

Proves exact correspondence between the table-level degree, cost, bitmask, and small-component
local solver (`optLocalCoverSmallTable` in `PolyTimeLocalSmall.lean`) and the graph-level
specification (`IsLocalCompCover`, `coverCost` in `LocalComponentSolver.lean`).

## Main results

* `Papers.arxiv_2311_17010.tabDeg_eq`: `tabDeg adj v.1 = (tableSimpleGraph adj).degree v`.
* `Papers.arxiv_2311_17010.edgeInListBool_iff`: undirected edge membership equivalence.
* `Papers.arxiv_2311_17010.coverListCostTable_eq`: `coverListCostTable` agrees with `coverCost`.
* `Papers.arxiv_2311_17010.optLocalCoverSmallTable_spec`: exact feasibility, optimality, and
  cost correspondence on components with at most `8` vertices.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Degree, Edge-List Membership, and Cost Correspondences -/

/-- `tabDeg adj v.1` equals the vertex degree of `v` in `tableSimpleGraph adj`. -/
theorem tabDeg_eq (adj : List (List Bool)) (v : Fin adj.length) :
    tabDeg adj v.1 = (tableSimpleGraph adj).degree v := by
  simp only [tabDeg_apply]
  have hfr : (List.finRange adj.length).map Fin.val = List.range adj.length :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← hfr, List.filter_map, List.length_map]
  have hnd : ((List.finRange adj.length).filter (cAdj adj v.1 ∘ Fin.val)).Nodup :=
    (List.nodup_finRange adj.length).filter _
  rw [← List.toFinset_card_of_nodup hnd, SimpleGraph.degree]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Function.comp_apply, SimpleGraph.mem_neighborFinset]
  exact cAdj_iff adj v w

/-- `edgeInListBool E a b` tests undirected edge membership in `edgeListToSym2Finset n E`. -/
theorem edgeInListBool_iff {n : ℕ} (E : List (ℕ × ℕ))
    (hdom : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (a b : Fin n) :
    edgeInListBool E a.1 b.1 = true ↔ s(a, b) ∈ edgeListToSym2Finset n E := by
  simp only [edgeInListBool_apply, edgeListToSym2Finset_eq, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hp⟩
    have hd := hdom e he
    refine ⟨e, he, ?_⟩
    simp only [hd.1, hd.2, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff, Fin.ext_iff]
    exact hp
  · rintro ⟨e, he, hs⟩
    have hd := hdom e he
    simp only [hd.1, hd.2, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff, Fin.ext_iff] at hs
    exact ⟨e, he, hs⟩

/-- `coverListCostTable` equals `coverCost` on undirected-duplicate-free edge lists inside `Fin n`.
-/
theorem coverListCostTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (E : List (ℕ × ℕ)) (hdom : ∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length)
    (hnd : (E.map fun e => s(e.1, e.2)).Nodup) :
    coverListCostTable cost E =
      coverCost (tableObstructionInst adj links cost hd hno5)
        (edgeListToSym2Finset adj.length E) := by
  induction E with
  | nil => simp [coverListCostTable_apply, coverCost_eq_sum, edgeListToSym2Finset_eq]
  | cons e rest ih =>
    have he := hdom e List.mem_cons_self
    have hrest : ∀ f ∈ rest, f.1 < adj.length ∧ f.2 < adj.length := fun f hf =>
      hdom f (List.mem_cons_of_mem e hf)
    obtain ⟨hnotmem, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hcons : edgeListToSym2Finset adj.length (e :: rest) =
        insert s(⟨e.1, he.1⟩, ⟨e.2, he.2⟩) (edgeListToSym2Finset adj.length rest) := by
      simp [edgeListToSym2Finset_eq, he.1, he.2]
    have hnot : s(⟨e.1, he.1⟩, ⟨e.2, he.2⟩) ∉ edgeListToSym2Finset adj.length rest := by
      intro hm
      simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hm
      obtain ⟨f, hf, hsf⟩ := hm
      have hfd := hrest f hf
      simp only [hfd.1, hfd.2, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff,
        Fin.ext_iff] at hsf
      refine hnotmem (List.mem_map.mpr ⟨f, hf, ?_⟩)
      rw [Sym2.eq_iff]; exact hsf
    simp only [coverListCostTable_apply] at ih ⊢; rw [coverCost_eq_sum] at ih ⊢
    rw [List.map_cons, List.sum_cons, hcons, Finset.sum_insert hnot]
    rw [tableObstructionInst_cost_mk, ih hrest hnd_rest]

/-! ### Bitmask Subsets (`subOfMask12`, `subOfMask4`) -/

/-- Extracting the `i`-th bit of a sum of distinct powers of two recovers membership in `S`. -/
theorem bit_div_pow_two_sum (S : Finset ℕ) (i : ℕ) :
    ((∑ j ∈ S, 2 ^ j) / 2 ^ i) % 2 = if i ∈ S then 1 else 0 := by
  set lo := S.filter fun j => j < i
  set hiS := S.filter fun j => i < j
  have hsum_lo : ∑ j ∈ lo, 2 ^ j < 2 ^ i := by
    have hsub : lo ⊆ Finset.range i := fun j hj =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hle : ∑ j ∈ lo, 2 ^ j ≤ ∑ j ∈ Finset.range i, 2 ^ j :=
      Finset.sum_le_sum_of_subset hsub
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have := hgeom i; omega
  have hhi_dvd : 2 ^ (i + 1) ∣ ∑ j ∈ hiS, 2 ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hij : i + 1 ≤ j := (Finset.mem_filter.mp hj).2
    exact Nat.pow_dvd_pow 2 hij
  obtain ⟨q, hq⟩ := hhi_dvd
  have hpart : ∀ x ∈ S, x < i ∨ x = i ∨ i < x := fun x _ => lt_trichotomy x i
  have hdisj1 : Disjoint lo hiS := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  by_cases hiS_mem : i ∈ S
  · have hEq : S = insert i (lo ∪ hiS) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, lo, hiS, Finset.mem_filter]
      constructor
      · intro hx; rcases hpart x hx with h | rfl | h
        · exact Or.inr (Or.inl ⟨hx, h⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hx, h⟩)
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
    have hnot : i ∉ lo ∪ hiS := by simp [lo, hiS]
    conv_lhs =>
      rw [hEq, Finset.sum_insert hnot, Finset.sum_union hdisj1, hq, pow_succ,
        show 2 ^ i + (∑ j ∈ lo, 2 ^ j + 2 ^ i * 2 * q) =
          ∑ j ∈ lo, 2 ^ j + 2 ^ i * (1 + 2 * q) by ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hsum_lo, zero_add]
    simp only [hiS_mem, ↓reduceIte]; omega
  · have hEq : S = lo ∪ hiS := by
      ext x; simp only [Finset.mem_union, lo, hiS, Finset.mem_filter]
      constructor
      · intro hx; rcases hpart x hx with h | rfl | h
        · exact Or.inl ⟨hx, h⟩
        · exact absurd hx hiS_mem
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
    conv_lhs =>
      rw [hEq, Finset.sum_union hdisj1, hq, pow_succ,
        show ∑ j ∈ lo, 2 ^ j + 2 ^ i * 2 * q = ∑ j ∈ lo, 2 ^ j + 2 ^ i * (2 * q) by ring,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hsum_lo, zero_add]
    simp only [hiS_mem, ↓reduceIte]; omega

/-- The sum of `2 ^ j` over any subset `S` of `{0, ..., k - 1}` is strictly less than `2 ^ k`. -/
theorem sum_pow_two_lt (k : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, j < k) :
    ∑ j ∈ S, 2 ^ j < 2 ^ k := by
  have hsub : S ⊆ Finset.range k := fun j hj => Finset.mem_range.mpr (hS j hj)
  have hle : ∑ j ∈ S, 2 ^ j ≤ ∑ j ∈ Finset.range k, 2 ^ j := Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have := hgeom k; omega

private lemma bitPairs12_mem_iff (p : ℕ × ℕ) :
    p ∈ bitPairs12 ↔ p.1 < 12 ∧ p.2 = 2 ^ p.1 := by
  rcases p with ⟨i, w⟩
  constructor
  · intro h; simp only [bitPairs12_apply, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rintro ⟨hi, hw⟩; dsimp only at hi hw; subst hw; interval_cases i <;> decide

/-- Membership characterization of the `4`-bit lookup table `bitPairs4`. -/
theorem bitPairs4_mem_iff (p : ℕ × ℕ) :
    p ∈ bitPairs4 ↔ p.1 < 4 ∧ p.2 = 2 ^ p.1 := by
  rcases p with ⟨i, w⟩
  constructor
  · intro h; simp only [bitPairs4_apply, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rintro ⟨hi, hw⟩; dsimp only at hi hw; subst hw; interval_cases i <;> decide

private lemma subOfMask12_sublist (L : List (ℕ × ℕ)) (mask : ℕ) :
    ∀ e ∈ subOfMask12 L mask, e ∈ L := by
  intro e he
  simp only [subOfMask12_apply, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at he
  obtain ⟨ip, ⟨_, hlt, _⟩, rfl⟩ := he
  rw [getD_eq_getElem_of_lt _ _ _ hlt]
  exact List.getElem_mem hlt

private lemma subOfMask12_nodup_sym2 (L : List (ℕ × ℕ)) (hnd : (L.map fun e => s(e.1, e.2)).Nodup)
    (mask : ℕ) : ((subOfMask12 L mask).map fun e => s(e.1, e.2)).Nodup := by
  simp only [subOfMask12_apply]
  rw [List.map_map]
  have hbp_nd : bitPairs12.Nodup := by decide
  have hfil_nd : (bitPairs12.filter fun ip =>
      decide (ip.1 < L.length) && ((mask / ip.2) % 2 == 1)).Nodup := hbp_nd.filter _
  refine List.Nodup.map_on ?_ hfil_nd
  intro p hp q hq hEq
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  simp only [Function.comp_apply, getD_eq_getElem_of_lt _ _ _ hp.2.1,
    getD_eq_getElem_of_lt _ _ _ hq.2.1] at hEq
  have hidx : p.1 = q.1 := by
    have h' : (L.map fun e => s(e.1, e.2))[p.1]'(by simpa using hp.2.1) =
        (L.map fun e => s(e.1, e.2))[q.1]'(by simpa using hq.2.1) := by
      simpa using hEq
    exact (List.Nodup.getElem_inj_iff hnd).mp h'
  have hp2 := ((bitPairs12_mem_iff p).mp hp.1).2
  have hq2 := ((bitPairs12_mem_iff q).mp hq.1).2
  exact Prod.ext hidx (by rw [hp2, hq2, hidx])

/-- Every edge selected by `subOfMask4 L mask` belongs to `L`. -/
theorem subOfMask4_mem_subset (L : List (ℕ × ℕ)) (mask : ℕ) :
    ∀ e ∈ subOfMask4 L mask, e ∈ L := by
  intro e he
  simp only [subOfMask4_apply, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at he
  obtain ⟨ip, ⟨_, hlt, _⟩, rfl⟩ := he
  rw [getD_eq_getElem_of_lt _ _ _ hlt]
  exact List.getElem_mem hlt

/-- `subOfMask4` preserves absence of undirected duplicate edges. -/
theorem subOfMask4_nodup_sym2 (L : List (ℕ × ℕ)) (hnd : (L.map fun e => s(e.1, e.2)).Nodup)
    (mask : ℕ) : ((subOfMask4 L mask).map fun e => s(e.1, e.2)).Nodup := by
  simp only [subOfMask4_apply]
  rw [List.map_map]
  have hbp_nd : bitPairs4.Nodup := by decide
  have hfil_nd : (bitPairs4.filter fun ip =>
      decide (ip.1 < L.length) && ((mask / ip.2) % 2 == 1)).Nodup := hbp_nd.filter _
  refine List.Nodup.map_on ?_ hfil_nd
  intro p hp q hq hEq
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  simp only [Function.comp_apply, getD_eq_getElem_of_lt _ _ _ hp.2.1,
    getD_eq_getElem_of_lt _ _ _ hq.2.1] at hEq
  have hidx : p.1 = q.1 := by
    have h' : (L.map fun e => s(e.1, e.2))[p.1]'(by simpa using hp.2.1) =
        (L.map fun e => s(e.1, e.2))[q.1]'(by simpa using hq.2.1) := by
      simpa using hEq
    exact (List.Nodup.getElem_inj_iff hnd).mp h'
  have hp2 := ((bitPairs4_mem_iff p).mp hp.1).2
  have hq2 := ((bitPairs4_mem_iff q).mp hq.1).2
  exact Prod.ext hidx (by rw [hp2, hq2, hidx])

/-! ### Exact Correspondence for `optLocalCoverSmallTable` -/

private lemma internalLinks_card_le_twelve (inst : ObstructionCoverInstance 4)
    {c : ChainComponent (Fin inst.n)} (hcard : c.verts.card ≤ 8) :
    (internalLinks inst c).card ≤ 12 := by
  classical
  have hord : ∀ e ∈ internalLinks inst c, ∃ u ∈ c.verts, ∃ v ∈ c.verts,
      u.1 < v.1 ∧ inst.graph.Adj u v ∧ e = s(u, v) := by
    intro e he
    have hlink := (Finset.mem_filter.mp he).1
    have hverts := (Finset.mem_filter.mp he).2
    have hadj := inst.links_subset_edges e hlink
    revert hverts hadj
    refine Sym2.ind (fun x y hverts hadj => ?_) e
    have hne : x.1 ≠ y.1 := Fin.val_ne_of_ne (inst.graph.ne_of_adj hadj)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, hverts x (by simp), y, hverts y (by simp), h, hadj, rfl⟩
    · exact ⟨y, hverts y (by simp), x, hverts x (by simp), h, hadj.symm, Sym2.eq_swap⟩
  let P := (c.verts ×ˢ c.verts).filter fun p => inst.graph.Adj p.1 p.2
  let P_lt := P.filter fun p => p.1.1 < p.2.1
  let P_gt := P.filter fun p => p.2.1 < p.1.1
  have hcard_le : (internalLinks inst c).card ≤ P_lt.card := by
    have himg : internalLinks inst c ⊆ P_lt.image fun p => s(p.1, p.2) := by
      intro e he
      obtain ⟨u, hu, v, hv, hlt, hadj, rfl⟩ := hord e he
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj⟩, hlt⟩, rfl⟩
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  have hgt_eq : P_gt.card = P_lt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.symm⟩, h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
    · intro ⟨a, b⟩ h
      simp only [P_lt, P, Finset.mem_filter, Finset.mem_product] at h
      exact ⟨(b, a), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.1.2, h.1.1.1⟩, h.1.2.symm⟩, h.2⟩, rfl⟩
  have hdisj : Disjoint P_lt P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have htwo : 2 * P_lt.card ≤ P.card := by
    have hsub : P_lt ∪ P_gt ⊆ P := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hgt_eq] at hle; omega
  have hP_le : P.card ≤ 3 * c.verts.card := by
    have hbi : P = c.verts.biUnion fun u =>
        ((inst.graph.neighborFinset u).filter fun v => v ∈ c.verts).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨u, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hu, hv⟩, hadj⟩; exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl⟩
      · rintro ⟨u', hu', v', ⟨hadj, hv'⟩, hEq⟩
        cases hEq; exact ⟨⟨hu', hv'⟩, hadj⟩
    rw [hbi]
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ u ∈ c.verts,
        (((inst.graph.neighborFinset u).filter fun v => v ∈ c.verts).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩).card ≤ 3 := fun u _ => by
      rw [Finset.card_map]
      exact (Finset.card_filter_le _ _).trans (inst.degree_le_three u)
    calc ∑ u ∈ c.verts, _ ≤ ∑ _u ∈ c.verts, 3 := Finset.sum_le_sum hterm
      _ = 3 * c.verts.card := by simp [Nat.mul_comm]
  omega

private lemma isLocalCompCoverTable_iff (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (tc : TabComp) (htc_lt : ∀ x ∈ tabCompVerts tc, x < adj.length)
    (htc_mem : ∀ x : Fin adj.length, x.1 ∈ tabCompVerts tc ↔
      x ∈ (tabCompToChain adj.length tc).verts)
    (S : Finset (Fin adj.length)) (SL : List ℕ) (hSL : ∀ x : Fin adj.length, x.1 ∈ SL ↔ x ∈ S)
    (E : List (ℕ × ℕ)) (hdom : ∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length) :
    isLocalCompCoverTable adj links tc SL E = true ↔
      IsLocalCompCover (tableObstructionInst adj links cost hd hno5)
        (tabCompToChain adj.length tc) S (edgeListToSym2Finset adj.length E) := by
  set inst := tableObstructionInst adj links cost hd hno5
  set c := tabCompToChain adj.length tc
  set F := edgeListToSym2Finset adj.length E
  simp only [isLocalCompCoverTable_apply, isLocalCompCover_iff]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  simp only [List.all_eq_true]
  have hpart1 : (∀ e ∈ E, ((tabLink adj links e.1 e.2 && (tabCompVerts tc).contains e.1) &&
      (tabCompVerts tc).contains e.2) = true) ↔ F ⊆ internalLinks inst c := by
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro h e he
      simp only [F, edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at he
      obtain ⟨p, hp, hsp⟩ := he
      have hd' := hdom p hp
      simp only [hd'.1, hd'.2, and_self, ↓reduceDIte, Option.some.injEq] at hsp
      subst hsp
      obtain ⟨⟨hl, hv1⟩, hv2⟩ := h p hp
      refine Finset.mem_filter.mpr ⟨(mem_tableObstructionInst_links_iff adj links cost hd hno5
        ⟨p.1, hd'.1⟩ ⟨p.2, hd'.2⟩).mpr hl, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact (htc_mem ⟨p.1, hd'.1⟩).mp hv1
      · exact (htc_mem ⟨p.2, hd'.2⟩).mp hv2
    · intro h p hp
      have hd' := hdom p hp
      have hmemF : s(⟨p.1, hd'.1⟩, ⟨p.2, hd'.2⟩) ∈ F := by
        simp only [F, edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
        exact ⟨p, hp, by simp [hd'.1, hd'.2]⟩
      have hint := h hmemF
      obtain ⟨hlink, hverts⟩ := Finset.mem_filter.mp hint
      exact ⟨⟨(mem_tableObstructionInst_links_iff adj links cost hd hno5 _ _).mp hlink,
        (htc_mem ⟨p.1, hd'.1⟩).mpr (hverts _ (by simp))⟩,
        (htc_mem ⟨p.2, hd'.2⟩).mpr (hverts _ (by simp))⟩
  have hpart2 : (∀ v ∈ tabCompVerts tc,
      (if (tabDeg adj v == 3) && !SL.contains v then E.any fun e => e.1 == v || e.2 == v
        else true) = true) ↔
      (∀ v ∈ c.verts, inst.graph.degree v = 3 → v ∉ S → ∃ e ∈ F, v ∈ e) := by
    constructor
    · intro h v hv hdeg hnotS
      have hvm := (htc_mem v).mpr hv
      have hcond : ((tabDeg adj v.1 == 3) && !SL.contains v.1) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not, tabDeg_eq adj v, hSL v]
        exact ⟨hdeg, hnotS⟩
      have hres := h v.1 hvm
      simp only [hcond, ↓reduceIte] at hres
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hres
      have hd' := hdom p hp
      refine ⟨s(⟨p.1, hd'.1⟩, ⟨p.2, hd'.2⟩), ?_, ?_⟩
      · simp only [F, edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap]
        exact ⟨p, hp, by simp [hd'.1, hd'.2]⟩
      · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hpe
        rw [Sym2.mem_iff]
        rcases hpe with h1 | h2
        · exact Or.inl (Fin.ext h1.symm)
        · exact Or.inr (Fin.ext h2.symm)
    · intro h v hv
      have hvlt := htc_lt v hv
      by_cases hcond : ((tabDeg adj v == 3) && !SL.contains v) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hcond
        have hdeg : inst.graph.degree ⟨v, hvlt⟩ = 3 := by
          rw [← tabDeg_eq adj ⟨v, hvlt⟩]; exact hcond.1
        have hnotS : (⟨v, hvlt⟩ : Fin adj.length) ∉ S := fun hm => hcond.2 ((hSL _).mpr hm)
        obtain ⟨e, heF, hve⟩ := h ⟨v, hvlt⟩ ((htc_mem ⟨v, hvlt⟩).mp hv) hdeg hnotS
        simp only [F, edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at heF
        obtain ⟨p, hp, hsp⟩ := heF
        have hd' := hdom p hp
        simp only [hd'.1, hd'.2, and_self, ↓reduceDIte, Option.some.injEq] at hsp
        subst hsp
        refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
        rcases Sym2.mem_iff.mp hve with h1 | h2
        · exact Or.inl (congrArg Fin.val h1).symm
        · exact Or.inr (congrArg Fin.val h2).symm
      · have hf := Bool.eq_false_iff.mpr hcond
        rw [hf]; rfl
  have hpart3 : (∀ a ∈ tabCompVerts tc, ∀ b ∈ tabCompVerts tc, ∀ c' ∈ tabCompVerts tc,
      ∀ d ∈ tabCompVerts tc,
      (if decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
          decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
          cAdj adj a b && cAdj adj b c' && cAdj adj c' d && cAdj adj d a then
        edgeInListBool E a b || edgeInListBool E b c' ||
          edgeInListBool E c' d || edgeInListBool E d a
      else true) = true) ↔
      (∀ a b c' d : Fin adj.length, IsSquare inst.graph a b c' d →
        a ∈ c.verts → b ∈ c.verts → c' ∈ c.verts → d ∈ c.verts →
        s(a, b) ∈ F ∨ s(b, c') ∈ F ∨ s(c', d) ∈ F ∨ s(d, a) ∈ F) := by
    have hsq_bool : ∀ a b c' d : Fin adj.length,
        (decide (a.1 ≠ b.1) && decide (a.1 ≠ c'.1) && decide (a.1 ≠ d.1) &&
         decide (b.1 ≠ c'.1) && decide (b.1 ≠ d.1) && decide (c'.1 ≠ d.1) &&
         cAdj adj a.1 b.1 && cAdj adj b.1 c'.1 && cAdj adj c'.1 d.1 && cAdj adj d.1 a.1) = true ↔
        IsSquare inst.graph a b c' d := fun a b c' d => by
      simp only [isSquare_iff, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, Bool.and_eq_true, decide_eq_true_eq,
        cAdj_iff, ne_eq, Fin.ext_iff]
      tauto
    constructor
    · intro h a b c' d hsq ha hb hc' hd'
      have hres := h a.1 ((htc_mem a).mpr ha) b.1 ((htc_mem b).mpr hb)
        c'.1 ((htc_mem c').mpr hc') d.1 ((htc_mem d).mpr hd')
      simp only [(hsq_bool a b c' d).mpr hsq, ↓reduceIte] at hres
      simp only [Bool.or_eq_true, edgeInListBool_iff E hdom] at hres
      rcases hres with ((h' | h') | h') | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
    · intro h a ha b hb c' hc' d hd'
      have ha' := htc_lt a ha; have hb' := htc_lt b hb
      have hc'' := htc_lt c' hc'; have hd'' := htc_lt d hd'
      by_cases hcond : (decide (a ≠ b) && decide (a ≠ c') && decide (a ≠ d) &&
          decide (b ≠ c') && decide (b ≠ d) && decide (c' ≠ d) &&
          cAdj adj a b && cAdj adj b c' && cAdj adj c' d && cAdj adj d a) = true
      · simp only [hcond, ↓reduceIte]
        have hsq := (hsq_bool ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c', hc''⟩ ⟨d, hd''⟩).mp hcond
        have hcov := h ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c', hc''⟩ ⟨d, hd''⟩ hsq
          ((htc_mem _).mp ha) ((htc_mem _).mp hb) ((htc_mem _).mp hc') ((htc_mem _).mp hd')
        simp only [Bool.or_eq_true]
        have hab := edgeInListBool_iff E hdom ⟨a, ha'⟩ ⟨b, hb'⟩
        have hbc := edgeInListBool_iff E hdom ⟨b, hb'⟩ ⟨c', hc''⟩
        have hcd := edgeInListBool_iff E hdom ⟨c', hc''⟩ ⟨d, hd''⟩
        have hda := edgeInListBool_iff E hdom ⟨d, hd''⟩ ⟨a, ha'⟩
        rcases hcov with h' | h' | h' | h'
        · exact Or.inl (Or.inl (Or.inl (hab.mpr h')))
        · exact Or.inl (Or.inl (Or.inr (hbc.mpr h')))
        · exact Or.inl (Or.inr (hcd.mpr h'))
        · exact Or.inr (hda.mpr h')
      · have hf := Bool.eq_false_iff.mpr hcond
        rw [hf]; rfl
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨hpart1.mp h1, hpart2.mp h2, hpart3.mp h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨hpart1.mpr h1, hpart2.mpr h2⟩, hpart3.mpr h3⟩⟩

/-- Exact feasibility, optimality, and cost specification of `optLocalCoverSmallTable` on
components with at most `8` vertices. -/
theorem optLocalCoverSmallTable_spec (adj links : List (List Bool)) (cost : List (List ℕ))
    (hd : 4 ≤ adj.length)
    (hno5 : ∀ A B : Finset (Fin adj.length), ¬ IsObstruction (tableSimpleGraph adj) 5 A B)
    (tc : TabComp) (htc_lt : ∀ x ∈ tabCompVerts tc, x < adj.length)
    (htc_mem : ∀ x : Fin adj.length, x.1 ∈ tabCompVerts tc ↔
      x ∈ (tabCompToChain adj.length tc).verts)
    (hcard : (tabCompToChain adj.length tc).verts.card ≤ 8)
    (S : Finset (Fin adj.length)) (SL : List ℕ) (hSL : ∀ x : Fin adj.length, x.1 ∈ SL ↔ x ∈ S) :
    let inst := tableObstructionInst adj links cost hd hno5
    let c := tabCompToChain adj.length tc
    (optLocalCoverSmallTable adj links cost tc SL = none ↔ ¬ ∃ F, IsLocalCompCover inst c S F) ∧
    ∀ E, optLocalCoverSmallTable adj links cost tc SL = some E →
      (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
      (E.map fun e => s(e.1, e.2)).Nodup ∧
      coverListCostTable cost E = coverCost inst (edgeListToSym2Finset adj.length E) ∧
      IsLocalCompCover inst c S (edgeListToSym2Finset adj.length E) ∧
      ∀ F', IsLocalCompCover inst c S F' →
        coverCost inst (edgeListToSym2Finset adj.length E) ≤ coverCost inst F' := by
  set inst := tableObstructionInst adj links cost hd hno5
  set c := tabCompToChain adj.length tc
  set L := internalLinksTable adj links tc
  have hL_dom : ∀ e ∈ L, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 < e.2 := by
    intro ⟨u, v⟩ h
    simp only [L, internalLinksTable_apply, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, hx, y, ⟨hy, ⟨⟨hxy, _⟩, _⟩, _⟩, hEq⟩ := h; cases hEq; exact ⟨hx, hy, hxy⟩
  have hL_nd : (L.map fun e => s(e.1, e.2)).Nodup := by
    have hLnd : L.Nodup := by
      unfold L; simp only [internalLinksTable_apply]
      refine List.nodup_flatMap.mpr ⟨fun u _ =>
        (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
        List.nodup_range.imp_of_mem fun {u v} _ _ huv =>
          List.disjoint_left.mpr fun p h1 h2 => ?_⟩
      obtain ⟨_, _, hp1⟩ := List.mem_map.mp h1; obtain ⟨_, _, hp2⟩ := List.mem_map.mp h2
      exact huv (congrArg Prod.fst (hp1.trans hp2.symm))
    refine List.Nodup.map_on (fun p hp q hq hEq => ?_) hLnd
    have hp' := hL_dom p hp; have hq' := hL_dom q hq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega
  have hL_set : edgeListToSym2Finset adj.length L = internalLinks inst c := by
    ext s; refine Sym2.ind (fun u v => ?_) s
    simp only [edgeListToSym2Finset_eq, L, internalLinksTable_apply, List.mem_toFinset,
      List.mem_filterMap,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
      List.contains_eq_mem, decide_eq_true_eq, internalLinks_eq, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨x, hx, y, ⟨hy, ⟨⟨_, hl⟩, hxv⟩, hyv⟩, rfl⟩, hs⟩
      simp only [hx, hy, and_self, ↓reduceDIte, Option.some.injEq] at hs
      rw [← hs]
      refine ⟨(mem_tableObstructionInst_links_iff adj links cost hd hno5 ⟨x, hx⟩ ⟨y, hy⟩).mpr hl,
        fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact (htc_mem ⟨x, hx⟩).mp hxv
      · exact (htc_mem ⟨y, hy⟩).mp hyv
    · rintro ⟨hlink, hverts⟩
      have hadj := inst.links_subset_edges _ hlink
      have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne (inst.graph.ne_of_adj hadj)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u.1, v.1), ⟨u.1, u.2, v.1, ⟨v.2, ⟨⟨hlt,
            (mem_tableObstructionInst_links_iff adj links cost hd hno5 u v).mp hlink⟩,
            (htc_mem u).mpr (hverts u (by simp))⟩, (htc_mem v).mpr (hverts v (by simp))⟩, rfl⟩,
          by simp [u.2, v.2]⟩
      · refine ⟨(v.1, u.1), ⟨v.1, v.2, u.1, ⟨u.2, ⟨⟨hgt,
            (mem_tableObstructionInst_links_iff adj links cost hd hno5 v u).mp
              (by rwa [Sym2.eq_swap])⟩,
            (htc_mem v).mpr (hverts v (by simp))⟩, (htc_mem u).mpr (hverts u (by simp))⟩, rfl⟩, ?_⟩
        rw [dite_eq_left ⟨v.2, u.2⟩]; exact congrArg some Sym2.eq_swap
  have hL_len : L.length ≤ 12 := by
    have hcard_eq : (edgeListToSym2Finset adj.length L).card = L.length := by
      have hmap : L.filterMap (fun e =>
          if h : e.1 < adj.length ∧ e.2 < adj.length then
            some s((⟨e.1, h.1⟩ : Fin adj.length), (⟨e.2, h.2⟩ : Fin adj.length))
          else none) =
          L.attach.map fun ⟨e, he⟩ =>
            s((⟨e.1, (hL_dom e he).1⟩ : Fin adj.length),
              (⟨e.2, (hL_dom e he).2.1⟩ : Fin adj.length)) := by
        have haux : ∀ (M : List (ℕ × ℕ)) (hM : ∀ e ∈ M, e.1 < adj.length ∧ e.2 < adj.length),
            M.filterMap (fun e =>
              if h : e.1 < adj.length ∧ e.2 < adj.length then
                some s((⟨e.1, h.1⟩ : Fin adj.length), (⟨e.2, h.2⟩ : Fin adj.length))
              else none) =
            M.attach.map fun ⟨e, he⟩ =>
              s((⟨e.1, (hM e he).1⟩ : Fin adj.length),
                (⟨e.2, (hM e he).2⟩ : Fin adj.length)) := by
          intro M; induction M with
          | nil => intro _; rfl
          | cons a r ih =>
            intro hM; have ha := hM a List.mem_cons_self
            simp only [List.filterMap_cons, ha.1, ha.2, and_self, ↓reduceDIte, List.attach_cons,
              List.map_cons, List.map_map]
            congr 1; exact ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
        exact haux L fun e he => ⟨(hL_dom e he).1, (hL_dom e he).2.1⟩
      have hnd_fm : (L.filterMap fun e =>
          if h : e.1 < adj.length ∧ e.2 < adj.length then
            some s((⟨e.1, h.1⟩ : Fin adj.length), (⟨e.2, h.2⟩ : Fin adj.length))
          else none).Nodup := by
        rw [hmap]
        have h2 : (L.attach.map fun ⟨e, he⟩ => s(⟨e.1, (hL_dom e he).1⟩, ⟨e.2,
          (hL_dom e he).2.1⟩)).map
            (Sym2.map Fin.val) = L.map fun e => s(e.1, e.2) := by
          rw [List.map_map]
          exact List.attach_map_val (l := L) (f := fun e => s(e.1, e.2))
        exact List.Nodup.of_map (Sym2.map Fin.val) (by rw [h2]; exact hL_nd)
      rw [edgeListToSym2Finset_eq, List.toFinset_card_of_nodup hnd_fm, hmap, List.length_map,
        List.length_attach]
    rw [← hcard_eq, hL_set]
    exact internalLinks_card_le_twelve inst hcard
  have hex_mask : ∀ F' : Finset (Sym2 (Fin adj.length)), F' ⊆ internalLinks inst c →
      ∃ mask < 4096, edgeListToSym2Finset adj.length (subOfMask12 L mask) = F' := by
    intro F' hF'
    let I : Finset ℕ := (Finset.range L.length).filter fun i =>
      let e := L.getD i (0, 0)
      if h : e.1 < adj.length ∧ e.2 < adj.length then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) ∈ F' else False
    have hI_lt : ∀ j ∈ I, j < 12 := fun j hj => by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
    refine ⟨∑ j ∈ I, 2 ^ j, sum_pow_two_lt 12 I hI_lt, ?_⟩
    ext s; refine Sym2.ind (fun u v => ?_) s
    simp only [edgeListToSym2Finset_eq, subOfMask12_apply, List.mem_toFinset, List.mem_filterMap,
      List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨e, ⟨ip, ⟨hip, hlt, hbit⟩, rfl⟩, hs⟩
      obtain ⟨_, hip2⟩ := (bitPairs12_mem_iff ip).mp hip
      rw [hip2, bit_div_pow_two_sum I ip.1] at hbit
      have hip_mem : ip.1 ∈ I := by by_contra h; simp [h] at hbit
      have hcond := (Finset.mem_filter.mp hip_mem).2
      rw [getD_eq_getElem_of_lt _ _ _ hlt] at hs hcond
      have hdm := hL_dom L[ip.1] (List.getElem_mem hlt)
      simp only [hdm.1, hdm.2.1, and_self, ↓reduceDIte, Option.some.injEq] at hs hcond
      rwa [← hs]
    · intro hsuv
      have hmemL : s(u, v) ∈ edgeListToSym2Finset adj.length L := by rw [hL_set]; exact hF' hsuv
      simp only [edgeListToSym2Finset_eq, List.mem_toFinset, List.mem_filterMap] at hmemL
      obtain ⟨e, heL, hse⟩ := hmemL
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heL
      have hdm := hL_dom L[i] heL
      have hi12 : i < 12 := by omega
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by
        rw [getD_eq_getElem_of_lt _ _ _ hi]
        simp only [hdm.1, hdm.2.1, and_self, ↓reduceDIte, Option.some.injEq] at hse ⊢
        rwa [hse]⟩
      refine ⟨L.getD i (0, 0), ⟨(i, 2 ^ i), ⟨(bitPairs12_mem_iff (i, 2 ^ i)).mpr ⟨hi12, rfl⟩,
        hi, by rw [bit_div_pow_two_sum I i]; simp [hiI]⟩, rfl⟩, ?_⟩
      rw [getD_eq_getElem_of_lt _ _ _ hi]; exact hse
  let Good (E : List (ℕ × ℕ)) : Prop :=
    (∀ e ∈ E, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2) ∧
    (E.map fun e => s(e.1, e.2)).Nodup ∧
    IsLocalCompCover inst c S (edgeListToSym2Finset adj.length E)
  let step := fun (acc : Option (List (ℕ × ℕ))) (mask : ℕ) =>
    let F := subOfMask12 L mask
    if isLocalCompCoverTable adj links tc SL F then betterOptCoverTable cost acc (some F) else acc
  have hfold : ∀ (ms : List ℕ) (init : Option (List (ℕ × ℕ))),
      (∀ E, init = some E → Good E) →
      let res := ms.foldl step init
      (∀ E, res = some E → Good E ∧
        (∀ E₀, init = some E₀ → coverListCostTable cost E ≤ coverListCostTable cost E₀) ∧
        (∀ m ∈ ms, isLocalCompCoverTable adj links tc SL (subOfMask12 L m) = true →
          coverListCostTable cost E ≤ coverListCostTable cost (subOfMask12 L m))) ∧
      (res = none → init = none ∧
        ∀ m ∈ ms, isLocalCompCoverTable adj links tc SL (subOfMask12 L m) = false) := by
    intro ms; induction ms with
    | nil =>
      intro init hinit
      refine ⟨fun E hE => ⟨hinit E hE, fun E₀ h0 => by
        rw [List.foldl_nil] at hE; rw [hE] at h0; cases h0; exact le_rfl,
        fun _ hm => by cases hm⟩, fun hn => ⟨hn, fun _ hm => by cases hm⟩⟩
    | cons m rest ih =>
      intro init hinit
      rw [List.foldl_cons]
      have hfm_dom : ∀ e ∈ subOfMask12 L m, e.1 < adj.length ∧ e.2 < adj.length ∧ e.1 ≠ e.2 := by
        intro e he; have h := hL_dom e (subOfMask12_sublist L m e he)
        exact ⟨h.1, h.2.1, by omega⟩
      have hstep_good : ∀ E, step init m = some E → Good E := by
        intro E hE; dsimp only [step] at hE
        split_ifs at hE with hc
        · have hgood_m : Good (subOfMask12 L m) := ⟨hfm_dom, subOfMask12_nodup_sym2 L hL_nd m,
            (isLocalCompCoverTable_iff adj links cost hd hno5 tc htc_lt htc_mem S SL hSL _
              (fun e he => ⟨(hfm_dom e he).1, (hfm_dom e he).2.1⟩)).mp hc⟩
          simp only [betterOptCoverTable_apply] at hE
          cases init with
          | none =>
            simp only [Option.elim_none] at hE
            have hEq := Option.some.inj hE; rw [← hEq]; exact hgood_m
          | some E₁ =>
            simp only [Option.elim_some] at hE; split_ifs at hE
            · have hEq := Option.some.inj hE; rw [← hEq]; exact hinit E₁ rfl
            · have hEq := Option.some.inj hE; rw [← hEq]; exact hgood_m
        · exact hinit E hE
      obtain ⟨hsome, hnone⟩ := ih (step init m) hstep_good
      refine ⟨fun E hE => ?_, fun hn => ?_⟩
      · obtain ⟨hg, hle_st, hle_r⟩ := hsome E hE
        refine ⟨hg, fun E₀ h0 => ?_, fun k hk hkc => ?_⟩
        · dsimp only [step] at hle_st
          split_ifs at hle_st with hc
          · simp only [betterOptCoverTable_apply] at hle_st; rw [h0] at hle_st
            simp only [Option.elim_some] at hle_st
            split_ifs at hle_st with hlt
            · exact hle_st E₀ rfl
            · have hle := hle_st _ rfl; simp only [Bool.not_eq_true', decide_eq_false_iff_not,
                not_lt] at hlt
              omega
          · exact hle_st E₀ h0
        · rcases List.mem_cons.mp hk with rfl | hkr
          · dsimp only [step] at hle_st
            simp only [hkc, ↓reduceIte, betterOptCoverTable_apply] at hle_st
            cases init with
            | none => simp only [Option.elim_none] at hle_st; exact hle_st _ rfl
            | some E₁ =>
              simp only [Option.elim_some] at hle_st; split_ifs at hle_st with hlt
              · have hle := hle_st E₁ rfl
                simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hlt
                omega
              · exact hle_st _ rfl
          · exact hle_r k hkr hkc
      · obtain ⟨hst_n, hr_n⟩ := hnone hn
        dsimp only [step] at hst_n
        have hmf : isLocalCompCoverTable adj links tc SL (subOfMask12 L m) = false := by
          by_contra ht
          have hmt : isLocalCompCoverTable adj links tc SL (subOfMask12 L m) = true :=
            Bool.eq_true_of_not_eq_false ht
          simp only [hmt, ↓reduceIte, betterOptCoverTable_apply] at hst_n
          cases init with
          | none => simp only [Option.elim_none] at hst_n; cases hst_n
          | some _ => simp only [Option.elim_some] at hst_n; split_ifs at hst_n
        rw [hmf] at hst_n
        exact ⟨hst_n, fun k hk => by
          rcases List.mem_cons.mp hk with rfl | hkr
          · exact hmf
          · exact hr_n k hkr⟩
  obtain ⟨hs, hn⟩ := hfold (List.range 4096) none (fun _ h => by cases h)
  change (optLocalCoverSmallTable adj links cost tc SL = none ↔ _) ∧ _
  have hcost_good : ∀ E, Good E →
      coverListCostTable cost E = coverCost inst (edgeListToSym2Finset adj.length E) :=
    fun E hG => coverListCostTable_eq adj links cost hd hno5 E
      (fun e he => ⟨(hG.1 e he).1, (hG.1 e he).2.1⟩) hG.2.1
  refine ⟨⟨fun hnone ⟨F', hF'⟩ => ?_, fun hno => ?_⟩, fun E hE => ?_⟩
  · obtain ⟨mask, hm, hmeq⟩ := hex_mask F' hF'.1
    have hdom_m : ∀ e ∈ subOfMask12 L mask, e.1 < adj.length ∧ e.2 < adj.length := fun e he => by
      have h := hL_dom e (subOfMask12_sublist L mask e he); exact ⟨h.1, h.2.1⟩
    have ht : isLocalCompCoverTable adj links tc SL (subOfMask12 L mask) = true :=
      (isLocalCompCoverTable_iff adj links cost hd hno5 tc htc_lt htc_mem S SL hSL _ hdom_m).mpr
        (hmeq.symm ▸ hF')
    have hf := (hn hnone).2 mask (List.mem_range.mpr hm)
    rw [ht] at hf; cases hf
  · cases hres : optLocalCoverSmallTable adj links cost tc SL with
    | none => rfl
    | some E => exact absurd ⟨_, (hs E hres).1.2.2⟩ hno
  · obtain ⟨hG, -, hmin⟩ := hs E hE
    refine ⟨hG.1, hG.2.1, hcost_good E hG, hG.2.2, fun F' hF' => ?_⟩
    obtain ⟨mask, hm, hmeq⟩ := hex_mask F' hF'.1
    have hdom_m : ∀ e ∈ subOfMask12 L mask, e.1 < adj.length ∧ e.2 < adj.length := fun e he => by
      have h := hL_dom e (subOfMask12_sublist L mask e he); exact ⟨h.1, h.2.1⟩
    have ht : isLocalCompCoverTable adj links tc SL (subOfMask12 L mask) = true :=
      (isLocalCompCoverTable_iff adj links cost hd hno5 tc htc_lt htc_mem S SL hSL _ hdom_m).mpr
        (hmeq.symm ▸ hF')
    have hle := hmin mask (List.mem_range.mpr hm) ht
    rw [hcost_good E hG, coverListCostTable_eq adj links cost hd hno5 _ hdom_m
      (subOfMask12_nodup_sym2 L hL_nd mask), hmeq] at hle
    exact hle


end Papers.arxiv_2311_17010
