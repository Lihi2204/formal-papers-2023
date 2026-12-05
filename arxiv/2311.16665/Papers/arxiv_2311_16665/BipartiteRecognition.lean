module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16665.BipartiteLargeCycle
public import Papers.arxiv_2311_16665.BipartiteWitness
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartiteness Recognition and Cyclic Diamond Lower Bounds (`arXiv:2311.16665`, Section 6 Part 3)

This module completes the formalization of Section 6 of Gabriëlle Zwaneveld, *"Recognizing Trees
From Incomplete Decks"*, `arXiv:2311.16665` (*Journal of Graph Theory*, 2025), under standard Lean
axioms:
1. Unified `NoMidCycle` distance-preservation and cyclic-interval lemmas for both the smallest
large cycle `K` in `G` and the shortest odd cycle `L`
   in `H`.
2. Simple vertices in `G`: `IsSimpleInG` and
   `isSimpleInG_of_mem_deg_two`.
3. White-vertex cycle coloring and Theorem `\label{thm bipartite}`:
   `not_hasCommonCards_isBipartite_not_isBipartite`,
   `not_hasCommonCards_isBipartite_not_isBipartite_rat`, and
   `isBipartite_isRecognizableFromCards`.
4. Connected cyclic diamond lower-bound family from Figure `\ref{fig:bipartiet}`
   (`diamondBipartite m` and `diamondNonBipartite m` for even `m ≥ 2` on `n = 4 * m + 3` vertices
   sharing `2 * m + 2 = (n + 1) / 2` common cards).

## Source correspondence (`main.tex`)

* Lines 637–644: `NoMidCycle`, `finCycDist_le_walk_length_of_noMidCycle`,
  `finCycDist_le_cycle_of_noMidCycle`, `finCycDist_K_le_small_cycle`, `finCycDist_L_le_small_cycle`.
* Lines 646–651: `cycInterval`, `cycInterval_card_le`, `mem_cycInterval_iff`,
  `exists_cycInterval_inter_cycle_of_noMidCycle`, `exists_cycInterval_K_inter_small_cycle`,
  `exists_cycInterval_L_inter_small_cycle`.
* Lines 653–661: `IsSimpleInG`, `isSimpleInG_of_mem_deg_two`.
* Lines 152–154 & 665–685: `maxFinDist`,
  `not_hasCommonCards_isBipartite_not_isBipartite`,
  `not_hasCommonCards_isBipartite_not_isBipartite_rat`, `isBipartite_isRecognizableFromCards`.
* Lines 692–698 (Figure `\ref{fig:bipartiet}`, re-exported from `BipartiteWitness`):
  `DiamondVert`, `card_diamondVert`, `diamondBipartite`, `diamondNonBipartite`,
  `diamondBipartite_connected`, `diamondNonBipartite_connected`, `not_isAcyclic_diamondBipartite`,
  `not_isAcyclic_diamondNonBipartite`, `isBipartite_diamondBipartite`,
  `not_isBipartite_diamondNonBipartite`, `hasCommonCards_diamondBipartite_diamondNonBipartite`,
  `not_isBipartite_isRecognizableFromCards_half_add_one`.
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-!
### 1. Unified `NoMidCycle`, Distance, and Intervals
-/

/-- A cycle length `M` in an `n`-vertex graph `X` satisfies `NoMidCycle X n M` if every simple
cycle of length strictly less than `M` satisfies `3 * c.length + 12 ≤ n`. -/
def NoMidCycle {U : Type*} (X : SimpleGraph U) (n M : ℕ) : Prop :=
  ∀ (u : U) (c : X.Walk u u), c.IsCycle → c.length < M → 3 * c.length + 12 ≤ n

theorem noMidCycle_def {U : Type*} (X : SimpleGraph U) (n M : ℕ) :
    NoMidCycle X n M =
      (∀ (u : U) (c : X.Walk u u), c.IsCycle → c.length < M → 3 * c.length + 12 ≤ n) := by
  rfl

@[simp, grind =]
theorem noMidCycle_iff {U : Type*} {X : SimpleGraph U} {n M : ℕ} :
    NoMidCycle X n M ↔
      ∀ (u : U) (c : X.Walk u u), c.IsCycle → c.length < M → 3 * c.length + 12 ≤ n := by
  rfl

private def finShift {M : ℕ} (i₀ x : Fin M) : Fin M :=
  ⟨(x.1 + M - i₀.1) % M, Nat.mod_lt _ (by have := i₀.2; omega)⟩

private lemma finShift_val {M : ℕ} (i₀ x : Fin M) :
    (finShift i₀ x).1 = if i₀.1 ≤ x.1 then x.1 - i₀.1 else x.1 + M - i₀.1 := by
  have := i₀.2; have := x.2; dsimp [finShift]; split_ifs with h
  · rw [show x.1 + M - i₀.1 = (x.1 - i₀.1) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma finShift_bijective {M : ℕ} (i₀ : Fin M) : Function.Bijective (finShift i₀) := by
  refine Finite.injective_iff_bijective.mp fun a b hab ↦ Fin.ext ?_
  have h := congrArg Fin.val hab; rw [finShift_val, finShift_val] at h
  have := a.2; have := b.2; have := i₀.2; split_ifs at h <;> omega

private lemma finCycDist_finShift {M : ℕ} (i₀ a b : Fin M) :
    finCycDist (finShift i₀ a) (finShift i₀ b) = finCycDist a b := by
  have := a.2; have := b.2; have := i₀.2
  rw [finCycDist_def, finCycDist_def, finShift_val, finShift_val]; split_ifs <;> omega

private lemma finShift_self {M : ℕ} (i₀ : Fin M) : (finShift i₀ i₀).1 = 0 := by
  rw [finShift_val, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.sub_self]

private lemma finShift_sub {M : ℕ} {i₀ i x : Fin M}
    (hle : (finShift i₀ i).1 ≤ (finShift i₀ x).1) :
    (finShift i x).1 = (finShift i₀ x).1 - (finShift i₀ i).1 := by
  have := i₀.2; have := i.2; have := x.2
  simp only [finShift_val] at hle ⊢
  split_ifs at hle ⊢ <;> omega

private lemma cycArcFwd_support_subset {U : Type*} {X : SimpleGraph U} {u₀ : U}
    {c : X.Walk u₀ u₀} (hc : c.IsCycle) {i j : Fin c.length} (hij : i.1 ≤ j.1) :
    ∀ z ∈ (cycArcFwd c hij).support, z ∈ c.support := by
  classical
  have hj := j.2
  let I : Finset (Fin c.length) := Finset.univ.filter fun t ↦ i.1 ≤ t.1 ∧ t.1 ≤ j.1
  let S : Finset U := I.image (cycVert c)
  have hS_sub : S ⊆ (cycArcFwd c hij).support.toFinset := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact List.mem_toFinset.mpr
      ((mem_cycArcFwd_support_iff hc hij t).mpr (Finset.mem_filter.mp ht).2)
  have hI_card : I.card = j.1 - i.1 + 1 := by
    have hbij : I.card = (Finset.Icc i.1 j.1).card := Finset.card_bij (fun t _ ↦ t.1)
      (fun t ht ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ ⟨⟨m, by have := Finset.mem_Icc.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hm⟩, rfl⟩
    rw [hbij, Nat.card_Icc]; omega
  have hS_card : S.card = (cycArcFwd c hij).support.toFinset.card := by
    rw [Finset.card_image_of_injective _ (cycVert_injective hc), hI_card,
      List.toFinset_card_of_nodup (cycArcFwd_isPath hc hij).support_nodup, Walk.length_support,
      cycArcFwd_length]
  have hEq : S = (cycArcFwd c hij).support.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  intro z hz
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hEq ▸ List.mem_toFinset.mpr hz)
  exact cycVert_mem_support c t

private lemma cycArcWrap_support_subset {U : Type*} {X : SimpleGraph U} {u₀ : U}
    {c : X.Walk u₀ u₀} (hc : c.IsCycle) {i j : Fin c.length} (hij : i.1 < j.1) :
    ∀ z ∈ (cycArcWrap c hij).support, z ∈ c.support := by
  classical
  have hi := i.2; have hj := j.2
  let I₁ : Finset (Fin c.length) := Finset.univ.filter fun t ↦ t.1 ≤ i.1
  let I₂ : Finset (Fin c.length) := Finset.univ.filter fun t ↦ j.1 ≤ t.1
  let S : Finset U := (I₁ ∪ I₂).image (cycVert c)
  have hS_sub : S ⊆ (cycArcWrap c hij).support.toFinset := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    refine List.mem_toFinset.mpr ((mem_cycArcWrap_support_iff hc hij t).mpr ?_)
    rcases Finset.mem_union.mp ht with h1 | h2
    · exact Or.inr (Finset.mem_filter.mp h1).2
    · exact Or.inl (Finset.mem_filter.mp h2).2
  have hI₁_card : I₁.card = i.1 + 1 := by
    have hbij : I₁.card = (Finset.Icc 0 i.1).card := Finset.card_bij (fun t _ ↦ t.1)
      (fun t ht ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ ⟨⟨m, by have := Finset.mem_Icc.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hm).2⟩, rfl⟩
    rw [hbij, Nat.card_Icc]; omega
  have hI₂_card : I₂.card = c.length - j.1 := by
    rw [← Nat.card_Ico j.1 c.length]
    exact Finset.card_bij (fun t _ ↦ t.1)
      (fun t ht ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩
  have hdisj : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hS_card : S.card = (cycArcWrap c hij).support.toFinset.card := by
    rw [Finset.card_image_of_injective _ (cycVert_injective hc),
      Finset.card_union_of_disjoint hdisj, hI₁_card, hI₂_card,
      List.toFinset_card_of_nodup (cycArcWrap_isPath hc hij).support_nodup, Walk.length_support,
      cycArcWrap_length]; omega
  have hEq : S = (cycArcWrap c hij).support.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  intro z hz
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hEq ▸ List.mem_toFinset.mpr hz)
  exact cycVert_mem_support c t

private lemma exists_arc_pair_of_isCycle {U : Type*} {X : SimpleGraph U} {u₀ : U}
    {c : X.Walk u₀ u₀} (hc : c.IsCycle) {i j : Fin c.length} (hij : i ≠ j) :
    ∃ Pshort Plong : X.Walk (cycVert c i) (cycVert c j),
      Pshort.IsPath ∧ Plong.IsPath ∧
      Pshort.length = finCycDist i j ∧ Plong.length = c.length - finCycDist i j ∧
      (∀ z, z ∈ Pshort.support → z ∈ c.support) ∧
      (∀ z, z ∈ Plong.support → z ∈ c.support) ∧
      (∀ z, z ∈ Pshort.support → z ∈ Plong.support → z = cycVert c i ∨ z = cycVert c j) ∧
      (∀ t : Fin c.length, cycVert c t ∈ Pshort.support ∨ cycVert c t ∈ Plong.support) := by
  wlog hij_lt : i.1 < j.1 generalizing i j
  · have hji_lt : j.1 < i.1 := by
      have := Fin.val_injective.ne hij
      omega
    obtain ⟨Ps, Pl, hPs, hPl, hls, hll, hss, hsl, hdisj, hcov⟩ := this hij.symm hji_lt
    refine ⟨Ps.reverse, Pl.reverse, hPs.reverse, hPl.reverse,
      by rw [Walk.length_reverse, hls, finCycDist_comm],
      by rw [Walk.length_reverse, hll, finCycDist_comm],
      fun z hz ↦ hss z (by simpa [Walk.support_reverse] using hz),
      fun z hz ↦ hsl z (by simpa [Walk.support_reverse] using hz),
      fun z hzs hzl ↦ (hdisj z (by simpa [Walk.support_reverse] using hzs)
        (by simpa [Walk.support_reverse] using hzl)).symm,
      fun t ↦ by simpa [Walk.support_reverse] using hcov t⟩
  have hi := i.2; have hj := j.2
  set p₁ := cycArcFwd c hij_lt.le
  set p₂ := (cycArcWrap c hij_lt).reverse
  have hp₁ : p₁.IsPath := cycArcFwd_isPath hc hij_lt.le
  have hp₂ : p₂.IsPath := (cycArcWrap_isPath hc hij_lt).reverse
  have hl₁ : p₁.length = j.1 - i.1 := cycArcFwd_length c hij_lt.le
  have hl₂ : p₂.length = i.1 + c.length - j.1 := by
    rw [Walk.length_reverse, cycArcWrap_length]
  have hs₁ : ∀ z, z ∈ p₁.support → z ∈ c.support := cycArcFwd_support_subset hc hij_lt.le
  have hs₂ : ∀ z, z ∈ p₂.support → z ∈ c.support := fun z hz ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact cycArcWrap_support_subset hc hij_lt z hz
  have hdisj₁₂ : ∀ z, z ∈ p₁.support → z ∈ p₂.support →
      z = cycVert c i ∨ z = cycVert c j := fun z hz₁ hz₂ ↦ by
    obtain ⟨t, rfl⟩ := exists_cycVert_of_mem_support hc (hs₁ z hz₁)
    rw [mem_cycArcFwd_support_iff hc hij_lt.le t] at hz₁
    rw [Walk.support_reverse, List.mem_reverse, mem_cycArcWrap_support_iff hc hij_lt t] at hz₂
    rcases (by omega : t.1 = i.1 ∨ t.1 = j.1) with hti | htj
    · exact Or.inl (congrArg (cycVert c) (Fin.ext hti))
    · exact Or.inr (congrArg (cycVert c) (Fin.ext htj))
  have hcov₁₂ : ∀ t : Fin c.length, cycVert c t ∈ p₁.support ∨ cycVert c t ∈ p₂.support :=
    fun t ↦ by
      rw [mem_cycArcFwd_support_iff hc hij_lt.le t,
        Walk.support_reverse, List.mem_reverse, mem_cycArcWrap_support_iff hc hij_lt t]
      omega
  have hdist : finCycDist i j = min p₁.length p₂.length := by
    rw [finCycDist_def, ite_eq_left_iff.mpr fun h ↦ (h hij_lt.le).elim, hl₁, hl₂]
  by_cases hle : p₁.length ≤ p₂.length
  · refine ⟨p₁, p₂, hp₁, hp₂, ?_, ?_, hs₁, hs₂, hdisj₁₂, hcov₁₂⟩
    · rw [hdist, min_eq_left hle]
    · rw [hdist, min_eq_left hle]; omega
  · refine ⟨p₂, p₁, hp₂, hp₁, ?_, ?_, hs₂, hs₁,
      fun z hz₂ hz₁ ↦ hdisj₁₂ z hz₁ hz₂, fun t ↦ (hcov₁₂ t).symm⟩
    · rw [hdist, min_eq_right (Nat.le_of_not_ge hle)]
    · rw [hdist, min_eq_right (Nat.le_of_not_ge hle)]; omega

private lemma first_mem_walk_support {U : Type*} {X : SimpleGraph U} (S : Set U) :
    ∀ {a b : U} (W : X.Walk a b), b ∈ S →
      ∃ (z : U) (W₁ : X.Walk a z) (W₂ : X.Walk z b),
        z ∈ S ∧ W₁.length + W₂.length = W.length ∧ (∀ u ∈ W₁.support, u ∈ S → u = z)
  | a, _, .nil, hb => ⟨a, .nil, .nil, hb, rfl, fun _ hu _ ↦ by simpa using hu⟩
  | a, b, .cons hadj W', hb => by
    by_cases ha : a ∈ S
    · exact ⟨a, .nil, .cons hadj W', ha, by simp, fun _ hu _ ↦ by simpa using hu⟩
    · obtain ⟨z, W₁, W₂, hzS, hlen, hmin⟩ := first_mem_walk_support S W' hb
      refine ⟨z, .cons hadj W₁, W₂, hzS, by simp [Walk.length_cons]; omega, fun u hu huS ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact (ha huS).elim
      · exact hmin u hu' huS

private lemma finCycDist_le_of_internally_disjoint_isPath {U : Type*} {X : SimpleGraph U}
    {n : ℕ} {u₀ : U} {cyc : X.Walk u₀ u₀} (hcyc : cyc.IsCycle)
    (hnoMid : NoMidCycle X n cyc.length) (hkM : 5 * n + 12 ≤ 6 * cyc.length)
    {i j : Fin cyc.length} (hij : i ≠ j)
    {P : X.Walk (cycVert cyc i) (cycVert cyc j)} (hP : P.IsPath)
    (hdisj : ∀ z ∈ P.support, z ∈ cyc.support → z = cycVert cyc i ∨ z = cycVert cyc j) :
    finCycDist i j ≤ P.length := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, Plong, -, hPlong, -, hPl_len, -, hPl_sub, hPl_disj, -⟩ :=
    exists_arc_pair_of_isCycle hcyc hij
  have h1_Pl : 1 < Plong.length := by
    have h3 := hcyc.three_le_length
    have h2 := two_mul_finCycDist_le i j
    omega
  have htail_disj : Plong.support.tail.Disjoint P.reverse.support.tail :=
    List.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      have hzi : z ≠ cycVert cyc i := fun h ↦ by
        have hnd := hPlong.support_nodup
        rw [walk_support_eq_cons, List.nodup_cons] at hnd
        exact hnd.1 (h ▸ hz₁)
      have hzj : z ≠ cycVert cyc j := fun h ↦ by
        have hnd := hP.reverse.support_nodup
        rw [walk_support_eq_cons, List.nodup_cons] at hnd
        exact hnd.1 (h ▸ hz₂)
      have hzP : z ∈ P.support := by
        have := List.mem_of_mem_tail hz₂
        rwa [Walk.support_reverse, List.mem_reverse] at this
      exact (hdisj z hzP (hPl_sub z (List.mem_of_mem_tail hz₁))).elim hzi hzj
  have hc_new : (Plong.append P.reverse).IsCycle :=
    hPlong.isCycle_append hP.reverse htail_disj (Or.inl h1_Pl)
  have hlen_new : (Plong.append P.reverse).length = cyc.length - finCycDist i j + P.length := by
    rw [Walk.length_append, Walk.length_reverse, hPl_len]
  have hlt_M : (Plong.append P.reverse).length < cyc.length := by omega
  have hno := hnoMid _ _ hc_new hlt_M
  have hP_pos : 1 ≤ P.length := by
    have hne : cycVert cyc i ≠ cycVert cyc j := (cycVert_injective hcyc).ne hij
    exact Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
  have h2d := two_mul_finCycDist_le i j
  omega

/-- **Lemma `\label{distance}` (unified `NoMidCycle` form)**: if `cyc` satisfies
`NoMidCycle X n cyc.length` and `5 * n + 12 ≤ 6 * cyc.length`, then `cyc` is isometric in `X`:
for any walk `Q` between `cycVert cyc i` and `cycVert cyc j`, `finCycDist i j ≤ Q.length`. -/
theorem finCycDist_le_walk_length_of_noMidCycle {U : Type*} {X : SimpleGraph U}
    {n : ℕ} {u₀ : U} {cyc : X.Walk u₀ u₀} (hcyc : cyc.IsCycle)
    (hnoMid : NoMidCycle X n cyc.length) (hkM : 5 * n + 12 ≤ 6 * cyc.length)
    {i j : Fin cyc.length} (Q : X.Walk (cycVert cyc i) (cycVert cyc j)) :
    finCycDist i j ≤ Q.length := by
  classical
  suffices ∀ (m : ℕ) (i : Fin cyc.length) {a b : U}
      (ha : a = cycVert cyc i) (hb : b = cycVert cyc j) (Q : X.Walk a b),
      Q.length = m → finCycDist i j ≤ Q.length from this Q.length i rfl rfl Q rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i a b ha hb Q hQm
    by_cases hij : i = j
    · subst hij; simp
    · cases Q with
      | nil => exact absurd (cycVert_injective hcyc (ha.symm.trans hb)) hij
      | @cons _ w _ hadj Q' =>
        obtain ⟨z, Q₁', Q₂, hz_cyc, hlen_split, hfirst⟩ :=
          first_mem_walk_support {x | x ∈ cyc.support} Q' (hb ▸ cycVert_mem_support cyc j)
        obtain ⟨k, rfl⟩ := exists_cycVert_of_mem_support hcyc hz_cyc
        let Q₁ : X.Walk (cycVert cyc i) (cycVert cyc k) := (Walk.cons hadj Q₁').copy ha rfl
        let P₁ := Q₁.bypass
        have hP₁ : P₁.IsPath := Q₁.bypass_isPath
        have hP₁_len : P₁.length ≤ Q₁.length := Q₁.length_bypass_le_length
        have hd_ik : finCycDist i k ≤ Q₁.length := by
          by_cases hik : i = k
          · subst hik; simp
          · refine (finCycDist_le_of_internally_disjoint_isPath hcyc hnoMid hkM hik hP₁
              fun u hu hu_cyc ↦ ?_).trans hP₁_len
            have huQ₁ : u ∈ Q₁.support := Q₁.support_bypass_subset_support (by simpa [P₁] using hu)
            rw [Walk.support_copy, Walk.support_cons, List.mem_cons] at huQ₁
            rcases huQ₁ with rfl | huQ₁'
            · exact Or.inl ha
            · exact Or.inr (hfirst u huQ₁' hu_cyc)
        have hQ₁_len : Q₁.length = Q₁'.length + 1 := by simp [Q₁]
        have hQ_len : (Walk.cons hadj Q').length = Q'.length + 1 := Walk.length_cons hadj Q'
        have hQ₂_lt : Q₂.length < m := by omega
        have hd_kj : finCycDist k j ≤ Q₂.length := ih Q₂.length hQ₂_lt k rfl hb Q₂ rfl
        have htri := finCycDist_triangle i k j
        omega

/-- **Lemma `\label{distance}` (cycle-to-cycle form)**: under `NoMidCycle X n cyc.length` and
`5 * n + 12 ≤ 6 * cyc.length`, for any cycle `C` in `X` and any two vertices
`cycVert cyc iK = cycVert C iC` and `cycVert cyc jK = cycVert C jC`, the distance along `cyc` is
at most the distance along `C`. -/
theorem finCycDist_le_cycle_of_noMidCycle {U : Type*} {X : SimpleGraph U}
    {n : ℕ} {u₀ w₀ : U} {cyc : X.Walk u₀ u₀} {C : X.Walk w₀ w₀}
    (hcyc : cyc.IsCycle) (hC : C.IsCycle)
    (hnoMid : NoMidCycle X n cyc.length) (hkM : 5 * n + 12 ≤ 6 * cyc.length)
    {iK jK : Fin cyc.length} {iC jC : Fin C.length}
    (hi : cycVert cyc iK = cycVert C iC) (hj : cycVert cyc jK = cycVert C jC) :
    finCycDist iK jK ≤ finCycDist iC jC := by
  by_cases hij : iC = jC
  · subst hij
    have hik : iK = jK := cycVert_injective hcyc (hi.trans hj.symm)
    subst hik; simp
  · obtain ⟨Pshort, -, -, -, hlen, -⟩ := exists_arc_pair_of_isCycle hC hij
    let Q : X.Walk (cycVert cyc iK) (cycVert cyc jK) := Pshort.copy hi.symm hj.symm
    have hQ : Q.length = finCycDist iC jC := by simp [Q, hlen]
    exact hQ ▸ finCycDist_le_walk_length_of_noMidCycle hcyc hnoMid hkM Q

private lemma adj_cycVert_iff_of_noMidCycle {U : Type*} {X : SimpleGraph U}
    {n : ℕ} {u₀ : U} {cyc : X.Walk u₀ u₀} (hcyc : cyc.IsCycle)
    (hnoMid : NoMidCycle X n cyc.length) (hkM : 5 * n + 12 ≤ 6 * cyc.length)
    (i j : Fin cyc.length) :
    X.Adj (cycVert cyc i) (cycVert cyc j) ↔ finCycDist i j = 1 := by
  have h3 := hcyc.three_le_length
  refine ⟨fun hadj ↦ ?_, fun hdist ↦ ?_⟩
  · have hne : i ≠ j := fun h ↦ X.loopless.irrefl _ (h ▸ hadj)
    have hle := finCycDist_le_walk_length_of_noMidCycle hcyc hnoMid hkM hadj.toWalk
    have hne0 : finCycDist i j ≠ 0 := mt finCycDist_eq_zero_iff.mp hne
    simp only [Adj.length_toWalk] at hle
    omega
  · wlog hij_le : i.1 ≤ j.1 generalizing i j
    · rw [finCycDist_comm] at hdist; exact (this j i hdist (by omega)).symm
    have hi := i.2; have hj := j.2; rw [finCycDist_def] at hdist
    rcases (by split_ifs at hdist; omega :
        j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = cyc.length - 1)) with hj_eq | ⟨hi0, hj_last⟩
    · change X.Adj (cyc.getVert i.1) (cyc.getVert j.1)
      rw [hj_eq]; exact cyc.adj_getVert_succ hi
    · change X.Adj (cyc.getVert i.1) (cyc.getVert j.1); rw [hi0, Walk.getVert_zero]
      have hadj_last := cyc.adj_getVert_succ (i := cyc.length - 1) (by omega)
      rw [show cyc.length - 1 + 1 = cyc.length by omega, Walk.getVert_length, ← hj_last]
        at hadj_last
      exact hadj_last.symm

private lemma noMidCycle_oddGirth {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k)
    {w₀ : W} {L : H.Walk w₀ w₀} (_hL : L.IsCycle) (hL_min : H.oddGirth = L.length) :
    NoMidCycle H n L.length := by
  intro u c hc hlt
  have heven : Even c.length := by
    rw [← Nat.not_odd_iff_even]
    intro hodd
    have := hc.oddGirth_le_length hodd
    omega
  exact three_mul_even_isCycle_length_add_twelve_le hV hW hG hH hk hGH hc heven

/-- Under `5 * n + 12 ≤ 6 * k`, a bipartite graph `G` and non-bipartite graph `H` on `n` vertices
sharing `k` common cards admit a smallest large cycle `K` in `G` (`k ≤ K.length`) satisfying
`NoMidCycle G n K.length`. -/
theorem exists_smallest_large_isCycle_of_bipartite_commonCards {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k) :
    ∃ (u₀ : V) (K : G.Walk u₀ u₀), K.IsCycle ∧ k ≤ K.length ∧ NoMidCycle G n K.length := by
  classical
  let P : ℕ → Prop := fun m ↦ k ≤ m ∧ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m
  have hex : ∃ m, P m := by
    obtain ⟨u, c, hc, hkm⟩ :=
      exists_large_isCycle_of_bipartite_commonCards hV hW hG hH hk hGH
    exact ⟨c.length, hkm, u, c, hc, rfl⟩
  let m := Nat.find hex
  obtain ⟨hkm, u₀, K, hK, hKm⟩ := Nat.find_spec hex
  refine ⟨u₀, K, hK, hKm ▸ hkm, fun u c hc hlt ↦ ?_⟩
  have hclt : c.length < k := by
    by_contra hge; push Not at hge
    exact Nat.find_min hex (hKm ▸ hlt) ⟨hge, u, c, hc, rfl⟩
  exact three_mul_small_isCycle_length_add_twelve_le hV hW hG hH hk hGH hc hclt

/-- **Lemma `\label{distance}` (for `K` in `G`)**: for a smallest large cycle `K` in `G`
(`NoMidCycle G n K.length`, `k ≤ K.length`) and any small cycle `C` in `G`, distance along `K` is
at most distance along `C`. -/
theorem finCycDist_K_le_small_cycle {V : Type*} {G : SimpleGraph V} {n k : ℕ}
    (hk : 5 * n + 12 ≤ 6 * k) {u₀ w₀ : V} {K : G.Walk u₀ u₀} {C : G.Walk w₀ w₀}
    (hK : K.IsCycle) (hkK : k ≤ K.length) (hK_noMid : NoMidCycle G n K.length)
    (hC : C.IsCycle) {iK jK : Fin K.length} {iC jC : Fin C.length}
    (hi : cycVert K iK = cycVert C iC) (hj : cycVert K jK = cycVert C jC) :
    finCycDist iK jK ≤ finCycDist iC jC :=
  finCycDist_le_cycle_of_noMidCycle hK hC hK_noMid (by omega) hi hj

/-- **Lemma `\label{distance}` (for `L` in `H`)**: for a shortest odd cycle `L` in `H`
(`L.length = H.oddGirth`) and any cycle `C` in `H`, distance along `L` is at most distance along
`C`. -/
theorem finCycDist_L_le_small_cycle {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k)
    {u₀ w₀ : W} {L : H.Walk u₀ u₀} {C : H.Walk w₀ w₀}
    (hL : L.IsCycle) (hL_min : H.oddGirth = L.length) (hC : C.IsCycle)
    {iL jL : Fin L.length} {iC jC : Fin C.length}
    (hi : cycVert L iL = cycVert C iC) (hj : cycVert L jL = cycVert C jC) :
    finCycDist iL jL ≤ finCycDist iC jC :=
  finCycDist_le_cycle_of_noMidCycle hL hC
    (noMidCycle_oddGirth hV hW hG hH hk hGH hL hL_min)
    (by have := commonCards_le_oddGirth hG hH hGH; omega) hi hj

/-- The cyclic arc interval `{i₀, i₀ + 1, ..., i₀ + d}` along a cycle of length `M`. -/
def cycInterval {M : ℕ} [NeZero M] (i₀ : Fin M) (d : ℕ) : Finset (Fin M) :=
  (Finset.range (d + 1)).image fun t ↦ ⟨(i₀.1 + t) % M, Nat.mod_lt _ (NeZero.pos M)⟩

theorem cycInterval_card_le {M : ℕ} [NeZero M] (i₀ : Fin M) (d : ℕ) :
    (cycInterval i₀ d).card ≤ d + 1 :=
  Finset.card_image_le.trans (by simp)

theorem mem_cycInterval_iff {M : ℕ} [NeZero M] {i₀ j : Fin M} {d : ℕ} :
    j ∈ cycInterval i₀ d ↔ ∃ t ≤ d, (i₀.1 + t) % M = j.1 := by
  simp only [cycInterval, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, Nat.lt_succ_iff.mp ht, congrArg Fin.val h⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, Nat.lt_succ_iff.mpr ht, Fin.ext h⟩⟩

private lemma mem_cycInterval_iff_finShift {M : ℕ} [NeZero M] {i₀ j : Fin M} {d : ℕ}
    (hd : d < M) :
    j ∈ cycInterval i₀ d ↔ (finShift i₀ j).1 ≤ d := by
  rw [mem_cycInterval_iff, finShift_val]
  have hi₀ := i₀.2; have hj := j.2
  constructor
  · rintro ⟨t, ht, hmod⟩
    by_cases hsum : i₀.1 + t < M
    · rw [Nat.mod_eq_of_lt hsum] at hmod
      rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim]; omega
    · rw [show i₀.1 + t = (i₀.1 + t - M) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hmod
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]; omega
  · intro hle
    split_ifs at hle with h
    · refine ⟨j.1 - i₀.1, hle, ?_⟩
      rw [show i₀.1 + (j.1 - i₀.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
    · refine ⟨j.1 + M - i₀.1, hle, ?_⟩
      rw [show i₀.1 + (j.1 + M - i₀.1) = j.1 + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]

private lemma exists_exact_cycInterval_of_diam_le {M : ℕ} [NeZero M]
    {A : Finset (Fin M)} (hA : A.Nonempty) {D : ℕ} (hD : 3 * D < M)
    (hdiam : ∀ i ∈ A, ∀ j ∈ A, finCycDist i j ≤ D) :
    ∃ i₀ ∈ A, ∃ d ≤ D,
      (⟨(i₀.1 + d) % M, Nat.mod_lt _ (NeZero.pos M)⟩ : Fin M) ∈ A ∧
      A ⊆ cycInterval i₀ d ∧
      ∀ x ∈ A, (finShift i₀ x).1 ≤ d := by
  classical
  have hM_pos : 0 < M := NeZero.pos M
  have hDM : D < M := by omega
  obtain ⟨u, huA⟩ := hA
  let s₀ : Fin M := ⟨(u.1 + M - D) % M, Nat.mod_lt _ hM_pos⟩
  have hs₀_val : s₀.1 = if D ≤ u.1 then u.1 - D else u.1 + M - D := by
    have := u.2; dsimp [s₀]; split_ifs with h
    · rw [show u.1 + M - D = (u.1 - D) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hsu : (finShift s₀ u).1 = D := by
    have := u.2; rw [finShift_val, hs₀_val]; split_ifs <;> omega
  have hbound : ∀ x ∈ A, (finShift s₀ x).1 ≤ 2 * D := fun x hx ↦ by
    have hdx := hdiam u huA x hx
    rw [← finCycDist_finShift s₀ u x, finCycDist_def, hsu] at hdx
    have := (finShift s₀ x).2; split_ifs at hdx <;> omega
  have hdiff : ∀ x ∈ A, ∀ y ∈ A,
      (finShift s₀ x).1 ≤ (finShift s₀ y).1 → (finShift s₀ y).1 - (finShift s₀ x).1 ≤ D := by
    intro x hx y hy hxy
    have hbx := hbound x hx; have hby := hbound y hy
    have hdxy := hdiam x hx y hy
    rw [← finCycDist_finShift s₀ x y, finCycDist_def,
      ite_eq_left_iff.mpr fun hc ↦ (hc hxy).elim] at hdxy
    have := (finShift s₀ x).2; have := (finShift s₀ y).2; omega
  let S_vals : Finset ℕ := A.image fun x ↦ (finShift s₀ x).1
  have hS_ne : S_vals.Nonempty := ⟨(finShift s₀ u).1, Finset.mem_image_of_mem _ huA⟩
  obtain ⟨i₀, hi₀A, hi₀_min⟩ := Finset.mem_image.mp (S_vals.min'_mem hS_ne)
  obtain ⟨j₀, hj₀A, hj₀_max⟩ := Finset.mem_image.mp (S_vals.max'_mem hS_ne)
  have hmin_le : ∀ x ∈ A, (finShift s₀ i₀).1 ≤ (finShift s₀ x).1 := fun x hx ↦
    hi₀_min.symm ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  have hle_max : ∀ x ∈ A, (finShift s₀ x).1 ≤ (finShift s₀ j₀).1 := fun x hx ↦
    hj₀_max.symm ▸ Finset.le_max' S_vals (finShift s₀ x).1 (Finset.mem_image_of_mem _ hx)
  set d := (finShift s₀ j₀).1 - (finShift s₀ i₀).1
  have hd_le_D : d ≤ D := hdiff i₀ hi₀A j₀ hj₀A (hmin_le j₀ hj₀A)
  have hdM : d < M := by omega
  have hj₀_eq : j₀ = ⟨(i₀.1 + d) % M, Nat.mod_lt _ hM_pos⟩ := by
    have hi₀j₀ := finShift_sub (hmin_le j₀ hj₀A)
    change (finShift i₀ j₀).1 = d at hi₀j₀
    rw [finShift_val] at hi₀j₀
    have := i₀.2; have := j₀.2; apply Fin.ext; dsimp only
    split_ifs at hi₀j₀
    · rw [show i₀.1 + d = j₀.1 by omega, Nat.mod_eq_of_lt j₀.2]
    · rw [show i₀.1 + d = j₀.1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
  refine ⟨i₀, hi₀A, d, hd_le_D, hj₀_eq ▸ hj₀A, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_cycInterval_iff_finShift hdM, finShift_sub (hmin_le x hx)]
    have := hle_max x hx; omega
  · rw [finShift_sub (hmin_le x hx)]; have := hle_max x hx; omega

/-- **Corollary `\label{interval}` (unified `NoMidCycle` form)**: if `cyc` satisfies
`NoMidCycle X n cyc.length`, `5 * n + 12 ≤ 6 * cyc.length`, and `C` is a small cycle
(`3 * C.length + 12 ≤ n`), then all vertices of `cyc ∩ C` lie in a single cyclic interval of
size at most `C.length / 2 + 1`. -/
theorem exists_cycInterval_inter_cycle_of_noMidCycle {U : Type*}
    {X : SimpleGraph U} {n : ℕ} {u₀ w₀ : U} {cyc : X.Walk u₀ u₀} {C : X.Walk w₀ w₀}
    (hcyc : cyc.IsCycle) (hC : C.IsCycle)
    (hnoMid : NoMidCycle X n cyc.length) (hkM : 5 * n + 12 ≤ 6 * cyc.length)
    (hC_small : 3 * C.length + 12 ≤ n) :
    have : NeZero cyc.length := ⟨by have := hcyc.three_le_length; omega⟩
    ∃ i₀ : Fin cyc.length, (cycInterval i₀ (C.length / 2)).card ≤ C.length / 2 + 1 ∧
      ∀ i : Fin cyc.length, cycVert cyc i ∈ C.support → i ∈ cycInterval i₀ (C.length / 2) := by
  classical
  have : NeZero cyc.length := ⟨by have := hcyc.three_le_length; omega⟩
  let A : Finset (Fin cyc.length) := Finset.univ.filter fun i ↦ cycVert cyc i ∈ C.support
  by_cases hAne : A.Nonempty
  · have hD : 3 * (C.length / 2) < cyc.length := by omega
    have hdiam : ∀ i ∈ A, ∀ j ∈ A, finCycDist i j ≤ C.length / 2 := fun i hi j hj ↦ by
      obtain ⟨iC, hiC⟩ := exists_cycVert_of_mem_support hC (Finset.mem_filter.mp hi).2
      obtain ⟨jC, hjC⟩ := exists_cycVert_of_mem_support hC (Finset.mem_filter.mp hj).2
      exact (finCycDist_le_cycle_of_noMidCycle hcyc hC hnoMid hkM hiC.symm hjC.symm).trans
        (by have := two_mul_finCycDist_le iC jC; omega)
    obtain ⟨i₀, -, d, hd, -, hsub, -⟩ := exists_exact_cycInterval_of_diam_le hAne hD hdiam
    refine ⟨i₀, cycInterval_card_le i₀ (C.length / 2), fun i hi ↦ ?_⟩
    have hiI := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    rw [mem_cycInterval_iff] at hiI ⊢
    obtain ⟨t, ht, hmod⟩ := hiI
    exact ⟨t, ht.trans hd, hmod⟩
  · refine ⟨⟨0, hcyc.three_le_length.trans_lt' (by omega)⟩, cycInterval_card_le _ _,
      fun i hi ↦ False.elim (hAne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)⟩

/-- **Corollary `\label{interval}` (for `K` in `G`)**: for any small cycle `C` in `G`, all vertices
of `K ∩ C` lie in a single cyclic interval of `K` of size at most `C.length / 2 + 1`. -/
theorem exists_cycInterval_K_inter_small_cycle {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k)
    {u₀ w₀ : V} {K : G.Walk u₀ u₀} {C : G.Walk w₀ w₀}
    (hK : K.IsCycle) (hkK : k ≤ K.length) (hK_noMid : NoMidCycle G n K.length)
    (hC : C.IsCycle) (hC_lt : C.length < k) :
    have : NeZero K.length := ⟨by have := hK.three_le_length; omega⟩
    ∃ i₀ : Fin K.length, (cycInterval i₀ (C.length / 2)).card ≤ C.length / 2 + 1 ∧
      ∀ i : Fin K.length, cycVert K i ∈ C.support → i ∈ cycInterval i₀ (C.length / 2) :=
  exists_cycInterval_inter_cycle_of_noMidCycle hK hC hK_noMid (by omega)
    (three_mul_small_isCycle_length_add_twelve_le hV hW hG hH hk hGH hC hC_lt)

/-- **Corollary `\label{interval}` (for `L` in `H`)**: for any even cycle `C` in `H`, all vertices
of `L ∩ C` lie in a single cyclic interval of `L` of size at most `C.length / 2 + 1`. -/
theorem exists_cycInterval_L_inter_small_cycle {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k)
    {u₀ w₀ : W} {L : H.Walk u₀ u₀} {C : H.Walk w₀ w₀}
    (hL : L.IsCycle) (hL_min : H.oddGirth = L.length)
    (hC : C.IsCycle) (hC_even : Even C.length) :
    have : NeZero L.length := ⟨by have := hL.three_le_length; omega⟩
    ∃ i₀ : Fin L.length, (cycInterval i₀ (C.length / 2)).card ≤ C.length / 2 + 1 ∧
      ∀ i : Fin L.length, cycVert L i ∈ C.support → i ∈ cycInterval i₀ (C.length / 2) :=
  exists_cycInterval_inter_cycle_of_noMidCycle hL hC
    (noMidCycle_oddGirth hV hW hG hH hk hGH hL hL_min)
    (by have := commonCards_le_oddGirth hG hH hGH; omega)
    (three_mul_even_isCycle_length_add_twelve_le hV hW hG hH hk hGH hC hC_even)

/-! ### 2. Simple Vertices in `G` (`\label{again simple vertices}`, `main.tex:653-661`) -/

/-- A vertex `v` of `G` is *simple* (for the card threshold `k`) if `G.degree v = 2` and `v` does
not lie in any small cycle of length strictly less than `k`. -/
def IsSimpleInG {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v : V) : Prop :=
  G.degree v = 2 ∧ ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length < k → v ∉ c.support

theorem isSimpleInG_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (v : V) :
    IsSimpleInG G k v =
      (G.degree v = 2 ∧ ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length < k → v ∉ c.support) := by
  rfl

@[simp, grind =]
theorem isSimpleInG_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {v : V} :
    IsSimpleInG G k v ↔
      G.degree v = 2 ∧ ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length < k → v ∉ c.support := by
  rfl

private lemma exists_two_neighbors_of_isCycle_mem {U : Type*} {X : SimpleGraph U}
    {u₀ v : U} {c : X.Walk u₀ u₀} (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ a b : U, a ≠ b ∧ a ∈ c.support ∧ b ∈ c.support ∧ X.Adj v a ∧ X.Adj v b := by
  classical
  let c' : X.Walk v v := c.rotate v hv
  have hc' : c'.IsCycle := hc.rotate hv
  have h3 := hc'.three_le_length
  have hsupp : ∀ z, z ∈ c'.support → z ∈ c.support := fun z hz ↦ by
    rw [walk_support_eq_cons c'] at hz
    exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hv) fun hzt ↦
      List.mem_of_mem_tail (((Walk.support_rotate c v hv).mem_iff).mp hzt)
  refine ⟨c'.getVert 1, c'.getVert (c'.length - 1), fun heq ↦ ?_,
    hsupp _ (c'.getVert_mem_support 1), hsupp _ (c'.getVert_mem_support (c'.length - 1)), ?_, ?_⟩
  · have hinj := hc'.getVert_injOn (show 1 ∈ {x | 1 ≤ x ∧ x ≤ c'.length} by simp; omega)
      (show c'.length - 1 ∈ {x | 1 ≤ x ∧ x ≤ c'.length} by simp; omega) heq
    omega
  · have h := c'.adj_getVert_succ (i := 0) (by omega)
    rwa [Walk.getVert_zero] at h
  · have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length] at h
    exact h.symm

private lemma cycArc_long_via_finShift {U : Type*} {X : SimpleGraph U} {u₀ : U}
    {c : X.Walk u₀ u₀} (hc : c.IsCycle) (_h3 : 3 ≤ c.length)
    (i₀ j₀ : Fin c.length) (d : ℕ) (hd1 : 1 ≤ d) (_h2d : 2 * d ≤ c.length)
    (hj₀_val : (finShift i₀ j₀).1 = d) :
    ∃ Plong : X.Walk (cycVert c i₀) (cycVert c j₀),
      Plong.IsPath ∧ Plong.length = c.length - d ∧
      ∀ z ∈ Plong.support, ∃ t : Fin c.length,
        cycVert c t = z ∧ ((finShift i₀ t).1 = 0 ∨ d ≤ (finShift i₀ t).1) := by
  have hi₀ := i₀.2; have hj₀ := j₀.2
  have hne : i₀.1 ≠ j₀.1 := fun h ↦ by
    have : i₀ = j₀ := Fin.ext h
    subst this; rw [finShift_self] at hj₀_val; omega
  rcases lt_or_gt_of_ne hne with hij | hji
  · refine ⟨(cycArcWrap c hij).reverse, (cycArcWrap_isPath hc hij).reverse, ?_, fun z hz ↦ ?_⟩
    · rw [Walk.length_reverse, cycArcWrap_length]
      rw [finShift_val, ite_eq_left_iff.mpr fun h ↦ (h hij.le).elim] at hj₀_val; omega
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨t, rfl⟩ := exists_cycVert_of_mem_support hc (cycArcWrap_support_subset hc hij z hz)
      rw [mem_cycArcWrap_support_iff hc hij t] at hz
      refine ⟨t, rfl, ?_⟩
      have := t.2; rw [finShift_val] at hj₀_val ⊢; split_ifs at hj₀_val ⊢ <;> omega
  · refine ⟨(cycArcFwd c hji.le).reverse, (cycArcFwd_isPath hc hji.le).reverse, ?_, fun z hz ↦ ?_⟩
    · rw [Walk.length_reverse, cycArcFwd_length]
      rw [finShift_val, ite_eq_right_iff.mpr fun h ↦ by omega] at hj₀_val; omega
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      obtain ⟨t, rfl⟩ := exists_cycVert_of_mem_support hc (cycArcFwd_support_subset hc hji.le z hz)
      rw [mem_cycArcFwd_support_iff hc hji.le t] at hz
      refine ⟨t, rfl, ?_⟩
      have := t.2; rw [finShift_val] at hj₀_val ⊢; split_ifs at hj₀_val ⊢ <;> omega

/-- **Lemma `\label{again simple vertices}`**: every vertex `v` of degree `2` in bipartite `G`
corresponding to a common card with non-bipartite `H` (`5 * n + 12 ≤ 6 * k`) is simple in `G`. -/
theorem isSimpleInG_of_mem_deg_two {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k)
    {v : V} {w : W} (hiso : Nonempty (G.deleteVertex v ≃g H.deleteVertex w))
    (hdeg : G.degree v = 2) :
    IsSimpleInG G k v := by
  classical
  rw [isSimpleInG_iff]; refine ⟨hdeg, fun uC C hC hC_lt hvC ↦ ?_⟩
  have hC_small := three_mul_small_isCycle_length_add_twelve_le hV hW hG hH hk hGH hC hC_lt
  have hn12 : 12 ≤ n := by omega
  obtain ⟨uK, K, hK, hkK, hK_noMid⟩ :=
    exists_smallest_large_isCycle_of_bipartite_commonCards hV hW hG hH hk hGH
  have hvK : v ∈ K.support := by
    by_contra hv_not_K
    have huK : uK ≠ v := fun h ↦ hv_not_K (h ▸ K.start_mem_support)
    obtain ⟨e⟩ := hiso
    let emb : G.deleteVertex v ↪g H := e.toEmbedding.trans (deleteVertexEmbedding H w)
    let K_H : H.Walk (emb ⟨uK, huK⟩) (emb ⟨uK, huK⟩) :=
      (liftWalkDeleteVertex K huK huK hv_not_K).map emb.toHom
    have hKH : K_H.IsCycle :=
      (isCycle_map_iff_of_injective emb.toHom emb.injective).mpr
        (liftWalkDeleteVertex_isCycle hK huK hv_not_K)
    have hKH_len : K_H.length = K.length := by simp [K_H]
    have hKH_even : Even K_H.length := hKH_len ▸ (isBipartite_iff_forall_walk_even.mp hG) uK K
    have hle := three_mul_even_isCycle_length_add_twelve_le hV hW hG hH hk hGH hKH hKH_even
    omega
  obtain ⟨iv, rfl⟩ := exists_cycVert_of_mem_support hK hvK
  have hMK : 12 ≤ K.length := by omega
  have : NeZero K.length := ⟨by omega⟩
  let i_prev : Fin K.length := ⟨(iv.1 + K.length - 1) % K.length, Nat.mod_lt _ (by omega)⟩
  let i_next : Fin K.length := ⟨(iv.1 + 1) % K.length, Nat.mod_lt _ (by omega)⟩
  have hip_val : i_prev.1 = if iv.1 = 0 then K.length - 1 else iv.1 - 1 := by
    have := iv.2; dsimp [i_prev]; split_ifs with h
    · rw [h, show 0 + K.length - 1 = K.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show iv.1 + K.length - 1 = (iv.1 - 1) + K.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hin_val : i_next.1 = if iv.1 + 1 = K.length then 0 else iv.1 + 1 := by
    have := iv.2; dsimp [i_next]; split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hfp_dist : finCycDist iv i_prev = 1 := by
    have := iv.2; rw [finCycDist_def, hip_val]; split_ifs <;> omega
  have hfn_dist : finCycDist iv i_next = 1 := by
    have := iv.2; rw [finCycDist_def, hin_val]; split_ifs <;> omega
  have hadj_prev : G.Adj (cycVert K iv) (cycVert K i_prev) :=
    (adj_cycVert_iff_of_noMidCycle hK hK_noMid (by omega) iv i_prev).mpr hfp_dist
  have hadj_next : G.Adj (cycVert K iv) (cycVert K i_next) :=
    (adj_cycVert_iff_of_noMidCycle hK hK_noMid (by omega) iv i_next).mpr hfn_dist
  have hp_ne_n : cycVert K i_prev ≠ cycVert K i_next := (cycVert_injective hK).ne (Fin.ne_of_val_ne
    (by have := iv.2; rw [hip_val, hin_val]; split_ifs <;> omega))
  have hnbr_eq : G.neighborFinset (cycVert K iv) = {cycVert K i_prev, cycVert K i_next} :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr hadj_prev)
        (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hadj_next)))
      (by rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hp_ne_n]) |>.symm
  obtain ⟨a, b, hab, haC, hbC, hva, hvb⟩ := exists_two_neighbors_of_isCycle_mem hC hvC
  have ha_mem : a ∈ ({cycVert K i_prev, cycVert K i_next} : Finset V) :=
    hnbr_eq ▸ (G.mem_neighborFinset _ _).mpr hva
  have hb_mem : b ∈ ({cycVert K i_prev, cycVert K i_next} : Finset V) :=
    hnbr_eq ▸ (G.mem_neighborFinset _ _).mpr hvb
  have hprevC : cycVert K i_prev ∈ C.support := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact (hab rfl).elim
    · exact haC
    · exact hbC
    · exact (hab rfl).elim
  have hnextC : cycVert K i_next ∈ C.support := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
    · exact (hab rfl).elim
    · exact hbC
    · exact haC
    · exact (hab rfl).elim
  let A : Finset (Fin K.length) := Finset.univ.filter fun i ↦ cycVert K i ∈ C.support
  have hAne : A.Nonempty := ⟨iv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩⟩
  have hD : 3 * (C.length / 2) < K.length := by omega
  have hdiam : ∀ i ∈ A, ∀ j ∈ A, finCycDist i j ≤ C.length / 2 := fun i hi j hj ↦ by
    obtain ⟨iC, hiC⟩ := exists_cycVert_of_mem_support hC (Finset.mem_filter.mp hi).2
    obtain ⟨jC, hjC⟩ := exists_cycVert_of_mem_support hC (Finset.mem_filter.mp hj).2
    exact (finCycDist_le_cycle_of_noMidCycle hK hC hK_noMid (by omega) hiC.symm hjC.symm).trans
      (by have := two_mul_finCycDist_le iC jC; omega)
  obtain ⟨i₀, hi₀A, d, hd_le, hj₀A, hsub, hshift_le⟩ :=
    exists_exact_cycInterval_of_diam_le hAne hD hdiam
  let j₀ : Fin K.length := ⟨(i₀.1 + d) % K.length, Nat.mod_lt _ (by omega)⟩
  have hj₀_val_mod : j₀.1 = if i₀.1 + d < K.length then i₀.1 + d else i₀.1 + d - K.length := by
    have := i₀.2; dsimp [j₀]; split_ifs with hsum
    · exact Nat.mod_eq_of_lt hsum
    · rw [show i₀.1 + d = (i₀.1 + d - K.length) + K.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  have hshift_j₀ : (finShift i₀ j₀).1 = d := by
    have := i₀.2; rw [finShift_val, hj₀_val_mod]; split_ifs <;> omega
  have hiv_shift : 0 < (finShift i₀ iv).1 ∧ (finShift i₀ iv).1 < d := by
    have hiv_le := hshift_le iv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩)
    have hprev_le := hshift_le i_prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprevC⟩)
    have hnext_le := hshift_le i_next (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnextC⟩)
    have hprev_shift : (finShift i₀ i_prev).1 =
        if (finShift i₀ iv).1 = 0 then K.length - 1 else (finShift i₀ iv).1 - 1 := by
      have := i₀.2; have := iv.2; rw [finShift_val, finShift_val, hip_val]
      split_ifs <;> omega
    have hnext_shift : (finShift i₀ i_next).1 =
        if (finShift i₀ iv).1 + 1 = K.length then 0 else (finShift i₀ iv).1 + 1 := by
      have := i₀.2; have := iv.2; rw [finShift_val, finShift_val, hin_val]
      split_ifs <;> omega
    have hne0 : (finShift i₀ iv).1 ≠ 0 := fun h0 ↦ by
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc h0).elim] at hprev_shift; omega
    have hned : (finShift i₀ iv).1 ≠ d := fun hd_eq ↦ by
      rw [ite_eq_right_iff.mpr fun hc ↦ by omega] at hnext_shift; omega
    omega
  have hd_ge2 : 2 ≤ d := by omega
  have h2d : 2 * d ≤ K.length := by omega
  obtain ⟨Plong, hPlong, hPlong_len, hPlong_supp⟩ :=
    cycArc_long_via_finShift hK hK.three_le_length i₀ j₀ d (by omega) h2d hshift_j₀
  have hi₀C : cycVert K i₀ ∈ C.support := (Finset.mem_filter.mp hi₀A).2
  have hj₀C : cycVert K j₀ ∈ C.support := (Finset.mem_filter.mp hj₀A).2
  obtain ⟨iC, hiC⟩ := exists_cycVert_of_mem_support hC hi₀C
  obtain ⟨jC, hjC⟩ := exists_cycVert_of_mem_support hC hj₀C
  have hi₀_ne_j₀ : i₀ ≠ j₀ := fun h ↦ by
    have : (finShift i₀ i₀).1 = (finShift i₀ j₀).1 := congrArg (fun x ↦ (finShift i₀ x).1) h
    rw [finShift_self, hshift_j₀] at this; omega
  have hiC_ne_jC : iC ≠ jC := fun h ↦
    hi₀_ne_j₀ (cycVert_injective hK (hiC.symm.trans (h ▸ hjC)))
  obtain ⟨C₁, C₂, hC₁, hC₂, -, -, hC₁_sub, hC₂_sub, hC_disj, -⟩ :=
    exists_arc_pair_of_isCycle hC hiC_ne_jC
  have hiv_ne_i₀ : cycVert K iv ≠ cycVert K i₀ := (cycVert_injective hK).ne fun h ↦ by
    have : (finShift i₀ iv).1 = (finShift i₀ i₀).1 := congrArg (fun x ↦ (finShift i₀ x).1) h
    rw [finShift_self] at this; omega
  have hiv_ne_j₀ : cycVert K iv ≠ cycVert K j₀ := (cycVert_injective hK).ne fun h ↦ by
    have : (finShift i₀ iv).1 = (finShift i₀ j₀).1 := congrArg (fun x ↦ (finShift i₀ x).1) h
    rw [hshift_j₀] at this; omega
  have hv_not_Plong : cycVert K iv ∉ Plong.support := fun hm ↦ by
    obtain ⟨t, ht_eq, ht_pos⟩ := hPlong_supp _ hm
    rw [cycVert_injective hK ht_eq] at ht_pos
    omega
  have hchoose_C : ∃ Q : G.Walk (cycVert K i₀) (cycVert K j₀),
      Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ C.support) ∧ cycVert K iv ∉ Q.support := by
    by_cases hv₁ : cycVert K iv ∈ C₁.support
    · refine ⟨C₂.copy hiC hjC, (Walk.isPath_copy ..).mpr hC₂,
        fun z hz ↦ hC₂_sub z (by simpa using hz), fun hv₂ ↦ ?_⟩
      rcases hC_disj (cycVert K iv) hv₁ (by simpa using hv₂) with h | h
      · exact hiv_ne_i₀ (h.trans hiC)
      · exact hiv_ne_j₀ (h.trans hjC)
    · exact ⟨C₁.copy hiC hjC, (Walk.isPath_copy ..).mpr hC₁,
        fun z hz ↦ hC₁_sub z (by simpa using hz), fun hv₁' ↦ hv₁ (by simpa using hv₁')⟩
  obtain ⟨Q, hQ, hQ_sub, hv_not_Q⟩ := hchoose_C
  have htail_disj : Plong.support.tail.Disjoint Q.reverse.support.tail :=
    List.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      have hzi₀ : z ≠ cycVert K i₀ := fun h ↦ by
        have hnd := hPlong.support_nodup; rw [walk_support_eq_cons, List.nodup_cons] at hnd
        exact hnd.1 (h ▸ hz₁)
      have hzj₀ : z ≠ cycVert K j₀ := fun h ↦ by
        have hnd := hQ.reverse.support_nodup; rw [walk_support_eq_cons, List.nodup_cons] at hnd
        exact hnd.1 (h ▸ hz₂)
      obtain ⟨t, rfl, ht_pos⟩ := hPlong_supp z (List.mem_of_mem_tail hz₁)
      have hzQ : cycVert K t ∈ Q.support := by
        have := List.mem_of_mem_tail hz₂; rwa [Walk.support_reverse, List.mem_reverse] at this
      have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hQ_sub _ hzQ⟩
      have ht_le := hshift_le t htA
      rcases ht_pos with h0 | hd_le
      · exact hzi₀ (congrArg (cycVert K) ((finShift_bijective i₀).injective
          (Fin.ext (h0.trans (finShift_self i₀).symm))))
      · exact hzj₀ (congrArg (cycVert K) ((finShift_bijective i₀).injective
          (Fin.ext (by omega))))
  have h1_Plong : 1 < Plong.length := by omega
  let C_big : G.Walk (cycVert K i₀) (cycVert K i₀) := Plong.append Q.reverse
  have hC_big : C_big.IsCycle := hPlong.isCycle_append hQ.reverse htail_disj (Or.inl h1_Plong)
  have hv_not_big : cycVert K iv ∉ C_big.support := fun hm ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hm
    exact hm.elim hv_not_Plong hv_not_Q
  have hQ_len_ge : d ≤ Q.length := by
    have h1 := finCycDist_le_walk_length_of_noMidCycle hK hK_noMid (by omega) Q
    have hdist_eq : finCycDist i₀ j₀ = d := by
      rw [← finCycDist_finShift i₀ i₀ j₀, finCycDist_def, finShift_self, hshift_j₀,
        ite_eq_left_iff.mpr fun hc ↦ (hc (Nat.zero_le _)).elim]; omega
    omega
  have hk_le_big : k ≤ C_big.length := by
    simp only [C_big, Walk.length_append, Walk.length_reverse, hPlong_len]; omega
  have hi₀_ne_iv : cycVert K i₀ ≠ cycVert K iv := hiv_ne_i₀.symm
  obtain ⟨e⟩ := hiso
  let emb : G.deleteVertex (cycVert K iv) ↪g H := e.toEmbedding.trans (deleteVertexEmbedding H w)
  let C_H : H.Walk (emb ⟨cycVert K i₀, hi₀_ne_iv⟩) (emb ⟨cycVert K i₀, hi₀_ne_iv⟩) :=
    (liftWalkDeleteVertex C_big hi₀_ne_iv hi₀_ne_iv hv_not_big).map emb.toHom
  have hCH : C_H.IsCycle := (isCycle_map_iff_of_injective emb.toHom emb.injective).mpr
    (liftWalkDeleteVertex_isCycle hC_big hi₀_ne_iv hv_not_big)
  have hCH_len : C_H.length = C_big.length := by simp [C_H]
  have hCH_even : Even C_H.length :=
    hCH_len ▸ (isBipartite_iff_forall_walk_even.mp hG) _ C_big
  have hle := three_mul_even_isCycle_length_add_twelve_le hV hW hG hH hk hGH hCH hCH_even
  omega

/-!
### 3. White-Vertex Coloring and Theorem `\label{thm bipartite}` (`main.tex:152-154, 665-685`)
-/

/-- The maximum finite graph distance between any pair of reachable vertices in `X` (`0` if `X`
has no edges or is empty). -/
noncomputable def maxFinDist {U : Type*} (X : SimpleGraph U) : ℕ :=
  sSup {d : ℕ | ∃ x y : U, X.Reachable x y ∧ X.dist x y = d}

theorem maxFinDist_def {U : Type*} (X : SimpleGraph U) :
    maxFinDist X = sSup {d : ℕ | ∃ x y : U, X.Reachable x y ∧ X.dist x y = d} := by
  rfl

private lemma maxFinDist_bddAbove {U : Type*} [Finite U] (X : SimpleGraph U) :
    BddAbove {d : ℕ | ∃ x y : U, X.Reachable x y ∧ X.dist x y = d} := by
  have := Fintype.ofFinite U
  refine ⟨Fintype.card U, ?_⟩
  rintro d ⟨x, y, hr, rfl⟩
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  have hlt := hp.length_lt
  omega

theorem maxFinDist_eq_of_iso {U W : Type*} {X : SimpleGraph U} {Y : SimpleGraph W} (e : X ≃g Y) :
    maxFinDist X = maxFinDist Y := by
  have hset : {d : ℕ | ∃ x y : U, X.Reachable x y ∧ X.dist x y = d} =
      {d : ℕ | ∃ x y : W, Y.Reachable x y ∧ Y.dist x y = d} := by
    ext d; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hr, rfl⟩
      exact ⟨e x, e y, e.reachable_iff.mpr hr, e.dist_eq x y⟩
    · rintro ⟨x, y, hr, rfl⟩
      refine ⟨e.symm x, e.symm y, e.symm.reachable_iff.mpr hr, ?_⟩
      simp [e.symm.dist_eq x y]
  simp [maxFinDist_def, hset]

private lemma le_maxFinDist_of_reachable {U : Type*} [Finite U] {X : SimpleGraph U} {x y : U}
    (hr : X.Reachable x y) {d : ℕ} (hd : d ≤ X.dist x y) :
    d ≤ maxFinDist X :=
  hd.trans (le_csSup (maxFinDist_bddAbove X) ⟨x, y, hr, rfl⟩)

private lemma maxFinDist_le_of_forall_reachable {U : Type*} {X : SimpleGraph U}
    {B : ℕ} (hB : ∀ x y : U, X.Reachable x y → X.dist x y ≤ B) :
    maxFinDist X ≤ B := by
  rw [maxFinDist_def]
  exact csSup_le' fun d ⟨x, y, hr, hd⟩ ↦ hd ▸ hB x y hr

private lemma cyc_del_reach_dist {U : Type*} {X : SimpleGraph U} {u₀ : U}
    {cyc : X.Walk u₀ u₀} (hcyc : cyc.IsCycle) (i₀ : Fin cyc.length) :
    ∀ k : ℕ, ∀ a b : Fin cyc.length,
      1 ≤ (finShift i₀ a).1 → (finShift i₀ a).1 ≤ (finShift i₀ b).1 →
      (finShift i₀ b).1 ≤ cyc.length - 1 →
      (finShift i₀ b).1 - (finShift i₀ a).1 = k →
      ∃ (ha : cycVert cyc a ≠ cycVert cyc i₀) (hb : cycVert cyc b ≠ cycVert cyc i₀),
        (X.deleteVertex (cycVert cyc i₀)).Reachable ⟨cycVert cyc a, ha⟩ ⟨cycVert cyc b, hb⟩ ∧
        (X.deleteVertex (cycVert cyc i₀)).dist ⟨cycVert cyc a, ha⟩ ⟨cycVert cyc b, hb⟩ ≤ k
  | 0, a, b, ha1, hab, _, hk => by
    have hshift_eq : finShift i₀ a = finShift i₀ b := Fin.ext (by omega)
    obtain rfl : a = b := (finShift_bijective i₀).injective hshift_eq
    have ha_ne : cycVert cyc a ≠ cycVert cyc i₀ := (cycVert_injective hcyc).ne fun h ↦ by
      subst h; rw [finShift_self] at ha1; omega
    exact ⟨ha_ne, ha_ne, Reachable.rfl, by simp⟩
  | k + 1, a, b, ha1, hab, hb_le, hk => by
    have ha := a.2; have hi₀ := i₀.2; have h3 := hcyc.three_le_length
    let a' : Fin cyc.length := ⟨(a.1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
    have ha'_val : a'.1 = if a.1 + 1 = cyc.length then 0 else a.1 + 1 := by
      dsimp [a']; split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have ha_lt : (finShift i₀ a).1 + 1 < cyc.length := by omega
    have ha'_shift : (finShift i₀ a').1 = (finShift i₀ a).1 + 1 := by
      rw [finShift_val] at ha1 ha_lt ⊢
      rw [finShift_val, ha'_val]
      split_ifs at ha1 ha_lt ⊢ <;> omega
    have hadj : X.Adj (cycVert cyc a) (cycVert cyc a') := by
      change X.Adj (cyc.getVert a.1) (cyc.getVert a'.1)
      rw [ha'_val]; split_ifs with h
      · have hadj_last := cyc.adj_getVert_succ (i := a.1) ha
        rw [h, Walk.getVert_length] at hadj_last
        rwa [Walk.getVert_zero]
      · exact cyc.adj_getVert_succ ha
    obtain ⟨ha'_ne, hb_ne, hreach', hdist'⟩ := cyc_del_reach_dist hcyc i₀ k a' b
      (by omega) (by omega) hb_le (by omega)
    have ha_ne : cycVert cyc a ≠ cycVert cyc i₀ := (cycVert_injective hcyc).ne fun h ↦ by
      subst h; rw [finShift_self] at ha1; omega
    have hadj_del : (X.deleteVertex (cycVert cyc i₀)).Adj
        ⟨cycVert cyc a, ha_ne⟩ ⟨cycVert cyc a', ha'_ne⟩ := hadj
    refine ⟨ha_ne, hb_ne, hadj_del.reachable.trans hreach', ?_⟩
    have htri := hadj_del.reachable.dist_triangle_left ⟨cycVert cyc b, hb_ne⟩
    have hstep : (X.deleteVertex (cycVert cyc i₀)).dist
        ⟨cycVert cyc a, ha_ne⟩ ⟨cycVert cyc a', ha'_ne⟩ = 1 :=
      dist_eq_one_iff_adj.mpr hadj_del
    omega

private lemma cyc_prev_next {U : Type*} {X : SimpleGraph U} {u₀ : U}
    {cyc : X.Walk u₀ u₀} (hcyc : cyc.IsCycle) (i : Fin cyc.length) :
    let p : Fin cyc.length :=
      ⟨(i.1 + cyc.length - 1) % cyc.length, Nat.mod_lt _ (by have := hcyc.three_le_length; omega)⟩
    let q : Fin cyc.length :=
      ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ (by have := hcyc.three_le_length; omega)⟩
    p.1 = (if i.1 = 0 then cyc.length - 1 else i.1 - 1) ∧
    q.1 = (if i.1 + 1 = cyc.length then 0 else i.1 + 1) ∧
    finCycDist i p = 1 ∧ finCycDist i q = 1 ∧
    (finShift i q).1 = 1 ∧ (finShift i p).1 = cyc.length - 1 ∧
    cycVert cyc p ≠ cycVert cyc q ∧
    X.Adj (cycVert cyc i) (cycVert cyc p) ∧ X.Adj (cycVert cyc i) (cycVert cyc q) := by
  have h3 := hcyc.three_le_length; have hi := i.2
  let p : Fin cyc.length := ⟨(i.1 + cyc.length - 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
  let q : Fin cyc.length := ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
  have hp_val : p.1 = if i.1 = 0 then cyc.length - 1 else i.1 - 1 := by
    dsimp [p]; split_ifs with h
    · rw [h, show 0 + cyc.length - 1 = cyc.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show i.1 + cyc.length - 1 = (i.1 - 1) + cyc.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hq_val : q.1 = if i.1 + 1 = cyc.length then 0 else i.1 + 1 := by
    dsimp [q]; split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hp_val, hq_val, by rw [finCycDist_def, hp_val]; split_ifs <;> omega,
    by rw [finCycDist_def, hq_val]; split_ifs <;> omega,
    by rw [finShift_val, hq_val]; split_ifs <;> omega,
    by rw [finShift_val, hp_val]; split_ifs <;> omega,
    (cycVert_injective hcyc).ne (Fin.ne_of_val_ne (by rw [hp_val, hq_val]; split_ifs <;> omega)),
    ?_, ?_⟩
  · change X.Adj (cyc.getVert i.1) (cyc.getVert p.1)
    rw [hp_val]; split_ifs with h
    · have h' := cyc.adj_getVert_succ (i := cyc.length - 1) (by omega)
      rw [show cyc.length - 1 + 1 = cyc.length by omega, Walk.getVert_length] at h'
      change X.Adj (cyc.getVert i.1) (cyc.getVert (cyc.length - 1))
      rw [h, Walk.getVert_zero]; exact h'.symm
    · have h' := cyc.adj_getVert_succ (i := i.1 - 1) (by omega)
      rw [show i.1 - 1 + 1 = i.1 by omega] at h'; exact h'.symm
  · change X.Adj (cyc.getVert i.1) (cyc.getVert q.1)
    rw [hq_val]; split_ifs with h
    · have h' := cyc.adj_getVert_succ (i := i.1) hi
      rw [h, Walk.getVert_length] at h'; rwa [Walk.getVert_zero]
    · exact cyc.adj_getVert_succ hi

private lemma cycle_length_sub_two_le_maxFinDist_deleteVertex {U : Type*} [Finite U]
    {X : SimpleGraph U} {u₀ : U} {cyc : X.Walk u₀ u₀} (hcyc : cyc.IsCycle)
    (i₀ : Fin cyc.length)
    (hmin : ∀ (z : U) (c : X.Walk z z), c.IsCycle → cycVert cyc i₀ ∈ c.support →
      cyc.length ≤ c.length) :
    cyc.length - 2 ≤ maxFinDist (X.deleteVertex (cycVert cyc i₀)) := by
  have h3 := hcyc.three_le_length
  obtain ⟨-, -, -, -, hq_sh, hp_sh, hpq_ne, hadjp, hadjq⟩ := cyc_prev_next hcyc i₀
  let i₁ : Fin cyc.length := ⟨(i₀.1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
  let i₂ : Fin cyc.length := ⟨(i₀.1 + cyc.length - 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
  have hq_sh' : (finShift i₀ i₁).1 = 1 := hq_sh
  have hp_sh' : (finShift i₀ i₂).1 = cyc.length - 1 := hp_sh
  obtain ⟨hi₁_ne, hi₂_ne, hreach, -⟩ :=
    cyc_del_reach_dist hcyc i₀ (cyc.length - 2) i₁ i₂ (by omega) (by omega) (by omega) (by omega)
  refine le_maxFinDist_of_reachable hreach ?_
  obtain ⟨P, hP, hP_len⟩ := hreach.exists_path_of_dist
  let P' : X.Walk (cycVert cyc i₁) (cycVert cyc i₂) := P.map ⟨Subtype.val, id⟩
  have hP' : P'.IsPath := hP.map Subtype.val_injective
  have hv_not : cycVert cyc i₀ ∉ P'.support := fun hm ↦ by
    rw [Walk.support_map] at hm
    obtain ⟨z, -, hz⟩ := List.mem_map.mp hm
    exact z.2 hz
  have hcyc_new := isCycle_cons_concat hP' hpq_ne.symm hv_not hadjq hadjp
  have hle := hmin _ _ hcyc_new (Walk.start_mem_support _)
  simp only [Walk.length_cons, Walk.length_concat, P', Walk.length_map, hP_len] at hle
  omega

private lemma exists_cons_of_walk_ne {U : Type*} {X : SimpleGraph U} {a b : U}
    (P : X.Walk a b) (hab : a ≠ b) (hP : P.IsPath) :
    ∃ (c : U) (_ : X.Adj a c) (Q : X.Walk c b),
      Q.IsPath ∧ a ∉ Q.support ∧ Q.length + 1 = P.length ∧
      ∀ w ∈ Q.support, w ∈ P.support := by
  cases P with
  | nil => exact absurd rfl hab
  | cons hadj Q =>
    rw [Walk.cons_isPath_iff] at hP
    exact ⟨_, hadj, Q, hP.1, hP.2, by simp, fun w hw ↦ List.mem_cons_of_mem _ hw⟩

private lemma exists_white_vertex_maxFinDist_deleteVertex_le {U : Type*} [Fintype U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {n k : ℕ} (hU : Fintype.card U = n)
    {u₀ : U} {cyc : X.Walk u₀ u₀} (hcyc : cyc.IsCycle)
    (hnoMid : NoMidCycle X n cyc.length) (hk : 5 * n + 12 ≤ 6 * k) (hkM : k ≤ cyc.length)
    {A_U : Finset U} (hA_card : A_U.card = k) (hA_sub : ∀ x ∈ A_U, x ∈ cyc.support) :
    ∃ v ∈ A_U, X.degree v = 2 ∧ maxFinDist (X.deleteVertex v) ≤ cyc.length - 2 := by
  classical
  have h3 := hcyc.three_le_length
  have hM_le_n : cyc.length ≤ n := by
    have hle := Finset.card_le_univ cyc.support.toFinset
    rwa [support_toFinset_card_of_isCycle hcyc, hU] at hle
  have hn12 : 12 ≤ n := by omega
  have hkM' : 5 * n + 12 ≤ 6 * cyc.length := by omega
  have : NeZero cyc.length := ⟨by omega⟩
  let OutSet : Set U := {z : U | z ∉ cyc.support}
  let X_out := X.induce OutSet
  have hOut_filt : (Finset.univ.filter fun z : U ↦ z ∉ cyc.support).card = n - cyc.length := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
      (p := fun z ↦ z ∈ cyc.support)
    have hcyc_card : (Finset.univ.filter fun z : U ↦ z ∈ cyc.support).card = cyc.length := by
      rw [show (Finset.univ.filter fun z : U ↦ z ∈ cyc.support) = cyc.support.toFinset by
        ext z; simp, support_toFinset_card_of_isCycle hcyc]
    rw [Finset.card_univ, hU, hcyc_card] at hsplit; omega
  have hOut_card : Fintype.card OutSet = n - cyc.length := by
    rw [Fintype.card_of_subtype (Finset.univ.filter fun z : U ↦ z ∉ cyc.support)
      (fun z ↦ by simp [OutSet]), hOut_filt]
  have hsum_comp : ∑ B : X_out.ConnectedComponent, B.supp.ncard = n - cyc.length := by
    have hfib : (∑ B : X_out.ConnectedComponent,
        (Finset.univ.filter fun z : OutSet ↦ X_out.connectedComponentMk z = B).card) =
        n - cyc.length := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := X_out.connectedComponentMk)
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, hOut_card]
    rw [← hfib]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hEq : (Finset.univ.filter fun z : OutSet ↦ X_out.connectedComponentMk z = B) =
        B.supp.toFinset := by ext z; simp [ConnectedComponent.mem_supp_iff]
    rw [hEq, ← Set.ncard_coe_finset, Set.coe_toFinset]
  have hB_pos : ∀ B : X_out.ConnectedComponent, 1 ≤ B.supp.ncard := fun B ↦
    B.nonempty_supp.ncard_pos (Set.toFinite _)
  have hB_le : ∀ B : X_out.ConnectedComponent, B.supp.ncard ≤ n - cyc.length := fun B ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ B)).trans hsum_comp.le
  let N_B (B : X_out.ConnectedComponent) : Finset (Fin cyc.length) :=
    Finset.univ.filter fun i ↦ ∃ z : OutSet, z ∈ B.supp ∧ X.Adj (cycVert cyc i) z.1
  have hB_D : ∀ B : X_out.ConnectedComponent, 3 * (B.supp.ncard + 1) < cyc.length := fun B ↦ by
    have := hB_le B; omega
  have hN_diam : ∀ B : X_out.ConnectedComponent, ∀ i ∈ N_B B, ∀ j ∈ N_B B,
      finCycDist i j ≤ B.supp.ncard + 1 := by
    intro B i hi j hj
    obtain ⟨z₁, hz₁B, hadj₁⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨z₂, hz₂B, hadj₂⟩ := (Finset.mem_filter.mp hj).2
    have hreach : X_out.Reachable z₁ z₂ := by
      rw [← ConnectedComponent.eq, (ConnectedComponent.mem_supp_iff B z₁).mp hz₁B,
        (ConnectedComponent.mem_supp_iff B z₂).mp hz₂B]
    obtain ⟨P, hP, -⟩ := hreach.exists_path_of_dist
    have hP_sub : P.support.toFinset ⊆ B.supp.toFinset := fun w hw ↦ by
      rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
      have hr : X_out.Reachable z₁ w := (P.takeUntil w (List.mem_toFinset.mp hw)).reachable
      rw [← ConnectedComponent.eq] at hr
      exact hr.symm.trans ((ConnectedComponent.mem_supp_iff B z₁).mp hz₁B)
    have hP_len : P.length + 1 ≤ B.supp.ncard := by
      have hcard := Finset.card_le_card hP_sub
      rwa [List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support,
        ← Set.ncard_coe_finset, Set.coe_toFinset] at hcard
    let W : X.Walk (cycVert cyc i) (cycVert cyc j) :=
      .cons hadj₁ ((P.map ⟨Subtype.val, id⟩).concat hadj₂.symm)
    have hW_len : W.length ≤ B.supp.ncard + 1 := by
      simp only [W, Walk.length_cons, Walk.length_concat, Walk.length_map]; omega
    exact (finCycDist_le_walk_length_of_noMidCycle hcyc hnoMid hkM' W).trans hW_len
  have hred_exists : ∀ B : X_out.ConnectedComponent,
      ∃ R : Finset (Fin cyc.length), R.card ≤ 5 * B.supp.ncard ∧
        ∀ j ∈ N_B B, ∀ i : Fin cyc.length, finCycDist i j ≤ B.supp.ncard → i ∈ R := by
    intro B; set b := B.supp.ncard
    by_cases hNB : (N_B B).Nonempty
    · obtain ⟨i₀, -, d, hd, -, hsub, -⟩ :=
        exists_exact_cycInterval_of_diam_le hNB (hB_D B) (hN_diam B)
      have hb_pos := hB_pos B; have hBD := hB_D B
      let s₀ : Fin cyc.length := ⟨(i₀.1 + cyc.length - b) % cyc.length, Nat.mod_lt _ (by omega)⟩
      have hs₀_val : s₀.1 = if b ≤ i₀.1 then i₀.1 - b else i₀.1 + cyc.length - b := by
        have := i₀.2; dsimp [s₀]; split_ifs with h
        · rw [show i₀.1 + cyc.length - b = (i₀.1 - b) + cyc.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      refine ⟨cycInterval s₀ (d + 2 * b),
        (cycInterval_card_le s₀ (d + 2 * b)).trans (by omega), fun j hj i hij ↦ ?_⟩
      have hjI : j ∈ cycInterval i₀ d := hsub hj
      rw [mem_cycInterval_iff_finShift (by omega)] at hjI
      rw [mem_cycInterval_iff_finShift (by omega)]
      have hshift_j : (finShift s₀ j).1 = b + (finShift i₀ j).1 := by
        have := i₀.2; have := j.2; rw [finShift_val, hs₀_val]; rw [finShift_val] at hjI ⊢
        split_ifs at hjI ⊢ <;> omega
      rw [← finCycDist_finShift s₀ i j, finCycDist_def] at hij
      have hsi := (finShift s₀ i).2; have hsj := (finShift s₀ j).2
      split_ifs at hij <;> omega
    · exact ⟨∅, Nat.zero_le _, fun j hj ↦ False.elim (hNB ⟨j, hj⟩)⟩
  choose redOf hred_card hred_cov using hred_exists
  let Red : Finset (Fin cyc.length) := Finset.univ.biUnion redOf
  have hRed_card : Red.card ≤ 5 * (n - cyc.length) := calc
    Red.card ≤ ∑ B : X_out.ConnectedComponent, (redOf B).card := Finset.card_biUnion_le
    _ ≤ ∑ B : X_out.ConnectedComponent, 5 * B.supp.ncard := Finset.sum_le_sum fun B _ ↦ hred_card B
    _ = 5 * ∑ B : X_out.ConnectedComponent, B.supp.ncard := (Finset.mul_sum ..).symm
    _ = 5 * (n - cyc.length) := by rw [hsum_comp]
  let A_cyc : Finset (Fin cyc.length) := Finset.univ.filter fun i ↦ cycVert cyc i ∈ A_U
  have hA_cyc_card : A_cyc.card = k := by
    have hbij : A_cyc.image (cycVert cyc) = A_U := by
      ext x; simp only [A_cyc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ ?_⟩
      obtain ⟨i, rfl⟩ := exists_cycVert_of_mem_support hcyc (hA_sub x hx); exact ⟨i, hx, rfl⟩
    rwa [← hbij, Finset.card_image_of_injective _ (cycVert_injective hcyc)] at hA_card
  have hsdiff : (A_cyc \ Red).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro hsub
    have hle : k ≤ 5 * (n - cyc.length) := hA_cyc_card ▸ (Finset.card_le_card hsub).trans hRed_card
    omega
  obtain ⟨i₀, hi₀_diff⟩ := hsdiff
  obtain ⟨hi₀A, hi₀_not_Red⟩ := Finset.mem_sdiff.mp hi₀_diff
  have hi₀_U : cycVert cyc i₀ ∈ A_U := (Finset.mem_filter.mp hi₀A).2
  have hi₀_not_red : ∀ B : X_out.ConnectedComponent, i₀ ∉ redOf B := fun B hB ↦
    hi₀_not_Red (Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, hB⟩)
  have hno_out_adj : ∀ z : U, X.Adj (cycVert cyc i₀) z → z ∈ cyc.support := fun z hadj ↦ by
    by_contra hz_out
    let z' : OutSet := ⟨z, hz_out⟩
    exact hi₀_not_red (X_out.connectedComponentMk z') (hred_cov _ i₀
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z', (ConnectedComponent.mem_supp_iff _ _).mpr rfl,
        hadj⟩) i₀ (by simp))
  let v₀ : U := cycVert cyc i₀
  obtain ⟨hp_val, hq_val, hdp, hdq, -, -, hpq_ne, hadjp, hadjq⟩ := cyc_prev_next hcyc i₀
  let i₁ : Fin cyc.length := ⟨(i₀.1 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
  let i₂ : Fin cyc.length := ⟨(i₀.1 + cyc.length - 1) % cyc.length, Nat.mod_lt _ (by omega)⟩
  have hnbr_eq : X.neighborFinset v₀ = {cycVert cyc i₂, cycVert cyc i₁} := by
    ext u; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hadj ↦ ?_, fun hu ↦ hu.elim (· ▸ hadjp) (· ▸ hadjq)⟩
    obtain ⟨j, rfl⟩ := exists_cycVert_of_mem_support hcyc (hno_out_adj u hadj)
    have hdist := (adj_cycVert_iff_of_noMidCycle hcyc hnoMid hkM' i₀ j).mp hadj
    have hj := j.2; have hi₀ := i₀.2; rw [finCycDist_def] at hdist
    have hpv : i₂.1 = if i₀.1 = 0 then cyc.length - 1 else i₀.1 - 1 := hp_val
    have hqv : i₁.1 = if i₀.1 + 1 = cyc.length then 0 else i₀.1 + 1 := hq_val
    rcases (by rw [hpv, hqv]; split_ifs at hdist ⊢ <;> omega : j.1 = i₂.1 ∨ j.1 = i₁.1) with
      h1 | h2
    · exact Or.inl (congrArg (cycVert cyc) (Fin.ext h1))
    · exact Or.inr (congrArg (cycVert cyc) (Fin.ext h2))
  have hdeg : X.degree v₀ = 2 := by
    rw [← X.card_neighborFinset_eq_degree, hnbr_eq, Finset.card_pair hpq_ne]
  refine ⟨v₀, hi₀_U, hdeg, maxFinDist_le_of_forall_reachable fun x y hxy ↦ ?_⟩
  obtain ⟨P, hP, hP_len⟩ := hxy.exists_path_of_dist
  by_cases hP_cyc : ∃ w ∈ P.support, w.1 ∈ cyc.support
  · obtain ⟨w_cyc, hw_P, hw_supp⟩ := hP_cyc
    have lift_reach_out : ∀ {a b : {u : U // u ≠ v₀}} (W : (X.deleteVertex v₀).Walk a b),
        (∀ w ∈ W.support, w.1 ∈ OutSet) →
        ∀ ha : a.1 ∈ OutSet, ∀ hb : b.1 ∈ OutSet, X_out.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b W; induction W with
      | nil => intro _ _ _; exact Reachable.rfl
      | @cons a c b hadj W' ih =>
        intro hW ha hb; have hc : c.1 ∈ OutSet := hW c (by simp)
        have hadj' : X_out.Adj ⟨a.1, ha⟩ ⟨c.1, hc⟩ := hadj
        exact hadj'.reachable.trans (ih (fun w hw ↦ hW w (by simp [hw])) hc hb)
    have proj_bound : ∀ z : {u : U // u ≠ v₀},
        (X.deleteVertex v₀).Reachable z w_cyc →
        ∃ (i_z : Fin cyc.length) (hz_ne : cycVert cyc i_z ≠ v₀) (b_z : ℕ),
          (X.deleteVertex v₀).Reachable z ⟨cycVert cyc i_z, hz_ne⟩ ∧
          (X.deleteVertex v₀).dist z ⟨cycVert cyc i_z, hz_ne⟩ ≤ b_z ∧
          b_z + 1 ≤ (finShift i₀ i_z).1 ∧ (finShift i₀ i_z).1 ≤ cyc.length - 1 - b_z := by
      intro z hz_reach; obtain ⟨W⟩ := hz_reach
      obtain ⟨v_z, W₁, -, hv_z_supp, -, hfirst⟩ :=
        first_mem_walk_support {u : {a : U // a ≠ v₀} | u.1 ∈ cyc.support} W hw_supp
      obtain ⟨i_z, hi_z_eq⟩ := exists_cycVert_of_mem_support hcyc hv_z_supp
      have hz_ne : cycVert cyc i_z ≠ v₀ := hi_z_eq ▸ v_z.2
      have hvz_eq : v_z = ⟨cycVert cyc i_z, hz_ne⟩ := Subtype.ext hi_z_eq.symm
      have hi_z_ne : i_z ≠ i₀ := fun h ↦ hz_ne (congrArg (cycVert cyc) h)
      have hshift_pos : 1 ≤ (finShift i₀ i_z).1 := by
        by_contra hlt; push Not at hlt
        exact hi_z_ne ((finShift_bijective i₀).injective (Fin.ext (by rw [finShift_self]; omega)))
      have hshift_le : (finShift i₀ i_z).1 ≤ cyc.length - 1 := by
        have := (finShift i₀ i_z).2; omega
      let P₁ := W₁.bypass
      by_cases hz_cyc : z.1 ∈ cyc.support
      · have hzv : z = v_z := hfirst z W₁.start_mem_support hz_cyc
        refine ⟨i_z, hz_ne, 0, hzv ▸ hvz_eq ▸ Reachable.rfl, by rw [hzv, hvz_eq]; simp,
          by omega, by omega⟩
      · have hne_zv : v_z ≠ z := fun h ↦ hz_cyc (h ▸ hv_z_supp)
        obtain ⟨u', hadj_del, Q_out, hQ_out, hvz_not_Q, hlen_Q, hQ_mem⟩ :=
          exists_cons_of_walk_ne P₁.reverse hne_zv W₁.bypass_isPath.reverse
        have hQ_out_supp : ∀ w ∈ Q_out.support, w.1 ∈ OutSet := fun w hw hw_cyc ↦
          hvz_not_Q ((hfirst w (W₁.support_bypass_subset_support
            ((Walk.support_reverse P₁ ▸ List.mem_reverse.mp) (hQ_mem w hw))) hw_cyc) ▸ hw)
        have hu'_out : u'.1 ∈ OutSet := hQ_out_supp u' Q_out.start_mem_support
        let u'_out : OutSet := ⟨u'.1, hu'_out⟩
        let B := X_out.connectedComponentMk u'_out
        have hQ_sub : Q_out.support.toFinset.image Subtype.val ⊆
            B.supp.toFinset.image Subtype.val := fun a ha ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
          have hw_Q : w ∈ Q_out.support := List.mem_toFinset.mp hw
          have hw_out := hQ_out_supp w hw_Q
          have hr_out := lift_reach_out (Q_out.takeUntil w hw_Q)
            (fun y hy ↦ hQ_out_supp y (Q_out.support_takeUntil_subset_support hw_Q hy))
            hu'_out hw_out
          have hw_B : (⟨w.1, hw_out⟩ : OutSet) ∈ B.supp :=
            (ConnectedComponent.mem_supp_iff B _).mpr (ConnectedComponent.eq.mpr hr_out).symm
          exact Finset.mem_image.mpr ⟨⟨w.1, hw_out⟩, Set.mem_toFinset.mpr hw_B, rfl⟩
        have hQ_len : Q_out.length + 1 ≤ B.supp.ncard := by
          have hcard := Finset.card_le_card hQ_sub
          rwa [Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_image_of_injective _ Subtype.val_injective,
            List.toFinset_card_of_nodup hQ_out.support_nodup, Walk.length_support,
            ← Set.ncard_coe_finset, Set.coe_toFinset] at hcard
        have hP₁_len : P₁.length ≤ B.supp.ncard := by rw [Walk.length_reverse] at hlen_Q; omega
        have hi_z_NB : i_z ∈ N_B B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u'_out,
          (ConnectedComponent.mem_supp_iff B u'_out).mpr rfl,
          by simpa [hi_z_eq] using (hadj_del : X.Adj v_z.1 u'.1)⟩
        have hdist_noRed : B.supp.ncard + 1 ≤ finCycDist i₀ i_z := by
          by_contra hlt; push Not at hlt
          exact hi₀_not_red B (hred_cov B i_z hi_z_NB i₀ (by omega))
        have hfin_eq : finCycDist i₀ i_z =
            min (finShift i₀ i_z).1 (cyc.length - (finShift i₀ i_z).1) := by
          rw [← finCycDist_finShift i₀ i₀ i_z, finCycDist_def, finShift_self,
            ite_eq_left_iff.mpr fun hc ↦ (hc (Nat.zero_le _)).elim]
          simp
        have hdist_z : (X.deleteVertex v₀).dist z ⟨cycVert cyc i_z, hz_ne⟩ ≤ B.supp.ncard :=
          (SimpleGraph.dist_le (P₁.copy rfl hvz_eq)).trans (by simpa using hP₁_len)
        refine ⟨i_z, hz_ne, B.supp.ncard, (P₁.copy rfl hvz_eq).reachable, hdist_z, ?_, ?_⟩ <;>
          omega
    have h_side : ∀ {a b : {u : U // u ≠ v₀}} (ia ib : Fin cyc.length)
        (ha : cycVert cyc ia ≠ v₀) (hb : cycVert cyc ib ≠ v₀) (ba bb : ℕ),
        (X.deleteVertex v₀).Reachable a ⟨cycVert cyc ia, ha⟩ →
        (X.deleteVertex v₀).dist a ⟨cycVert cyc ia, ha⟩ ≤ ba →
        ba + 1 ≤ (finShift i₀ ia).1 →
        (X.deleteVertex v₀).Reachable b ⟨cycVert cyc ib, hb⟩ →
        (X.deleteVertex v₀).dist b ⟨cycVert cyc ib, hb⟩ ≤ bb →
        (finShift i₀ ib).1 ≤ cyc.length - 1 - bb →
        (finShift i₀ ia).1 ≤ (finShift i₀ ib).1 →
        (X.deleteVertex v₀).dist a b ≤ cyc.length - 2 := by
      intro a b ia ib ha hb ba bb hra hda ha_lo hrb hdb hb_hi hab_sh
      obtain ⟨ha', hb', hrm, hdm⟩ := cyc_del_reach_dist hcyc i₀
        ((finShift i₀ ib).1 - (finShift i₀ ia).1) ia ib (by omega) hab_sh (by omega) rfl
      have hrm' : (X.deleteVertex v₀).Reachable ⟨cycVert cyc ia, ha⟩ ⟨cycVert cyc ib, hb⟩ := hrm
      have hdm' : (X.deleteVertex v₀).dist ⟨cycVert cyc ia, ha⟩ ⟨cycVert cyc ib, hb⟩ ≤
          (finShift i₀ ib).1 - (finShift i₀ ia).1 := hdm
      have ht1 := hra.dist_triangle_left b
      have ht2 := hrm'.dist_triangle_left b
      have hdb' : (X.deleteVertex v₀).dist ⟨cycVert cyc ib, hb⟩ b ≤ bb := by
        rw [SimpleGraph.dist_comm]; exact hdb
      omega
    obtain ⟨i_x, hx_ne, b_x, hrx, hdx, hbx_lo, hbx_hi⟩ :=
      proj_bound x (P.takeUntil w_cyc hw_P).reachable
    obtain ⟨i_y, hy_ne, b_y, hry, hdy, hby_lo, hby_hi⟩ :=
      proj_bound y (P.reverse.takeUntil w_cyc (by simpa using hw_P)).reachable
    by_cases hxy_sh : (finShift i₀ i_x).1 ≤ (finShift i₀ i_y).1
    · exact h_side i_x i_y hx_ne hy_ne b_x b_y hrx hdx hbx_lo hry hdy hby_hi hxy_sh
    · rw [SimpleGraph.dist_comm]
      exact h_side i_y i_x hy_ne hx_ne b_y b_x hry hdy hby_lo hrx hdx hbx_hi (by omega)
  · push Not at hP_cyc
    have hP_sub : P.support.toFinset.image Subtype.val ⊆
        (Finset.univ.filter fun z : U ↦ z ∉ cyc.support) := fun a ha ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_cyc w (List.mem_toFinset.mp hw)⟩
    have hcard := Finset.card_le_card hP_sub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support, hP_len, hOut_filt] at hcard
    omega

private lemma mem_support_large_cycle_of_commonCard {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k) {uK : V} {K : G.Walk uK uK} (hK : K.IsCycle) (hkK : k ≤ K.length)
    {v : V} {w : W} (hiso : Nonempty (G.deleteVertex v ≃g H.deleteVertex w)) : v ∈ K.support := by
  classical
  by_contra hv_not_K
  have huK : uK ≠ v := fun h ↦ hv_not_K (h ▸ K.start_mem_support)
  obtain ⟨e⟩ := hiso
  let emb : G.deleteVertex v ↪g H := e.toEmbedding.trans (deleteVertexEmbedding H w)
  let K_H : H.Walk (emb ⟨uK, huK⟩) (emb ⟨uK, huK⟩) :=
    (liftWalkDeleteVertex K huK huK hv_not_K).map emb.toHom
  have hKH : K_H.IsCycle := (isCycle_map_iff_of_injective emb.toHom emb.injective).mpr
    (liftWalkDeleteVertex_isCycle hK huK hv_not_K)
  have hKH_len : K_H.length = K.length := by simp [K_H]
  have hKH_even : Even K_H.length := hKH_len ▸ (isBipartite_iff_forall_walk_even.mp hG) uK K
  have hle := three_mul_even_isCycle_length_add_twelve_le hV hW hG hH hk hGH hKH hKH_even
  have hn12 : 12 ≤ n := by
    have := hK.three_le_length; have hcard := Finset.card_le_univ K.support.toFinset
    rw [support_toFinset_card_of_isCycle hK, hV] at hcard; omega
  omega

private lemma exists_smallest_large_isCycle_with_min {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k)
    (hGH : G.HasCommonCards H k) :
    ∃ (u₀ : V) (K : G.Walk u₀ u₀), K.IsCycle ∧ k ≤ K.length ∧ NoMidCycle G n K.length ∧
      ∀ (z : V) (c : G.Walk z z), c.IsCycle → k ≤ c.length → K.length ≤ c.length := by
  classical
  let P : ℕ → Prop := fun m ↦ k ≤ m ∧ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m
  have hex : ∃ m, P m := by
    obtain ⟨u, c, hc, hkm⟩ := exists_large_isCycle_of_bipartite_commonCards hV hW hG hH hk hGH
    exact ⟨c.length, hkm, u, c, hc, rfl⟩
  obtain ⟨hkm, u₀, K, hK, hKm⟩ := Nat.find_spec hex
  refine ⟨u₀, K, hK, hKm ▸ hkm, fun u c hc hlt ↦ ?_, fun z c hc hkc ↦ ?_⟩
  · have hclt : c.length < k := by
      by_contra hge; push Not at hge
      exact Nat.find_min hex (hKm ▸ hlt) ⟨hge, u, c, hc, rfl⟩
    exact three_mul_small_isCycle_length_add_twelve_le hV hW hG hH hk hGH hc hclt
  · rw [hKm]; exact Nat.find_min' hex ⟨hkc, z, c, hc, rfl⟩

/-- **Theorem `\label{thm bipartite}`** (natural-number threshold): a bipartite graph `G` and a
non-bipartite graph `H` on `n` vertices cannot share `k` common cards whenever
`5 * n + 12 ≤ 6 * k`. -/
theorem not_hasCommonCards_isBipartite_not_isBipartite {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * n + 12 ≤ 6 * k) :
    ¬ G.HasCommonCards H k := by
  classical
  intro hGH
  have hGH' := hGH
  rw [hasCommonCards_iff] at hGH
  obtain ⟨S, T, φ, hS_card, hφ⟩ := hGH
  have hT_card : T.card = k := by
    simpa [Fintype.card_coe] using (Fintype.card_congr φ.symm).trans (by simpa using hS_card)
  have hedge := card_edgeFinset_eq_of_bipartite_commonCards hV hW hG hH hk hGH'
  obtain ⟨uK, K, hK, hkK, hK_noMid, hK_min⟩ :=
    exists_smallest_large_isCycle_with_min hV hW hG hH hk hGH'
  obtain ⟨wL, L, hL, hL_odd, hL_min⟩ := exists_oddGirth_eq_length hH
  have hkL : k ≤ L.length := by have := commonCards_le_oddGirth hG hH hGH'; omega
  have hL_noMid := noMidCycle_oddGirth hV hW hG hH hk hGH' hL hL_min
  have hS_sub : ∀ v ∈ S, v ∈ K.support := fun v hv ↦
    mem_support_large_cycle_of_commonCard hV hW hG hH hk hGH' hK hkK (hφ ⟨v, hv⟩)
  have hT_sub : ∀ w ∈ T, w ∈ L.support := fun w hw ↦ by
    simpa using mem_support_odd_isCycle_of_commonCard hG (hφ (φ.symm ⟨w, hw⟩)) hL hL_odd
  obtain ⟨v₀, hv₀S, hv₀_deg, hv₀_diam⟩ :=
    exists_white_vertex_maxFinDist_deleteVertex_le hV hK hK_noMid hk hkK hS_card hS_sub
  obtain ⟨w₀, hw₀T, hw₀_deg, hw₀_diam⟩ :=
    exists_white_vertex_maxFinDist_deleteVertex_le hW hL hL_noMid hk hkL hT_card hT_sub
  let w₀' : W := (φ ⟨v₀, hv₀S⟩).1
  have hiso_v₀ : Nonempty (G.deleteVertex v₀ ≃g H.deleteVertex w₀') := hφ ⟨v₀, hv₀S⟩
  have hw₀'_deg : H.degree w₀' = 2 := by
    rw [← degree_eq_of_deleteVertex_iso hedge hiso_v₀, hv₀_deg]
  have hw₀'_simp := isSimpleInH_of_mem_deg_two hG hH hiso_v₀ hw₀'_deg
  obtain ⟨iw₀', hiw₀'⟩ := exists_cycVert_of_mem_support hL (hT_sub w₀' (φ ⟨v₀, hv₀S⟩).2)
  have hL_le_K : L.length ≤ K.length := by
    have hlow := cycle_length_sub_two_le_maxFinDist_deleteVertex hL iw₀' fun z c hc hmem ↦ by
      rw [hiw₀'] at hmem
      have hc_odd : Odd c.length := by
        rw [← Nat.not_even_iff_odd]
        intro heven; exact (isSimpleInH_iff.mp hw₀'_simp).2 z c hc heven hmem
      have := hc.oddGirth_le_length hc_odd; omega
    rw [hiw₀'] at hlow; obtain ⟨ev₀⟩ := hiso_v₀
    have hmax_eq := maxFinDist_eq_of_iso ev₀
    have hK3 := hK.three_le_length; have hL3 := hL.three_le_length; omega
  let v₀' : V := (φ.symm ⟨w₀, hw₀T⟩).1
  have hiso_w₀ : Nonempty (G.deleteVertex v₀' ≃g H.deleteVertex w₀) := by
    have h := hφ (φ.symm ⟨w₀, hw₀T⟩)
    rwa [Equiv.apply_symm_apply] at h
  have hv₀'_deg : G.degree v₀' = 2 := by
    rw [degree_eq_of_deleteVertex_iso hedge hiso_w₀, hw₀_deg]
  have hv₀'_simp := isSimpleInG_of_mem_deg_two hV hW hG hH hk hGH' hiso_w₀ hv₀'_deg
  obtain ⟨iv₀', hiv₀'⟩ := exists_cycVert_of_mem_support hK (hS_sub v₀' (φ.symm ⟨w₀, hw₀T⟩).2)
  have hK_le_L : K.length ≤ L.length := by
    have hlow := cycle_length_sub_two_le_maxFinDist_deleteVertex hK iv₀' fun z c hc hmem ↦ by
      rw [hiv₀'] at hmem
      have hkc : k ≤ c.length := by
        by_contra hlt; push Not at hlt
        exact (isSimpleInG_iff.mp hv₀'_simp).2 z c hc hlt hmem
      exact hK_min z c hc hkc
    rw [hiv₀'] at hlow; obtain ⟨ew₀⟩ := hiso_w₀
    have hmax_eq := maxFinDist_eq_of_iso ew₀
    have hK3 := hK.three_le_length; have hL3 := hL.three_le_length; omega
  have hlen_eq : K.length = L.length := le_antisymm hK_le_L hL_le_K
  have hK_even : Even K.length := (isBipartite_iff_forall_walk_even.mp hG) uK K
  rw [hlen_eq] at hK_even
  exact (Nat.not_even_iff_odd.mpr hL_odd) hK_even

/-- **Theorem `\label{thm bipartite}`** (rational threshold): a bipartite graph `G` and a
non-bipartite graph `H` on `n` vertices cannot share `k` common cards whenever
`5 * (n : ℚ) / 6 + 2 ≤ (k : ℚ)`. -/
theorem not_hasCommonCards_isBipartite_not_isBipartite_rat {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (hG : G.IsBipartite) (hH : ¬ H.IsBipartite) (hk : 5 * (n : ℚ) / 6 + 2 ≤ (k : ℚ)) :
    ¬ G.HasCommonCards H k :=
  not_hasCommonCards_isBipartite_not_isBipartite hV hW hG hH
    ((rat_five_div_six_add_two_le_iff n k).mp hk)

/-- **Theorem `\label{thm bipartite}`** (`IsRecognizableFromCards` form): bipartiteness of
`n`-vertex graphs is recognizable from any `(5 * n + 5) / 6 + 2` cards (the integer ceiling
`⌈5n / 6 + 2⌉`). -/
theorem isBipartite_isRecognizableFromCards.{u} (n : ℕ) :
    IsRecognizableFromCards.{u}
      (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.IsBipartite)
      n ((5 * n + 5) / 6 + 2) := by
  rw [isRecognizableFromCards_def]
  intro V W _ _ hV hW G H hGH
  have hk : 5 * n + 12 ≤ 6 * ((5 * n + 5) / 6 + 2) := by omega
  constructor
  · intro hG; by_contra hH
    exact not_hasCommonCards_isBipartite_not_isBipartite hV hW hG hH hk hGH
  · intro hH; by_contra hG
    exact not_hasCommonCards_isBipartite_not_isBipartite hW hV hH hG hk hGH.symm

end Papers.arxiv_2311_16665
