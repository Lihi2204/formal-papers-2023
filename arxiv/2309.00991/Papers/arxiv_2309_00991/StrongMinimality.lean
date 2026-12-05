module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Stability.DefinableClosure
public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.DistLangBridge
public import Papers.arxiv_2309_00991.QuantifierElimination
public import Papers.arxiv_2309_00991.TreeStability

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Strong Minimality and Connected Closure for $\mathcal{T}_r$ (`arXiv:2309.00991v1`, §3.1 Prop. 3.5)

Formalization of Proposition 3.5 in Section 3.1 of Darío García & Melissa Robles,
*"Pseudofiniteness and measurability of the everywhere infinite forest"*, *J. Symbolic Logic*
(2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under standard Lean axioms.
Proposition 3.6 ($\omega$-stability and `acl = dcl = conv` for $\mathcal{T}_\infty$) appears in
`OmegaStability.lean`.

## Main declarations

* `ncard_metricSphere_eq_of_model_T_reg`, `finite_metricBall_of_model_T_reg`,
  `ncard_metricBall_le_of_model_T_reg`
* `isStronglyMinimal_T_reg_inf_dist`, `isStronglyMinimal_T_reg_inf`,
  `isStronglyMinimal_T_reg_dist`, `isStronglyMinimal_T_reg`
* `acl_eq_connClosure_T_reg_inf`, `acl_eq_connClosure_of_graph_T_reg_inf`,
  `acl_eq_connClosure_T_reg_inf_dist`, `acl_eq_connClosure_T_reg`,
  `acl_eq_connClosure_T_reg_dist`, `acl_singleton_T_reg_inf`, `acl_singleton_T_reg`
* `isTrivialPregeometry_acl_T_reg_inf`, `isTrivialPregeometry_acl_T_reg_inf_dist`,
  `isTrivialPregeometry_acl_T_reg`, `isTrivialPregeometry_acl_T_reg_dist`

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §3.1, Proposition 3.5
  (`L786–797`).

## Formalization notes

* For the literal theory `T_reg r` / `T_reg_dist r` (`\label{def:Tr}`, `L745–751`, where the
  infinity scheme is commented out in the compiled TeX), strong minimality fails for
  $r \in \{0, 1\}$ (counterexamples in `TreeStability.lean`); Proposition 3.5 holds for all
  `r : ℕ` under `T_reg_inf r` / `T_reg_inf_dist r`, and unconditionally under `T_reg r` /
  `T_reg_dist r` for `2 ≤ r`.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Cardinal

/-! ## Metric Spheres, Strong Minimality, and `acl = conn` for $\mathcal{T}_r$ (Prop. 3.5) -/

private lemma path_eq_of_isAcyclic' {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) {a b : V}
    {p q : G.Walk a b} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((hG.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩)

private lemma length_eq_dist_of_isPath' {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q, hq, hq_dist⟩ := p.reachable.exists_path_of_dist
  rw [path_eq_of_isAcyclic' hG hp hq, hq_dist]

private lemma edist_eq_length_of_isPath' {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : G.edist a b = p.length := by
  rw [length_eq_dist_of_isPath' hG hp, p.reachable.coe_dist_eq_edist]

private lemma edist_eq_coe_dist' {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : G.edist a b < ⊤) : G.edist a b = (G.dist a b : ℕ∞) :=
  (exists_walk_of_edist_ne_top hab.ne).elim fun w _ ↦ w.reachable.coe_dist_eq_edist.symm

private lemma dist_eq_of_edist_eq_coe' {V : Type*} {G : SimpleGraph V} {a b : V} {k : ℕ}
    (h : G.edist a b = k) : G.dist a b = k :=
  Nat.cast_injective ((edist_eq_coe_dist' (h ▸ ENat.natCast_lt_top k)).symm.trans h)

private lemma dist_eq_add_of_edist_eq_add' {V : Type*} {G : SimpleGraph V} {u v w x y z : V}
    (huv : G.edist u v < ⊤) (h : G.edist u v = G.edist w x + G.edist y z) :
    G.edist w x < ⊤ ∧ G.edist y z < ⊤ ∧ G.dist u v = G.dist w x + G.dist y z := by
  have hwx : G.edist w x < ⊤ := lt_of_le_of_lt le_self_add (h.symm.trans_lt huv)
  have hyz : G.edist y z < ⊤ := lt_of_le_of_lt le_add_self (h.symm.trans_lt huv)
  rw [edist_eq_coe_dist' huv, edist_eq_coe_dist' hwx, edist_eq_coe_dist' hyz] at h
  exact ⟨hwx, hyz, Nat.cast_injective (by push_cast at h ⊢; exact h)⟩

private lemma edist_pred_of_pathSet {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a z : V} {k : ℕ} (hk : G.edist a z = k + 1) :
    ∃! y : V, y ∈ G.metricSphere a k ∧ G.Adj y z := by
  have hk_eq : G.edist a z = ((k + 1 : ℕ) : ℕ∞) := by simpa [Nat.cast_add_one] using hk
  obtain ⟨⟨y, ⟨hy_path, hay⟩, hy_uniq⟩, _⟩ :=
    existsUnique_mem_pathSet_edist hG hk_eq (Nat.le_add_right k 1)
  have hyz_ed : G.edist y z = 1 := by
    have hsplit := (pathSet_split_of_mem hG hy_path).1
    obtain ⟨_, hyz_lt, hn⟩ := dist_eq_add_of_edist_eq_add' (hk_eq ▸ ENat.natCast_lt_top _)
      hsplit.symm
    rw [dist_eq_of_edist_eq_coe' hk_eq, dist_eq_of_edist_eq_coe' hay] at hn
    exact (edist_eq_coe_dist' hyz_lt).trans (congrArg Nat.cast (by omega))
  refine ⟨y, ⟨hay, edist_eq_one_iff_adj.mp hyz_ed⟩, fun y' ⟨hy'k, hy'z⟩ ↦ hy_uniq y' ⟨?_, hy'k⟩⟩
  refine (mem_pathSet_iff_edist_add_eq hG (hk_eq ▸ ENat.natCast_lt_top _)).mpr ?_
  rw [hy'k, edist_eq_one_iff_adj.mpr hy'z, hk_eq, Nat.cast_add_one]

private lemma adj_of_edist_succ_step {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a y : V} {k : ℕ} (hy : G.edist a y = k) {z : V} (hz : z ∈ G.neighborSet y) :
    (k = 0 ∧ G.edist a z = 1) ∨
      (1 ≤ k ∧ ((z ∈ pathSet G a y ∧ G.edist a z = (k - 1 : ℕ)) ∨
        (z ∉ pathSet G a y ∧ G.edist a z = k + 1))) := by
  have hz_adj : G.Adj y z := hz
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · left
    obtain rfl : a = y := edist_eq_zero_iff.mp hy
    exact ⟨rfl, edist_eq_one_iff_adj.mpr hz_adj⟩
  · right
    refine ⟨hk_pos, ?_⟩
    by_cases hzp : z ∈ pathSet G a y
    · left
      have hsplit := (pathSet_split_of_mem hG hzp).1
      obtain ⟨haz, _, hn⟩ := dist_eq_add_of_edist_eq_add' (hy ▸ ENat.natCast_lt_top k) hsplit.symm
      rw [dist_eq_of_edist_eq_coe' hy,
        dist_eq_of_edist_eq_coe' (edist_eq_one_iff_adj.mpr hz_adj.symm)] at hn
      exact ⟨hzp, (edist_eq_coe_dist' haz).trans (congrArg Nat.cast (by omega))⟩
    · right
      have hy_lt : G.edist a y < ⊤ := hy ▸ ENat.natCast_lt_top k
      obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG hy_lt
      have hzp_supp : z ∉ p.support := fun hmem ↦
        hzp ((pathSet_eq_support_of_isPath hG hp).symm ▸ hmem)
      have hcat : (p.concat hz_adj).IsPath := hp.concat hzp_supp hz_adj
      have hlen_p : p.length = k :=
        (length_eq_dist_of_isPath' hG hp).trans (dist_eq_of_edist_eq_coe' hy)
      have hed : G.edist a z = (p.concat hz_adj).length := edist_eq_length_of_isPath' hG hcat
      rw [Walk.length_concat, hlen_p, Nat.cast_add_one] at hed
      exact ⟨hzp, hed⟩

/-- **Proposition 3.5 (sphere size)**: in any `r`-regular acyclic graph `G`, every metric sphere
`G.metricSphere a k` is finite and has cardinality `1` for `k = 0` and `r * (r - 1) ^ (k - 1)` for
`1 ≤ k`. -/
theorem ncard_metricSphere_eq_of_model_T_reg {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hreg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = r)
    (a : V) : ∀ k : ℕ, (G.metricSphere a k).Finite ∧
      (G.metricSphere a k).ncard = if k = 0 then 1 else r * (r - 1) ^ (k - 1)
  | 0 => by
    rw [metricSphere_zero]
    exact ⟨Set.finite_singleton a, Set.ncard_singleton a⟩
  | 1 => by
    have heq : G.metricSphere a 1 = G.neighborSet a := by
      ext y
      simp only [mem_metricSphere_iff, Nat.cast_one, edist_eq_one_iff_adj, mem_neighborSet]
    rw [heq]
    simpa using hreg a
  | k + 2 => by
    classical
    obtain ⟨hS_fin, hS_card⟩ := ncard_metricSphere_eq_of_model_T_reg hG hreg a (k + 1)
    let S := G.metricSphere a (k + 1)
    let C : V → Set V := fun y ↦ G.neighborSet y ∩ G.metricSphere a (k + 2)
    have hC_fin : ∀ y : V, (C y).Finite := fun y ↦ (hreg y).1.inter_of_left _
    have hC_card : ∀ y ∈ S, (C y).ncard = r - 1 := fun y hy ↦ by
      have hy_ed : G.edist a y = (k + 1 : ℕ) := hy
      have hy_ed' : G.edist a y = (k : ℕ) + 1 := by simpa [Nat.cast_add_one] using hy_ed
      obtain ⟨p, ⟨hp_sph, hp_adj⟩, hp_uniq⟩ := edist_pred_of_pathSet hG hy_ed'
      have heq_C : C y = G.neighborSet y \ {p} := by
        ext z
        simp only [C, mem_inter_iff, mem_metricSphere_iff, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ⟨hz_adj, hz_ed⟩
          refine ⟨hz_adj, fun hzp ↦ ?_⟩
          rw [hzp, hp_sph] at hz_ed
          exact absurd (Nat.cast_injective hz_ed) (by omega)
        · rintro ⟨hz_adj, hz_ne⟩
          refine ⟨hz_adj, ?_⟩
          rcases adj_of_edist_succ_step hG hy_ed hz_adj with ⟨h0, _⟩ | ⟨_, h_in | h_out⟩
          · omega
          · rcases h_in with ⟨_, hz_ed⟩
            have hz_ed' : G.edist a z = (k : ℕ) := by simpa using hz_ed
            exact absurd (hp_uniq z ⟨hz_ed', hz_adj.symm⟩) hz_ne
          · exact by simpa [Nat.cast_add_one] using h_out.2
      have hcard_p := Set.ncard_sdiff_singleton_add_one hp_adj.symm (hreg y).1
      rw [heq_C]
      have hy_card := (hreg y).2
      omega
    have hU : G.metricSphere a (k + 2) = ⋃ y ∈ S, C y := by
      ext z
      simp only [mem_metricSphere_iff, mem_iUnion, C, mem_inter_iff, mem_neighborSet]
      refine ⟨fun hz ↦ ?_, fun ⟨y, _, _, hyz⟩ ↦ hyz⟩
      have hz' : G.edist a z = ((k + 1 : ℕ) : ℕ∞) + 1 := by
        simpa [Nat.cast_add_one, add_assoc] using hz
      obtain ⟨y, ⟨hy_sph, hyz⟩, _⟩ := edist_pred_of_pathSet hG hz'
      exact ⟨y, hy_sph, hyz, hz⟩
    have hdisj : Set.Pairwise S
        (fun y₁ y₂ ↦ Disjoint ((hC_fin y₁).toFinset) ((hC_fin y₂).toFinset)) := by
      intro y₁ hy₁ y₂ hy₂ hne
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Set.Finite.mem_toFinset, C, mem_inter_iff, mem_metricSphere_iff] at hz₁ hz₂
      have hz' : G.edist a z = ((k + 1 : ℕ) : ℕ∞) + 1 := by
        simpa [Nat.cast_add_one, add_assoc] using hz₁.2
      obtain ⟨_, _, hp_uniq⟩ := edist_pred_of_pathSet hG hz'
      exact hne ((hp_uniq y₁ ⟨hy₁, hz₁.1⟩).trans (hp_uniq y₂ ⟨hy₂, hz₂.1⟩).symm)
    let Sfin : Finset V := hS_fin.toFinset
    have hU_fin : G.metricSphere a (k + 2) =
        ((Sfin.biUnion fun y ↦ (hC_fin y).toFinset : Finset V) : Set V) := by
      rw [hU]
      ext z
      simp [Sfin, S]
    have hdisj_fin : Set.Pairwise (Sfin : Set V)
        (fun y₁ y₂ ↦ Disjoint ((hC_fin y₁).toFinset) ((hC_fin y₂).toFinset)) := by
      simpa [Sfin, S] using hdisj
    refine ⟨hU_fin ▸ Finset.finite_toSet _, ?_⟩
    rw [hU_fin, Set.ncard_coe_finset, Finset.card_biUnion hdisj_fin]
    have hsum : ∑ y ∈ Sfin, (hC_fin y).toFinset.card = ∑ _y ∈ Sfin, (r - 1) :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact hC_card y ((hS_fin.mem_toFinset).mp hy)
    rw [hsum, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      hS_card]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ]
    ring

/-- Finiteness of `G.metricBall a K` for any `r`-regular acyclic graph `G`. -/
theorem finite_metricBall_of_model_T_reg {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hreg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = r)
    (a : V) (K : ℕ) : (G.metricBall a K).Finite := by
  have heq : G.metricBall a K = ⋃ k ∈ Finset.range (K + 1), G.metricSphere a k := by
    ext y
    simp only [mem_metricBall_iff, mem_iUnion, Finset.mem_range, mem_metricSphere_iff, exists_prop]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk, hky⟩ ↦ hky ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)⟩
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hy (ENat.natCast_lt_top K)).ne
    exact ⟨k, Nat.lt_succ_iff.mpr (Nat.cast_le.mp (hk ▸ hy)), hk.symm⟩
  rw [heq]
  exact (Finset.finite_toSet _).biUnion fun k _ ↦
    (ncard_metricSphere_eq_of_model_T_reg hG hreg a k).1

/-- Explicit `ncard` upper bound on `G.metricBall a K` in terms of `r` and `K`. -/
theorem ncard_metricBall_le_of_model_T_reg {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hreg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = r)
    (a : V) (K : ℕ) :
    (G.metricBall a K).ncard ≤ ∑ k ∈ Finset.range (K + 1),
      (if k = 0 then 1 else r * (r - 1) ^ (k - 1)) := by
  classical
  have hfin : ∀ k : ℕ, (G.metricSphere a k).Finite :=
    fun k ↦ (ncard_metricSphere_eq_of_model_T_reg hG hreg a k).1
  have heq : G.metricBall a K =
      (((Finset.range (K + 1)).biUnion fun k ↦ (hfin k).toFinset : Finset V) : Set V) := by
    ext y
    simp only [mem_metricBall_iff, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_range,
      Set.mem_iUnion, Set.Finite.mem_toFinset, mem_metricSphere_iff, exists_prop]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk, hky⟩ ↦ hky ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)⟩
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hy (ENat.natCast_lt_top K)).ne
    exact ⟨k, Nat.lt_succ_iff.mpr (Nat.cast_le.mp (hk ▸ hy)), hk.symm⟩
  rw [heq, Set.ncard_coe_finset]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  exact (ncard_metricSphere_eq_of_model_T_reg hG hreg a k).2.le

private lemma edist_agree_outside_balls {V : Type*} (G : SimpleGraph V) (K : ℕ) {n : ℕ}
    (u : Fin n → V) {y₁ y₂ : V}
    (hy₁ : y₁ ∉ ⋃ i : Fin n, G.metricBall (u i) K)
    (hy₂ : y₂ ∉ ⋃ i : Fin n, G.metricBall (u i) K) :
    ∀ x₁ x₂ : Fin n ⊕ Fin 1, ∀ k ≤ K,
      G.edist (Sum.elim u (fun _ ↦ y₁) x₁) (Sum.elim u (fun _ ↦ y₁) x₂) = k ↔
        G.edist (Sum.elim u (fun _ ↦ y₂) x₁) (Sum.elim u (fun _ ↦ y₂) x₂) = k := by
  have hy₁_gt : ∀ i : Fin n, (K : ℕ∞) < G.edist (u i) y₁ := fun i ↦ by
    by_contra hle
    exact hy₁ (Set.mem_iUnion.mpr ⟨i, not_lt.mp hle⟩)
  have hy₂_gt : ∀ i : Fin n, (K : ℕ∞) < G.edist (u i) y₂ := fun i ↦ by
    by_contra hle
    exact hy₂ (Set.mem_iUnion.mpr ⟨i, not_lt.mp hle⟩)
  rintro (i | _) (j | _) k hk
  · exact Iff.rfl
  · exact iff_of_false
      (fun heq ↦ not_lt_of_ge (heq ▸ Nat.cast_le.mpr hk) (hy₁_gt i))
      (fun heq ↦ not_lt_of_ge (heq ▸ Nat.cast_le.mpr hk) (hy₂_gt i))
  · dsimp only [Sum.elim_inr, Sum.elim_inl]
    rw [@SimpleGraph.edist_comm _ G y₁ (u j), @SimpleGraph.edist_comm _ G y₂ (u j)]
    exact iff_of_false
      (fun heq ↦ not_lt_of_ge (heq ▸ Nat.cast_le.mpr hk) (hy₁_gt j))
      (fun heq ↦ not_lt_of_ge (heq ▸ Nat.cast_le.mpr hk) (hy₂_gt j))
  · simp

private lemma isStronglyMinimal_distLang_of_qe_and_reg {V : Type*} [Nonempty V] [Infinite V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) {r : ℕ}
    (hreg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = r)
    {Td : distLang.Theory} (hQE : Td.HasQuantifierElimination)
    (hMd : @Theory.Model distLang V (distStructure G) Td) :
    @Language.IsStronglyMinimal distLang V (distStructure G) := by
  classical
  let _ : distLang.Structure V := distStructure G
  rw [Language.isStronglyMinimal_iff]
  refine ⟨inferInstance, fun n φ ↦ ?_⟩
  obtain ⟨ψ, hψ, hiff⟩ := hQE.exists_isQF φ
  let K : ℕ := distFormulaMaxK ψ
  let Bbound : ℕ := ∑ k ∈ Finset.range (K + 1), (if k = 0 then 1 else r * (r - 1) ^ (k - 1))
  refine ⟨n * Bbound, fun u ↦ ?_⟩
  let B : Set V := ⋃ i : Fin n, G.metricBall (u i) K
  let Bfin : Finset V := (Finset.univ : Finset (Fin n)).biUnion fun i ↦
    (finite_metricBall_of_model_T_reg hG hreg (u i) K).toFinset
  have hB_fin : B.Finite := Set.finite_iUnion fun i ↦ finite_metricBall_of_model_T_reg hG hreg _ K
  have hB_eq : B = (Bfin : Set V) := by
    ext y
    simp [B, Bfin]
  have hB_encard : B.encard ≤ (n * Bbound : ℕ) := by
    have hnc : B.ncard ≤ n * Bbound := by
      rw [hB_eq, Set.ncard_coe_finset]
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum (fun i _ ↦ (by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact ncard_metricBall_le_of_model_T_reg hG hreg (u i) K :
        ((finite_metricBall_of_model_T_reg hG hreg (u i) K).toFinset).card ≤ Bbound))).trans
        (by simp [Bbound])
    rw [← hB_fin.cast_ncard_eq]
    exact Nat.cast_le.mpr hnc
  have hreal : ∀ y : V, φ.Realize (Sum.elim u (fun _ ↦ y)) ↔
      @BoundedFormula.Realize distLang V (distStructure G) (Fin n ⊕ Fin 1) 0 ψ
        (Sum.elim u (fun _ ↦ y)) default := fun y ↦
    BoundedFormula.realize_iff.mp
      (Theory.ModelsBoundedFormula.realize_boundedFormula hiff
        (@Theory.ModelType.mk distLang Td V (distStructure G) hMd inferInstance)
        (v := Sum.elim u (fun _ ↦ y)) (xs := default))
  by_cases hfull : (Bᶜ).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hfull
    have hcongr : ∀ y ∉ B, φ.Realize (Sum.elim u (fun _ ↦ y)) ↔
        φ.Realize (Sum.elim u (fun _ ↦ y₀)) := fun y hy ↦ by
      rw [hreal y, hreal y₀]
      refine realize_qf_distLang_congr_of_edist_le G G ψ hψ ?_
      rintro (x₁ | f₁) (x₂ | f₂) k hk
      · exact edist_agree_outside_balls G K u hy hy₀ x₁ x₂ k hk
      · exact Fin.elim0 f₂
      · exact Fin.elim0 f₁
      · exact Fin.elim0 f₁
    by_cases hy₀_sat : φ.Realize (Sum.elim u (fun _ ↦ y₀))
    · right
      refine (Set.encard_le_encard fun y hy ↦ ?_).trans hB_encard
      by_contra hnot
      exact hy ((hcongr y hnot).mpr hy₀_sat)
    · left
      refine (Set.encard_le_encard fun y hy ↦ ?_).trans hB_encard
      by_contra hnot
      exact hy₀_sat ((hcongr y hnot).mp hy)
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hfull
    left
    refine (Set.encard_le_encard fun y _ ↦ ?_).trans hB_encard
    rw [hfull]
    trivial

/-- **Proposition 3.5 (`T_reg_inf_dist r`)**: for every `r : ℕ`, every model of
`T_reg_inf_dist r` is strongly minimal in `distLang`. -/
theorem isStronglyMinimal_T_reg_inf_dist (V : Type*) {r : ℕ} [S : distLang.Structure V]
    [hM : V ⊨ T_reg_inf_dist r] : @Language.IsStronglyMinimal distLang V S := by
  have _ : Nonempty V := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hcard : V ⊨ (graphToDistLHom.onSentence (cardAtLeastSentence Language.graph 1)) :=
      hM.realize_of_mem _ (by
        rw [T_reg_inf_dist_def]
        exact Or.inl ⟨cardAtLeastSentence Language.graph 1,
          by rw [T_reg_inf_def]; exact Or.inr ⟨1, rfl⟩, rfl⟩)
    let _ : Language.graph.Structure V := graphToDistLHom.reduct V
    have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom.isExpansionOn_reduct V
    have hcard' : V ⊨ cardAtLeastSentence Language.graph 1 :=
      (graphToDistLHom.realize_onSentence V _).mp hcard
    obtain ⟨f, _⟩ := (realize_cardAtLeastSentence (L := Language.graph) (M := V) 1).mp hcard'
    exact IsEmpty.false (f 0)
  obtain ⟨hT, hG, hInf, hstr⟩ := ofDistGraph_models_T_reg_inf V (r := r)
  have hT_reg : @Theory.Model _ V (ofDistGraph V).structure (T_reg r) :=
    @Theory.Model.mono _ V (ofDistGraph V).structure _ _ hT
      (by rw [T_reg_inf_def]; exact Set.subset_union_left)
  have hreg := ((model_T_reg_iff (ofDistGraph V) r).mp hT_reg).2
  rw [← hstr] at hM ⊢
  exact isStronglyMinimal_distLang_of_qe_and_reg (ofDistGraph V) hG hreg (qe_T_reg_inf_dist r) hM

/-- **Proposition 3.5 (`T_reg_inf r`)**: for every `r : ℕ`, every model of `T_reg_inf r` is
strongly minimal in `Language.graph`. -/
theorem isStronglyMinimal_T_reg_inf (V : Type*) {r : ℕ} [S : Language.graph.Structure V]
    [hM : V ⊨ T_reg_inf r] : @Language.IsStronglyMinimal Language.graph V S := by
  have hreg : V ⊨ T_reg r := hM.mono (by rw [T_reg_inf_def]; exact Set.subset_union_left)
  have hsg : V ⊨ Theory.simpleGraph :=
    hreg.mono (by rw [T_reg_def]; exact Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨G, hGs⟩ := structure_eq_fromRel_of_model_simpleGraph hsg
  rw [← hGs] at hM ⊢
  let _ : distLang.Structure V := distStructure G
  have hMd : @Theory.Model distLang V (distStructure G) (T_reg_inf_dist r) :=
    (distStructure_models_T_reg_inf_dist_iff G r).mpr hM
  exact (isStronglyMinimal_graph_iff_isStronglyMinimal_distLang G).mpr
    (@isStronglyMinimal_T_reg_inf_dist V r (distStructure G) hMd)

/-- **Proposition 3.5 (`T_reg_dist r`, $r \ge 2$)**: for `2 ≤ r`, every nonempty model of
`T_reg_dist r` is strongly minimal in `distLang`. -/
theorem isStronglyMinimal_T_reg_dist (V : Type*) {r : ℕ} (hr : 2 ≤ r) [Nonempty V]
    [S : distLang.Structure V] [hM : V ⊨ T_reg_dist r] :
    @Language.IsStronglyMinimal distLang V S := by
  obtain ⟨hT, _, hstr⟩ := ofDistGraph_models_T_reg V (r := r)
  have hinf := (infinite_of_model_T_reg (ofDistGraph V) hr hT).2
  have hMd : @Theory.Model distLang V S (T_reg_inf_dist r) := by
    rw [← hstr, distStructure_models_T_reg_inf_dist_iff]
    exact hinf
  exact @isStronglyMinimal_T_reg_inf_dist V r S hMd

/-- **Proposition 3.5 (`T_reg r`, $r \ge 2$)**: for `2 ≤ r`, every nonempty model of `T_reg r`
is strongly minimal in `Language.graph`. -/
theorem isStronglyMinimal_T_reg (V : Type*) {r : ℕ} (hr : 2 ≤ r) [Nonempty V]
    [S : Language.graph.Structure V] [hM : V ⊨ T_reg r] :
    @Language.IsStronglyMinimal Language.graph V S := by
  have hsg : V ⊨ Theory.simpleGraph :=
    hM.mono (by rw [T_reg_def]; exact Set.subset_union_left.trans Set.subset_union_left)
  obtain ⟨G, hGs⟩ := structure_eq_fromRel_of_model_simpleGraph hsg
  rw [← hGs] at hM ⊢
  have hMinf : @Theory.Model _ V G.structure (T_reg_inf r) := (infinite_of_model_T_reg G hr hM).2
  exact @isStronglyMinimal_T_reg_inf V r G.structure hMinf

private lemma formula_of_definable₁_finset {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {D : Set M} (hD : A.Definable₁ L D) :
    ∃ (n : ℕ) (u : Fin n → M) (φ : L.Formula (Fin n ⊕ Fin 1)),
      (∀ i : Fin n, u i ∈ A) ∧ ∀ y : M, y ∈ D ↔ φ.Realize (Sum.elim u (fun _ ↦ y)) := by
  obtain ⟨A₀, hA₀_sub, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨φ₀, hφ₀⟩ := Set.definable_iff_exists_formula_sum.mp hD₀
  let e : ↥(A₀ : Set M) ≃ Fin A₀.card := A₀.equivFin
  refine ⟨A₀.card, fun i ↦ (e.symm i).1, φ₀.relabel (Sum.map ⇑e id),
    fun i ↦ hA₀_sub (e.symm i).2, fun y ↦ ?_⟩
  have hmem : y ∈ D ↔
      (fun _ : Fin 1 ↦ y) ∈ {v : Fin 1 → M | φ₀.Realize (Sum.elim Subtype.val v)} := by
    rw [← hφ₀]
    rfl
  rw [hmem, Set.mem_ofPred_eq, Formula.realize_relabel]
  refine Eq.to_iff (congrArg φ₀.Realize (funext fun p ↦ match p with
    | .inl a => congrArg Subtype.val (e.symm_apply_apply a).symm
    | .inr i => by simp [Subsingleton.elim i 0]))

private lemma acl_eq_connClosure_of_qe_and_reg {V : Type*} [Nonempty V] [Infinite V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) {r : ℕ}
    (hreg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = r)
    {Td : distLang.Theory} (hQE : Td.HasQuantifierElimination)
    (hMd : @Theory.Model distLang V (distStructure G) Td) (A : Set V) :
    @Language.acl Language.graph V G.structure A = connClosure G A := by
  let _ : Language.graph.Structure V := G.structure
  let _ : distLang.Structure V := distStructure G
  ext b
  rw [Language.mem_acl_iff, mem_connClosure_iff]
  constructor
  · rintro ⟨D, hD_def, hD_fin, hb_mem⟩
    by_contra hnot
    push Not at hnot
    have hD_dist : @Set.Definable₁ V A distLang (distStructure G) D :=
      (definable₁_graph_iff_definable₁_distLang G A D).mp hD_def
    obtain ⟨n, u, φ, huA, hφ⟩ := formula_of_definable₁_finset hD_dist
    obtain ⟨ψ, hψ, hiff⟩ := hQE.exists_isQF φ
    let K : ℕ := distFormulaMaxK ψ
    let B : Set V := ⋃ i : Fin n, G.metricBall (u i) K
    have hB_fin : B.Finite := Set.finite_iUnion fun i ↦ finite_metricBall_of_model_T_reg hG hreg _ K
    have hB_inf : Bᶜ.Infinite := hB_fin.infinite_compl
    have hb_out : b ∉ B := by
      intro hbB
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hbB
      have htop : G.edist (u i) b = ⊤ := by
        rw [@SimpleGraph.edist_comm _ G (u i) b]
        exact top_le_iff.mp (hnot (u i) (huA i))
      exact absurd hi (not_le_of_gt (htop ▸ ENat.natCast_lt_top K))
    have hsub : Bᶜ ⊆ D := fun y hy ↦ by
      rw [hφ]
      have hreal : ∀ z : V, φ.Realize (Sum.elim u (fun _ ↦ z)) ↔
          @BoundedFormula.Realize distLang V (distStructure G) (Fin n ⊕ Fin 1) 0 ψ
            (Sum.elim u (fun _ ↦ z)) default := fun z ↦
        BoundedFormula.realize_iff.mp
          (Theory.ModelsBoundedFormula.realize_boundedFormula hiff
            (@Theory.ModelType.mk distLang Td V (distStructure G) hMd inferInstance)
            (v := Sum.elim u (fun _ ↦ z)) (xs := default))
      rw [hreal y]
      refine (realize_qf_distLang_congr_of_edist_le G G ψ hψ ?_).mp
        ((hreal b).mp ((hφ b).mp hb_mem))
      rintro (x₁ | f₁) (x₂ | f₂) k hk
      · exact edist_agree_outside_balls G K u hb_out hy x₁ x₂ k hk
      · exact Fin.elim0 f₂
      · exact Fin.elim0 f₁
      · exact Fin.elim0 f₁
    exact hB_inf (hD_fin.subset hsub)
  · rintro ⟨a, ha, hba⟩
    rw [SimpleGraph.edist_comm] at hba
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hba.ne
    refine ⟨G.metricSphere a k, ?_, (ncard_metricSphere_eq_of_model_T_reg hG hreg a k).1, hk.symm⟩
    rw [definable₁_graph_iff_definable₁_distLang]
    dsimp only [Set.Definable₁]
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨distAtomFormula k (Term.var (.inl ⟨a, ha⟩)) (Term.var (.inr 0)), ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, mem_metricSphere_iff, realize_distAtomFormula, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr]
/-- **Proposition 3.5 (`acl = conn`, `T_reg_inf r`)**: in every model of `T_reg_inf r`, algebraic
closure in `Language.graph` coincides with `connClosure`. -/
theorem acl_eq_connClosure_T_reg_inf (V : Type*) {r : ℕ} [S : Language.graph.Structure V]
    [hM : V ⊨ T_reg_inf r] (A : Set V) :
    @Language.acl Language.graph V S A =
      @connClosure V (Classical.choose (structure_eq_fromRel_of_model_simpleGraph
        (hM.mono (by
          rw [T_reg_inf_def, T_reg_def]
          exact ((Set.subset_union_left.trans Set.subset_union_left).trans
            Set.subset_union_left))))) A := by
  have hsg : V ⊨ Theory.simpleGraph :=
    hM.mono (by
      rw [T_reg_inf_def, T_reg_def]
      exact ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left))
  let G := Classical.choose (structure_eq_fromRel_of_model_simpleGraph hsg)
  have hGs : G.structure = S :=
    Classical.choose_spec (structure_eq_fromRel_of_model_simpleGraph hsg)
  have hinf : Infinite V := not_finite_iff_infinite.mp fun _ ↦ by
    let _ : Fintype V := Fintype.ofFinite V
    have hc : V ⊨ cardAtLeastSentence Language.graph (Fintype.card V + 1) :=
      hM.realize_of_mem _ (by rw [T_reg_inf_def]; exact Or.inr ⟨_, rfl⟩)
    obtain ⟨f, hf⟩ :=
      (realize_cardAtLeastSentence (L := Language.graph) (M := V) (Fintype.card V + 1)).mp hc
    have hle := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hle
    omega
  have _ : Nonempty V := inferInstance
  have hM' : @Theory.Model _ V G.structure (T_reg_inf r) := hGs ▸ hM
  have hreg_m : @Theory.Model _ V G.structure (T_reg r) :=
    @Theory.Model.mono _ V G.structure _ _ hM' (by rw [T_reg_inf_def]; exact Set.subset_union_left)
  obtain ⟨hG, hreg⟩ := (model_T_reg_iff G r).mp hreg_m
  have hMd : @Theory.Model distLang V (distStructure G) (T_reg_inf_dist r) :=
    (distStructure_models_T_reg_inf_dist_iff G r).mpr hM'
  have hcl : @Language.acl Language.graph V S A = @Language.acl Language.graph V G.structure A :=
    congrArg (fun (c : ClosureOperator (Set V)) ↦ c A)
      (congrArg (fun S' ↦ @Language.acl Language.graph V S') hGs.symm)
  rw [hcl]
  exact acl_eq_connClosure_of_qe_and_reg G hG hreg (qe_T_reg_inf_dist r) hMd A

/-- Explicit-graph version of `acl_eq_connClosure_T_reg_inf`. -/
theorem acl_eq_connClosure_of_graph_T_reg_inf {V : Type*} (G : SimpleGraph V) {r : ℕ}
    [hM : @Theory.Model Language.graph V G.structure (T_reg_inf r)] (A : Set V) :
    @Language.acl Language.graph V G.structure A = connClosure G A := by
  have hinf : Infinite V := not_finite_iff_infinite.mp fun _ ↦ by
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Language.graph.Structure V := G.structure
    have hc : V ⊨ cardAtLeastSentence Language.graph (Fintype.card V + 1) :=
      hM.realize_of_mem _ (by rw [T_reg_inf_def]; exact Or.inr ⟨_, rfl⟩)
    obtain ⟨f, hf⟩ :=
      (realize_cardAtLeastSentence (L := Language.graph) (M := V) (Fintype.card V + 1)).mp hc
    have hle := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hle
    omega
  have _ : Nonempty V := inferInstance
  have hreg_m : @Theory.Model _ V G.structure (T_reg r) :=
    @Theory.Model.mono _ V G.structure _ _ hM (by rw [T_reg_inf_def]; exact Set.subset_union_left)
  obtain ⟨hG, hreg⟩ := (model_T_reg_iff G r).mp hreg_m
  have hMd : @Theory.Model distLang V (distStructure G) (T_reg_inf_dist r) :=
    (distStructure_models_T_reg_inf_dist_iff G r).mpr hM
  exact acl_eq_connClosure_of_qe_and_reg G hG hreg (qe_T_reg_inf_dist r) hMd A

/-- Explicit-graph `distLang` version of `acl_eq_connClosure_T_reg_inf`. -/
theorem acl_eq_connClosure_T_reg_inf_dist {V : Type*} (G : SimpleGraph V) {r : ℕ}
    [hM : @Theory.Model distLang V (distStructure G) (T_reg_inf_dist r)] (A : Set V) :
    @Language.acl distLang V (distStructure G) A = connClosure G A := by
  have hMg : @Theory.Model Language.graph V G.structure (T_reg_inf r) :=
    (distStructure_models_T_reg_inf_dist_iff G r).mp hM
  rw [← acl_graph_eq_acl_distLang]
  exact @acl_eq_connClosure_of_graph_T_reg_inf V G r hMg A

/-- **Proposition 3.5 (`acl = conn`, `T_reg r` for $r \ge 2$)**: for `2 ≤ r`, algebraic closure in
any nonempty model of `T_reg r` equals `connClosure`. -/
theorem acl_eq_connClosure_T_reg {V : Type*} (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r) [Nonempty V]
    [hM : @Theory.Model Language.graph V G.structure (T_reg r)] (A : Set V) :
    @Language.acl Language.graph V G.structure A = connClosure G A := by
  have hMinf : @Theory.Model _ V G.structure (T_reg_inf r) := (infinite_of_model_T_reg G hr hM).2
  exact @acl_eq_connClosure_of_graph_T_reg_inf V G r hMinf A

/-- `distLang` version of `acl_eq_connClosure_T_reg` for `2 ≤ r`. -/
theorem acl_eq_connClosure_T_reg_dist {V : Type*} (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    [Nonempty V] [hM : @Theory.Model distLang V (distStructure G) (T_reg_dist r)] (A : Set V) :
    @Language.acl distLang V (distStructure G) A = connClosure G A := by
  have hMg : @Theory.Model Language.graph V G.structure (T_reg r) :=
    (distStructure_models_T_reg_dist_iff G r).mp hM
  rw [← acl_graph_eq_acl_distLang]
  exact @acl_eq_connClosure_T_reg V G r hr ‹_› hMg A

/-- **Proposition 3.5 (singleton `acl`)**: in any model of `T_reg_inf r`,
`acl {a} = {b | ∃ k : ℕ, G.edist a b = k}`. -/
theorem acl_singleton_T_reg_inf {V : Type*} (G : SimpleGraph V) {r : ℕ}
    [hM : @Theory.Model Language.graph V G.structure (T_reg_inf r)] (a : V) :
    @Language.acl Language.graph V G.structure {a} = {b : V | ∃ k : ℕ, G.edist a b = k} := by
  rw [@acl_eq_connClosure_of_graph_T_reg_inf V G r hM {a}]
  ext b
  simp only [mem_connClosure_iff, mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  rw [SimpleGraph.edist_comm]
  exact ⟨fun h ↦ by obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h.ne; exact ⟨k, hk.symm⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ ENat.natCast_lt_top k⟩

/-- **Proposition 3.5 (singleton `acl`, `T_reg r` for $r \ge 2$)**: for `2 ≤ r`,
`acl {a} = {b | ∃ k : ℕ, G.edist a b = k}`. -/
theorem acl_singleton_T_reg {V : Type*} (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r) [Nonempty V]
    [hM : @Theory.Model Language.graph V G.structure (T_reg r)] (a : V) :
    @Language.acl Language.graph V G.structure {a} = {b : V | ∃ k : ℕ, G.edist a b = k} := by
  have hMinf : @Theory.Model _ V G.structure (T_reg_inf r) := (infinite_of_model_T_reg G hr hM).2
  exact @acl_singleton_T_reg_inf V G r hMinf a

private lemma connClosure_trivial_decomp {V : Type*} (G : SimpleGraph V) (A : Set V) :
    connClosure G A = connClosure G ∅ ∪ ⋃ a ∈ A, connClosure G {a} := by
  ext b
  simp [connClosure_def]

/-- **Proposition 3.5 (trivial pregeometry, `T_reg_inf r`)**: algebraic closure on every model of
`T_reg_inf r` is a trivial pregeometry. -/
theorem isTrivialPregeometry_acl_T_reg_inf {V : Type*} (G : SimpleGraph V) {r : ℕ}
    [hM : @Theory.Model Language.graph V G.structure (T_reg_inf r)] :
    IsTrivialPregeometry (@Language.acl Language.graph V G.structure) := by
  let _ : Language.graph.Structure V := G.structure
  have hsm : Language.graph.IsStronglyMinimal V :=
    @isStronglyMinimal_T_reg_inf V r G.structure hM
  rw [isTrivialPregeometry_iff]
  refine ⟨hsm.isPregeometry_acl, fun A ↦ ?_⟩
  simp only [@acl_eq_connClosure_of_graph_T_reg_inf V G r hM]
  exact connClosure_trivial_decomp G A

/-- `distLang` version of `isTrivialPregeometry_acl_T_reg_inf`. -/
theorem isTrivialPregeometry_acl_T_reg_inf_dist {V : Type*} (G : SimpleGraph V) {r : ℕ}
    [hM : @Theory.Model distLang V (distStructure G) (T_reg_inf_dist r)] :
    IsTrivialPregeometry (@Language.acl distLang V (distStructure G)) := by
  let _ : distLang.Structure V := distStructure G
  have hsm : distLang.IsStronglyMinimal V :=
    @isStronglyMinimal_T_reg_inf_dist V r (distStructure G) hM
  rw [isTrivialPregeometry_iff]
  refine ⟨hsm.isPregeometry_acl, fun A ↦ ?_⟩
  simp only [@acl_eq_connClosure_T_reg_inf_dist V G r hM]
  exact connClosure_trivial_decomp G A

/-- **Proposition 3.5 (trivial pregeometry, `T_reg r` for $r \ge 2$)**: algebraic closure on every
nonempty model of `T_reg r` (`2 ≤ r`) is a trivial pregeometry. -/
theorem isTrivialPregeometry_acl_T_reg {V : Type*} (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    [Nonempty V] [hM : @Theory.Model Language.graph V G.structure (T_reg r)] :
    IsTrivialPregeometry (@Language.acl Language.graph V G.structure) := by
  have hMinf : @Theory.Model _ V G.structure (T_reg_inf r) := (infinite_of_model_T_reg G hr hM).2
  exact @isTrivialPregeometry_acl_T_reg_inf V G r hMinf

/-- `distLang` version of `isTrivialPregeometry_acl_T_reg` for `2 ≤ r`. -/
theorem isTrivialPregeometry_acl_T_reg_dist {V : Type*} (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    [Nonempty V] [hM : @Theory.Model distLang V (distStructure G) (T_reg_dist r)] :
    IsTrivialPregeometry (@Language.acl distLang V (distStructure G)) := by
  have hMg : @Theory.Model Language.graph V G.structure (T_reg r) :=
    (distStructure_models_T_reg_dist_iff G r).mp hM
  have hMd : @Theory.Model distLang V (distStructure G) (T_reg_inf_dist r) :=
    (distStructure_models_T_reg_inf_dist_iff G r).mpr (infinite_of_model_T_reg G hr hMg).2
  exact @isTrivialPregeometry_acl_T_reg_inf_dist V G r hMd

end Papers.arxiv_2309_00991
