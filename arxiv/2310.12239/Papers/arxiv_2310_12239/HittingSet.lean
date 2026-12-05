module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.Eccentricity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bunches, Clusters, and the Thorup–Zwick Hitting Set Theorem

This module defines Thorup–Zwick landmarks, bunches, and clusters (`main.tex:272-280`) and proves
the Thorup–Zwick hitting set theorem (`main.tex:276, 535-536`) unconditionally under standard Lean
axioms via exact finite subset averaging (hockey-stick identity for clusters, Bernoulli ratio for
bunches).

## Main definitions

- `Papers.arxiv_2310_12239.distToSet`, `pivot`, `bunch`, `cluster`, `clusterUnion`:
  Thorup–Zwick landmarks, bunches, and clusters (`main.tex:272-280`).

## Main results

- `Papers.arxiv_2310_12239.mem_bunch_iff_mem_cluster`,
  `Papers.arxiv_2310_12239.mem_clusterUnion_iff`: bunch-cluster duality (`main.tex:280, 566`).
- `Papers.arxiv_2310_12239.exists_thorupZwick_hittingSet`: for any finite graph `G` on `n ≥ 1`
  vertices and real `1 ≤ s ≤ n`, there exists nonempty `A ⊆ V` with `|A| ≤ 3 ⌊s⌋ (⌊log₂ n⌋ + 1)`
  such that `|B_A(v)| ≤ 4 n / s` and `|C_A(w)| ≤ 4 n / s` for all `v, w ∈ V`.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset

section PivotAPI

variable {V : Type*}

/-- Extended distance from vertex `v` to a landmark set `A`: `min_{a ∈ A} d_G(v, a)`
(`⊤` if `A = ∅`). -/
noncomputable def distToSet (G : SimpleGraph V) (A : Finset V) (v : V) : ℕ∞ :=
  A.inf fun a => G.edist v a

/-- Closest landmark `p_A(v) ∈ A` to `v` (breaking ties arbitrarily; `main.tex:272`). -/
noncomputable def pivot (G : SimpleGraph V) (A : Finset V) (hA : A.Nonempty) (v : V) : V :=
  (Finset.exists_mem_eq_inf' hA fun a => G.edist v a).choose

theorem pivot_mem (G : SimpleGraph V) (A : Finset V) (hA : A.Nonempty) (v : V) :
    pivot G A hA v ∈ A :=
  (Finset.exists_mem_eq_inf' hA fun a => G.edist v a).choose_spec.1

theorem edist_pivot_eq (G : SimpleGraph V) (A : Finset V) (hA : A.Nonempty) (v : V) :
    G.edist v (pivot G A hA v) = distToSet G A v := by
  have hspec := (Finset.exists_mem_eq_inf' hA fun a => G.edist v a).choose_spec.2
  rw [distToSet, ← Finset.inf'_eq_inf hA]
  exact hspec.symm

theorem distToSet_le_edist {G : SimpleGraph V} {A : Finset V} {v a : V} (ha : a ∈ A) :
    distToSet G A v ≤ G.edist v a :=
  Finset.inf_le ha

theorem edist_pivot_le (G : SimpleGraph V) {A : Finset V} (hA : A.Nonempty) {v a : V}
    (ha : a ∈ A) : G.edist v (pivot G A hA v) ≤ G.edist v a := by
  rw [edist_pivot_eq]
  exact distToSet_le_edist ha

theorem dist_pivot_le {G : SimpleGraph V} (hconn : G.Connected) {A : Finset V} (hA : A.Nonempty)
    {v a : V} (ha : a ∈ A) : G.dist v (pivot G A hA v) ≤ G.dist v a := by
  have h := edist_pivot_le G hA (v := v) ha
  rw [← (hconn v _).coe_dist_eq_edist, ← (hconn v _).coe_dist_eq_edist] at h
  exact_mod_cast h

theorem distToSet_eq_zero_of_mem {G : SimpleGraph V} {A : Finset V} {v : V} (hv : v ∈ A) :
    distToSet G A v = 0 :=
  le_antisymm ((distToSet_le_edist hv).trans_eq G.edist_self) bot_le

theorem distToSet_pos_of_notMem {G : SimpleGraph V} {A : Finset V} {v : V} (hv : v ∉ A) :
    0 < distToSet G A v := by
  by_cases hA : A.Nonempty
  · rw [← edist_pivot_eq G A hA v]
    exact G.edist_pos_of_ne fun h => hv (h ▸ pivot_mem G A hA v)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp [distToSet]

theorem distToSet_anti {G : SimpleGraph V} {A₁ A₂ : Finset V} (h : A₁ ⊆ A₂) (v : V) :
    distToSet G A₂ v ≤ distToSet G A₁ v :=
  Finset.inf_mono h

end PivotAPI

section BunchesClusters

variable {V : Type*} [Fintype V]

/-- The bunch `B_A(v) = { w ∈ V | d_G(v, w) < d_G(v, p_A(v)) }` (`main.tex:273`). -/
noncomputable def bunch (G : SimpleGraph V) (A : Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => G.edist v w < distToSet G A v

/-- The cluster `C_A(w) = { v ∈ V | d_G(w, v) < d_G(v, p_A(v)) }` (`main.tex:274`). -/
noncomputable def cluster (G : SimpleGraph V) (A : Finset V) (w : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => G.edist w v < distToSet G A v

/-- The union of clusters `C_A(S) = ⋃_{w ∈ S} C_A(w)` (`main.tex:280`). -/
noncomputable def clusterUnion (G : SimpleGraph V) (A S : Finset V) : Finset V := by
  classical
  exact S.biUnion (cluster G A)

theorem mem_bunch_iff {G : SimpleGraph V} {A : Finset V} {v w : V} :
    w ∈ bunch G A v ↔ G.edist v w < distToSet G A v := by
  classical
  simp [bunch]

theorem mem_cluster_iff {G : SimpleGraph V} {A : Finset V} {w v : V} :
    v ∈ cluster G A w ↔ G.edist w v < distToSet G A v := by
  classical
  simp [cluster]

/-- Bunch-cluster duality: `w ∈ B_A(v) ↔ v ∈ C_A(w)` (`main.tex:280, 566`). -/
theorem mem_bunch_iff_mem_cluster {G : SimpleGraph V} {A : Finset V} {v w : V} :
    w ∈ bunch G A v ↔ v ∈ cluster G A w := by
  rw [mem_bunch_iff, mem_cluster_iff, G.edist_comm]

/-- `v ∈ C_A(S)` iff `S` intersects `B_A(v)` (`main.tex:280, 565-568`). -/
theorem mem_clusterUnion_iff {G : SimpleGraph V} {A S : Finset V} {v : V} :
    v ∈ clusterUnion G A S ↔ ∃ w ∈ S, w ∈ bunch G A v := by
  classical
  simp only [clusterUnion, Finset.mem_biUnion, mem_bunch_iff_mem_cluster]

theorem bunch_anti {G : SimpleGraph V} {A₁ A₂ : Finset V} (h : A₁ ⊆ A₂) (v : V) :
    bunch G A₂ v ⊆ bunch G A₁ v := by
  intro w hw
  rw [mem_bunch_iff] at hw ⊢
  exact lt_of_lt_of_le hw (distToSet_anti h v)

theorem cluster_anti {G : SimpleGraph V} {A₁ A₂ : Finset V} (h : A₁ ⊆ A₂) (w : V) :
    cluster G A₂ w ⊆ cluster G A₁ w := by
  intro v hv
  rw [mem_cluster_iff] at hv ⊢
  exact lt_of_lt_of_le hv (distToSet_anti h v)

theorem bunch_eq_empty_of_mem {G : SimpleGraph V} {A : Finset V} {v : V} (hv : v ∈ A) :
    bunch G A v = ∅ := by
  ext w
  rw [mem_bunch_iff, distToSet_eq_zero_of_mem hv]
  simp

theorem cluster_eq_empty_of_mem {G : SimpleGraph V} {A : Finset V} {w : V} (hw : w ∈ A) :
    cluster G A w = ∅ := by
  ext v
  rw [mem_cluster_iff]
  simp only [Finset.notMem_empty, iff_false, not_lt]
  rw [G.edist_comm]
  exact distToSet_le_edist hw

theorem self_mem_bunch_of_notMem {G : SimpleGraph V} {A : Finset V} {v : V} (hv : v ∉ A) :
    v ∈ bunch G A v := by
  rw [mem_bunch_iff, G.edist_self]
  exact distToSet_pos_of_notMem hv

theorem card_clusterUnion_le (G : SimpleGraph V) (A S : Finset V) :
    (clusterUnion G A S).card ≤ ∑ w ∈ S, (cluster G A w).card := by
  classical
  exact Finset.card_biUnion_le

theorem sum_card_cluster_eq_sum_card_bunch_inter [DecidableEq V] (G : SimpleGraph V)
    (A W : Finset V) :
    ∑ w ∈ W, (cluster G A w).card = ∑ v : V, (bunch G A v ∩ W).card := by
  classical
  calc ∑ w ∈ W, (cluster G A w).card
      = ∑ w ∈ W, ∑ v : V, if w ∈ bunch G A v then 1 else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1
          ext v
          simp [mem_bunch_iff_mem_cluster]
    _ = ∑ v : V, ∑ w ∈ W, if w ∈ bunch G A v then 1 else 0 := Finset.sum_comm
    _ = ∑ v : V, (bunch G A v ∩ W).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1
          ext w
          simp [Finset.mem_inter, and_comm]

/-! ### Unconditional Thorup–Zwick Hitting Set Theorem -/

/-- Hockey-stick identity: `∑_{j < m} choose j k = choose m (k + 1)`. -/
private theorem sum_range_choose (k : ℕ) :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, Nat.choose j k = Nat.choose m (k + 1)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_choose k m, Nat.choose_succ_succ, add_comm]

/-- Averaging lemma over `k`-subsets of `W`: for a fixed vertex `v`,
`(k + 1) * ∑_{S ∈ W.powersetCard k} |B_{A ∪ S}(v) ∩ W| ≤ |W| * choose |W| k`. -/
private theorem sum_powersetCard_card_bunch_inter_le [DecidableEq V] {G : SimpleGraph V}
    (ord : LinearOrder V) (A W : Finset V) (v : V) (k : ℕ) :
    (k + 1) * ∑ S ∈ W.powersetCard k, (bunch G (A ∪ S) v ∩ W).card ≤
      W.card * Nat.choose W.card k := by
  classical
  let rankW : V → ℕ := fun w => (W.filter fun z => bfsLt G ord v z w).card
  have hrank_lt_of_bfsLt : ∀ {a b}, a ∈ W → bfsLt G ord v a b → rankW a < rankW b := by
    intro a b ha hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, ?_⟩
      intro hm
      exact bfsLt_irrefl G ord v a (Finset.mem_filter.mp hm).2
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, bfsLt_trans G ord v hz.2 hab⟩
  have hrank_lt : ∀ w ∈ W, rankW w < W.card := by
    intro w hw
    have hsub : W.filter (fun z => bfsLt G ord v z w) ⊂ W := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨w, hw, fun hm => bfsLt_irrefl G ord v w (Finset.mem_filter.mp hm).2⟩
    exact Finset.card_lt_card hsub
  have hrank_inj : Set.InjOn rankW (W : Set V) := by
    intro a ha b hb heq
    rcases bfsLt_trichotomy G ord v a b with h1 | rfl | h2
    · exact absurd heq (hrank_lt_of_bfsLt ha h1).ne
    · rfl
    · exact absurd heq.symm (hrank_lt_of_bfsLt hb h2).ne
  have himg_rankW : W.image rankW = Finset.range W.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨w, hw, rfl⟩
      exact Finset.mem_range.mpr (hrank_lt w hw)
    · rw [Finset.card_range, Finset.card_image_of_injOn hrank_inj]
  have hterm : ∀ S ∈ W.powersetCard k,
      (bunch G (A ∪ S) v ∩ W).card ≤
        ((Finset.range W.card).filter fun i => ∀ a ∈ S, i < rankW a).card := by
    intro S _
    have himg : (bunch G (A ∪ S) v ∩ W).image rankW ⊆
        (Finset.range W.card).filter fun i => ∀ a ∈ S, i < rankW a := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨w, hw, rfl⟩
      rcases Finset.mem_inter.mp hw with ⟨hwb, hwW⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrank_lt w hwW), fun a haS => ?_⟩
      have hed : G.edist v w < G.edist v a :=
        lt_of_lt_of_le (mem_bunch_iff.mp hwb) (distToSet_le_edist (Finset.mem_union_right A haS))
      exact hrank_lt_of_bfsLt hwW (bfsLt_of_edist_lt hed)
    calc (bunch G (A ∪ S) v ∩ W).card
        = ((bunch G (A ∪ S) v ∩ W).image rankW).card :=
          (Finset.card_image_of_injOn (hrank_inj.mono Finset.inter_subset_right)).symm
      _ ≤ ((Finset.range W.card).filter fun i => ∀ a ∈ S, i < rankW a).card :=
          Finset.card_le_card himg
  have htail_card : ∀ i ∈ Finset.range W.card,
      (W.filter fun a => i < rankW a).card = W.card - 1 - i := by
    intro i hi
    have hi_lt : i < W.card := Finset.mem_range.mp hi
    have himg_tail : (W.filter fun a => i < rankW a).image rankW = Finset.Ioo i W.card := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨a, ⟨haW, hij⟩, rfl⟩
        exact ⟨hij, hrank_lt a haW⟩
      · rintro ⟨hij, hjW⟩
        have hj_mem : j ∈ W.image rankW := by rw [himg_rankW]; exact Finset.mem_range.mpr hjW
        rcases Finset.mem_image.mp hj_mem with ⟨a, haW, rfl⟩
        exact ⟨a, ⟨haW, hij⟩, rfl⟩
    calc (W.filter fun a => i < rankW a).card
        = ((W.filter fun a => i < rankW a).image rankW).card :=
          (Finset.card_image_of_injOn (hrank_inj.mono (Finset.filter_subset _ _))).symm
      _ = (Finset.Ioo i W.card).card := by rw [himg_tail]
      _ = W.card - 1 - i := by rw [Nat.card_Ioo]; omega
  have hsum_le : ∑ S ∈ W.powersetCard k, (bunch G (A ∪ S) v ∩ W).card ≤
      Nat.choose W.card (k + 1) := by
    calc ∑ S ∈ W.powersetCard k, (bunch G (A ∪ S) v ∩ W).card
        ≤ ∑ S ∈ W.powersetCard k,
            ((Finset.range W.card).filter fun i => ∀ a ∈ S, i < rankW a).card :=
          Finset.sum_le_sum hterm
      _ = ∑ S ∈ W.powersetCard k, ∑ i ∈ Finset.range W.card,
            if ∀ a ∈ S, i < rankW a then 1 else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ i ∈ Finset.range W.card, ∑ S ∈ W.powersetCard k,
            if ∀ a ∈ S, i < rankW a then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.range W.card, Nat.choose (W.card - 1 - i) k := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          have hfilt_eq : (W.powersetCard k).filter (fun S => ∀ a ∈ S, i < rankW a) =
              (W.filter fun a => i < rankW a).powersetCard k := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
            exact ⟨fun ⟨⟨hSW, hSc⟩, hlt⟩ => ⟨fun a ha => ⟨hSW ha, hlt a ha⟩, hSc⟩,
              fun ⟨hS, hSc⟩ => ⟨⟨fun a ha => (hS ha).1, hSc⟩, fun a ha => (hS ha).2⟩⟩
          rw [hfilt_eq, Finset.card_powersetCard, htail_card i hi]
      _ = ∑ j ∈ Finset.range W.card, Nat.choose j k := by
          refine Finset.sum_nbij (fun i => W.card - 1 - i) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_range] at hi ⊢
            omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_range] at ha hb
            dsimp only at hab
            omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨W.card - 1 - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
              by dsimp only; omega⟩
          · intro _ _
            rfl
      _ = Nat.choose W.card (k + 1) := sum_range_choose k W.card
  calc (k + 1) * ∑ S ∈ W.powersetCard k, (bunch G (A ∪ S) v ∩ W).card
      ≤ (k + 1) * Nat.choose W.card (k + 1) := Nat.mul_le_mul_left _ hsum_le
    _ = Nat.choose W.card k * (W.card - k) := by
        rw [mul_comm, Nat.choose_succ_right_eq]
    _ ≤ Nat.choose W.card k * W.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = W.card * Nat.choose W.card k := mul_comm _ _

/-- One halving step for clusters. -/
private theorem exists_cluster_halving_step [DecidableEq V] {G : SimpleGraph V}
    (ord : LinearOrder V) (A : Finset V) {k : ℕ} (hk : 1 ≤ k)
    (hWk : k ≤ (Finset.univ.filter fun w => 2 * Fintype.card V / k < (cluster G A w).card).card) :
    ∃ S : Finset V, S.card = k ∧
      2 * (Finset.univ.filter fun w =>
          2 * Fintype.card V / k < (cluster G (A ∪ S) w).card).card <
        (Finset.univ.filter fun w =>
          2 * Fintype.card V / k < (cluster G A w).card).card := by
  classical
  set W := Finset.univ.filter fun w => 2 * Fintype.card V / k < (cluster G A w).card
  have hsum_all : (k + 1) * ∑ S ∈ W.powersetCard k, ∑ w ∈ W, (cluster G (A ∪ S) w).card ≤
      Fintype.card V * W.card * Nat.choose W.card k := by
    have heq : ∑ S ∈ W.powersetCard k, ∑ w ∈ W, (cluster G (A ∪ S) w).card =
        ∑ v : V, ∑ S ∈ W.powersetCard k, (bunch G (A ∪ S) v ∩ W).card := by
      calc ∑ S ∈ W.powersetCard k, ∑ w ∈ W, (cluster G (A ∪ S) w).card
          = ∑ S ∈ W.powersetCard k, ∑ v : V, (bunch G (A ∪ S) v ∩ W).card :=
            Finset.sum_congr rfl fun S _ => sum_card_cluster_eq_sum_card_bunch_inter G (A ∪ S) W
        _ = ∑ v : V, ∑ S ∈ W.powersetCard k, (bunch G (A ∪ S) v ∩ W).card := Finset.sum_comm
    rw [heq, Finset.mul_sum]
    calc ∑ v : V, (k + 1) * ∑ S ∈ W.powersetCard k, (bunch G (A ∪ S) v ∩ W).card
        ≤ ∑ _v : V, W.card * Nat.choose W.card k :=
          Finset.sum_le_sum fun v _ => sum_powersetCard_card_bunch_inter_le ord A W v k
      _ = Fintype.card V * (W.card * Nat.choose W.card k) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card V * W.card * Nat.choose W.card k := by ring
  have hne : (W.powersetCard k).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hWk
  obtain ⟨S, hS_mem, hS_le⟩ : ∃ S ∈ W.powersetCard k,
      (k + 1) * ∑ w ∈ W, (cluster G (A ∪ S) w).card ≤ Fintype.card V * W.card := by
    by_contra hall
    push Not at hall
    have hgt : (W.powersetCard k).card * (Fintype.card V * W.card) <
        ∑ S ∈ W.powersetCard k, (k + 1) * ∑ w ∈ W, (cluster G (A ∪ S) w).card := by
      have hstrict : ∑ _S ∈ W.powersetCard k, Fintype.card V * W.card <
          ∑ S ∈ W.powersetCard k, (k + 1) * ∑ w ∈ W, (cluster G (A ∪ S) w).card :=
        Finset.sum_lt_sum_of_nonempty hne hall
      rwa [Finset.sum_const, smul_eq_mul] at hstrict
    rw [Finset.card_powersetCard, ← Finset.mul_sum] at hgt
    have hcomm : Nat.choose W.card k * (Fintype.card V * W.card) =
        Fintype.card V * W.card * Nat.choose W.card k := by ring
    omega
  refine ⟨S, (Finset.mem_powersetCard.mp hS_mem).2, ?_⟩
  set W' := Finset.univ.filter fun w => 2 * Fintype.card V / k < (cluster G (A ∪ S) w).card
  have hW'_sub : W' ⊆ W := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _,
      lt_of_lt_of_le hw.2 (Finset.card_le_card (cluster_anti Finset.subset_union_left w))⟩
  have hT_gt : 2 * Fintype.card V < k * (2 * Fintype.card V / k + 1) :=
    Nat.lt_mul_div_succ (2 * Fintype.card V) (by omega)
  have hW'_bound : W'.card * (2 * Fintype.card V / k + 1) ≤
      ∑ w ∈ W, (cluster G (A ∪ S) w).card := by
    calc W'.card * (2 * Fintype.card V / k + 1)
        = ∑ _w ∈ W', (2 * Fintype.card V / k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ W', (cluster G (A ∪ S) w).card :=
          Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w ∈ W, (cluster G (A ∪ S) w).card := Finset.sum_le_sum_of_subset hW'_sub
  have hn_pos : 0 < Fintype.card V := by
    have hW_pos : 0 < W.card := lt_of_lt_of_le (by omega) hWk
    have hW_le : W.card ≤ Fintype.card V := Finset.card_le_univ W
    omega
  by_cases hW'0 : W'.card = 0
  · rw [hW'0]; omega
  · have hW'_pos : 0 < W'.card := Nat.pos_of_ne_zero hW'0
    have hlt_all : 2 * W'.card * Fintype.card V < Fintype.card V * W.card := by
      calc 2 * W'.card * Fintype.card V
          = W'.card * (2 * Fintype.card V) := by ring
        _ < W'.card * (k * (2 * Fintype.card V / k + 1)) := Nat.mul_lt_mul_of_pos_left hT_gt hW'_pos
        _ = k * (W'.card * (2 * Fintype.card V / k + 1)) := by ring
        _ ≤ (k + 1) * (W'.card * (2 * Fintype.card V / k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ k)
        _ ≤ (k + 1) * ∑ w ∈ W, (cluster G (A ∪ S) w).card := Nat.mul_le_mul_left _ hW'_bound
        _ ≤ Fintype.card V * W.card := hS_le
    nlinarith

/-- Iterated halving yields a landmark set `A_cluster` of size `≤ k * (Nat.log 2 n + 1)` bounding
every cluster by `2 * n / k`. -/
private theorem exists_cluster_hittingSet_aux {G : SimpleGraph V}
    (ord : LinearOrder V) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m : ℕ) (A : Finset V),
      (Finset.univ.filter fun w => 2 * Fintype.card V / k < (cluster G A w).card).card ≤ m →
      ∃ A' : Finset V, A ⊆ A' ∧
        A'.card ≤ A.card + (if m = 0 then 0 else k * (Nat.log 2 m + 1)) ∧
        ∀ w : V, (cluster G A' w).card ≤ 2 * Fintype.card V / k := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A hm
    set W := Finset.univ.filter fun w => 2 * Fintype.card V / k < (cluster G A w).card
    by_cases hW0 : W.card = 0
    · refine ⟨A, subset_rfl, Nat.le_add_right _ _, fun w => ?_⟩
      by_contra hgt
      push Not at hgt
      have hw : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have : 0 < W.card := Finset.card_pos.mpr ⟨w, hw⟩
      omega
    · have hm_ne : m ≠ 0 := by omega
      by_cases hWk : W.card ≤ k
      · refine ⟨A ∪ W, Finset.subset_union_left, ?_, fun w => ?_⟩
        · rw [ite_eq_right hm_ne]
          have h1 : k ≤ k * (Nat.log 2 m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos _)
          exact (Finset.card_union_le A W).trans (by omega)
        · by_cases hwW : w ∈ W
          · rw [cluster_eq_empty_of_mem (Finset.mem_union_right A hwW), Finset.card_empty]
            exact Nat.zero_le _
          · have hle : (cluster G A w).card ≤ 2 * Fintype.card V / k := by
              by_contra hgt
              push Not at hgt
              exact hwW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
            exact (Finset.card_le_card (cluster_anti Finset.subset_union_left w)).trans hle
      · push Not at hWk
        obtain ⟨S, hSc, hhalf⟩ := exists_cluster_halving_step ord A hk hWk.le
        set W' := Finset.univ.filter fun w => 2 * Fintype.card V / k < (cluster G (A ∪ S) w).card
        change 2 * W'.card < W.card at hhalf
        have hW'_le : W'.card ≤ m / 2 := by omega
        have hm2_lt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm_ne) (by decide)
        obtain ⟨A', hA'sub, hA'card, hA'bound⟩ := ih (m / 2) hm2_lt (A ∪ S) hW'_le
        refine ⟨A', Finset.subset_union_left.trans hA'sub, ?_, hA'bound⟩
        rw [ite_eq_right hm_ne]
        have hAuS : (A ∪ S).card ≤ A.card + k := (Finset.card_union_le A S).trans (by omega)
        split_ifs at hA'card with hm20
        · have : k ≤ k * (Nat.log 2 m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos _)
          omega
        · have hm_ge2 : 2 ≤ m := by omega
          have hlog : Nat.log 2 (m / 2) + 1 = Nat.log 2 m := by
            rw [Nat.log_div_base 2 m]
            exact Nat.sub_add_cancel (Nat.log_pos (by decide) hm_ge2)
          have hmul : k + k * (Nat.log 2 (m / 2) + 1) = k * (Nat.log 2 m + 1) := by
            rw [hlog]; ring
          omega

/-- Descending factorial ratio inequality for `m ≤ n` and `k ≤ m`:
`m.descFactorial k * n^k ≤ n.descFactorial k * m^k`. -/
private theorem descFactorial_mul_pow_le {m n : ℕ} (hmn : m ≤ n) :
    ∀ k : ℕ, k ≤ m →
      (m.descFactorial k : ℝ) * (n : ℝ) ^ k ≤ (n.descFactorial k : ℝ) * (m : ℝ) ^ k
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := descFactorial_mul_pow_le hmn k (by omega)
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      push_cast
      have hstep : ((m - k : ℕ) : ℝ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) * (m : ℝ) := by
        have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hmk, hnk]
        have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      calc ((m - k : ℕ) : ℝ) * (m.descFactorial k : ℝ) * ((n : ℝ) ^ k * (n : ℝ))
          = ((m.descFactorial k : ℝ) * (n : ℝ) ^ k) * (((m - k : ℕ) : ℝ) * (n : ℝ)) := by ring
        _ ≤ ((n.descFactorial k : ℝ) * (m : ℝ) ^ k) * (((n - k : ℕ) : ℝ) * (m : ℝ)) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = ((n - k : ℕ) : ℝ) * (n.descFactorial k : ℝ) * ((m : ℝ) ^ k * (m : ℝ)) := by ring

/-- When `2 * n < k * t`, strictly fewer than half of all `k`-subsets of an `n`-set miss a fixed
`t`-subset: `2 * choose (n - t) k < choose n k`. -/
private theorem two_mul_choose_sub_lt {n t k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (htn : t ≤ n)
    (hkt : 2 * n < k * t) : 2 * Nat.choose (n - t) k < Nat.choose n k := by
  by_cases hntk : n - t < k
  · rw [Nat.choose_eq_zero_of_lt hntk, mul_zero]
    exact Nat.choose_pos hkn
  · push Not at hntk
    set m := n - t
    have hm_pos : 0 < m := lt_of_lt_of_le (by omega) hntk
    have hmn : m ≤ n := Nat.sub_le n t
    have hdesc := descFactorial_mul_pow_le hmn k hntk
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_pos hmn)
    have hrat : (1 : ℝ) + (t : ℝ) / (m : ℝ) = (n : ℝ) / (m : ℝ) := by
      have hm_add : (m : ℝ) + (t : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel htn
      field_simp
      linarith
    have hbern : (2 : ℝ) < ((n : ℝ) / (m : ℝ)) ^ k := by
      have hge : (-2 : ℝ) ≤ (t : ℝ) / (m : ℝ) := by
        linarith [show (0 : ℝ) ≤ (t : ℝ) / (m : ℝ) by positivity]
      have h1 : (1 : ℝ) + (k : ℝ) * ((t : ℝ) / (m : ℝ)) ≤ ((1 : ℝ) + (t : ℝ) / (m : ℝ)) ^ k :=
        one_add_mul_le_pow hge k
      rw [hrat] at h1
      have hkt_r : (2 : ℝ) * (n : ℝ) < (k : ℝ) * (t : ℝ) := by exact_mod_cast hkt
      have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have h2 : (2 : ℝ) < (k : ℝ) * ((t : ℝ) / (m : ℝ)) := by
        rw [← mul_div_assoc, lt_div_iff₀ hm_rpos]
        nlinarith
      linarith
    have hpow_lt : (2 : ℝ) * (m : ℝ) ^ k < (n : ℝ) ^ k := by
      rw [div_pow, lt_div_iff₀ (pow_pos hm_rpos k)] at hbern
      linarith
    have hnd_pos : (0 : ℝ) < (n.descFactorial k : ℝ) := by
      have : 0 < n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos hkn)
      exact_mod_cast this
    have hdesc_lt : (2 : ℝ) * (m.descFactorial k : ℝ) < (n.descFactorial k : ℝ) := by
      have hmul : (2 : ℝ) * (m.descFactorial k : ℝ) * (n : ℝ) ^ k <
          (n.descFactorial k : ℝ) * (n : ℝ) ^ k := by
        calc (2 : ℝ) * (m.descFactorial k : ℝ) * (n : ℝ) ^ k
            = 2 * ((m.descFactorial k : ℝ) * (n : ℝ) ^ k) := by ring
          _ ≤ 2 * ((n.descFactorial k : ℝ) * (m : ℝ) ^ k) := by linarith
          _ = (n.descFactorial k : ℝ) * (2 * (m : ℝ) ^ k) := by ring
          _ < (n.descFactorial k : ℝ) * (n : ℝ) ^ k :=
              mul_lt_mul_of_pos_left hpow_lt hnd_pos
      exact lt_of_mul_lt_mul_right hmul (pow_pos hn_rpos k).le
    have hdesc_nat : 2 * m.descFactorial k < n.descFactorial k := by exact_mod_cast hdesc_lt
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at hdesc_nat
    have hcomm : 2 * (k.factorial * Nat.choose m k) = k.factorial * (2 * Nat.choose m k) := by ring
    rw [hcomm] at hdesc_nat
    exact Nat.lt_of_mul_lt_mul_left hdesc_nat

/-- One halving step for bunches via `k`-subset hitting-set averaging. -/
private theorem exists_bunch_halving_step [DecidableEq V] {G : SimpleGraph V}
    (ord : LinearOrder V) (A : Finset V) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V)
    (hUne : (Finset.univ.filter fun v => 2 * Fintype.card V / k < (bunch G A v).card).Nonempty) :
    ∃ S : Finset V, S.card = k ∧
      2 * (Finset.univ.filter fun v =>
          2 * Fintype.card V / k < (bunch G (A ∪ S) v).card).card <
        (Finset.univ.filter fun v =>
          2 * Fintype.card V / k < (bunch G A v).card).card := by
  set n := Fintype.card V with hn_def
  set t := 2 * n / k + 1 with ht_def
  set U := Finset.univ.filter fun v => 2 * n / k < (bunch G A v).card
  have ht_le_n : t ≤ n := by
    obtain ⟨v₀, hv₀⟩ := hUne
    have h1 : t ≤ (bunch G A v₀).card := (Finset.mem_filter.mp hv₀).2
    exact h1.trans (Finset.card_le_univ _)
  let Bv : V → Finset V := fun v => insert v (bfsPrefix G ord v (t - 1))
  have hBv_card : ∀ v, (Bv v).card = t := by
    intro v
    have hv_not : v ∉ bfsPrefix G ord v (t - 1) := fun hm =>
      (mem_bfsPrefix_iff.mp hm).1 rfl
    have ht1 : t - 1 ≤ n - 1 := Nat.sub_le_sub_right ht_le_n 1
    change (insert v (bfsPrefix G ord v (t - 1))).card = t
    rw [Finset.card_insert_of_notMem hv_not, card_bfsPrefix (by rw [← hn_def]; exact ht1)]
    exact Nat.sub_add_cancel (by rw [ht_def]; exact Nat.succ_pos _)
  have hhit_leaves : ∀ (S : Finset V) (v : V), (S ∩ Bv v).Nonempty →
      (bunch G (A ∪ S) v).card ≤ 2 * n / k := by
    intro S v ⟨a, ha⟩
    rcases Finset.mem_inter.mp ha with ⟨haS, haBv⟩
    have hsub : bunch G (A ∪ S) v ⊆ Bv v \ {a} := by
      intro w hw
      have hed : G.edist v w < G.edist v a :=
        lt_of_lt_of_le (mem_bunch_iff.mp hw) (distToSet_le_edist (Finset.mem_union_right A haS))
      refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr fun h => by
        rw [h] at hed; exact lt_irrefl _ hed⟩
      by_cases hwv : w = v
      · subst hwv
        exact Finset.mem_insert_self w _
      · refine Finset.mem_insert_of_mem (mem_bfsPrefix_iff.mpr ⟨hwv, ?_⟩)
        rcases Finset.mem_insert.mp haBv with rfl | haPref
        · rw [G.edist_self] at hed
          exact absurd hed (not_lt_of_ge bot_le)
        · exact (bfsRank_lt_of_bfsLt hwv (bfsLt_of_edist_lt hed)).trans
            (mem_bfsPrefix_iff.mp haPref).2
    have hcard_sdiff : (Bv v \ {a}).card = t - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr haBv), hBv_card v,
        Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard_sdiff, ht_def, Nat.add_sub_cancel] at hle
    exact hle
  have hkt : 2 * n < k * t := Nat.lt_mul_div_succ (2 * n) (by omega)
  have hmiss : ∀ v ∈ U,
      2 * ((Finset.univ.powersetCard k).filter fun S => S ∩ Bv v = ∅).card < Nat.choose n k := by
    intro v _
    have heq : (Finset.univ.powersetCard k).filter (fun S => S ∩ Bv v = ∅) =
        (Finset.univ \ Bv v).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff,
        Finset.subset_univ, true_and, Finset.disjoint_iff_inter_eq_empty, and_comm]
    rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hBv_card v]
    exact two_mul_choose_sub_lt hk hkn ht_le_n hkt
  have hsum_lt : 2 * ∑ S ∈ Finset.univ.powersetCard k,
      (U.filter fun v => S ∩ Bv v = ∅).card < U.card * Nat.choose n k := by
    have hswap : ∑ S ∈ Finset.univ.powersetCard k, (U.filter fun v => S ∩ Bv v = ∅).card =
        ∑ v ∈ U, ((Finset.univ.powersetCard k).filter fun S => S ∩ Bv v = ∅).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ v ∈ U, 2 * ((Finset.univ.powersetCard k).filter fun S => S ∩ Bv v = ∅).card
        < ∑ _v ∈ U, Nat.choose n k := Finset.sum_lt_sum_of_nonempty hUne hmiss
      _ = U.card * Nat.choose n k := by rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨S, hS_mem, hS_lt⟩ : ∃ S ∈ Finset.univ.powersetCard k,
      2 * (U.filter fun v => S ∩ Bv v = ∅).card < U.card := by
    by_contra hall
    push Not at hall
    have hge : Nat.choose n k * U.card ≤
        ∑ S ∈ Finset.univ.powersetCard k, 2 * (U.filter fun v => S ∩ Bv v = ∅).card := by
      calc Nat.choose n k * U.card
          = (Finset.univ.powersetCard k : Finset (Finset V)).card * U.card := by
            rw [Finset.card_powersetCard, Finset.card_univ]
        _ = ∑ _S ∈ Finset.univ.powersetCard k, U.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ S ∈ Finset.univ.powersetCard k, 2 * (U.filter fun v => S ∩ Bv v = ∅).card :=
            Finset.sum_le_sum hall
    rw [← Finset.mul_sum] at hge
    have hcomm : Nat.choose n k * U.card = U.card * Nat.choose n k := mul_comm _ _
    omega
  refine ⟨S, (Finset.mem_powersetCard.mp hS_mem).2, ?_⟩
  have hsubU : (Finset.univ.filter fun v => 2 * n / k < (bunch G (A ∪ S) v).card) ⊆
      U.filter fun v => S ∩ Bv v = ∅ := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le hv' (Finset.card_le_card (bunch_anti Finset.subset_union_left v))⟩, ?_⟩
    by_contra hne_inter
    have hle := hhit_leaves S v (Finset.nonempty_iff_ne_empty.mpr hne_inter)
    omega
  have hcard_le := Finset.card_le_card hsubU
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcard_le) hS_lt

/-- Iterated halving yields a landmark set `A_bunch` of size `≤ k * (Nat.log 2 n + 1)` bounding
every bunch by `2 * n / k`. -/
private theorem exists_bunch_hittingSet_aux {G : SimpleGraph V}
    (ord : LinearOrder V) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∀ (m : ℕ) (A : Finset V),
      (Finset.univ.filter fun v => 2 * Fintype.card V / k < (bunch G A v).card).card ≤ m →
      ∃ A' : Finset V, A ⊆ A' ∧
        A'.card ≤ A.card + (if m = 0 then 0 else k * (Nat.log 2 m + 1)) ∧
        ∀ v : V, (bunch G A' v).card ≤ 2 * Fintype.card V / k := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A hm
    set U := Finset.univ.filter fun v => 2 * Fintype.card V / k < (bunch G A v).card
    by_cases hU0 : U.card = 0
    · refine ⟨A, subset_rfl, Nat.le_add_right _ _, fun v => ?_⟩
      by_contra hgt
      push Not at hgt
      have hv : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have : 0 < U.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · have hm_ne : m ≠ 0 := by omega
      have hUne : U.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hU0)
      obtain ⟨S, hSc, hhalf⟩ := exists_bunch_halving_step ord A hk hkn hUne
      set U' := Finset.univ.filter fun v => 2 * Fintype.card V / k < (bunch G (A ∪ S) v).card
      change 2 * U'.card < U.card at hhalf
      have hU'_le : U'.card ≤ m / 2 := by omega
      have hm2_lt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm_ne) (by decide)
      obtain ⟨A', hA'sub, hA'card, hA'bound⟩ := ih (m / 2) hm2_lt (A ∪ S) hU'_le
      refine ⟨A', Finset.subset_union_left.trans hA'sub, ?_, hA'bound⟩
      rw [ite_eq_right hm_ne]
      have hAuS : (A ∪ S).card ≤ A.card + k := (Finset.card_union_le A S).trans (by omega)
      split_ifs at hA'card with hm20
      · have : k ≤ k * (Nat.log 2 m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos _)
        omega
      · have hm_ge2 : 2 ≤ m := by omega
        have hlog : Nat.log 2 (m / 2) + 1 = Nat.log 2 m := by
          rw [Nat.log_div_base 2 m]
          exact Nat.sub_add_cancel (Nat.log_pos (by decide) hm_ge2)
        have hmul : k + k * (Nat.log 2 (m / 2) + 1) = k * (Nat.log 2 m + 1) := by
          rw [hlog]; ring
        omega

/-- **Thorup–Zwick Hitting Set Theorem** (proved unconditionally under standard Lean axioms;
cited at `main.tex:276, 535`): for any finite graph `G` on `n ≥ 1` vertices and real parameter
`1 ≤ s ≤ n`, there exists a nonempty set `A ⊆ V` with
`|A| ≤ 3 * ⌊s⌋₊ * (Nat.log 2 n + 1)`, `|B_A(v)| ≤ 4 n / s`, and `|C_A(w)| ≤ 4 n / s` for all
`v, w ∈ V`. -/
theorem exists_thorupZwick_hittingSet [Nonempty V] (G : SimpleGraph V) (ord : LinearOrder V)
    {s : ℝ} (hs1 : 1 ≤ s) (hsn : s ≤ (Fintype.card V : ℝ)) :
    ∃ A : Finset V, A.Nonempty ∧
      A.card ≤ 3 * ⌊s⌋₊ * (Nat.log 2 (Fintype.card V) + 1) ∧
      (∀ v : V, ((bunch G A v).card : ℝ) ≤ 4 * (Fintype.card V : ℝ) / s) ∧
      (∀ w : V, ((cluster G A w).card : ℝ) ≤ 4 * (Fintype.card V : ℝ) / s) := by
  classical
  set n := Fintype.card V
  set k := ⌊s⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hs1 : ((1 : ℕ) : ℝ) ≤ s)
  have hkn : k ≤ n := Nat.floor_le_of_le hsn
  have hn_ne : n ≠ 0 := Fintype.card_ne_zero
  obtain ⟨Ac, -, hAc_card, hAc_bound⟩ := exists_cluster_hittingSet_aux (G := G) ord hk1 n ∅
    (Finset.card_le_univ _)
  obtain ⟨Ab, -, hAb_card, hAb_bound⟩ := exists_bunch_hittingSet_aux (G := G) ord hk1 hkn n ∅
    (Finset.card_le_univ _)
  rw [Finset.card_empty, zero_add, ite_eq_right hn_ne] at hAc_card hAb_card
  let v₀ : V := Classical.arbitrary V
  let A : Finset V := insert v₀ (Ac ∪ Ab)
  have hAc_sub : Ac ⊆ A := Finset.subset_union_left.trans (Finset.subset_insert v₀ _)
  have hAb_sub : Ab ⊆ A := Finset.subset_union_right.trans (Finset.subset_insert v₀ _)
  have hA_card : A.card ≤ 3 * k * (Nat.log 2 n + 1) := by
    have h1 : A.card ≤ (Ac ∪ Ab).card + 1 := Finset.card_insert_le _ _
    have h2 : (Ac ∪ Ab).card ≤ Ac.card + Ab.card := Finset.card_union_le _ _
    have h3 : 1 ≤ k * (Nat.log 2 n + 1) := Nat.mul_pos hk1 (Nat.succ_pos _)
    nlinarith
  have hs_le_2k : s ≤ 2 * (k : ℝ) := by
    have hlt : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hdiv_le : ((2 * n / k : ℕ) : ℝ) ≤ 4 * (n : ℝ) / s := by
    have hs_pos : (0 : ℝ) < s := by linarith
    have h1 : ((2 * n / k : ℕ) : ℝ) * (k : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self (2 * n) k)
    rw [le_div_iff₀ hs_pos]
    calc ((2 * n / k : ℕ) : ℝ) * s
        ≤ ((2 * n / k : ℕ) : ℝ) * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_le_2k (Nat.cast_nonneg _)
      _ = 2 * (((2 * n / k : ℕ) : ℝ) * (k : ℝ)) := by ring
      _ ≤ 2 * (2 * (n : ℝ)) := by linarith
      _ = 4 * (n : ℝ) := by ring
  refine ⟨A, Finset.insert_nonempty v₀ _, hA_card, fun v => ?_, fun w => ?_⟩
  · have hle : (bunch G A v).card ≤ 2 * n / k :=
      (Finset.card_le_card (bunch_anti hAb_sub v)).trans (hAb_bound v)
    exact (by exact_mod_cast hle : ((bunch G A v).card : ℝ) ≤ ((2 * n / k : ℕ) : ℝ)).trans hdiv_le
  · have hle : (cluster G A w).card ≤ 2 * n / k :=
      (Finset.card_le_card (cluster_anti hAc_sub w)).trans (hAc_bound w)
    exact (by exact_mod_cast hle : ((cluster G A w).card : ℝ) ≤ ((2 * n / k : ℕ) : ℝ)).trans hdiv_le

end BunchesClusters

end Papers.arxiv_2310_12239
