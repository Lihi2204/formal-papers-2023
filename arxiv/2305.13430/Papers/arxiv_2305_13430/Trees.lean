module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Esther Conrad, "Introduction
   to Robust Power Domination", arXiv:2305.13430 (v1), https://arxiv.org/abs/2305.13430.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13430.GeneralBounds

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Set.Card

/-!
# Robust Power Domination of Trees

This module formalizes Section 5 (*Trees*) of Bjorkman and Conrad, *Introduction to Robust Power
Domination* (`arXiv:2305.13430v1`), including:

- **Theorem 5.1** (`powerDomNumber_tree_eq_spiderNumber`, `thm:treeshhhh02`, Haynes–Hedetniemi–
  Hedetniemi–Henning 2002 Theorem 12): for every finite tree `T`, `γ_P(T) = sp(T)`;
- **Theorem 5.2** (`robustPowerDominationNumber_tree`, `thm:trees`): for every finite tree `T` and
  `k ≥ 0`, `γ̈_P^k(T) = (k + 1) · sp(T)`.
-/

public section

namespace Papers.arxiv_2305_13430

open SimpleGraph

universe u

variable {V : Type u}

/-- **Theorem 5.1** (`thm:treeshhhh02`, Haynes–Hedetniemi–Hedetniemi–Henning 2002 Theorem 12):
for any finite tree `T`, its power domination number equals its spider number `sp(T)`. -/
theorem powerDomNumber_tree_eq_spiderNumber [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.powerDomNumber = T.spiderNumber :=
  hT.powerDomNumber_eq_spiderNumber

/-- In a zero-forcing closed set `C`, if `u ∈ C` is adjacent to `v` and every other neighbor of `u`
belongs to `C`, then `v ∈ C`. -/
private lemma mem_of_zeroForcingStep_eq_tree {G : SimpleGraph V} {C : Set V}
    (hC : G.zeroForcingStep C = C) {u v : V} (hu : u ∈ C) (huv : G.Adj u v)
    (huniq : ∀ w : V, G.Adj u w → w ≠ v → w ∈ C) :
    v ∈ C := by
  by_contra hv
  have hzf : G.ZeroForces C u v :=
    (zeroForces_iff G C u v).mpr ⟨hu, hv, huv, fun w huw hw ↦ by
      by_contra hne
      exact hw (huniq w huw hne)⟩
  have hstep : v ∈ G.zeroForcingStep C := (mem_zeroForcingStep G C v).mpr (Or.inr ⟨u, hzf⟩)
  rw [hC] at hstep
  exact hv hstep

/-- Multiplicity formula when moving `n` copies from vertex `a` to vertex `b`. -/
private lemma count_shift [DecidableEq V] (M : Multiset V) (a b : V) (n : ℕ) (x : V) :
    (M - Multiset.replicate n a + Multiset.replicate n b).count x =
      (M.count x - if x = a then n else 0) + if x = b then n else 0 := by
  rw [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate, Multiset.count_replicate]
  simp only [eq_comm]

/-- Rooted-tree sector boundary helper: if `c` is a child of `v` in `(G, r)`, `x ∈ hT.sector r c`,
`G.Adj x y`, and `y ≠ v`, then `y ∈ hT.sector r c`. -/
private lemma mem_sector_of_adj_of_ne_parent {G : SimpleGraph V} (hT : G.IsTree)
    {r v c x y : V} (hc : hT.IsChild r v c) (hx : x ∈ hT.sector r c)
    (hxy : G.Adj x y) (hyv : y ≠ v) :
    y ∈ hT.sector r c := by
  rcases (hT.adj_iff_isChild_or_isChild).mp hxy with hxy_ch | hyx_ch
  · exact hT.isAncestor_trans hx hxy_ch.isAncestor
  · rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hyx_ch.ne_root).mp hx with rfl | hanc
    · exact absurd (hyx_ch.unique_parent hc) hyv
    · rwa [hT.isAncestor_treeParent_of_isChild hyx_ch] at hanc

/-- Rooted-tree child-sector uniqueness: if `c` is a child of `v` in `(G, r)` and `x` is a neighbor
of `v` lying in `hT.sector r c`, then `x = c`. -/
private lemma eq_child_of_adj_mem_sector {G : SimpleGraph V} (hT : G.IsTree)
    {r v c x : V} (hc : hT.IsChild r v c) (hvx : G.Adj v x) (hx : x ∈ hT.sector r c) :
    x = c := by
  rcases (hT.adj_iff_isChild_or_isChild).mp hvx with hvx_ch | hxv_ch
  · by_contra hxc
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hvx_ch hc hxc)
      (hT.self_mem_sector r x) hx
  · exfalso
    have hxc : x = c :=
      hT.isAncestor_antisymm (hT.isAncestor_trans hxv_ch.isAncestor hc.isAncestor) hx
    subst hxc
    exact hT.notMem_sector_of_isChild hxv_ch hc.isAncestor

/-- Every neighbor of a vertex `v` in `(G, r)` is either `hT.treeParent r v` or a child of `v`. -/
private lemma adj_eq_treeParent_or_isChild {G : SimpleGraph V} (hT : G.IsTree)
    (r : V) {v w : V} (hvw : G.Adj v w) :
    w = hT.treeParent r v ∨ hT.IsChild r v w := by
  rcases (hT.adj_iff_isChild_or_isChild).mp hvw with hvw_ch | hwv_ch
  · exact Or.inr hvw_ch
  · exact Or.inl (hT.isAncestor_treeParent_of_isChild hwv_ch).symm

/-- In a finite tree `G` rooted at `r`, if `v ≠ r` has parent `p_v`, `T₀` is a power dominating
set of `G` with `v ∉ T₀`, and `T'` agrees with `T₀` on `hT.sector r v` (`T₀ ∩ sector = T' ∩ sector`)
while `{p_v, v} ⊆ G.powerDomClosure T'`, then `N_G[v] ⊆ G.powerDomClosure T'`. -/
private lemma closedNeighborSet_subset_powerDomClosure_of_sector_agree [Finite V]
    {G : SimpleGraph V} (hT : G.IsTree) {r v : V}
    {T₀ T' : Set V} (hT₀ : G.IsPowerDominatingSet T₀) (hvT₀ : v ∉ T₀)
    (hagree : ∀ x ∈ hT.sector r v, x ∈ T₀ ↔ x ∈ T')
    (hpv_cl : hT.treeParent r v ∈ G.powerDomClosure T')
    (hv_cl : v ∈ G.powerDomClosure T') :
    G.closedNeighborSet v ⊆ G.powerDomClosure T' := by
  classical
  set C' := G.powerDomClosure T'
  have hC'step : G.zeroForcingStep C' = C' := G.zeroForcingStep_powerDomClosure T'
  have hchild_sector : ∀ c : V, hT.IsChild r v c → ¬ G.PowerForces T₀ v c →
      hT.sector r c ⊆ C' := by
    intro c hc hnot_pf
    have hsec_sub_v : hT.sector r c ⊆ hT.sector r v :=
      fun _ hx ↦ hT.isAncestor_trans hc.isAncestor hx
    have hstage : ∀ t : ℕ, ∀ x ∈ hT.sector r c, x ∈ G.powerDomStep T₀ t → x ∈ C' := by
      intro t
      induction t with
      | zero =>
        intro x hx_sec hx0
        rw [powerDomStep_zero, mem_setClosedNeighborSet] at hx0
        rcases hx0 with hxT₀ | ⟨w, hwT₀, hwx⟩
        · exact G.subset_powerDomClosure T' ((hagree x (hsec_sub_v hx_sec)).mp hxT₀)
        · by_cases hwv : w = v
          · exact absurd (hwv ▸ hwT₀) hvT₀
          · have hw_sec_c : w ∈ hT.sector r c :=
              mem_sector_of_adj_of_ne_parent hT hc hx_sec hwx.symm hwv
            have hwT' : w ∈ T' := (hagree w (hsec_sub_v hw_sec_c)).mp hwT₀
            exact G.setClosedNeighborSet_subset_powerDomClosure T'
              ((mem_setClosedNeighborSet G T' x).mpr (Or.inr ⟨w, hwT', hwx⟩))
      | succ t ih =>
        intro x hx_sec hxt
        rw [powerDomStep_succ, mem_zeroForcingStep] at hxt
        rcases hxt with hxt0 | ⟨u, hzf⟩
        · exact ih x hx_sec hxt0
        · by_cases huv : u = v
          · subst huv
            have hux : G.Adj u x := ((zeroForces_iff G _ u x).mp hzf).2.2.1
            have hxc : x = c := eq_child_of_adj_mem_sector hT hc hux hx_sec
            subst hxc
            exact absurd ⟨t, hzf⟩ hnot_pf
          · obtain ⟨hu_step, _, hux, huniq⟩ := (zeroForces_iff G _ u x).mp hzf
            have hu_sec_c : u ∈ hT.sector r c :=
              mem_sector_of_adj_of_ne_parent hT hc hx_sec hux.symm huv
            refine mem_of_zeroForcingStep_eq_tree hC'step (ih u hu_sec_c hu_step) hux
              (fun z huz hzx ↦ ?_)
            by_cases hzv : z = v
            · exact hzv ▸ hv_cl
            · have hz_sec_c : z ∈ hT.sector r c :=
                mem_sector_of_adj_of_ne_parent hT hc hu_sec_c huz hzv
              by_contra hzC'
              have hz_not_step : z ∉ G.powerDomStep T₀ t := fun hz_st ↦ hzC' (ih z hz_sec_c hz_st)
              exact hzx (huniq z huz hz_not_step)
    intro x hx_sec
    have hx_cl : x ∈ G.powerDomClosure T₀ := by
      have huniv : G.powerDomClosure T₀ = Set.univ := hT₀
      rw [huniv]; trivial
    obtain ⟨t, hxt⟩ := (G.mem_powerDomClosure T₀ x).mp hx_cl
    exact hstage t x hx_sec hxt
  by_cases hex_pf : ∃ c : V, hT.IsChild r v c ∧ G.PowerForces T₀ v c
  · obtain ⟨c₀, hc₀_ch, hc₀_pf⟩ := hex_pf
    have hall_other : ∀ w : V, G.Adj v w → w ≠ c₀ → w ∈ C' := by
      intro w hvw hwc₀
      rcases adj_eq_treeParent_or_isChild hT r hvw with rfl | hch
      · exact hpv_cl
      · have hnpf : ¬ G.PowerForces T₀ v w := fun hpf ↦ hwc₀ (hc₀_pf.unique_target hpf).symm
        exact hchild_sector w hch hnpf (hT.self_mem_sector r w)
    have hc₀_cl : c₀ ∈ C' := mem_of_zeroForcingStep_eq_tree hC'step hv_cl hc₀_ch.adj hall_other
    intro w hw
    rw [mem_closedNeighborSet] at hw
    rcases hw with rfl | hvw
    · exact hv_cl
    · by_cases hwc₀ : w = c₀
      · exact hwc₀ ▸ hc₀_cl
      · exact hall_other w hvw hwc₀
  · push Not at hex_pf
    intro w hw
    rw [mem_closedNeighborSet] at hw
    rcases hw with rfl | hvw
    · exact hv_cl
    · rcases adj_eq_treeParent_or_isChild hT r hvw with rfl | hch
      · exact hpv_cl
      · exact hchild_sector w hch (hex_pf w hch) (hT.self_mem_sector r w)

/-- **Theorem 5.2** (`thm:trees`): for every finite tree `G` and every `k ≥ 0`,
`γ̈_P^k(G) = (k + 1) · sp(G)`. -/
theorem robustPowerDominationNumber_tree [Finite V] {G : SimpleGraph V} (hT : G.IsTree) (k : ℕ) :
    robustPowerDominationNumber G k = (k + 1) * G.spiderNumber := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hneV : Nonempty V := hT.connected.nonempty
  rw [← hT.powerDomNumber_eq_spiderNumber]
  apply le_antisymm (robust_le_succ_mul_powerDomNumber G k)
  by_cases hgp1 : G.powerDomNumber = 1
  · rw [(powerDomNumber_eq_one_iff_robust G k).mp hgp1, hgp1, mul_one]
  · have hgp_ge1 : 1 ≤ G.powerDomNumber := @one_le_powerDomNumber _ _ hneV G
    have hgp2 : 2 ≤ G.powerDomNumber := by omega
    have hΔ : ∃ v : V, 3 ≤ (G.neighborSet v).encard := by
      by_contra hno
      have hle2 : ∀ v : V, (G.neighborSet v).encard ≤ 2 := by
        intro v
        by_contra hgt
        have hv3 : 3 ≤ (G.neighborSet v).encard := by
          rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)] at hgt ⊢
          have hlt2 : ¬ (G.neighborSet v).ncard ≤ 2 := by exact_mod_cast hgt
          exact_mod_cast (show 3 ≤ (G.neighborSet v).ncard by omega)
        exact hno ⟨v, hv3⟩
      exact hgp1 (powerDomNumber_eq_one_of_deg_le_two hT.connected hle2)
    by_contra hnot_ge
    have hlt_goal : robustPowerDominationNumber G k < (k + 1) * G.powerDomNumber :=
      not_le.mp hnot_ge
    let Good (S : Multiset V) : Prop :=
      IsMinRobustPowerDominatingSet G k S ∧ ∀ x ∈ S, 3 ≤ (G.neighborSet x).encard
    let badFin (S : Multiset V) : Finset V :=
      S.toFinset.filter (fun x ↦ S.count x ≤ k)
    let candSet : Finset (Multiset V) :=
      (Finset.univ : Finset (V → Fin (k + 2))).image
        (fun f ↦ (Finset.univ : Finset V).val.bind (fun v ↦ Multiset.replicate (f v).1 v))
    have hGood_in_cand : ∀ S : Multiset V, Good S → S ∈ candSet := by
      intro S hS
      refine Finset.mem_image.mpr ⟨fun v ↦ ⟨S.count v, ?_⟩, Finset.mem_univ _, ?_⟩
      · have hle := count_le_succ_of_isMinRobustPowerDominatingSet hS.1 v
        omega
      · ext v
        rw [Multiset.count_bind, ← Finset.sum_eq_multiset_sum, Finset.sum_eq_single v]
        · simp [Multiset.count_replicate_self]
        · intro w _ hwv; simp [Multiset.count_replicate, hwv]
        · intro h; exact absurd (Finset.mem_univ v) h
    have hGood_props : ∀ S : Multiset V, Good S →
        G.powerDomNumber ≤ S.toFinset.card ∧ (badFin S).Nonempty := by
      intro S hGS
      obtain ⟨hS_rPDS, hS_card⟩ := (isMinRobustPowerDominatingSet_iff G k S).mp hGS.1
      have hPDS0 : G.IsPowerDominatingSet (S.toFinset : Set V) := by
        have h0 := (isRobustPowerDominatingSet_iff_sub.mp hS_rPDS) 0 (Multiset.zero_le _)
          (Nat.zero_le k)
        have hset : {w : V | w ∈ S - 0} = (S.toFinset : Set V) := by ext w; simp
        rwa [hset] at h0
      have hgp_le : G.powerDomNumber ≤ S.toFinset.card :=
        G.powerDomNumber_le_card_of_isPowerDominatingSet hPDS0
      refine ⟨hgp_le, ?_⟩
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hcnt_ge : ∀ x ∈ S.toFinset, k + 1 ≤ S.count x := by
        intro x hx
        by_contra hlt
        have hmem : x ∈ badFin S := Finset.mem_filter.mpr ⟨hx, by omega⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty x hmem
      have hcard_ge : (k + 1) * S.toFinset.card ≤ S.card := by
        calc (k + 1) * S.toFinset.card
            = ∑ _x ∈ S.toFinset, (k + 1) := by simp [Nat.mul_comm]
          _ ≤ ∑ x ∈ S.toFinset, S.count x := Finset.sum_le_sum hcnt_ge
          _ = S.card := Multiset.toFinset_sum_count_eq S
      have hge := (Nat.mul_le_mul_left (k + 1) hgp_le).trans hcard_ge
      omega
    let goodFin : Finset (Multiset V) := candSet.filter Good
    have hgood_ne : goodFin.Nonempty := by
      obtain ⟨S₀, hS₀min, hS₀deg⟩ :=
        exists_isMinRobustPowerDominatingSet_deg_ge_three hT.connected hΔ k
      exact ⟨S₀, Finset.mem_filter.mpr ⟨hGood_in_cand S₀ ⟨hS₀min, hS₀deg⟩, hS₀min, hS₀deg⟩⟩
    obtain ⟨S_best, hS_best_mem, hS_best_min⟩ :=
      goodFin.exists_min_image (fun S ↦ (badFin S).card) hgood_ne
    set b₀ : ℕ := (badFin S_best).card
    -- Select root `r` and nonempty `pool ⊆ goodFin` preserved under valid upward shifts.
    have hex_pool : ∃ (r : V) (pool : Finset (Multiset V)),
        pool.Nonempty ∧
        (∀ S ∈ pool, Good S ∧ r ∈ S.toFinset ∧ (badFin S \ {r}).Nonempty) ∧
        (∀ S ∈ pool, ∀ S' : Multiset V, Good S' → r ∈ S'.toFinset →
          S.count r ≤ S'.count r → (badFin S').card ≤ (badFin S).card → S' ∈ pool) := by
      by_cases hex_heavy : ∃ S₀ ∈ goodFin, (badFin S₀).card = b₀ ∧
          ∃ r ∈ S₀.toFinset, k + 1 ≤ S₀.count r
      · obtain ⟨S₀, hS₀_gf, hS₀_b, r, _, hr_cnt⟩ := hex_heavy
        let pool := goodFin.filter (fun S ↦ (badFin S).card = b₀ ∧ k + 1 ≤ S.count r)
        refine ⟨r, pool, ⟨S₀, Finset.mem_filter.mpr ⟨hS₀_gf, hS₀_b, hr_cnt⟩⟩, ?_, ?_⟩
        · intro S hSp
          obtain ⟨hS_gf, _, hrS_cnt⟩ := Finset.mem_filter.mp hSp
          have hGS : Good S := (Finset.mem_filter.mp hS_gf).2
          have hr_in : r ∈ S.toFinset :=
            Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
          obtain ⟨x, hx_bad⟩ := (hGood_props S hGS).2
          have hxr : x ≠ r := fun h ↦ by
            subst h
            have hle := (Finset.mem_filter.mp hx_bad).2
            omega
          exact ⟨hGS, hr_in, ⟨x, Finset.mem_sdiff.mpr ⟨hx_bad, Finset.notMem_singleton.mpr hxr⟩⟩⟩
        · intro S hSp S' hGS' _ hr_mono hbad_le
          obtain ⟨_, hSb, hrS_cnt⟩ := Finset.mem_filter.mp hSp
          have hS'_gf : S' ∈ goodFin := Finset.mem_filter.mpr ⟨hGood_in_cand S' hGS', hGS'⟩
          have hmin := hS_best_min S' hS'_gf
          exact Finset.mem_filter.mpr ⟨hS'_gf, by omega, by omega⟩
      · push Not at hex_heavy
        have hGS_best : Good S_best := (Finset.mem_filter.mp hS_best_mem).2
        obtain ⟨r, hr_bad⟩ := (hGood_props S_best hGS_best).2
        have hr_best : r ∈ S_best.toFinset := (Finset.mem_filter.mp hr_bad).1
        let pool := goodFin.filter (fun S ↦ (badFin S).card = b₀ ∧ r ∈ S.toFinset)
        refine ⟨r, pool, ⟨S_best, Finset.mem_filter.mpr ⟨hS_best_mem, rfl, hr_best⟩⟩, ?_, ?_⟩
        · intro S hSp
          obtain ⟨hS_gf, hSb, hrS⟩ := Finset.mem_filter.mp hSp
          have hGS : Good S := (Finset.mem_filter.mp hS_gf).2
          have hbad_eq : badFin S = S.toFinset := by
            ext x
            simp only [badFin, Finset.mem_filter, and_iff_left_iff_imp]
            intro hx
            have hlt := hex_heavy S hS_gf hSb x hx
            omega
          have hcard2 : 2 ≤ (badFin S).card := by
            rw [hbad_eq]
            have hle := (hGood_props S hGS).1
            omega
          have hsub_ins : badFin S ⊆ insert r (badFin S \ {r}) := by
            intro z hz
            by_cases hzr : z = r
            · exact Finset.mem_insert.mpr (Or.inl hzr)
            · exact Finset.mem_insert.mpr (Or.inr
                (Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzr⟩))
          have hle_ins := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _)
          exact ⟨hGS, hrS, Finset.card_pos.mp (by omega)⟩
        · intro S hSp S' hGS' hrS' _ hbad_le
          obtain ⟨_, hSb, _⟩ := Finset.mem_filter.mp hSp
          have hS'_gf : S' ∈ goodFin := Finset.mem_filter.mpr ⟨hGood_in_cand S' hGS', hGS'⟩
          have hmin := hS_best_min S' hS'_gf
          exact Finset.mem_filter.mpr ⟨hS'_gf, by omega, hrS'⟩
    obtain ⟨r, pool, hpool_ne, hpool_props, hpool_step⟩ := hex_pool
    let Φ (S : Multiset V) : ℕ := ∑ x : V, S.count x * G.dist r x
    obtain ⟨S, hS_pool, hS_Φ_min⟩ := pool.exists_min_image Φ hpool_ne
    obtain ⟨hGS, hr_in_S, hbad_r_ne⟩ := hpool_props S hS_pool
    obtain ⟨hS_rPDS, hS_card_eq⟩ := (isMinRobustPowerDominatingSet_iff G k S).mp hGS.1
    -- Pick `v ∈ badFin S \ {r}` at maximum distance from `r`.
    obtain ⟨v, hv_sdiff, hv_max⟩ := (badFin S \ {r}).exists_max_image (G.dist r) hbad_r_ne
    obtain ⟨hv_bad, hvr_not⟩ := Finset.mem_sdiff.mp hv_sdiff
    have hvr : v ≠ r := Finset.notMem_singleton.mp hvr_not
    obtain ⟨hv_in_S, hv_cnt_le⟩ := Finset.mem_filter.mp hv_bad
    set m : ℕ := S.count v
    have hm_pos : 1 ≤ m := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv_in_S)
    -- Every proper descendant `u` of `v` in `(G, r)` belonging to `S` has `S.count u ≥ k + 1`.
    have hdesc_heavy : ∀ u ∈ hT.sector r v, u ≠ v → u ∈ S → k + 1 ≤ S.count u := by
      intro u hu_sec huv huS
      have hdist_lt : G.dist r v < G.dist r u := by
        simpa [vertexLength_def] using hT.vertexLength_lt_of_isAncestor_ne hu_sec huv.symm
      have hur : u ≠ r := by
        intro hur_eq
        rw [hur_eq, G.dist_self] at hdist_lt
        omega
      by_contra hlt
      have hu_bad : u ∈ badFin S \ {r} := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr huS, by omega⟩,
          Finset.notMem_singleton.mpr hur⟩
      have hle := hv_max u hu_bad
      omega
    -- Pick the nearest proper ancestor `w` of `v` with `deg(w) ≥ 3`.
    let ancD3 : Finset V :=
      (Finset.univ : Finset V).filter
        (fun z ↦ z ≠ v ∧ hT.IsAncestor r z v ∧ 3 ≤ (G.neighborSet z).encard)
    have hr_anc : r ∈ ancD3 := Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, hvr.symm, hT.isAncestor_root r v,
        hGS.2 r (Multiset.mem_toFinset.mp hr_in_S)⟩
    obtain ⟨w, hw_anc_mem, hw_max⟩ := ancD3.exists_max_image (G.dist r) ⟨r, hr_anc⟩
    obtain ⟨_, hwv, hw_anc, hw_deg3⟩ := Finset.mem_filter.mp hw_anc_mem
    have hw_dist_lt : G.dist r w < G.dist r v := by
      simpa [vertexLength_def] using hT.vertexLength_lt_of_isAncestor_ne hw_anc hwv
    have hw_not_sec : w ∉ hT.sector r v :=
      fun hw_sec ↦ hwv (hT.isAncestor_antisymm hw_anc hw_sec)
    -- Move the `m` copies of `v` in `S` up to `w`.
    set S' : Multiset V := S - Multiset.replicate m v + Multiset.replicate m w
    have hrep_mv_le : Multiset.replicate m v ≤ S := Multiset.le_count_iff_replicate_le.mp le_rfl
    have hm_le_card : m ≤ S.card := Multiset.count_le_card v S
    have hS'_cnt_v : S'.count v = 0 := by
      dsimp only [S']
      rw [count_shift]
      simp [hwv.symm, m]
    have hS'_cnt_w : S'.count w = S.count w + m := by
      dsimp only [S']
      rw [count_shift]
      simp [hwv]
    have hS'_cnt_other : ∀ x : V, x ≠ v → x ≠ w → S'.count x = S.count x := by
      intro x hxv hxw
      dsimp only [S']
      rw [count_shift]
      simp [hxv, hxw]
    have hS'_card : S'.card = S.card := by
      rw [Multiset.card_add, Multiset.card_sub hrep_mv_le, Multiset.card_replicate,
        Multiset.card_replicate, Nat.sub_add_cancel hm_le_card]
    have hS'_deg : ∀ x ∈ S', 3 ≤ (G.neighborSet x).encard := by
      intro x hx
      by_cases hxw : x = w
      · exact hxw ▸ hw_deg3
      · by_cases hxv : x = v
        · subst hxv
          exact absurd (Multiset.count_pos.mpr hx) (by simp [hS'_cnt_v])
        · have hxS : x ∈ S := by
            rw [← Multiset.count_pos, ← hS'_cnt_other x hxv hxw]
            exact Multiset.count_pos.mpr hx
          exact hGS.2 x hxS
    -- Show `S'` is a `k`-robust power dominating set (`7.trees.tex:31-64`).
    have hS'_rPDS : IsRobustPowerDominatingSet G k S' := by
      rw [isRobustPowerDominatingSet_iff_sub]
      intro B' hB'le hB'card
      have hB'v : B'.count v = 0 := by
        have hle := Multiset.count_le_of_le v hB'le
        omega
      set b : ℕ := B'.count w
      have hb_le_card : b ≤ B'.card := Multiset.count_le_card w B'
      by_cases hbm : m < b
      · -- Case `m < b`: `B := B' - replicate m w + replicate m v`, giving `S' - B' = S - B`.
        let B : Multiset V := B' - Multiset.replicate m w + Multiset.replicate m v
        have hrep_mw_le : Multiset.replicate m w ≤ B' :=
          Multiset.le_count_iff_replicate_le.mp (le_of_lt hbm)
        have hBle : B ≤ S := Multiset.le_iff_count.mpr fun x ↦ by
          have hle_x := Multiset.count_le_of_le x hB'le
          dsimp only [B, S'] at hle_x ⊢
          rw [count_shift] at hle_x ⊢
          split_ifs at hle_x ⊢ <;> subst_vars <;> omega
        have hBcard : B.card ≤ k := by
          rw [Multiset.card_add, Multiset.card_sub hrep_mw_le, Multiset.card_replicate,
            Multiset.card_replicate, Nat.sub_add_cancel (by omega : m ≤ B'.card)]
          exact hB'card
        have hsub_eq : S' - B' = S - B := Multiset.ext.mpr fun x ↦ by
          rw [Multiset.count_sub, Multiset.count_sub]
          dsimp only [B, S']
          rw [count_shift, count_shift]
          have hbw : B'.count w = b := rfl
          split_ifs <;> subst_vars <;> omega
        rw [hsub_eq]
        exact (isRobustPowerDominatingSet_iff_sub.mp hS_rPDS) B hBle hBcard
      · -- Case `b ≤ m`: `B := B' - replicate b w + replicate b v`.
        have hbm_le : b ≤ m := not_lt.mp hbm
        let B : Multiset V := B' - Multiset.replicate b w + Multiset.replicate b v
        have hrep_bw_le : Multiset.replicate b w ≤ B' :=
          Multiset.le_count_iff_replicate_le.mp le_rfl
        have hBle : B ≤ S := Multiset.le_iff_count.mpr fun x ↦ by
          have hle_x := Multiset.count_le_of_le x hB'le
          dsimp only [B, S'] at hle_x ⊢
          rw [count_shift] at hle_x ⊢
          split_ifs at hle_x ⊢ <;> subst_vars <;> omega
        have hBcard : B.card ≤ k := by
          rw [Multiset.card_add, Multiset.card_sub hrep_bw_le, Multiset.card_replicate,
            Multiset.card_replicate, Nat.sub_add_cancel hb_le_card]
          exact hB'card
        have hPDS_B : G.IsPowerDominatingSet {x : V | x ∈ S - B} :=
          (isRobustPowerDominatingSet_iff_sub.mp hS_rPDS) B hBle hBcard
        by_cases hw_rem : w ∈ S' - B'
        · set T' : Set V := {x : V | x ∈ S' - B'}
          set C' : Set V := G.powerDomClosure T'
          have hC'step : G.zeroForcingStep C' = C' := G.zeroForcingStep_powerDomClosure T'
          have hw_cn : G.closedNeighborSet w ⊆ C' := by
            intro y hy
            apply G.setClosedNeighborSet_subset_powerDomClosure T'
            rw [mem_setClosedNeighborSet]
            rw [mem_closedNeighborSet] at hy
            rcases hy with hyw | hwy
            · subst y; exact Or.inl hw_rem
            · exact Or.inr ⟨w, hw_rem, hwy⟩
          -- Propagate from `w` down the degree-`≤ 2` path to `pv := hT.treeParent r v`.
          set pv : V := hT.treeParent r v
          have hw_pv : hT.IsAncestor r w pv :=
            ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hw_anc).resolve_left hwv
          let q : G.Walk w pv := hT.uniquePath w pv
          have hq_deg : ∀ z ∈ q.support.tail, (G.neighborSet z).encard ≤ 2 := by
            intro z hz_tail
            have hz_supp : z ∈ q.support := List.mem_of_mem_tail hz_tail
            have hzw : z ≠ w := by
              intro hzw_eq
              have hnd := (hT.uniquePath_isPath w pv).support_nodup
              have hcons : q.support = w :: q.support.tail :=
                (List.cons_head_tail q.support_ne_nil).symm.trans
                  (congrArg (· :: q.support.tail) q.head_support)
              rw [hcons, List.nodup_cons] at hnd
              exact hnd.1 (hzw_eq ▸ hz_tail)
            have hz_anc_pv : hT.IsAncestor r z pv := by
              rw [IsTree.isAncestor_def, ← hT.uniquePath_append_of_mem_support hw_pv]
              exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz_supp)
            have hz_anc_v : hT.IsAncestor r z v :=
              hT.isAncestor_trans hz_anc_pv (hT.treeParent_isAncestor hvr)
            have hdist_z_pv := hT.isAncestor_iff_dist_add_dist_eq.mp hz_anc_pv
            have hdist_w_pv := hT.isAncestor_iff_dist_add_dist_eq.mp hw_pv
            have hdist_wz_pv := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_supp
            have hdist_pv_v : G.dist r pv + 1 = G.dist r v := by
              simpa [vertexLength_def] using hT.vertexLength_treeParent_add_one hvr
            have hwz_pos : 0 < G.dist w z := hT.connected.pos_dist_of_ne hzw.symm
            have hzv : z ≠ v := fun h ↦ by subst h; omega
            have hdist_lt : G.dist r w < G.dist r z := by omega
            by_contra hz_gt2
            have hz_ge3 : 3 ≤ (G.neighborSet z).encard := by
              rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)] at hz_gt2 ⊢
              have hlt2 : ¬ (G.neighborSet z).ncard ≤ 2 := by exact_mod_cast hz_gt2
              exact_mod_cast (show 3 ≤ (G.neighborSet z).ncard by omega)
            have hz_in_anc : z ∈ ancD3 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzv, hz_anc_v, hz_ge3⟩
            have hle := hw_max z hz_in_anc
            omega
          have hpv_cn : G.closedNeighborSet pv ⊆ C' :=
            closedNeighborSet_subset_of_walk_deg_le_two hC'step hw_cn q
              (hT.uniquePath_isPath w pv) hq_deg
          have hpv_cl : pv ∈ C' := hpv_cn (self_mem_closedNeighborSet G pv)
          have hv_cl : v ∈ C' :=
            hpv_cn ((mem_closedNeighborSet G pv v).mpr (Or.inr (hT.adj_treeParent hvr)))
          -- Compare `T'` on `hT.sector r v` with `T₀ := {x | x ∈ S - replicate m v}`.
          let T₀ : Set V := {x : V | x ∈ S - Multiset.replicate m v}
          have hT₀ : G.IsPowerDominatingSet T₀ :=
            (isRobustPowerDominatingSet_iff_sub.mp hS_rPDS) (Multiset.replicate m v) hrep_mv_le
              (by simpa [Multiset.card_replicate] using hv_cnt_le)
          have hvT₀ : v ∉ T₀ := by
            change v ∉ S - Multiset.replicate m v
            rw [Multiset.mem_sub, Multiset.count_replicate_self]
            omega
          have hagree : ∀ x ∈ hT.sector r v, x ∈ T₀ ↔ x ∈ T' := by
            intro x hx_sec
            by_cases hxv : x = v
            · have hvT' : v ∉ T' := by
                change v ∉ S' - B'
                rw [Multiset.mem_sub, hS'_cnt_v]
                omega
              rw [hxv]
              exact ⟨fun h ↦ absurd h hvT₀, fun h ↦ absurd h hvT'⟩
            · have hxw : x ≠ w := fun h ↦ hw_not_sec (h ▸ hx_sec)
              have hx_t0 : x ∈ T₀ ↔ x ∈ S := by
                change x ∈ S - Multiset.replicate m v ↔ x ∈ S
                rw [Multiset.mem_sub, Multiset.count_replicate]
                split_ifs with h
                · exact absurd h.symm hxv
                · exact Multiset.count_pos
              rw [hx_t0]
              constructor
              · intro hxS
                have hcnt_ge := hdesc_heavy x hx_sec hxv hxS
                have hB'x : B'.count x ≤ k := (Multiset.count_le_card x B').trans hB'card
                change x ∈ S' - B'
                rw [Multiset.mem_sub, hS'_cnt_other x hxv hxw]
                omega
              · intro hxT'
                change x ∈ S' - B' at hxT'
                rw [Multiset.mem_sub, hS'_cnt_other x hxv hxw] at hxT'
                exact Multiset.count_pos.mp (by omega)
          have hv_cn : G.closedNeighborSet v ⊆ C' :=
            closedNeighborSet_subset_powerDomClosure_of_sector_agree hT hT₀ hvT₀ hagree
              hpv_cl hv_cl
          have hN_sub : G.setClosedNeighborSet {x : V | x ∈ S - B} ⊆ C' := by
            intro y hy
            rw [mem_setClosedNeighborSet] at hy
            have hmem_cn : ∀ x : V, x ∈ S - B → G.closedNeighborSet x ⊆ C' := by
              intro x hxSB
              by_cases hxv : x = v
              · exact hxv ▸ hv_cn
              · by_cases hxw : x = w
                · exact hxw ▸ hw_cn
                · have hxT' : x ∈ T' := by
                    rw [Multiset.mem_sub] at hxSB
                    dsimp only [B] at hxSB
                    rw [count_shift] at hxSB
                    simp only [hxv, hxw, ↓reduceIte, Nat.sub_zero, Nat.add_zero] at hxSB
                    change x ∈ S' - B'
                    rw [Multiset.mem_sub, hS'_cnt_other x hxv hxw]
                    exact hxSB
                  intro z hz
                  apply G.setClosedNeighborSet_subset_powerDomClosure T'
                  rw [mem_setClosedNeighborSet]
                  rw [mem_closedNeighborSet] at hz
                  rcases hz with hzx | hxz
                  · subst z; exact Or.inl hxT'
                  · exact Or.inr ⟨x, hxT', hxz⟩
            rcases hy with hySB | ⟨x, hxSB, hxy⟩
            · exact hmem_cn y hySB (self_mem_closedNeighborSet G y)
            · exact hmem_cn x hxSB ((mem_closedNeighborSet G x y).mpr (Or.inr hxy))
          have hcl_sub : G.powerDomClosure {x : V | x ∈ S - B} ⊆ C' :=
            powerDomClosure_subset_of_zeroForcingStep_eq hN_sub hC'step
          have huniv : G.powerDomClosure {x : V | x ∈ S - B} = Set.univ := hPDS_B
          rw [huniv] at hcl_sub
          exact Set.eq_univ_of_univ_subset hcl_sub
        · -- Subcase `w ∉ S' - B'`: forces `S.count w = 0` and `b = m`, so `S' - B' = S - B`.
          rw [Multiset.mem_sub, not_lt, hS'_cnt_w] at hw_rem
          change S.count w + m ≤ b at hw_rem
          have hsub_eq : S' - B' = S - B := Multiset.ext.mpr fun x ↦ by
            rw [Multiset.count_sub, Multiset.count_sub]
            dsimp only [B, S']
            rw [count_shift, count_shift]
            have hbw : B'.count w = b := rfl
            split_ifs <;> subst_vars <;> omega
          rw [hsub_eq]
          exact hPDS_B
    -- Verify `S' ∈ pool` and `Φ S' < Φ S`, contradicting minimality of `Φ S`.
    have hGS' : Good S' :=
      ⟨(isMinRobustPowerDominatingSet_iff G k S').mpr ⟨hS'_rPDS, hS'_card.trans hS_card_eq⟩,
        hS'_deg⟩
    have hr_cnt_le : S.count r ≤ S'.count r := by
      by_cases hrw : r = w
      · subst hrw; rw [hS'_cnt_w]; omega
      · rw [hS'_cnt_other r hvr.symm hrw]
    have hr_in_S' : r ∈ S'.toFinset := by
      have hr_pos : 1 ≤ S.count r := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr_in_S)
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hr_pos.trans hr_cnt_le))
    have hbad_sub : badFin S' ⊆ insert w ((badFin S).erase v) := by
      intro x hx
      obtain ⟨hx_in, hx_le⟩ := Finset.mem_filter.mp hx
      have hx_pos : 0 < S'.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx_in)
      by_cases hxw : x = w
      · exact Finset.mem_insert.mpr (Or.inl hxw)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        have hxv : x ≠ v := fun h ↦ by subst h; rw [hS'_cnt_v] at hx_pos; omega
        rw [hS'_cnt_other x hxv hxw] at hx_pos hx_le
        exact Finset.mem_erase.mpr ⟨hxv,
          Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hx_pos), hx_le⟩⟩
    have hbad_le : (badFin S').card ≤ (badFin S).card := by
      calc (badFin S').card
          ≤ (insert w ((badFin S).erase v)).card := Finset.card_le_card hbad_sub
        _ ≤ ((badFin S).erase v).card + 1 := Finset.card_insert_le _ _
        _ = (badFin S).card := Finset.card_erase_add_one hv_bad
    have hS'_pool : S' ∈ pool := hpool_step S hS_pool S' hGS' hr_in_S' hr_cnt_le hbad_le
    have hΦ_id : ∀ x : V,
        S'.count x * G.dist r x + (if x = v then m * G.dist r v else 0) =
          S.count x * G.dist r x + (if x = w then m * G.dist r w else 0) := by
      intro x
      by_cases hxv : x = v
      · subst hxv
        simp [hS'_cnt_v, hwv.symm, m]
      · by_cases hxw : x = w
        · subst hxw
          simp [hS'_cnt_w, hwv, Nat.add_mul]
        · simp [hS'_cnt_other x hxv hxw, hxv, hxw]
    have hΦ_sum : Φ S' + m * G.dist r v = Φ S + m * G.dist r w := by
      have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
        (fun x _ ↦ hΦ_id x)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq'] at hsum
      simpa [Φ] using hsum
    have hmul_lt : m * G.dist r w < m * G.dist r v :=
      Nat.mul_lt_mul_of_pos_left hw_dist_lt (by omega)
    have hΦ_min := hS_Φ_min S' hS'_pool
    omega

end Papers.arxiv_2305_13430

end
