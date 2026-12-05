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

public import Papers.arxiv_2305_13430.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Bounds for Robust Power Domination (Part I)

This module formalizes the first half of Section 3 (*General bounds*) of Bjorkman and Conrad,
*Introduction to Robust Power Domination* (`arXiv:2305.13430v1`), including:

- monotonicity and basic bounds (`robustPowerDominationNumber_succ_ge`,
  `robustPowerDominationNumber_add_le`, `powerDomNumber_add_le_robust`,
  `robust_le_succ_mul_powerDomNumber`, `basic_robust_bounds`, Propositions 3.1, 3.3 and
  Corollary 3.2);
- minimum `k`-rPDSs supported on vertices of degree at least `3`
  (`exists_isMinRobustPowerDominatingSet_deg_ge_three`, Observation 3.4);
- forced multiplicity `k + 1` at vertices with two distinct terminal paths or a terminal cycle
  (`count_eq_succ_of_two_terminal_paths`, `count_eq_succ_of_two_distinct_terminal_paths`,
  `count_eq_succ_of_terminal_cycle`, Proposition 3.5).
-/

public section

namespace Papers.arxiv_2305_13430

open SimpleGraph

universe u

variable {V : Type u}

/-! ### Subadditivity and basic bounds (Propositions 3.1–3.3) -/

/-- **Proposition 3.1** (`prop:incr`): for every finite nonempty graph `G` and `k ≥ 0`,
`γ̈_P^k(G) + 1 ≤ γ̈_P^{k+1}(G)`. -/
theorem robustPowerDominationNumber_succ_ge [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    robustPowerDominationNumber G k + 1 ≤ robustPowerDominationNumber G (k + 1) := by
  classical
  obtain ⟨S, hSmin⟩ := exists_isMinRobustPowerDominatingSet G (k + 1)
  obtain ⟨hS, hScard⟩ := (isMinRobustPowerDominatingSet_iff G (k + 1) S).mp hSmin
  have hSpos : 0 < S.card := by
    have hk := (isRobustPowerDominatingSet_iff_card_eq.mp hS).1
    omega
  obtain ⟨v, hvS⟩ := Multiset.card_pos_iff_exists_mem.mp hSpos
  let S' : Multiset V := S.erase v
  have hS'_rPDS : IsRobustPowerDominatingSet G k S' := by
    rw [isRobustPowerDominatingSet_iff_sub]
    intro F' hF'S' hF'k
    have hcons : v ::ₘ S' = S := Multiset.cons_erase hvS
    have hF_le : v ::ₘ F' ≤ S := by
      rw [← hcons]
      exact Multiset.cons_le_cons v hF'S'
    have hF_card : (v ::ₘ F').card ≤ k + 1 := by
      rw [Multiset.card_cons]
      omega
    have hPDS := (isRobustPowerDominatingSet_iff_sub.mp hS) (v ::ₘ F') hF_le hF_card
    have hsub_eq : S - (v ::ₘ F') = S' - F' := by
      ext w
      rw [Multiset.count_sub, Multiset.count_sub, ← hcons, Multiset.count_cons,
        Multiset.count_cons]
      split_ifs <;> omega
    rwa [hsub_eq] at hPDS
  have hle := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hS'_rPDS
  have hcard' : S'.card + 1 = S.card := Multiset.card_erase_add_one hvS
  omega

/-- **Corollary 3.2** (`cor:incrj`): for every finite nonempty graph `G` and `k, j ≥ 0`,
`γ̈_P^k(G) + j ≤ γ̈_P^{k+j}(G)`. -/
theorem robustPowerDominationNumber_add_le [Finite V] [Nonempty V] (G : SimpleGraph V) (k j : ℕ) :
    robustPowerDominationNumber G k + j ≤ robustPowerDominationNumber G (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := robustPowerDominationNumber_succ_ge G (k + j)
    rw [show k + (j + 1) = k + j + 1 by omega]
    omega

/-- **Proposition 3.3, lower bound** (`prop:basicbounds`): `γ_P(G) + k ≤ γ̈_P^k(G)`. -/
theorem powerDomNumber_add_le_robust [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    G.powerDomNumber + k ≤ robustPowerDominationNumber G k := by
  have h := robustPowerDominationNumber_add_le G 0 k
  rw [robustPowerDominationNumber_zero, Nat.zero_add] at h
  exact h

/-- **Proposition 3.3, upper bound** (`prop:basicbounds`): `γ̈_P^k(G) ≤ (k + 1) · γ_P(G)`. -/
theorem robust_le_succ_mul_powerDomNumber [Finite V] (G : SimpleGraph V) (k : ℕ) :
    robustPowerDominationNumber G k ≤ (k + 1) * G.powerDomNumber := by
  obtain ⟨A, hA, hcard⟩ := G.exists_isPowerDominatingSet_finset_card_eq
  have hR := isRobustPowerDominatingSet_replicate_finset k hA
  have hle := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hR
  have hScard : (A.val.bind (Multiset.replicate (k + 1))).card = (k + 1) * A.card := by
    simp [Multiset.card_bind, mul_comm]
  rw [hScard, hcard] at hle
  exact hle

/-- **Proposition 3.3** (`prop:basicbounds`): `γ_P(G) + k ≤ γ̈_P^k(G) ≤ (k + 1) · γ_P(G)`. -/
theorem basic_robust_bounds [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    G.powerDomNumber + k ≤ robustPowerDominationNumber G k ∧
      robustPowerDominationNumber G k ≤ (k + 1) * G.powerDomNumber :=
  ⟨powerDomNumber_add_le_robust G k, robust_le_succ_mul_powerDomNumber G k⟩

/-! ### Minimum `k`-rPDSs on vertices of degree at least `3` (Observation 3.4) -/

private lemma enat_le_two_of_not_three_le {a : ℕ∞} (h : ¬ (3 : ℕ∞) ≤ a) : a ≤ 2 := by
  cases a with
  | top => exact absurd le_top h
  | coe n =>
    have hn : ¬ (3 ≤ n) := fun h3 ↦ h (by exact_mod_cast h3)
    exact_mod_cast (by omega : n ≤ 2)

private lemma three_le_of_not_le_two {a : ℕ∞} (h : ¬ a ≤ 2) : (3 : ℕ∞) ≤ a := by
  cases a with
  | top => exact le_top
  | coe n =>
    have hn : ¬ (n ≤ 2) := fun h2 ↦ h (by exact_mod_cast h2)
    exact_mod_cast (by omega : 3 ≤ n)

/-- **Observation 3.4** (`obs:deg3`): in a finite connected graph `G` with `Δ(G) ≥ 3`, there exists
a minimum `k`-rPDS in which every vertex has degree at least `3`. -/
theorem exists_isMinRobustPowerDominatingSet_deg_ge_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hΔ : ∃ v : V, 3 ≤ (G.neighborSet v).encard) (k : ℕ) :
    ∃ S : Multiset V, IsMinRobustPowerDominatingSet G k S ∧
      ∀ v ∈ S, 3 ≤ (G.neighborSet v).encard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let bad (S : Multiset V) : Finset V :=
    S.toFinset.filter (fun v ↦ (G.neighborSet v).encard ≤ 2)
  suffices hmain : ∀ n : ℕ, ∀ S : Multiset V,
      IsMinRobustPowerDominatingSet G k S → (bad S).card = n →
      ∃ T : Multiset V, IsMinRobustPowerDominatingSet G k T ∧
        ∀ v ∈ T, 3 ≤ (G.neighborSet v).encard by
    obtain ⟨S, hS⟩ := exists_isMinRobustPowerDominatingSet G k
    exact hmain (bad S).card S hS rfl
  intro n
  induction n with
  | zero =>
    intro S hS h0
    refine ⟨S, hS, fun v hv ↦ ?_⟩
    apply three_le_of_not_le_two
    intro hle
    have hmem : v ∈ bad S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hv, hle⟩
    have hpos : 0 < (bad S).card := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  | succ n ih =>
    intro S hS hcard
    have hbad_ne : (bad S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvbad⟩ := hbad_ne
    have hvS : v ∈ S := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hvbad).1
    have hvdeg : (G.neighborSet v).encard ≤ 2 := (Finset.mem_filter.mp hvbad).2
    let D : Finset V := Finset.univ.filter (fun w ↦ 3 ≤ (G.neighborSet w).encard)
    have hDne : D.Nonempty := by
      obtain ⟨w, hw⟩ := hΔ
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
    obtain ⟨u, huD, humin⟩ := Finset.exists_min_image D (fun w ↦ G.dist w v) hDne
    have hudeg : 3 ≤ (G.neighborSet u).encard := (Finset.mem_filter.mp huD).2
    have huv : u ≠ v := by
      rintro rfl
      exact absurd (hudeg.trans hvdeg) (by decide)
    obtain ⟨p₀, hp₀len⟩ := (hconn u v).exists_walk_length_eq_dist
    let p : G.Walk u v := p₀.bypass
    have hp_path : p.IsPath := p₀.bypass_isPath
    have hp_len : p.length = G.dist u v :=
      le_antisymm ((Walk.length_bypass_le_length p₀).trans hp₀len.le) (G.dist_le p)
    have hp_deg : ∀ x ∈ p.support.tail, (G.neighborSet x).encard ≤ 2 := by
      intro x hx
      have hxsup : x ∈ p.support := List.mem_of_mem_tail hx
      have hxu : x ≠ u := by
        have hnd : p.support.Nodup := hp_path.support_nodup
        have hsup : p.support = u :: p.support.tail := by
          have hcons : ∀ {a b : V} (w : G.Walk a b), w.support = a :: w.support.tail :=
            fun w ↦ by cases w <;> simp
          exact hcons p
        rw [hsup, List.nodup_cons] at hnd
        intro heq
        exact hnd.1 (heq ▸ hx)
      have hsplit := Walk.take_spec p hxsup
      have hlen_add : (p.takeUntil x hxsup).length + (p.dropUntil x hxsup).length = p.length := by
        rw [← Walk.length_append, hsplit]
      have hpos : 0 < (p.takeUntil x hxsup).length := by
        cases hq : p.takeUntil x hxsup with
        | nil => exact absurd rfl hxu.symm
        | cons _ _ => simp
      have hlt : G.dist x v < G.dist u v := by
        have hle := G.dist_le (p.dropUntil x hxsup)
        omega
      apply enat_le_two_of_not_three_le
      intro h3
      have hxD : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h3⟩
      have hle := humin x hxD
      omega
    let m : ℕ := S.count v
    have hm_le : Multiset.replicate m v ≤ S := Multiset.le_count_iff_replicate_le.mp le_rfl
    let S' : Multiset V := S - Multiset.replicate m v + Multiset.replicate m u
    have hS'_count : ∀ w : V,
        S'.count w = if w = u then S.count u + m else if w = v then 0 else S.count w := by
      intro w
      simp only [S', Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]
      by_cases hwu : w = u
      · subst hwu
        simp [huv.symm, m]
      · by_cases hwv : w = v
        · subst hwv
          simp [huv, huv.symm, m]
        · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv, m]
    have hS'_card : S'.card = S.card := by
      simp only [S', Multiset.card_add, Multiset.card_sub hm_le, Multiset.card_replicate]
      have hml : m ≤ S.card := Multiset.count_le_card v S
      omega
    obtain ⟨hS_rPDS, hS_card⟩ := (isMinRobustPowerDominatingSet_iff G k S).mp hS
    have hS'_rPDS : IsRobustPowerDominatingSet G k S' := by
      rw [isRobustPowerDominatingSet_iff_sub]
      intro F' hF'S' hF'k
      let a : ℕ := F'.count u
      let r : ℕ := min a m
      have hru_le : Multiset.replicate r u ≤ F' :=
        Multiset.le_count_iff_replicate_le.mp (Nat.min_le_left a m)
      let F : Multiset V := F' - Multiset.replicate r u + Multiset.replicate r v
      have hF_count : ∀ w : V,
          F.count w = if w = u then a - r else if w = v then r else F'.count w := by
        intro w
        have hFv0 : F'.count v = 0 := by
          have hle := Multiset.count_le_of_le v hF'S'
          rw [hS'_count v] at hle
          simp only [huv.symm, ↓reduceIte] at hle
          omega
        simp only [F, Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]
        by_cases hwu : w = u
        · subst hwu
          simp [huv.symm, a]
        · by_cases hwv : w = v
          · subst hwv
            simp [huv, huv.symm, hFv0]
          · simp [hwu, hwv, Ne.symm hwu, Ne.symm hwv]
      have hFS : F ≤ S := by
        rw [Multiset.le_iff_count]
        intro w
        rw [hF_count w]
        have hle := Multiset.count_le_of_le w hF'S'
        rw [hS'_count w] at hle
        by_cases hwu : w = u
        · subst hwu
          simp only [↓reduceIte] at hle ⊢
          change a ≤ S.count w + m at hle
          have hrdef : r = min a m := rfl
          omega
        · by_cases hwv : w = v
          · subst hwv
            simp only [hwu, ↓reduceIte]
            exact Nat.min_le_right a m
          · simp only [hwu, hwv, ↓reduceIte] at hle ⊢
            exact hle
      have hFk : F.card ≤ k := by
        have hFc : F.card = F'.card := by
          simp only [F, Multiset.card_add, Multiset.card_sub hru_le, Multiset.card_replicate]
          have hrl : r ≤ F'.card := (Nat.min_le_left a m).trans (Multiset.count_le_card u F')
          omega
        omega
      have hPDS_F : G.IsPowerDominatingSet {w : V | w ∈ S - F} :=
        (isRobustPowerDominatingSet_iff_sub.mp hS_rPDS) F hFS hFk
      by_cases hu_rem : u ∈ S' - F'
      · rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff] at hPDS_F ⊢
        set C : Set V := G.zeroForcingClosure (G.setClosedNeighborSet {w : V | w ∈ S' - F'})
        have hC_step : G.zeroForcingStep C = C := G.zeroForcingStep_zeroForcingClosure _
        have hsub : G.setClosedNeighborSet {w : V | w ∈ S - F} ⊆ C := by
          intro y hy
          rw [mem_setClosedNeighborSet] at hy
          have hmem_cn : ∀ w : V, w ∈ S - F → G.closedNeighborSet w ⊆ C := by
            intro w hw
            by_cases hwv : w = v
            · subst hwv
              have hu_cn : G.closedNeighborSet u ⊆ C := by
                intro z hz
                apply subset_zeroForcingClosure G
                rw [mem_setClosedNeighborSet]
                rw [mem_closedNeighborSet] at hz
                rcases hz with rfl | hadj
                · exact Or.inl hu_rem
                · exact Or.inr ⟨u, hu_rem, hadj⟩
              exact closedNeighborSet_subset_of_walk_deg_le_two hC_step hu_cn p hp_path hp_deg
            · have hw_rem : w ∈ S' - F' := by
                by_cases hwu : w = u
                · exact hwu ▸ hu_rem
                · rw [Multiset.mem_sub] at hw ⊢
                  rw [hS'_count w, hF_count w] at *
                  simp only [hwu, hwv, ↓reduceIte] at *
                  exact hw
              intro z hz
              apply subset_zeroForcingClosure G
              rw [mem_setClosedNeighborSet]
              rw [mem_closedNeighborSet] at hz
              rcases hz with rfl | hadj
              · exact Or.inl hw_rem
              · exact Or.inr ⟨w, hw_rem, hadj⟩
          rcases hy with hy | ⟨w, hw, hadj⟩
          · exact hmem_cn y hy (self_mem_closedNeighborSet G y)
          · exact hmem_cn w hw ((mem_closedNeighborSet G w y).mpr (Or.inr hadj))
        have hcl_sub : G.zeroForcingClosure (G.setClosedNeighborSet {w : V | w ∈ S - F}) ⊆ C := by
          calc G.zeroForcingClosure (G.setClosedNeighborSet {w : V | w ∈ S - F})
              ⊆ G.zeroForcingClosure C := zeroForcingClosure_mono hsub
            _ = C := G.zeroForcingClosure_idem _
        rw [hPDS_F] at hcl_sub
        exact Set.eq_univ_of_univ_subset hcl_sub
      · have hEq : {w : V | w ∈ S' - F'} = {w : V | w ∈ S - F} := by
          have ha_ge : S.count u + m ≤ a := by
            rw [Multiset.mem_sub] at hu_rem
            rw [hS'_count u] at hu_rem
            simp only [↓reduceIte] at hu_rem
            change ¬ a < S.count u + m at hu_rem
            omega
          have ha_le : a ≤ S.count u + m := by
            have := Multiset.count_le_of_le u hF'S'
            rw [hS'_count u] at this
            simp only [↓reduceIte] at this
            exact this
          have hreq : r = m := Nat.min_eq_right (by omega)
          ext w
          simp only [Set.mem_ofPred_eq, Multiset.mem_sub]
          rw [hS'_count w, hF_count w]
          by_cases hwu : w = u
          · subst hwu
            simp only [↓reduceIte]
            change a < S.count w + m ↔ a - r < S.count w
            omega
          · by_cases hwv : w = v
            · subst hwv
              simp only [hwu, ↓reduceIte]
              omega
            · simp only [hwu, hwv, ↓reduceIte]
        rw [hEq]
        exact hPDS_F
    have hS'_min : IsMinRobustPowerDominatingSet G k S' :=
      (isMinRobustPowerDominatingSet_iff G k S').mpr ⟨hS'_rPDS, hS'_card.trans hS_card⟩
    have hbad_eq : bad S' = (bad S).erase v := by
      ext w
      simp only [bad, Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_erase]
      constructor
      · rintro ⟨hwS', hwdeg⟩
        have hwu : w ≠ u := by
          rintro rfl
          exact absurd (hudeg.trans hwdeg) (by decide)
        have hwv : w ≠ v := by
          rintro rfl
          have hpos : 0 < S'.count w := Multiset.count_pos.mpr hwS'
          rw [hS'_count w] at hpos
          simp only [huv.symm, ↓reduceIte] at hpos
          omega
        refine ⟨hwv, ?_, hwdeg⟩
        rw [← Multiset.count_pos] at hwS' ⊢
        rw [hS'_count w] at hwS'
        simpa [hwu, hwv] using hwS'
      · rintro ⟨hwv, hwS, hwdeg⟩
        have hwu : w ≠ u := by
          rintro rfl
          exact absurd (hudeg.trans hwdeg) (by decide)
        refine ⟨?_, hwdeg⟩
        rw [← Multiset.count_pos] at hwS ⊢
        rw [hS'_count w]
        simpa [hwu, hwv] using hwS
    have hbad_card : (bad S').card = n := by
      rw [hbad_eq, Finset.card_erase_of_mem hvbad, hcard]
      omega
    exact ih S' hS'_min hbad_card

/-! ### Terminal paths and terminal cycles (Proposition 3.5) -/

private lemma eq_of_encard_eq_one {s : Set V} (hs : s.encard = 1) {a y : V}
    (ha : a ∈ s) (hy : y ∈ s) : y = a := by
  by_contra hne
  have hsub : ({a, y} : Set V) ⊆ s := by
    rintro z (rfl | rfl) <;> assumption
  have hle := Set.encard_le_encard hsub
  rw [Set.encard_pair (Ne.symm hne), hs] at hle
  exact absurd hle (by decide)

private lemma eq_or_eq_of_encard_eq_two {s : Set V} (hs : s.encard = 2) {a b y : V}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hy : y ∈ s) : y = a ∨ y = b := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hya, hyb⟩ := hnot
  have hsub : ({a, b, y} : Set V) ⊆ s := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have hcard3 : ({a, b, y} : Set V).encard = 3 := by
    rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_singleton]
    · norm_num
    · exact fun h ↦ hyb (Set.mem_singleton_iff.mp h).symm
    · simp [hab, Ne.symm hya]
  have hle := Set.encard_le_encard hsub
  rw [hcard3, hs] at hle
  exact absurd hle (by decide)

/-- Shared zero-forcing barrier: if `U` is a set of vertices of degree `≤ 2` avoiding `v` whose
neighborhoods stay in `U ∪ {v}`, and `v` has two distinct neighbors in `U`, then any minimum
`k`-rPDS supported on vertices of degree `≥ 3` places `k + 1` PMUs at `v`. -/
private lemma count_eq_succ_of_isolated_pair [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {S : Multiset V} (hS : IsMinRobustPowerDominatingSet G k S)
    (hdeg : ∀ x ∈ S, 3 ≤ (G.neighborSet x).encard)
    {v : V} {U : Set V} (hvU : v ∉ U)
    (hUdeg : ∀ x ∈ U, (G.neighborSet x).encard ≤ 2)
    (hUclosed : ∀ x ∈ U, G.neighborSet x ⊆ U ∪ {v})
    {x₁ x₂ : V} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (hne : x₁ ≠ x₂)
    (hadj₁ : G.Adj v x₁) (hadj₂ : G.Adj v x₂) :
    S.count v = k + 1 := by
  have hle := count_le_succ_of_isMinRobustPowerDominatingSet hS v
  by_contra hne_succ
  have hcnt : S.count v ≤ k := by omega
  let F : Multiset V := Multiset.replicate (S.count v) v
  have hFS : F ≤ S := Multiset.le_count_iff_replicate_le.mp le_rfl
  have hFk : F.card ≤ k := by simpa [F] using hcnt
  have hS_rPDS : IsRobustPowerDominatingSet G k S :=
    ((isMinRobustPowerDominatingSet_iff G k S).mp hS).1
  have hPDS : G.IsPowerDominatingSet {w : V | w ∈ S - F} :=
    (isRobustPowerDominatingSet_iff_sub.mp hS_rPDS) F hFS hFk
  set T : Set V := {w : V | w ∈ S - F}
  have hvT : v ∉ T := by
    change v ∉ S - F
    rw [Multiset.mem_sub]
    simp [F]
  have hUT : ∀ x ∈ U, x ∉ T := by
    intro x hx hxT
    have hxS : x ∈ S := Multiset.mem_of_le (Multiset.sub_le_self S F) hxT
    exact absurd ((hdeg x hxS).trans (hUdeg x hx)) (by decide)
  have hcn_sub : G.setClosedNeighborSet T ⊆ Uᶜ := by
    intro x hx hxU
    rw [mem_setClosedNeighborSet] at hx
    rcases hx with hxT | ⟨w, hwT, hwx⟩
    · exact hUT x hxU hxT
    · have hwU : w ∈ U ∪ {v} := hUclosed x hxU hwx.symm
      rcases hwU with hwU | rfl
      · exact hUT w hwU hwT
      · exact hvT hwT
  have hstep : G.zeroForcingStep Uᶜ = Uᶜ := by
    apply Set.Subset.antisymm _ (subset_zeroForcingStep G Uᶜ)
    intro y hy
    rw [mem_zeroForcingStep] at hy
    rcases hy with hy | ⟨w, hzf⟩
    · exact hy
    · obtain ⟨hwUc, hyUc, hwy, huniq⟩ := (zeroForces_iff G Uᶜ w y).mp hzf
      have hyU : y ∈ U := not_not.mp hyUc
      have hw_mem : w ∈ U ∪ {v} := hUclosed y hyU hwy.symm
      have hwv : w = v := by
        rcases hw_mem with hwU | hwv
        · exact absurd hwU hwUc
        · exact hwv
      subst hwv
      have h1 : x₁ = y := huniq x₁ hadj₁ (fun h ↦ h hx₁)
      have h2 : x₂ = y := huniq x₂ hadj₂ (fun h ↦ h hx₂)
      exact absurd (h1.trans h2.symm) hne
  have hcl_sub : G.zeroForcingClosure (G.setClosedNeighborSet T) ⊆ Uᶜ := by
    rw [← zeroForcingStep_iterate_natCard_eq_zeroForcingClosure]
    have hiter : ∀ t : ℕ, (G.zeroForcingStep)^[t] (G.setClosedNeighborSet T) ⊆ Uᶜ := by
      intro t
      induction t with
      | zero => exact hcn_sub
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact (zeroForcingStep_mono ih).trans hstep.le
    exact hiter _
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff] at hPDS
  rw [hPDS] at hcl_sub
  exact hcl_sub (Set.mem_univ x₁) hx₁

private lemma terminalPath_tail_deg_le_two {G : SimpleGraph V} {v u : V} {p : G.Walk v u}
    (hp : IsTerminalPath G p) {x : V} (hx : x ∈ p.support.tail) :
    (G.neighborSet x).encard ≤ 2 := by
  rw [isTerminalPath_def] at hp
  have hL : p.support.tail ≠ [] := List.ne_nil_of_mem hx
  have hsplit := List.dropLast_append_getLast hL
  have hx' : x ∈ p.support.tail.dropLast ++ [p.support.tail.getLast hL] := hsplit.symm ▸ hx
  rw [List.mem_append, List.mem_singleton] at hx'
  rcases hx' with h | rfl
  · exact (hp.2.2 x h).le
  · have hlast : p.support.tail.getLast hL = u := by
      rw [List.getLast_tail]
      exact p.getLast_support
    rw [hlast, hp.2.1]
    decide

private lemma terminalPath_tail_neighborSet_subset {G : SimpleGraph V} {v u : V}
    {p : G.Walk v u} (hp : IsTerminalPath G p) {x : V} (hx : x ∈ p.support.tail) :
    G.neighborSet x ⊆ {z : V | z ∈ p.support.tail} ∪ {v} := by
  rw [isTerminalPath_def] at hp
  set L : List V := p.support with hLdef
  have hLlen_eq : L.length = p.support.length := rfl
  have hnd : L.Nodup := hp.1.support_nodup
  have hLlen : 2 ≤ L.length := by
    have hpos : 0 < L.tail.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
    rw [List.length_tail] at hpos
    omega
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_tail] at hj
  rw [List.getElem_tail]
  have hL0 : L[0]'(by omega) = v := by
    have h := p.head_support
    rwa [List.head_eq_getElem] at h
  have hLlast : L[L.length - 1]'(by omega) = u := by
    have h := p.getLast_support
    rwa [List.getLast_eq_getElem] at h
  have hmem_union : ∀ k : ℕ, (hk : k < L.length) → L[k] ∈ {z : V | z ∈ L.tail} ∪ {v} := by
    intro k hk
    cases k with
    | zero => exact Or.inr hL0
    | succ k' =>
      refine Or.inl ?_
      have hk' : k' < L.tail.length := by rw [List.length_tail]; omega
      have : L.tail[k'] = L[k' + 1] := List.getElem_tail hk'
      rw [← this]
      exact List.getElem_mem hk'
  have hprev_adj : G.Adj L[j] L[j + 1] := by
    have h := List.isChain_iff_getElem.mp p.isChain_adj_support j (by omega)
    simpa only [← hLdef] using h
  by_cases hjlast : j + 1 = L.length - 1
  · have hxu : L[j + 1] = u := by
      have : L[j + 1] = L[L.length - 1] := by congr 1
      exact this.trans hLlast
    intro y hy
    have hyeq : y = L[j] :=
      eq_of_encard_eq_one (hxu.symm ▸ hp.2.1) hprev_adj.symm hy
    rw [hyeq]
    exact hmem_union j (by omega)
  · have hnext_lt : j + 2 < L.length := by omega
    have hnext_adj : G.Adj L[j + 1] L[j + 2] := by
      have h := List.isChain_iff_getElem.mp p.isChain_adj_support (j + 1) (by omega)
      simpa only [← hLdef] using h
    have hx_dl : L[j + 1] ∈ L.tail.dropLast := by
      have hlen_dl : j < L.tail.dropLast.length := by
        rw [List.length_dropLast, List.length_tail]
        omega
      have heq : L.tail.dropLast[j] = L[j + 1] := by
        rw [List.getElem_dropLast, List.getElem_tail]
      rw [← heq]
      exact List.getElem_mem hlen_dl
    have hdeg2 : (G.neighborSet L[j + 1]).encard = 2 := hp.2.2 _ hx_dl
    have hne : L[j] ≠ L[j + 2] := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    intro y hy
    rcases eq_or_eq_of_encard_eq_two hdeg2 hprev_adj.symm hnext_adj hne hy with rfl | rfl
    · exact hmem_union j (by omega)
    · exact hmem_union (j + 2) hnext_lt

private lemma terminalPath_endpoint_eq_of_same_step {G : SimpleGraph V}
    {a b u₁ u₂ : V} (hab : G.Adj a b)
    (q₁ : G.Walk b u₁) (q₂ : G.Walk b u₂)
    (hp₁ : IsTerminalPath G (Walk.cons hab q₁))
    (hp₂ : IsTerminalPath G (Walk.cons hab q₂)) :
    u₁ = u₂ := by
  induction q₁ generalizing a u₂ with
  | @nil b' =>
    rw [isTerminalPath_def] at hp₁ hp₂
    cases q₂ with
    | nil => rfl
    | cons hbc r₂ =>
      have hb_dl : b' ∈ (Walk.cons hab (Walk.cons hbc r₂)).support.tail.dropLast := by
        simp [Walk.support_cons, List.dropLast_cons_of_ne_nil r₂.support_ne_nil]
      have h1 : (G.neighborSet b').encard = 1 := hp₁.2.1
      have h2 : (G.neighborSet b').encard = 2 := hp₂.2.2 b' hb_dl
      rw [h1] at h2
      exact absurd h2 (by decide)
  | @cons b' c₁ u₁ hbc₁ r₁ ih =>
    rw [isTerminalPath_def] at hp₁ hp₂
    have hb_dl : b' ∈ (Walk.cons hab (Walk.cons hbc₁ r₁)).support.tail.dropLast := by
      simp [Walk.support_cons, List.dropLast_cons_of_ne_nil r₁.support_ne_nil]
    have hdeg2 : (G.neighborSet b').encard = 2 := hp₁.2.2 b' hb_dl
    cases q₂ with
    | nil =>
      have h1 : (G.neighborSet b').encard = 1 := hp₂.2.1
      rw [h1] at hdeg2
      exact absurd hdeg2 (by decide)
    | @cons _ c₂ _ hbc₂ r₂ =>
      have hac₁ : a ≠ c₁ := by
        have hnd := hp₁.1.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact fun h ↦ hnd.1 (Or.inr (h ▸ r₁.start_mem_support))
      have hac₂ : a ≠ c₂ := by
        have hnd := hp₂.1.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact fun h ↦ hnd.1 (Or.inr (h ▸ r₂.start_mem_support))
      have hc_eq : c₂ = c₁ := by
        rcases eq_or_eq_of_encard_eq_two hdeg2 hab.symm hbc₁ hac₁ hbc₂ with h | h
        · exact absurd h.symm hac₂
        · exact h
      subst hc_eq
      have hp₁' : IsTerminalPath G (Walk.cons hbc₁ r₁) := by
        rw [isTerminalPath_def]
        refine ⟨hp₁.1.of_cons, hp₁.2.1, fun x hx ↦ hp₁.2.2 x ?_⟩
        simp only [Walk.support_cons, List.tail_cons] at hx ⊢
        rw [List.dropLast_cons_of_ne_nil r₁.support_ne_nil]
        exact List.mem_cons_of_mem b' hx
      have hp₂' : IsTerminalPath G (Walk.cons hbc₁ r₂) := by
        rw [isTerminalPath_def]
        refine ⟨hp₂.1.of_cons, hp₂.2.1, fun x hx ↦ hp₂.2.2 x ?_⟩
        simp only [Walk.support_cons, List.tail_cons] at hx ⊢
        rw [List.dropLast_cons_of_ne_nil r₂.support_ne_nil]
        exact List.mem_cons_of_mem b' hx
      exact ih hbc₁ r₂ hp₁' hp₂'

private lemma ne_endpoint_of_two_terminal_paths {G : SimpleGraph V}
    (hconn : G.Connected) (hΔ : ∃ w : V, 3 ≤ (G.neighborSet w).encard)
    {v u₁ u₂ : V} (hne : u₁ ≠ u₂)
    {p₁ : G.Walk v u₁} {p₂ : G.Walk v u₂}
    (hp₁ : IsTerminalPath G p₁) (hp₂ : IsTerminalPath G p₂) : v ≠ u₁ := by
  rintro rfl
  have hdegv : (G.neighborSet v).encard = 1 := ((isTerminalPath_def G p₁).mp hp₁).2.1
  cases p₂ with
  | nil => exact hne rfl
  | @cons _ x₂ _ hvx₂ q₂ =>
    set W : Set V := {z : V | z ∈ (Walk.cons hvx₂ q₂).support.tail} ∪ {v}
    have hW_closed : ∀ x ∈ W, G.neighborSet x ⊆ W := by
      intro x hx
      rcases hx with hx | rfl
      · exact terminalPath_tail_neighborSet_subset hp₂ hx
      · intro y hy
        have hyx₂ : y = x₂ := eq_of_encard_eq_one hdegv hvx₂ hy
        rw [hyx₂]
        exact Or.inl (by simp [Walk.support_cons])
    have hall : ∀ w : V, w ∈ W := by
      intro w
      obtain ⟨r⟩ := hconn v w
      have hwalk : ∀ {a b : V} (r : G.Walk a b), a ∈ W → b ∈ W := by
        intro a b r
        induction r with
        | nil => exact id
        | cons hadj _ ih => intro ha; exact ih (hW_closed _ ha hadj)
      exact hwalk r (Or.inr rfl)
    obtain ⟨w, hw3⟩ := hΔ
    have hw2 : (G.neighborSet w).encard ≤ 2 := by
      rcases hall w with hw | rfl
      · exact terminalPath_tail_deg_le_two hp₂ hw
      · rw [hdegv]; decide
    exact absurd (hw3.trans hw2) (by decide)

private lemma isPath_loop_eq_nil {G : SimpleGraph V} {w : V} {p : G.Walk w w} (hp : p.IsPath) :
    p = Walk.nil := by
  cases p with
  | nil => rfl
  | cons _ q =>
    exfalso
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 q.end_mem_support

private lemma walk_eq_of_internal_deg_two {G : SimpleGraph V} {v : V} :
    ∀ {a b : V} (hab : G.Adj a b) (r₁ r₂ : G.Walk b v),
      (Walk.cons hab r₁).IsPath → (Walk.cons hab r₂).IsPath →
      (∀ x ∈ (Walk.cons hab r₁).support, x ≠ v → x ≠ a →
        (G.neighborSet x).encard = 2) →
      (∀ x ∈ (Walk.cons hab r₂).support, x ≠ v → x ≠ a →
        (G.neighborSet x).encard = 2) →
      r₁ = r₂ := by
  intro a b hab r₁
  induction r₁ generalizing a with
  | nil =>
    intro r₂ _ hr₂ _ _
    exact (isPath_loop_eq_nil hr₂.of_cons).symm
  | @cons b c₁ v' hbc₁ s₁ ih =>
    intro r₂ hr₁ hr₂ hint₁ hint₂
    have hbv : b ≠ v' := by
      rintro rfl
      have hnd := hr₁.of_cons.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 s₁.end_mem_support
    cases r₂ with
    | nil => exact absurd rfl hbv
    | @cons _ c₂ _ hbc₂ s₂ =>
      have hba : b ≠ a := (G.ne_of_adj hab).symm
      have hdeg2 : (G.neighborSet b).encard = 2 :=
        hint₁ b (by simp [Walk.support_cons]) hbv hba
      have hac₁ : a ≠ c₁ := by
        have hnd := hr₁.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact fun h ↦ hnd.1 (Or.inr (h ▸ s₁.start_mem_support))
      have hac₂ : a ≠ c₂ := by
        have hnd := hr₂.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact fun h ↦ hnd.1 (Or.inr (h ▸ s₂.start_mem_support))
      have hc_eq : c₂ = c₁ := by
        rcases eq_or_eq_of_encard_eq_two hdeg2 hab.symm hbc₁ hac₁ hbc₂ with h | h
        · exact absurd h.symm hac₂
        · exact h
      subst hc_eq
      have hs_eq := ih hbc₁ s₂ hr₁.of_cons hr₂.of_cons
        (fun x hx hxv _ ↦ hint₁ x (List.mem_cons_of_mem a hx) hxv
          (fun hxa ↦ (hr₁.support_nodup |> fun hnd ↦ by
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (hxa ▸ hx))))
        (fun x hx hxv _ ↦ hint₂ x (List.mem_cons_of_mem a hx) hxv
          (fun hxa ↦ (hr₂.support_nodup |> fun hnd ↦ by
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (hxa ▸ hx))))
      rw [hs_eq]

private lemma terminalPath_unique_of_same_endpoints {G : SimpleGraph V} {v u : V}
    {p₁ p₂ : G.Walk v u} (hp₁ : IsTerminalPath G p₁) (hp₂ : IsTerminalPath G p₂) :
    p₁ = p₂ := by
  rw [isTerminalPath_def] at hp₁ hp₂
  have hmem_dl : ∀ (p : G.Walk v u), ∀ x ∈ p.support, x ≠ v → x ≠ u →
      x ∈ p.support.tail.dropLast := by
    intro p x hx hxv hxu
    have hcons : p.support = v :: p.support.tail := by cases p <;> simp
    rw [hcons, List.mem_cons] at hx
    have hxt : x ∈ p.support.tail := hx.resolve_left hxv
    have hL : p.support.tail ≠ [] := List.ne_nil_of_mem hxt
    have hlast : p.support.tail.getLast hL = u := by
      rw [List.getLast_tail]; exact p.getLast_support
    have hsplit := List.dropLast_append_getLast hL
    have hx' : x ∈ p.support.tail.dropLast ++ [p.support.tail.getLast hL] := hsplit.symm ▸ hxt
    rw [hlast, List.mem_append, List.mem_singleton] at hx'
    exact hx'.resolve_right hxu
  have hmem_rev : ∀ {w₁ w₂ : V} (q : G.Walk w₁ w₂) {x : V},
      x ∈ q.reverse.support → x ∈ q.support := by
    intro w₁ w₂ q x hx
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact hx
  suffices hrev : p₁.reverse = p₂.reverse by
    calc p₁ = p₁.reverse.reverse := p₁.reverse_reverse.symm
      _ = p₂.reverse.reverse := congrArg Walk.reverse hrev
      _ = p₂ := p₂.reverse_reverse
  have hq₁_path : p₁.reverse.IsPath := hp₁.1.reverse
  have hq₂_path : p₂.reverse.IsPath := hp₂.1.reverse
  have hq₁_int : ∀ x ∈ p₁.reverse.support, x ≠ v → x ≠ u → (G.neighborSet x).encard = 2 :=
    fun x hx hxv hxu ↦ hp₁.2.2 x (hmem_dl p₁ x (hmem_rev p₁ hx) hxv hxu)
  have hq₂_int : ∀ x ∈ p₂.reverse.support, x ≠ v → x ≠ u → (G.neighborSet x).encard = 2 :=
    fun x hx hxv hxu ↦ hp₂.2.2 x (hmem_dl p₂ x (hmem_rev p₂ hx) hxv hxu)
  by_cases huv : u = v
  · subst huv
    exact (isPath_loop_eq_nil hq₁_path).trans (isPath_loop_eq_nil hq₂_path).symm
  · cases h1 : p₁.reverse with
    | nil => exact absurd rfl huv
    | @cons _ b₁ _ hub₁ r₁ =>
      cases h2 : p₂.reverse with
      | nil => exact absurd rfl huv
      | @cons _ b₂ _ hub₂ r₂ =>
        have hb_eq : b₂ = b₁ := eq_of_encard_eq_one hp₁.2.1 hub₁ hub₂
        subst hb_eq
        have hr_eq := walk_eq_of_internal_deg_two hub₁ r₁ r₂ (h1 ▸ hq₁_path) (h2 ▸ hq₂_path)
          (fun x hx hxv hxu ↦ hq₁_int x (h1 ▸ hx) hxv hxu)
          (fun x hx hxv hxu ↦ hq₂_int x (h2 ▸ hx) hxv hxu)
        simp [hr_eq]

/-- **Proposition 3.5 (1)** (`prop:twotermpathsortermcycle`): in a connected graph `G` with
`Δ(G) ≥ 3`, if `S` is a minimum `k`-rPDS supported on vertices of degree `≥ 3` and `v` has
terminal paths to two distinct leaves `u₁ ≠ u₂`, then `S.count v = k + 1`. -/
theorem count_eq_succ_of_two_terminal_paths [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hΔ : ∃ w : V, 3 ≤ (G.neighborSet w).encard)
    {k : ℕ} {S : Multiset V} (hS : IsMinRobustPowerDominatingSet G k S)
    (hdeg : ∀ x ∈ S, 3 ≤ (G.neighborSet x).encard)
    {v u₁ u₂ : V} (hne : u₁ ≠ u₂) {p₁ : G.Walk v u₁} {p₂ : G.Walk v u₂}
    (hp₁ : IsTerminalPath G p₁) (hp₂ : IsTerminalPath G p₂) :
    S.count v = k + 1 := by
  have hvu₁ : v ≠ u₁ := ne_endpoint_of_two_terminal_paths hconn hΔ hne hp₁ hp₂
  have hvu₂ : v ≠ u₂ := ne_endpoint_of_two_terminal_paths hconn hΔ hne.symm hp₂ hp₁
  cases p₁ with
  | nil => exact absurd rfl hvu₁
  | @cons _ x₁ _ hvx₁ q₁ =>
    cases p₂ with
    | nil => exact absurd rfl hvu₂
    | @cons _ x₂ _ hvx₂ q₂ =>
      have hxne : x₁ ≠ x₂ := by
        rintro rfl
        exact hne (terminalPath_endpoint_eq_of_same_step hvx₁ q₁ q₂ hp₁ hp₂)
      set U : Set V :=
        {z : V | z ∈ (Walk.cons hvx₁ q₁).support.tail} ∪
        {z : V | z ∈ (Walk.cons hvx₂ q₂).support.tail}
      have hvU : v ∉ U := by
        rintro (h | h)
        · have hnd := ((isTerminalPath_def G _).mp hp₁).1.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          rw [Walk.support_cons, List.tail_cons] at h
          exact hnd.1 h
        · have hnd := ((isTerminalPath_def G _).mp hp₂).1.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          rw [Walk.support_cons, List.tail_cons] at h
          exact hnd.1 h
      have hUdeg : ∀ x ∈ U, (G.neighborSet x).encard ≤ 2 := by
        rintro x (hx | hx)
        · exact terminalPath_tail_deg_le_two hp₁ hx
        · exact terminalPath_tail_deg_le_two hp₂ hx
      have hUclosed : ∀ x ∈ U, G.neighborSet x ⊆ U ∪ {v} := by
        rintro x (hx | hx) y hy
        · rcases terminalPath_tail_neighborSet_subset hp₁ hx hy with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · rcases terminalPath_tail_neighborSet_subset hp₂ hx hy with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      have hx₁U : x₁ ∈ U := Or.inl (by simp [Walk.support_cons])
      have hx₂U : x₂ ∈ U := Or.inr (by simp [Walk.support_cons])
      exact count_eq_succ_of_isolated_pair hS hdeg hvU hUdeg hUclosed hx₁U hx₂U hxne hvx₁ hvx₂

/-- **Proposition 3.5 (1), distinct-walk formulation** (`prop:twotermpathsortermcycle`): in a
connected graph `G` with `Δ(G) ≥ 3`, if `S` is a minimum `k`-rPDS supported on vertices of degree
`≥ 3` and `p₁ : G.Walk v u₁`, `p₂ : G.Walk v u₂` are two distinct terminal paths (`¬ HEq p₁ p₂`),
then `u₁ ≠ u₂` and `S.count v = k + 1`. -/
theorem count_eq_succ_of_two_distinct_terminal_paths [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hΔ : ∃ w : V, 3 ≤ (G.neighborSet w).encard)
    {k : ℕ} {S : Multiset V} (hS : IsMinRobustPowerDominatingSet G k S)
    (hdeg : ∀ x ∈ S, 3 ≤ (G.neighborSet x).encard)
    {v u₁ u₂ : V} {p₁ : G.Walk v u₁} {p₂ : G.Walk v u₂}
    (hp₁ : IsTerminalPath G p₁) (hp₂ : IsTerminalPath G p₂) (hp_ne : ¬ HEq p₁ p₂) :
    S.count v = k + 1 := by
  have hne : u₁ ≠ u₂ := by
    rintro rfl
    exact hp_ne (heq_of_eq (terminalPath_unique_of_same_endpoints hp₁ hp₂))
  exact count_eq_succ_of_two_terminal_paths hconn hΔ hS hdeg hne hp₁ hp₂

/-- **Proposition 3.5 (2)** (`prop:twotermpathsortermcycle`): if `S` is a minimum `k`-rPDS
supported on vertices of degree `≥ 3` and `v` has a terminal cycle, then `S.count v = k + 1`. -/
theorem count_eq_succ_of_terminal_cycle [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {S : Multiset V} (hS : IsMinRobustPowerDominatingSet G k S)
    (hdeg : ∀ x ∈ S, 3 ≤ (G.neighborSet x).encard)
    {v : V} {c : G.Walk v v} (hc : IsTerminalCycle G c) :
    S.count v = k + 1 := by
  rw [isTerminalCycle_def] at hc
  set L : List V := c.support with hLdef
  have hLlen_eq : L.length = c.support.length := rfl
  have hclen : 3 ≤ c.length := hc.1.three_le_length
  have hLlen : 4 ≤ L.length := by rw [hLlen_eq, Walk.length_support]; omega
  have hnd : L.tail.Nodup := hc.1.support_nodup
  have hL0 : L[0]'(by omega) = v := by
    have h := c.head_support
    rwa [List.head_eq_getElem] at h
  have hLlast : L[L.length - 1]'(by omega) = v := by
    have h := c.getLast_support
    rwa [List.getLast_eq_getElem] at h
  have htail_ne : L.tail ≠ [] := by
    intro h
    have h0 : L.tail.length = 0 := by rw [h]; rfl
    rw [List.length_tail] at h0
    omega
  have htail_last : L.tail.getLast htail_ne = v := by
    rw [List.getLast_tail]
    exact c.getLast_support
  set U : Set V := {z : V | z ∈ L.tail.dropLast}
  have hvU : v ∉ U := by
    have hsplit : L.tail.dropLast ++ [v] = L.tail := by
      rw [← htail_last]
      exact List.dropLast_append_getLast htail_ne
    have hnd' := hnd
    rw [← hsplit, List.nodup_append] at hnd'
    intro hv
    exact hnd'.2.2 v hv v (List.mem_singleton_self v) rfl
  have hUdeg : ∀ x ∈ U, (G.neighborSet x).encard ≤ 2 := fun x hx ↦ (hc.2 x hx).le
  have hmem_union : ∀ k : ℕ, (hk : k < L.length) → L[k] ∈ U ∪ {v} := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inr hL0
    · by_cases hklast : k = L.length - 1
      · subst hklast; exact Or.inr hLlast
      · refine Or.inl ?_
        have hidx : k - 1 < L.tail.dropLast.length := by
          rw [List.length_dropLast, List.length_tail]
          omega
        have heq : L.tail.dropLast[k - 1] = L[k] := by
          rw [List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        rw [← heq]
        exact List.getElem_mem hidx
  have hUclosed : ∀ x ∈ U, G.neighborSet x ⊆ U ∪ {v} := by
    intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_dropLast, List.length_tail] at hj
    have hxeq : L.tail.dropLast[j] = L[j + 1]'(by omega) := by
      rw [List.getElem_dropLast, List.getElem_tail]
    rw [hxeq] at hy
    have hdeg2 : (G.neighborSet (L[j + 1]'(by omega))).encard = 2 := by
      rw [← hxeq]; exact hc.2 _ (List.getElem_mem _)
    have hprev_adj : G.Adj (L[j]'(by omega)) (L[j + 1]'(by omega)) := by
      have h := List.isChain_iff_getElem.mp c.isChain_adj_support j (by omega)
      simpa only [← hLdef] using h
    have hnext_adj : G.Adj (L[j + 1]'(by omega)) (L[j + 2]'(by omega)) := by
      have h := List.isChain_iff_getElem.mp c.isChain_adj_support (j + 1) (by omega)
      simpa only [← hLdef] using h
    have hne : L[j]'(by omega) ≠ L[j + 2]'(by omega) := by
      cases j with
      | zero =>
        rw [hL0]
        intro heq
        have hmem2 : L[2]'(by omega) ∈ U := by
          have hidx : 1 < L.tail.dropLast.length := by
            rw [List.length_dropLast, List.length_tail]; omega
          have : L.tail.dropLast[1] = L[2]'(by omega) := by
            rw [List.getElem_dropLast, List.getElem_tail]
          rw [← this]
          exact List.getElem_mem hidx
        exact hvU (heq ▸ hmem2)
      | succ j' =>
        intro heq
        have h1 : L.tail[j']'(by rw [List.length_tail]; omega) = L[j' + 1]'(by omega) :=
          List.getElem_tail _
        have h2 : L.tail[j' + 2]'(by rw [List.length_tail]; omega) = L[j' + 3]'(by omega) :=
          List.getElem_tail _
        have htail_eq :
            L.tail[j']'(by rw [List.length_tail]; omega) =
            L.tail[j' + 2]'(by rw [List.length_tail]; omega) := by
          rw [h1, h2]; exact heq
        have := (List.Nodup.getElem_inj_iff hnd).mp htail_eq
        omega
    rcases eq_or_eq_of_encard_eq_two hdeg2 hprev_adj.symm hnext_adj hne hy with rfl | rfl
    · exact hmem_union j (by omega)
    · exact hmem_union (j + 2) (by omega)
  let x₁ : V := L[1]'(by omega)
  let x₂ : V := L[L.length - 2]'(by omega)
  have hx₁U : x₁ ∈ U := by
    have hidx : 0 < L.tail.dropLast.length := by
      rw [List.length_dropLast, List.length_tail]; omega
    have heq : L.tail.dropLast[0] = x₁ := by
      rw [List.getElem_dropLast, List.getElem_tail]
    rw [← heq]
    exact List.getElem_mem hidx
  have hx₂U : x₂ ∈ U := by
    have hidx : L.length - 3 < L.tail.dropLast.length := by
      rw [List.length_dropLast, List.length_tail]; omega
    have heq : L.tail.dropLast[L.length - 3] = x₂ := by
      rw [List.getElem_dropLast, List.getElem_tail]
      congr 1; omega
    rw [← heq]
    exact List.getElem_mem hidx
  have hxne : x₁ ≠ x₂ := by
    intro heq
    have h1 : L.tail[0]'(by rw [List.length_tail]; omega) = x₁ := List.getElem_tail _
    have h2 : L.tail[L.length - 3]'(by rw [List.length_tail]; omega) = x₂ := by
      rw [List.getElem_tail]; congr 1; omega
    have htail_eq :
        L.tail[0]'(by rw [List.length_tail]; omega) =
        L.tail[L.length - 3]'(by rw [List.length_tail]; omega) := by
      rw [h1, h2]; exact heq
    have := (List.Nodup.getElem_inj_iff hnd).mp htail_eq
    omega
  have hadj₁ : G.Adj v x₁ := by
    have h := List.isChain_iff_getElem.mp c.isChain_adj_support 0 (by omega)
    have h' : G.Adj (L[0]'(by omega)) x₁ := by simpa only [← hLdef] using h
    rwa [hL0] at h'
  have hadj₂ : G.Adj v x₂ := by
    have h := List.isChain_iff_getElem.mp c.isChain_adj_support (L.length - 2) (by omega)
    have h' : G.Adj x₂ (L[L.length - 2 + 1]'(by omega)) := by simpa only [← hLdef] using h
    have hlast_eq : L[L.length - 2 + 1]'(by omega) = v := by
      have : L[L.length - 2 + 1]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
      exact this.trans hLlast
    rw [hlast_eq] at h'
    exact h'.symm
  exact count_eq_succ_of_isolated_pair hS hdeg hvU hUdeg hUclosed hx₁U hx₂U hxne hadj₁ hadj₂

end Papers.arxiv_2305_13430

end
