module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "Singleton Coalition Graph Chains", arXiv:2304.07606,
   https://arxiv.org/abs/2304.07606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07606.ChainsLowDegree

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FinCases

/-!
# Singleton Coalition Graph Chains for Minimum Degree One

Formalization of Subsection 4.2 of "Singleton Coalition Graph Chains" by Davood Bakhshesh,
Michael A. Henning, and Dinabandhu Pradhan (`arXiv:2304.07606v1`), proved under standard Lean
axioms.

## Main declarations

- **Minimum degree one with a universal vertex**:
  `scChain_minDegree_one_universal`.
- **Minimum degree one with no universal vertex**:
  `scChain_minDegree_one_no_universal`.

## Source correspondence

Corresponds to Subsection 4.2 of `arXiv:2304.07606v1`
(`Singleton_Coalition_15_April_2023.tex`, lines 662--715):
- Theorem 9 (lines 667--679): `scChain_minDegree_one_universal`.
- Theorem 10 (lines 695--703): `scChain_minDegree_one_no_universal`.

## Formalization Notes

1. Theorem 9 part (b) (`Singleton_Coalition_15_April_2023.tex:673`) includes
   $L_{\mathrm{SCC}}(G) = 1$ in the hypothesis; `scChain_minDegree_one_universal` proves
   `sccLength G = 1` unconditionally in the conclusion.
2. In the proof of Theorem 10 for $n = 4$ (`Singleton_Coalition_15_April_2023.tex:710`), the text
   writes $G \cong C_4$; in fact $G$ has $\delta(G) = 1$ while $\mathrm{CG}(G, \Gamma_1) \cong C_4$.
   The theorem statement itself holds verbatim.
-/

public section

namespace Papers.arxiv_2304_07606

open SimpleGraph

/-! ### 1. Minimum Degree One with a Universal Vertex -/

section MinDegreeOneUniversalChains

variable {V : Type*}

private lemma iso_top_fin_two_of_full [Fintype V] {G : SimpleGraph V} (h2 : Fintype.card V = 2)
    (hfull : ∃ u : V, G.IsUniversal u) : Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  classical
  obtain ⟨u, hu⟩ := hfull
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  rw [top_adj]
  refine ⟨fun hne ↦ ?_, fun hab ↦ e.injective.ne (G.ne_of_adj hab)⟩
  have hab : a ≠ b := fun h ↦ hne (congrArg e h)
  have hor : a = u ∨ b = u := by
    by_contra hnot; push Not at hnot
    have hle := Finset.card_le_univ ({a, b, u} : Finset V)
    have hc3 : ({a, b, u} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hnot.1]), Finset.card_pair hnot.2]
    omega
  rcases hor with rfl | rfl
  · exact hu hab
  · exact (hu hab.symm).symm

private lemma unique_universal_of_minDegree_one [Fintype V] {G : SimpleGraph V}
    (hmd : graphMinDegree G = 1) (h3 : 3 ≤ Fintype.card V) (hfull : ∃ u : V, G.IsUniversal u) :
    ∃! u : V, G.IsUniversal u := by
  obtain ⟨f, hf⟩ := hfull
  have : Nonempty V := ⟨f⟩
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  by_contra hgf
  classical
  have hmin : G.minDegree = 1 := by rw [graphMinDegree_eq] at hmd; exact hmd
  have hge2 : 2 ≤ G.minDegree := by
    refine le_minDegree_of_forall_le_degree G 2 fun v ↦ ?_
    by_cases hvf : v = f
    · rw [hvf, (G.degree_eq_card_sub_one f).mpr hf]; omega
    · by_cases hvg : v = g
      · rw [hvg, (G.degree_eq_card_sub_one g).mpr hg]; omega
      · have hsub : ({f, g} : Finset V) ⊆ G.neighborFinset v := fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hwf | hwg
          · rw [hwf]; exact (G.mem_neighborFinset v f).mpr (hf (Ne.symm hvf)).symm
          · rw [hwg]; exact (G.mem_neighborFinset v g).mpr (hg (Ne.symm hvg)).symm
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair (Ne.symm hgf), G.card_neighborFinset_eq_degree] at hc
  omega

private lemma pendantCompleteGraph_three_iso_pathGraph_three :
    Nonempty (pendantCompleteGraph 3 ≃g pathGraph 3) := by
  refine ⟨{
    toEquiv := Equiv.refl _
    map_rel_iff' := fun {u v} ↦ by fin_cases u <;> fin_cases v <;> decide }⟩

private lemma singletonCoalitionGraph_pendantCompleteGraph_iso {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (singletonCoalitionGraph (pendantCompleteGraph n) ≃g
      ((⊥ : SimpleGraph (Fin 1)) ⊕g starGraph (⟨0, by omega⟩ : Fin (n - 1)))) := by
  let c₀ : Fin (n - 1) := ⟨0, by omega⟩
  let G := pendantCompleteGraph n
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have hv₁_univ : G.IsUniversal v₁ := fun w hne ↦ by
    refine (pendantCompleteGraph_adj_iff n v₁ w).mpr ⟨hne, ?_⟩
    by_cases hw0 : w.1 = 0
    · exact Or.inr (Or.inr ⟨rfl, hw0⟩)
    · exact Or.inl ⟨by simp [v₁], by omega⟩
  have hnu_v₀ : ¬ G.IsUniversal v₀ := fun h ↦ by
    have hadj := h (show v₀ ≠ v₂ by simp [v₀, v₂, Fin.ext_iff])
    simp [G, v₀, v₂] at hadj
  have hnu_ge2 : ∀ u : Fin n, 2 ≤ u.1 → ¬ G.IsUniversal u := fun u hu h ↦ by
    have hadj := h (show u ≠ v₀ by simp [v₀, Fin.ext_iff]; omega)
    simp [G, v₀] at hadj; omega
  let f : Fin n ≃ Fin 1 ⊕ Fin (n - 1) :=
    { toFun := fun k =>
        if k.1 = 1 then .inl 0 else if k.1 = 0 then .inr c₀ else .inr ⟨k.1 - 1, by omega⟩
      invFun := fun
        | .inl _ => v₁
        | .inr i => if i.1 = 0 then v₀ else ⟨i.1 + 1, by omega⟩
      left_inv := fun k ↦ by
        by_cases h1 : k.1 = 1
        · simp [h1, v₁, Fin.ext_iff]
        · by_cases h0 : k.1 = 0
          · simp [h0, c₀, v₀, Fin.ext_iff]
          · have hsub0 : k.1 - 1 ≠ 0 := by omega
            simp [h1, h0, hsub0, Fin.ext_iff]; omega
      right_inv := by
        rintro (a | i)
        · simp [Subsingleton.elim a 0, v₁]
        · by_cases hi : i.1 = 0
          · simp only [hi, ↓reduceIte, v₀]
            exact congrArg Sum.inr (Fin.ext hi.symm)
          · simp [hi] }
  refine ⟨{ toEquiv := f, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  rw [singletonCoalitionGraph_adj_iff]
  by_cases hu1 : u.1 = 1
  · have hu : u = v₁ := Fin.ext hu1
    subst hu
    have hiso := isIsolated_singletonCoalitionGraph_of_isUniversal hv₁_univ v
    have hfl : f v₁ = .inl 0 := by simp [f, v₁]
    rw [hfl]
    refine ⟨fun h ↦ ?_, fun h ↦ (hiso h).elim⟩
    cases h' : f v <;> rw [h'] at h <;> simp at h
  · by_cases hv1 : v.1 = 1
    · have hv : v = v₁ := Fin.ext hv1
      subst hv
      have hiso := isIsolated_singletonCoalitionGraph_of_isUniversal hv₁_univ u
      have hfl : f v₁ = .inl 0 := by simp [f, v₁]
      rw [hfl]
      refine ⟨fun h ↦ ?_, fun h ↦ (hiso h.symm).elim⟩
      cases h' : f u <;> rw [h'] at h <;> simp at h
    · by_cases hu0 : u.1 = 0 <;> by_cases hv0 : v.1 = 0
      · have h1 : u = v₀ := Fin.ext hu0; have h2 : v = v₀ := Fin.ext hv0
        subst h1; subst h2; simp
      · have h1 : u = v₀ := Fin.ext hu0; subst h1
        have hcoal : G.IsCoalition ({v₀} : Set (Fin n)) ({v} : Set (Fin n)) := by
          refine isCoalition_singleton_of_forall' (by simp [v₀, Fin.ext_iff]; omega)
            hnu_v₀ (hnu_ge2 v (by omega)) fun w ↦ ?_
          by_cases hw0 : w.1 = 0
          · exact Or.inl (Fin.ext hw0)
          · by_cases hw1 : w.1 = 1
            · exact Or.inr (Or.inl ((pendantCompleteGraph_adj_iff n v₀ w).mpr
                ⟨by simp [v₀, Fin.ext_iff]; omega, Or.inr (Or.inl ⟨rfl, hw1⟩)⟩))
            · by_cases hwv : w = v
              · exact Or.inr (Or.inr (Or.inl hwv))
              · exact Or.inr (Or.inr (Or.inr ((pendantCompleteGraph_adj_iff n v w).mpr
                  ⟨Ne.symm hwv, Or.inl ⟨by omega, by omega⟩⟩)))
        have hfu : f v₀ = .inr c₀ := by simp [f, v₀]
        have hfv : f v = .inr ⟨v.1 - 1, by omega⟩ := by simp [f, hv1, hv0]
        have hstar : ((⊥ : SimpleGraph (Fin 1)) ⊕g starGraph c₀).Adj (f v₀) (f v) := by
          rw [hfu, hfv]; simp [c₀, starGraph_adj, Fin.ext_iff]; omega
        exact ⟨fun _ ↦ hcoal, fun _ ↦ hstar⟩
      · have h2 : v = v₀ := Fin.ext hv0; subst h2
        have hcoal : G.IsCoalition ({u} : Set (Fin n)) ({v₀} : Set (Fin n)) := by
          refine isCoalition_singleton_of_forall' (by simp [v₀, Fin.ext_iff]; omega)
            (hnu_ge2 u (by omega)) hnu_v₀ fun w ↦ ?_
          by_cases hw0 : w.1 = 0
          · exact Or.inr (Or.inr (Or.inl (Fin.ext hw0)))
          · by_cases hw1 : w.1 = 1
            · exact Or.inr (Or.inr (Or.inr ((pendantCompleteGraph_adj_iff n v₀ w).mpr
                ⟨by simp [v₀, Fin.ext_iff]; omega, Or.inr (Or.inl ⟨rfl, hw1⟩)⟩)))
            · by_cases hwu : w = u
              · exact Or.inl hwu
              · exact Or.inr (Or.inl ((pendantCompleteGraph_adj_iff n u w).mpr
                  ⟨Ne.symm hwu, Or.inl ⟨by omega, by omega⟩⟩))
        have hfu : f u = .inr ⟨u.1 - 1, by omega⟩ := by simp [f, hu1, hu0]
        have hfv : f v₀ = .inr c₀ := by simp [f, v₀]
        have hstar : ((⊥ : SimpleGraph (Fin 1)) ⊕g starGraph c₀).Adj (f u) (f v₀) := by
          rw [hfu, hfv]; simp [c₀, starGraph_adj, Fin.ext_iff]; omega
        exact ⟨fun _ ↦ hcoal, fun _ ↦ hstar⟩
      · have hnc : ¬ G.IsCoalition ({u} : Set (Fin n)) ({v} : Set (Fin n)) :=
          not_isCoalition_singleton_of_witness' (w := v₀) (by simp [v₀, Fin.ext_iff]; omega)
            (by simp [v₀, Fin.ext_iff]; omega)
            (by simp [G, v₀]; omega) (by simp [G, v₀]; omega)
        have hfu : f u = .inr ⟨u.1 - 1, by omega⟩ := by simp [f, hu1, hu0]
        have hfv : f v = .inr ⟨v.1 - 1, by omega⟩ := by simp [f, hv1, hv0]
        have hnstar : ¬ ((⊥ : SimpleGraph (Fin 1)) ⊕g starGraph c₀).Adj (f u) (f v) := by
          rw [hfu, hfv]; simp [c₀, starGraph_adj, Fin.ext_iff]; omega
        exact ⟨fun h ↦ (hnstar h).elim, fun h ↦ (hnc h).elim⟩

/-- **Theorem**: Characterization of the $G$-SC chain and $L_{\mathrm{SCC}}(G)$
for SP-graphs $G$ of order $n$ with $\delta(G) = 1$ containing at least one full vertex. Note that
for $n > 3$, `sccLength G = 1` is proved unconditionally in the conclusion. -/
theorem scChain_minDegree_one_universal [Fintype V] {G : SimpleGraph V}
    (hsp : IsSingletonPartitionGraph G) (hmd : graphMinDegree G = 1)
    (hfull : ∃ u : V, G.IsUniversal u) :
    (Fintype.card V = 2 →
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) ∧ sccLength G = ⊤ ∧
        HasInfiniteAltSCChain G (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2))) ∧
    (∀ hgt : 3 < Fintype.card V,
      sccLength G = 1 ∧
        HasMaxSCChain1 G
          ((⊥ : SimpleGraph (Fin 1)) ⊕g
            starGraph (⟨0, by omega⟩ : Fin (Fintype.card V - 1)))) ∧
    (Fintype.card V = 3 →
      Nonempty (G ≃g pathGraph 3) ∧ sccLength G = ⊤ ∧
        HasInfiniteAltSCChain G (pathGraph 3)
          ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))) := by
  refine ⟨fun h2 ↦ ?_, fun hgt ↦ ?_, fun h3 ↦ ?_⟩
  · obtain ⟨e⟩ := iso_top_fin_two_of_full h2 hfull
    obtain ⟨e10⟩ := singletonCoalitionGraph_top_fin_two_iso
    obtain ⟨e01⟩ := singletonCoalitionGraph_bot_fin_two_iso
    have hch := hasInfiniteAltSCChain_of_period_two e isSingletonPartitionGraph_top_fin_two
      isSingletonPartitionGraph_bot_fin_two e10 e01
    exact ⟨⟨e⟩, hch.sccLength_eq_top ⟨fun f ↦ isEmpty_bot_fin_two_iso_top.false f.symm⟩, hch⟩
  · have huni := unique_universal_of_minDegree_one hmd (by omega) hfull
    obtain ⟨e⟩ := (isSingletonPartitionGraph_iff_of_minDegree_one_unique_universal G
      (by omega) hmd huni).mp hsp
    obtain ⟨es⟩ := singletonCoalitionGraph_pendantCompleteGraph_iso (by omega : 4 ≤ Fintype.card V)
    have hch := hasMaxSCChain1_of_iso hsp ((singletonCoalitionGraphIso e).trans es)
      (not_isSingletonPartitionGraph_bot_sum_star (by omega))
    exact ⟨hch.sccLength_eq, hch⟩
  · have huni := unique_universal_of_minDegree_one hmd (by omega) hfull
    obtain ⟨e'⟩ := (isSingletonPartitionGraph_iff_of_minDegree_one_unique_universal G
      (by omega) hmd huni).mp hsp
    have eCast : pendantCompleteGraph (Fintype.card V) ≃g pendantCompleteGraph 3 :=
      ⟨finCongr h3, by intro u v; simp [pendantCompleteGraph_adj_iff, Fin.ext_iff]⟩
    obtain ⟨ep⟩ := pendantCompleteGraph_three_iso_pathGraph_three
    let e := (e'.trans eCast).trans ep
    obtain ⟨e01⟩ := singletonCoalitionGraph_pathGraph_three_iso_bot_sum_top
    obtain ⟨e10⟩ := singletonCoalitionGraph_bot_one_sum_top_two_iso_pathGraph_three
    have hch := hasInfiniteAltSCChain_of_period_two e isSingletonPartitionGraph_pathGraph_three
      isSingletonPartitionGraph_bot_one_sum_top_two e01 e10
    exact ⟨⟨e⟩, hch.sccLength_eq_top ⟨fun f ↦
      isEmpty_bot_one_sum_top_two_iso_pathGraph_three.false f.symm⟩, hch⟩

end MinDegreeOneUniversalChains

/-! ### 2. Minimum Degree One with No Universal Vertex -/

section MinDegreeOneNoUniversalChains

variable {V : Type*}

private lemma connected_of_isInH1 {H : SimpleGraph V} (hH : IsInH1 H) : H.Connected := by
  rw [isInH1_def] at hH
  rcases hH with ⟨x₁, y₁, w₁, P₁, Q₁, _, _, _, _, _, _, huniv, _, _, _, hy, hx⟩
  have : Nonempty V := ⟨y₁⟩
  have hr_y : ∀ v : V, H.Reachable y₁ v := fun v ↦ by
    have hv : v ∈ ({x₁, y₁, w₁} ∪ P₁ ∪ Q₁ : Set V) := huniv ▸ Set.mem_univ v
    rcases hv with ((hxyw | hp) | hq)
    · rcases hxyw with hvx | hvy | hvw
      · rw [hvx]
        exact (hy w₁ (Or.inl (Or.inr rfl))).reachable.trans
          ((hx w₁ (Or.inl (Or.inr rfl))).mpr (Or.inr rfl)).symm.reachable
      · rw [hvy]
      · rw [hvw]; exact (hy w₁ (Or.inl (Or.inr rfl))).reachable
    · exact (hy v (Or.inl (Or.inl hp))).reachable
    · exact (hy v (Or.inr hq)).reachable
  exact ⟨fun u v ↦ (hr_y u).symm.trans (hr_y v)⟩

private lemma isInH1_four_le_card [Fintype V] {H : SimpleGraph V} (hH : IsInH1 H) :
    4 ≤ Fintype.card V := by
  classical
  rw [isInH1_def] at hH
  rcases hH with ⟨x₁, y₁, w₁, P₁, Q₁, hxy, hxw, hyw, _, hdP, hdQ, _, ⟨u, hu⟩, _⟩
  have hux : u ≠ x₁ := fun h ↦ hu.elim (fun hp ↦ Set.disjoint_left.mp hdP (by simp) (h ▸ hp))
    (fun hq ↦ Set.disjoint_left.mp hdQ (by simp) (h ▸ hq))
  have huy : u ≠ y₁ := fun h ↦ hu.elim (fun hp ↦ Set.disjoint_left.mp hdP (by simp) (h ▸ hp))
    (fun hq ↦ Set.disjoint_left.mp hdQ (by simp) (h ▸ hq))
  have huw : u ≠ w₁ := fun h ↦ hu.elim (fun hp ↦ Set.disjoint_left.mp hdP (by simp) (h ▸ hp))
    (fun hq ↦ Set.disjoint_left.mp hdQ (by simp) (h ▸ hq))
  have hc : ({x₁, y₁, w₁, u} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxw, hux.symm]),
      Finset.card_insert_of_notMem (by simp [hyw, huy.symm]), Finset.card_pair huw.symm]
  exact hc ▸ Finset.card_le_univ _

private lemma unique_deg_one_of_connected_isInF1 [Fintype V] {H : SimpleGraph V}
    (hF1 : IsInF1 H) (hconn : H.Connected) (h5 : 5 ≤ Fintype.card V) :
    ∀ [DecidableRel H.Adj], ∃ x₀ : V, ∀ v : V, H.degree v = 1 → v = x₀ := by
  classical
  intro inst
  rw [isInF1_def] at hF1
  rcases hF1 with ⟨x, y, w, P, Q, hxy, hxw, hyw, _, hdP, hdQ, huniv, _, hQ2, hNx, hNw, hP, hyQ, _⟩
  refine ⟨x, fun v hv1 ↦ ?_⟩
  have hnot_xyw : ∀ u ∈ P ∪ Q, u ≠ x ∧ u ≠ y ∧ u ≠ w := fun u hu ↦ by
    have hm : u ∉ ({x, y, w} : Set V) := fun h ↦ hu.elim
      (fun hp ↦ Set.disjoint_left.mp hdP h hp) (fun hq ↦ Set.disjoint_left.mp hdQ h hq)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
  have hPQ_card : 2 ≤ (P ∪ Q).ncard := by
    by_contra hlt
    have h1 : (P ∪ Q).ncard ≤ 1 := by omega
    have hcov : (Finset.univ : Finset V) ⊆ {x, y, w} ∪ (P ∪ Q).toFinset := fun a _ ↦ by
      have hm : a ∈ ({x, y, w} ∪ P ∪ Q : Set V) := huniv ▸ Set.mem_univ a
      rcases hm with ((hxyw | hp) | hq)
      · rcases hxyw with hax | hay | haw <;> [rw [hax]; rw [hay]; rw [haw]] <;> simp
      · simp [hp]
      · simp [hq]
    have hc := Finset.card_le_card hcov
    have hc1 : ({x, y, w} ∪ (P ∪ Q).toFinset : Finset V).card ≤
        ({x, y, w} : Finset V).card + (P ∪ Q).toFinset.card := Finset.card_union_le _ _
    have hc2 : ({x, y, w} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    rw [Finset.card_univ] at hc
    rw [← Set.ncard_eq_toFinset_card' (P ∪ Q)] at hc1
    omega
  have hxy_adj : H.Adj x y := by
    have : y ∈ H.neighborSet x := by rw [hNx]; rfl
    exact this
  have hdeg_ge2 : ∀ u : V, u ≠ x → 2 ≤ H.degree u := fun u hux ↦ by
    have hu : u ∈ ({x, y, w} ∪ P ∪ Q : Set V) := huniv ▸ Set.mem_univ u
    rcases hu with ((hxyw | hp) | hq)
    · rcases hxyw with hux' | huy' | huw'
      · exact absurd hux' hux
      · rw [huy']
        by_cases hQe : Q.Nonempty
        · obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := hQ2 hQe
          have hsub : ({x, q₁, q₂} : Finset V) ⊆ H.neighborFinset y := fun t ht ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [mem_neighborFinset]
            rcases ht with htx | ht1 | ht2
            · rw [htx]; exact hxy_adj.symm
            · rw [ht1]; exact hyQ q₁ hq₁
            · rw [ht2]; exact hyQ q₂ hq₂
          have hc := Finset.card_le_card hsub
          have hq1x := (hnot_xyw q₁ (Or.inr hq₁)).1
          have hq2x := (hnot_xyw q₂ (Or.inr hq₂)).1
          rw [Finset.card_insert_of_notMem (by simp [hq1x.symm, hq2x.symm]), Finset.card_pair hne,
            H.card_neighborFinset_eq_degree] at hc
          omega
        · rw [Set.not_nonempty_iff_eq_empty] at hQe
          have hex_p : ∃ p ∈ P, H.Adj y p := by
            by_contra hall; push Not at hall
            obtain ⟨walk⟩ := hconn.preconnected x w
            have hno_exit : ∀ a : V, (a = x ∨ a = y) → ∀ b, H.Adj a b → (b = x ∨ b = y) :=
              fun a ha b hab ↦ by
              rcases ha with hax | hay
              · rw [hax] at hab; have hm : b ∈ H.neighborSet x := hab; rw [hNx] at hm
                exact Or.inr hm
              · rw [hay] at hab
                have hb : b ∈ ({x, y, w} ∪ P ∪ Q : Set V) := huniv ▸ Set.mem_univ b
                rcases hb with ((hb' | hp) | hq)
                · rcases hb' with hbx | hby | hbw
                  · exact Or.inl hbx
                  · rw [hby] at hab; exact absurd hab (H.loopless.irrefl y)
                  · rw [hbw] at hab; exfalso
                    have hwm : y ∈ H.neighborSet w := hab.symm
                    rw [hNw] at hwm
                    exact hwm.elim
                      (fun hp ↦ Set.disjoint_left.mp hdP (by simp) hp)
                      (fun hq ↦ Set.disjoint_left.mp hdQ (by simp) hq)
                · exact (hall b hp hab).elim
                · rw [hQe] at hq; exact hq.elim
            have hstay : ∀ {a b : V} (p : H.Walk a b), (a = x ∨ a = y) → (b = x ∨ b = y) := by
              intro a b p ha
              induction p with
              | nil => exact ha
              | @cons a c b hadj _ ih => exact ih (hno_exit a ha c hadj)
            rcases hstay walk (Or.inl rfl) with hwx | hwy
            · exact hxw hwx.symm
            · exact hyw hwy.symm
          obtain ⟨p, hp, hyp⟩ := hex_p
          have hpx := (hnot_xyw p (Or.inl hp)).1
          have hsub : ({x, p} : Finset V) ⊆ H.neighborFinset y := fun t ht ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [mem_neighborFinset]
            rcases ht with htx | htp
            · rw [htx]; exact hxy_adj.symm
            · rw [htp]; exact hyp
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hpx.symm, H.card_neighborFinset_eq_degree] at hc
          exact hc
      · rw [huw']
        have hsub : (P ∪ Q).toFinset ⊆ H.neighborFinset w := fun t ht ↦ by
          rw [Set.mem_toFinset] at ht; rw [mem_neighborFinset, ← mem_neighborSet, hNw]; exact ht
        have hc := Finset.card_le_card hsub
        rw [← Set.ncard_eq_toFinset_card' (P ∪ Q), H.card_neighborFinset_eq_degree] at hc
        omega
    · have hsub : insert w ((P ∪ Q).toFinset.erase u) ⊆ H.neighborFinset u := fun t ht ↦ by
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp ht with htw | ht'
        · rw [htw]; exact (show u ∈ H.neighborSet w by rw [hNw]; exact Or.inl hp).symm
        · rw [Finset.mem_erase, Set.mem_toFinset] at ht'
          exact hP u hp t ht'.2 ht'.1
      have hw_not : w ∉ (P ∪ Q).toFinset.erase u := fun h ↦
        (hnot_xyw w (by simpa using (Finset.mem_erase.mp h).2)).2.2 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hw_not,
        Finset.card_erase_of_mem (Set.mem_toFinset.mpr (Or.inl hp)),
        ← Set.ncard_eq_toFinset_card' (P ∪ Q), H.card_neighborFinset_eq_degree] at hc
      omega
    · have hqu_w : H.Adj u w := (show u ∈ H.neighborSet w by rw [hNw]; exact Or.inr hq).symm
      have hqu_y : H.Adj u y := (hyQ u hq).symm
      have hsub : ({w, y} : Finset V) ⊆ H.neighborFinset u := fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [mem_neighborFinset]
        rcases ht with htw | hty <;> [rw [htw]; rw [hty]] <;> [exact hqu_w; exact hqu_y]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hyw.symm, H.card_neighborFinset_eq_degree] at hc
      exact hc
  by_contra hvx; have := hdeg_ge2 v hvx; omega

private lemma isInH1_completeBipartite_two {H : SimpleGraph V} [Fintype V]
    (hH : IsInH1 H) (hsp : IsSingletonPartitionGraph H) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2))) := by
  classical
  have h4 := isInH1_four_le_card hH
  obtain ⟨x₁, y₁, w₁, P₁, Q₁, hxy, hxw, hyw, _, hdP, hdQ, huniv, _, hQ2, hbip, hy, hx,
    _, _, _, _, hdegs, hmd1, _⟩ := hH.exists_degree_summary
  have hQe : Q₁ = ∅ := by
    by_contra hQne
    have hQe' : Q₁.Nonempty := Set.nonempty_iff_ne_empty.mpr hQne
    obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := hQ2 hQe'
    have hF1 : IsInF1 H := (isSingletonPartitionGraph_iff_isInF1 H (hmd1 hQe')
      hH.not_isUniversal).mp hsp
    have h5 : 5 ≤ Fintype.card V := by
      have hq1_not : q₁ ≠ x₁ ∧ q₁ ≠ y₁ ∧ q₁ ≠ w₁ := by
        have hm : q₁ ∉ ({x₁, y₁, w₁} : Set V) := fun h ↦ Set.disjoint_left.mp hdQ h hq₁
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
      have hq2_not : q₂ ≠ x₁ ∧ q₂ ≠ y₁ ∧ q₂ ≠ w₁ := by
        have hm : q₂ ∉ ({x₁, y₁, w₁} : Set V) := fun h ↦ Set.disjoint_left.mp hdQ h hq₂
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm; exact hm
      have hc : ({x₁, y₁, w₁, q₁, q₂} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxw, hq1_not.1.symm, hq2_not.1.symm]),
          Finset.card_insert_of_notMem (by simp [hyw, hq1_not.2.1.symm, hq2_not.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hq1_not.2.2.symm, hq2_not.2.2.symm]),
          Finset.card_pair hq12]
      exact hc ▸ Finset.card_le_univ _
    obtain ⟨x₀, hx₀⟩ := unique_deg_one_of_connected_isInF1 hF1 (connected_of_isInH1 hH) h5
    obtain ⟨_, _, _, hdq⟩ := hdegs
    exact hq12 ((hx₀ q₁ (hdq q₁ hq₁)).trans (hx₀ q₂ (hdq q₂ hq₂)).symm)
  let B := Finset.univ \ ({x₁, y₁} : Finset V)
  have hBcard : B.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hxy]
  let eB : B ≃ Fin (Fintype.card V - 2) := Fintype.equivFinOfCardEq (by simp [hBcard])
  let fwd : Fin 2 ⊕ Fin (Fintype.card V - 2) → V
    | .inl i => if i = 0 then x₁ else y₁
    | .inr j => (eB.symm j).1
  let bwd : V → Fin 2 ⊕ Fin (Fintype.card V - 2) := fun v ↦
    if hvx : v = x₁ then .inl 0 else if hvy : v = y₁ then .inl 1
    else .inr (eB ⟨v, by simp [B, hvx, hvy]⟩)
  have hmemB : ∀ {v : V}, v ≠ x₁ → v ≠ y₁ → v ∈ P₁ ∪ {w₁} := fun {v} hvx hvy ↦ by
    have hm : v ∈ ({x₁, y₁, w₁} ∪ P₁ ∪ Q₁ : Set V) := huniv ▸ Set.mem_univ v
    rcases hm with ((hxyw | hp) | hq)
    · rcases hxyw with rfl | rfl | rfl
      · exact absurd rfl hvx
      · exact absurd rfl hvy
      · exact Or.inr rfl
    · exact Or.inl hp
    · rw [hQe] at hq; exact hq.elim
  refine ⟨RelIso.symm {
    toFun := fwd, invFun := bwd
    left_inv := fun w ↦ by
      rcases w with i | j
      · fin_cases i <;> simp [fwd, bwd, hxy.symm]
      · have hm : (eB.symm j).1 ∈ B := (eB.symm j).2
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, not_or, true_and] at hm
        simp [fwd, bwd, hm.1, hm.2]
    right_inv := fun v ↦ by
      simp only [bwd]; split_ifs with h1 h2 <;> [exact h1.symm; exact h2.symm; simp [fwd]]
    map_rel_iff' := fun {u v} ↦ by
      rcases u with i | j <;> rcases v with i' | j'
      · fin_cases i <;> fin_cases i'
        · exact ⟨fun h ↦ (H.loopless.irrefl x₁ h).elim, fun h ↦ by simp at h⟩
        · refine ⟨fun hadj ↦ ?_, fun h ↦ by simp at h⟩
          exact (Set.disjoint_left.mp hbip.disjoint (Or.inr rfl)
            (hbip.mem_of_mem_adj (Or.inl rfl) hadj)).elim
        · refine ⟨fun hadj ↦ ?_, fun h ↦ by simp at h⟩
          exact (Set.disjoint_left.mp hbip.disjoint (Or.inl rfl)
            (hbip.mem_of_mem_adj (Or.inr rfl) hadj)).elim
        · exact ⟨fun h ↦ (H.loopless.irrefl y₁ h).elim, fun h ↦ by simp at h⟩
      · have hm := (eB.symm j').2
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, not_or, true_and] at hm
        have hB' := hmemB hm.1 hm.2
        fin_cases i
        · exact ⟨fun _ ↦ by simp, fun _ ↦ (hx _ (Or.inl hB')).mpr hB'⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ hy _ (Or.inl hB')⟩
      · have hm := (eB.symm j).2
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, not_or, true_and] at hm
        have hB' := hmemB hm.1 hm.2
        fin_cases i'
        · exact ⟨fun _ ↦ by simp, fun _ ↦ ((hx _ (Or.inl hB')).mpr hB').symm⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ (hy _ (Or.inl hB')).symm⟩
      · have hm := (eB.symm j).2; have hm' := (eB.symm j').2
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, not_or, true_and] at hm hm'
        have h1 := hmemB hm.1 hm.2; have h2 := hmemB hm'.1 hm'.2
        refine ⟨fun hadj ↦ ?_, fun h ↦ by simp at h⟩
        exact (Set.disjoint_left.mp hbip.disjoint
          (hbip.mem_of_mem_adj' (Or.inl h1)
            (show H.Adj (eB.symm j).1 (eB.symm j').1 from hadj).symm)
          (Or.inl h2)).elim }⟩

private lemma singletonCoalitionGraph_completeBipartite_two_iso {n : ℕ} (hn : 5 ≤ n) :
    Nonempty (singletonCoalitionGraph (completeBipartiteGraph (Fin 2) (Fin (n - 2))) ≃g
      ((⊥ : SimpleGraph (Fin 1)).join (starGraph (⟨0, by omega⟩ : Fin (n - 1))))) := by
  let c₀ : Fin (n - 1) := ⟨0, by omega⟩
  let G := completeBipartiteGraph (Fin 2) (Fin (n - 2))
  have hnu : ∀ v : Fin 2 ⊕ Fin (n - 2), ¬ G.IsUniversal v := by
    intro v hv
    rcases v with i | j
    · fin_cases i
      · have hadj := hv (show (.inl 0 : Fin 2 ⊕ Fin (n - 2)) ≠ .inl 1 by simp)
        simp [G] at hadj
      · have hadj := hv (show (.inl 1 : Fin 2 ⊕ Fin (n - 2)) ≠ .inl 0 by simp)
        simp [G] at hadj
    · let j' : Fin (n - 2) := if j.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne : (Sum.inr j : Fin 2 ⊕ Fin (n - 2)) ≠ .inr j' := by
        dsimp [j']; split_ifs <;> simp [Fin.ext_iff] <;> omega
      have hadj := hv hne; simp [G] at hadj
  let f : Fin 2 ⊕ Fin (n - 2) ≃ Fin 1 ⊕ Fin (n - 1) :=
    { toFun := fun
        | .inl 0 => .inl 0
        | .inl 1 => .inr c₀
        | .inr j => .inr ⟨j.1 + 1, by omega⟩
      invFun := fun
        | .inl _ => .inl 0
        | .inr k => if hk : k.1 = 0 then .inl 1 else .inr ⟨k.1 - 1, by omega⟩
      left_inv := by
        rintro (i | j)
        · fin_cases i <;> rfl
        · simp
      right_inv := by
        rintro (a | k)
        · simp [Subsingleton.elim a 0]
        · by_cases hk : k.1 = 0
          · simp only [hk]; exact congrArg Sum.inr (Fin.ext hk.symm)
          · simp [hk, Fin.ext_iff]; omega }
  refine ⟨{ toEquiv := f, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  rw [singletonCoalitionGraph_adj_iff]
  rcases u with i | j <;> rcases v with i' | j'
  · fin_cases i <;> fin_cases i'
    · simp [f]
    · have hc : G.IsCoalition ({.inl 0} : Set _) ({.inl 1} : Set _) := by
        refine isCoalition_singleton_of_forall' (by simp) (hnu _) (hnu _) fun w ↦ ?_
        rcases w with a | b
        · fin_cases a <;> [exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl))]
        · exact Or.inr (Or.inl (by simp [G]))
      exact ⟨fun _ ↦ hc, fun _ ↦ by simp [f, join_adj_inl_inr]⟩
    · have hc : G.IsCoalition ({.inl 1} : Set _) ({.inl 0} : Set _) := by
        refine isCoalition_singleton_of_forall' (by simp) (hnu _) (hnu _) fun w ↦ ?_
        rcases w with a | b
        · fin_cases a <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl]
        · exact Or.inr (Or.inl (by simp [G]))
      exact ⟨fun _ ↦ hc, fun _ ↦ by simp [f, join_adj_inr_inl]⟩
    · simp [f]
  · have hc : G.IsCoalition ({.inl i} : Set _) ({.inr j'} : Set _) := by
      refine isCoalition_singleton_of_forall' (by simp) (hnu _) (hnu _) fun w ↦ ?_
      rcases w with a | b
      · exact Or.inr (Or.inr (Or.inr (by simp [G])))
      · exact Or.inr (Or.inl (by simp [G]))
    fin_cases i
    · exact ⟨fun _ ↦ hc, fun _ ↦ by simp [f, join_adj_inl_inr]⟩
    · exact ⟨fun _ ↦ hc, fun _ ↦ by simp [f, c₀, join_adj_inr, starGraph_adj, Fin.ext_iff]⟩
  · have hc : G.IsCoalition ({.inr j} : Set _) ({.inl i'} : Set _) := by
      refine isCoalition_singleton_of_forall' (by simp) (hnu _) (hnu _) fun w ↦ ?_
      rcases w with a | b
      · exact Or.inr (Or.inl (by simp [G]))
      · exact Or.inr (Or.inr (Or.inr (by simp [G])))
    fin_cases i'
    · exact ⟨fun _ ↦ hc, fun _ ↦ by simp [f, join_adj_inr_inl]⟩
    · exact ⟨fun _ ↦ hc, fun _ ↦ by simp [f, c₀, join_adj_inr, starGraph_adj, Fin.ext_iff]⟩
  · let k : Fin (n - 2) :=
      if j.1 = 0 then (if j'.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
      else if j'.1 = 0 then (if j.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩)
      else ⟨0, by omega⟩
    have hkj : k ≠ j := by dsimp [k]; split_ifs <;> simp [Fin.ext_iff] <;> omega
    have hkj' : k ≠ j' := by dsimp [k]; split_ifs <;> simp [Fin.ext_iff] <;> omega
    have hnc : ¬ G.IsCoalition ({.inr j} : Set _) ({.inr j'} : Set _) :=
      not_isCoalition_singleton_of_witness' (w := .inr k)
        (fun h ↦ hkj (Sum.inr.inj h)) (fun h ↦ hkj' (Sum.inr.inj h))
        (by simp [G]) (by simp [G])
    have hnadj : ¬ ((⊥ : SimpleGraph (Fin 1)).join (starGraph c₀)).Adj
        (f (.inr j)) (f (.inr j')) := by
      simp [f, c₀, join_adj_inr, starGraph_adj, Fin.ext_iff]
    exact ⟨fun h ↦ (hnadj h).elim, fun h ↦ (hnc h).elim⟩

private lemma completeBipartite_two_two_iso_cycleGraph_four :
    Nonempty (completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4) := by
  refine ⟨{
    toFun := fun | .inl 0 => 0 | .inl 1 => 2 | .inr 0 => 1 | .inr 1 => 3
    invFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
    left_inv := by rintro (a | i) <;> [fin_cases a; fin_cases i] <;> rfl
    right_inv := fun k ↦ by fin_cases k <;> rfl
    map_rel_iff' := fun {u v} ↦ by
      rcases u with a | i <;> rcases v with b | j
      · fin_cases a <;> fin_cases b <;>
          exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by simp at h⟩
      · fin_cases a <;> fin_cases j <;> exact ⟨fun _ ↦ by simp, fun _ ↦ by decide⟩
      · fin_cases i <;> fin_cases b <;> exact ⟨fun _ ↦ by simp, fun _ ↦ by decide⟩
      · fin_cases i <;> fin_cases j <;>
          exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by simp at h⟩ }⟩

/-- **Theorem**: Characterization of the $G$-SC chain for SP-graphs $G$ of order
$n$ with $\delta(G) = 1$ and no full vertex. -/
theorem scChain_minDegree_one_no_universal [Fintype V] {G : SimpleGraph V}
    (hsp : IsSingletonPartitionGraph G) (hmd : graphMinDegree G = 1)
    (hnu : ∀ u : V, ¬ G.IsUniversal u) :
    (∃ H₁ : SimpleGraph V, IsInH1 H₁ ∧ HasMaxSCChain1 G H₁) ∨
    HasMaxSCChain3 G (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) (⊥ : SimpleGraph (Fin 4)) ∨
    (∃ h5 : 5 ≤ Fintype.card V,
      HasMaxSCChain2 G (completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2)))
        ((⊥ : SimpleGraph (Fin 1)).join
          (starGraph (⟨0, by omega⟩ : Fin (Fintype.card V - 1))))) := by
  have hF1 : IsInF1 G := (isSingletonPartitionGraph_iff_isInF1 G hmd hnu).mp hsp
  let H₁ := singletonCoalitionGraph G
  have hH1 : IsInH1 H₁ := isInH1_singletonCoalitionGraph_of_isInF1 hF1
  by_cases hsp1 : IsSingletonPartitionGraph H₁
  · right
    have h4 := isInH1_four_le_card hH1
    obtain ⟨e1⟩ := isInH1_completeBipartite_two hH1 hsp1
    by_cases hn4 : Fintype.card V = 4
    · left
      have eCast : completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2)) ≃g
          completeBipartiteGraph (Fin 2) (Fin 2) :=
        ⟨Equiv.sumCongr (Equiv.refl _) (finCongr (by omega)), by
          rintro (a | i) (b | j) <;> simp⟩
      obtain ⟨eC4⟩ := completeBipartite_two_two_iso_cycleGraph_four
      obtain ⟨e2⟩ := singletonCoalitionGraph_cycleGraph_four_iso
      obtain ⟨e3⟩ := singletonCoalitionGraph_top_fin_four_iso
      exact hasMaxSCChain3_of_iso hsp isSingletonPartitionGraph_cycleGraph_four
        isSingletonPartitionGraph_top_fin_four ((e1.trans eCast).trans eC4) e2 e3
        not_isSingletonPartitionGraph_bot_fin_four
    · right
      have h5 : 5 ≤ Fintype.card V := by omega
      obtain ⟨e2⟩ := singletonCoalitionGraph_completeBipartite_two_iso h5
      have hsp_kb : IsSingletonPartitionGraph
          (completeBipartiteGraph (Fin 2) (Fin (Fintype.card V - 2))) :=
        (isSingletonPartitionGraph_iff_of_iso e1).mp hsp1
      exact ⟨h5, hasMaxSCChain2_of_iso hsp hsp_kb e1 e2
        (not_isSingletonPartitionGraph_join_bot_star h5)⟩
  · left; exact ⟨H₁, hH1, hasMaxSCChain1_of_iso hsp Iso.refl hsp1⟩

end MinDegreeOneNoUniversalChains

end Papers.arxiv_2304_07606
