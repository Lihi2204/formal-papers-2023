module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.CycleArcs
public import Papers.arxiv_2312_09999.KuratowskiSwitch

/-!
# Cycle Bridge and Odd-Cycle Configuration Lemmas

Formalizes the six bridge and odd-cycle configuration lemmas from Section 2 of Győri–Li–Salia–
Tompkins–Varga–Zhu showing that each configuration forces a $(0 \bmod 4)$-cycle (`HasCycleDivFour`):

* Lemma 3: `leBridge_even_span`, `leBridge_adjustable_even_span`,
  `leBridge_crossed`, `leBridge_adjustable_crossed`, `leBridge_three_disjoint`.
* Lemma 4 (`\label{LeBridgeCrossed}`, Figure 1): `leBridgeCrossed`.
* Lemma 5 (`\label{LeBridgeAdjustablePath}`, Figure 2): `leBridgeAdjustablePath`.
* Lemma 6: `leTwoCycleBridge_disjoint`, `leTwoCycleBridge_one_vertex`,
  `leTwoCycleBridge_three_paths`.
* Lemma 7 (`\label{LeThreeCycleBridge}`, Figure 3): `leThreeCycleBridge`.
* Lemma 8 (`\label{LeThreeCyclePath}`, Figure 4): `leThreeCyclePath`.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), `\label{LeBridge}` (lines 192–209):
  `leBridge_even_span`, `leBridge_adjustable_even_span`, `leBridge_crossed`,
  `leBridge_adjustable_crossed`, `leBridge_three_disjoint`.
* `arXiv:2312.09999v1` (`main.tex`), `\label{LeBridgeCrossed}` (lines 211–232, Figure 1):
  `leBridgeCrossed`.
* `arXiv:2312.09999v1` (`main.tex`), `\label{LeBridgeAdjustablePath}` (lines 234–254, Figure 2):
  `leBridgeAdjustablePath`.
* `arXiv:2312.09999v1` (`main.tex`), `\label{LeTwoCycleBrige}` (lines 256–271):
  `leTwoCycleBridge_disjoint`, `leTwoCycleBridge_one_vertex`, `leTwoCycleBridge_three_paths`.
* `arXiv:2312.09999v1` (`main.tex`), `\label{LeThreeCycleBridge}` (lines 273–291, Figure 3):
  `leThreeCycleBridge`.
* `arXiv:2312.09999v1` (`main.tex`), `\label{LeThreeCyclePath}` (lines 293–311, Figure 4):
  `leThreeCyclePath`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Lemma 3: Even Bridges on an Even Cycle -/

section LeBridge
variable {V : Type*}

/-- **Lemma 3(1):** An even bridge of even span on an even cycle produces a
cycle of length divisible by $4$ via $\varTheta^e$. -/
theorem leBridge_even_span {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {x₁ y₁ : V} {p₁ : G.Walk x₁ y₁}
    (hp₁ : IsCycleBridge G L p₁) (he₁ : Even p₁.length)
    {i₁ j₁ : ℕ} (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length)
    (hx₁ : L[i₁]'hi₁ = x₁) (hy₁ : L[j₁]'hj₁ = y₁) (hspan : Even (cycleSpan L i₁ j₁)) :
    HasCycleDivFour G := by
  subst hx₁ hy₁
  have hij : i₁ ≠ j₁ := fun h ↦ hp₁.2.2.2.2.1 (by subst h; rfl)
  let a₁ := cycleArc G hL i₁ j₁ hi₁ hj₁
  let a₂ := (cycleArc G hL j₁ i₁ hj₁ hi₁).reverse
  have he_a₁ : Even a₁.length :=
    (even_cycleArc_length_iff_even_cycleSpan hL hLeven hi₁ hj₁).mpr hspan
  have he_a₂ : Even a₂.length := by
    have hsum := cycleArc_length_add_symm G hL hi₁ hj₁ hij
    rw [Nat.even_iff] at hLeven he_a₁ ⊢
    simp only [a₂, Walk.length_reverse]; simp only [a₁] at he_a₁; omega
  refine hasCycleDivFour_of_thetaEven hp₁.2.2.2.2.1 (cycleArc_isPath G hL i₁ j₁ hi₁ hj₁)
    (cycleArc_isPath G hL j₁ i₁ hj₁ hi₁).reverse hp₁.1 he_a₁ he_a₂ he₁
    (fun z hz1 hz2 ↦ cycleArc_internallyDisjoint G hL hi₁ hj₁ hij hz1 hz2)
    (fun z hz2 hzp ↦ hp₁.2.2.2.2.2.2 z hzp
      (cycleArc_mem_list G hL hj₁ hi₁ (by simpa [a₂, Walk.support_reverse] using hz2)))
    (fun z hz1 hzp ↦ hp₁.2.2.2.2.2.2 z hzp (cycleArc_mem_list G hL hi₁ hj₁ hz1))

/-- **Lemma 3(1) for adjustable bridges:** An adjustable bridge of even span on an even cycle
produces a cycle of length divisible by $4$. -/
theorem leBridge_adjustable_even_span {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {x₁ y₁ : V} {S : Set V} (hR : IsAdjustableBridge G L x₁ y₁ S)
    {i₁ j₁ : ℕ} (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length)
    (hx₁ : L[i₁]'hi₁ = x₁) (hy₁ : L[j₁]'hj₁ = y₁) (hspan : Even (cycleSpan L i₁ j₁)) :
    HasCycleDivFour G := by
  obtain ⟨pe, _, hpe, _, he, _, _, _⟩ := hR.exists_even_and_odd_bridge
  exact leBridge_even_span hL hLeven hpe he hi₁ hj₁ hx₁ hy₁ hspan

private lemma leBridge_crossed_h4Even {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {i₁ i₂ j₁ j₂ : ℕ} (hord : CyclicOrder4 L.length i₁ i₂ j₁ j₂)
    {p₁ : G.Walk (L[i₁]'hord.1) (L[j₁]'hord.2.2.1)}
    {p₂ : G.Walk (L[i₂]'hord.2.1) (L[j₂]'hord.2.2.2.1)}
    (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂)
    (hdisj : ∀ z ∈ p₁.support, z ∉ p₂.support) (he₁ : Even p₁.length) (he₂ : Even p₂.length)
    (he01 : Even (cycleArc G hL i₁ i₂ hord.1 hord.2.1).length)
    (he23 : Even (cycleArc G hL j₁ j₂ hord.2.2.1 hord.2.2.2.1).length) :
    HasCycleDivFour G := by
  have ⟨h12, h13, h14, h23, h24, h34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  let f : Fin 4 → V | 0 => L[i₁]'h1 | 1 => L[i₂]'h2 | 2 => L[j₂]'h4 | 3 => L[j₁]'h3
  have hf : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab <;>
      first | rfl | exact absurd (hL.getElem_inj _ _ hab) (by assumption)
            | exact absurd (hL.getElem_inj _ _ hab).symm (by assumption)
  let P := mkK4Walk (f := f) (cycleArc G hL i₁ i₂ h1 h2) (cycleArc G hL j₂ i₁ h4 h1).reverse
    p₁ p₂ (cycleArc G hL i₂ j₁ h2 h3) (cycleArc G hL j₁ j₂ h3 h4).reverse
  have hpath := mkK4Walk_isPath (f := f) (cycleArc_isPath G hL i₁ i₂ h1 h2)
    (cycleArc_isPath G hL j₂ i₁ h4 h1).reverse hp₁.1 hp₂.1
    (cycleArc_isPath G hL i₂ j₁ h2 h3) (cycleArc_isPath G hL j₁ j₂ h3 h4).reverse
  have hno01 := hord.not_mem_arc_endpoints hL; have hno12 := hord.rotate.not_mem_arc_endpoints hL
  have hno23 := hord.rotate.rotate.not_mem_arc_endpoints hL
  have hno30 := hord.rotate.rotate.rotate.not_mem_arc_endpoints hL
  have havoid := k4_havoid_of_ordered P (mkK4Walk_symm _ _ _ _ _ _)
    fun u v h hlt w hwu hwv hw ↦ by
    fin_cases u <;> fin_cases v <;> try (exfalso; revert hlt; decide)
    all_goals fin_cases w <;> (try exact absurd rfl hwu) <;> (try exact absurd rfl hwv)
    all_goals simp only [P, mkK4Walk_01, mkK4Walk_02, mkK4Walk_03, mkK4Walk_12, mkK4Walk_13,
      mkK4Walk_23, f, Walk.support_reverse, List.mem_reverse] at hw
    all_goals
      first
      | exact hno01.1 hw | exact hno01.2 hw | exact hno12.1 hw | exact hno12.2 hw
      | exact hno23.1 hw | exact hno23.2 hw | exact hno30.1 hw | exact hno30.2 hw
      | (rcases hp₁.2.2.2.2.2.2 _ hw (List.getElem_mem _) with heq | heq <;>
          first | exact absurd (hL.getElem_inj _ _ heq) (by assumption)
                | exact absurd (hL.getElem_inj _ _ heq).symm (by assumption))
      | (rcases hp₂.2.2.2.2.2.2 _ hw (List.getElem_mem _) with heq | heq <;>
          first | exact absurd (hL.getElem_inj _ _ heq) (by assumption)
                | exact absurd (hL.getElem_inj _ _ heq).symm (by assumption))
  have hp1_arc : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length) {z : V},
      z ∈ p₁.support → z ∈ (cycleArc G hL a b ha hb).support → z = f 0 ∨ z = f 3 :=
    fun {_ _} ha hb {_} hz1 hza ↦ hp₁.2.2.2.2.2.2 _ hz1 (cycleArc_mem_list G hL ha hb hza)
  have hp2_arc : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length) {z : V},
      z ∈ p₂.support → z ∈ (cycleArc G hL a b ha hb).support → z = f 1 ∨ z = f 2 :=
    fun {_ _} ha hb {_} hz2 hza ↦ hp₂.2.2.2.2.2.2 _ hz2 (cycleArc_mem_list G hL ha hb hza)
  have hdisj_all := k4_hdisj_of_ordered P (mkK4Walk_symm _ _ _ _ _ _)
    fun u₁ v₁ u₂ v₂ h₁ h₂ hlt1 hlt2 hord12 z hz1 hz2 ↦ by
    fin_cases u₁ <;> fin_cases v₁ <;> try (exfalso; revert hlt1; decide)
    all_goals (fin_cases u₂ <;> fin_cases v₂ <;> try (exfalso; revert hlt2; decide))
    all_goals try (exfalso; revert hord12; decide)
    all_goals simp only [P, mkK4Walk_01, mkK4Walk_02, mkK4Walk_03, mkK4Walk_12, mkK4Walk_13,
      mkK4Walk_23, f, Walk.support_reverse, List.mem_reverse] at hz1 hz2 ⊢
    all_goals
      first
      | (have h := hord.rotate.rotate.rotate.arc_inter_adjacent hL hz2 hz1; exact ⟨.inl h, .inl h⟩)
      | (have h := hord.arc_inter_adjacent hL hz1 hz2; exact ⟨.inr h, .inl h⟩)
      | (have h := hord.rotate.rotate.arc_inter_adjacent hL hz2 hz1; exact ⟨.inr h, .inl h⟩)
      | (have h := hord.rotate.arc_inter_adjacent hL hz1 hz2; exact ⟨.inr h, .inr h⟩)
      | exact absurd hz2 (fun h ↦ hord.arc_disjoint_opposite hL hz1 h)
      | exact absurd hz1 (fun h ↦ hord.rotate.arc_disjoint_opposite hL hz2 h)
      | exact absurd hz2 (hdisj z hz1)
      | (rcases hp1_arc _ _ hz2 hz1 with rfl | rfl <;>
          first | exact ⟨.inl rfl, .inl rfl⟩ | exact absurd hz1 hno01.1 | exact absurd hz1 hno30.2)
      | (rcases hp1_arc _ _ hz1 hz2 with rfl | rfl <;>
          first | exact ⟨.inr rfl, .inr rfl⟩ | exact absurd hz2 hno12.2 | exact absurd hz2 hno23.1)
      | (rcases hp2_arc _ _ hz2 hz1 with rfl | rfl <;>
          first | exact ⟨.inr rfl, .inl rfl⟩ | exact ⟨.inr rfl, .inr rfl⟩
                | exact absurd hz1 hno01.2 | exact absurd hz1 hno30.1)
      | (rcases hp2_arc _ _ hz1 hz2 with rfl | rfl <;>
          first | exact ⟨.inl rfl, .inl rfl⟩ | exact ⟨.inr rfl, .inl rfl⟩
                | exact absurd hz2 hno12.1 | exact absurd hz2 hno23.2)
  exact hasCycleDivFour_of_h4Even hf P (mkK4Walk_symm _ _ _ _ _ _) hpath havoid hdisj_all
    he01 he₂ (by simpa [P, Walk.length_reverse] using he23)
    (by simpa [P, Walk.length_reverse] using he₁)

/-- **Lemma 3(2):** Two crossed even bridges of an even cycle produce a cycle
of length divisible by $4$ via $\varTheta^e$ or $H_4^e$. -/
theorem leBridge_crossed {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {x₁ y₁ x₂ y₂ : V} {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂}
    (hcross : AreCrossedBridges G L p₁ p₂) (he₁ : Even p₁.length) (he₂ : Even p₂.length) :
    HasCycleDivFour G := by
  have haux : ∀ {i₁ j₁ i₂ j₂ : ℕ} (hord : CyclicOrder4 L.length i₁ i₂ j₁ j₂)
      {q₁ : G.Walk (L[i₁]'hord.1) (L[j₁]'hord.2.2.1)}
      {q₂ : G.Walk (L[i₂]'hord.2.1) (L[j₂]'hord.2.2.2.1)},
      IsCycleBridge G L q₁ → IsCycleBridge G L q₂ → (∀ z ∈ q₁.support, z ∉ q₂.support) →
      Even q₁.length → Even q₂.length → HasCycleDivFour G := by
    intro i₁ j₁ i₂ j₂ hord q₁ q₂ hq₁ hq₂ hdisj hqe₁ hqe₂
    by_cases hs1 : Even (cycleSpan L i₁ j₁)
    · exact leBridge_even_span hL hLeven hq₁ hqe₁ hord.1 hord.2.2.1 rfl rfl hs1
    by_cases hs2 : Even (cycleSpan L i₂ j₂)
    · exact leBridge_even_span hL hLeven hq₂ hqe₂ hord.2.1 hord.2.2.2.1 rfl rfl hs2
    have ⟨h12, h23, h34, h41⟩ := hord.cyclicDist_splits
    have hsp1 := (even_cycleSpan_iff hLeven hord.1 hord.2.2.1).not.mp hs1
    have hsp2 := (even_cycleSpan_iff hLeven hord.2.1 hord.2.2.2.1).not.mp hs2
    have hsp1' := (even_cycleSpan_iff hLeven hord.2.2.1 hord.1).not.mp (by rwa [cycleSpan_comm])
    rw [Nat.even_iff] at hsp1 hsp2 hsp1'
    by_cases h01e : Even (cycleArc G hL i₁ i₂ hord.1 hord.2.1).length
    · refine leBridge_crossed_h4Even hL hord hq₁ hq₂ hdisj hqe₁ hqe₂ h01e ?_
      rw [cycleArc_length, Nat.even_iff] at h01e ⊢; omega
    · refine leBridge_crossed_h4Even hL hord.rotate hq₂ hq₁.symm
        (fun z hz2 hz1 ↦ hdisj z (by simpa using hz1) hz2) hqe₂ (by simpa using hqe₁) ?_ ?_ <;>
      · rw [cycleArc_length, Nat.even_iff] at h01e ⊢; omega
  rcases hcross with ⟨hp₁, hp₂, hdisj, i₁, j₁, i₂, j₂, hi₁, hj₁, hi₂, hj₂, rfl, rfl, rfl, rfl, hord⟩
  rcases hord with h1 | h2
  · exact haux h1 hp₁ hp₂ hdisj he₁ he₂
  · exact haux h2 hp₁ hp₂.symm (fun z hz1 hz2 ↦ hdisj z hz1 (by simpa using hz2))
      he₁ (by simpa using he₂)

/-- **Lemma 3(2) for an adjustable bridge:** An even bridge and an adjustable bridge of an even
cycle that are vertex-disjoint with alternating endpoints produce a $(0 \bmod 4)$-cycle. -/
theorem leBridge_adjustable_crossed {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {x₁ y₁ x₂ y₂ : V} {p₁ : G.Walk x₁ y₁} {S₂ : Set V}
    (hp₁ : IsCycleBridge G L p₁) (he₁ : Even p₁.length)
    (hR₂ : IsAdjustableBridge G L x₂ y₂ S₂) (hdisj : ∀ z ∈ p₁.support, z ∉ S₂)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length)
    (hi₂ : i₂ < L.length) (hj₂ : j₂ < L.length)
    (hx₁ : L[i₁]'hi₁ = x₁) (hy₁ : L[j₁]'hj₁ = y₁)
    (hx₂ : L[i₂]'hi₂ = x₂) (hy₂ : L[j₂]'hj₂ = y₂)
    (hord : CyclicOrder4 L.length i₁ i₂ j₁ j₂ ∨ CyclicOrder4 L.length i₁ j₂ j₁ i₂) :
    HasCycleDivFour G := by
  obtain ⟨p₂, _, hp₂, _, he₂, _, hS₂, _⟩ := hR₂.exists_even_and_odd_bridge
  exact leBridge_crossed hL hLeven ⟨hp₁, hp₂, fun z hz1 hz2 ↦ hdisj z hz1 (hS₂ z hz2),
    i₁, j₁, i₂, j₂, hi₁, hj₁, hi₂, hj₂, hx₁, hy₁, hx₂, hy₂, hord⟩ he₁ he₂

private lemma odd_arc_add_bridge {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {a b : ℕ} (ha : a < L.length) (hb : b < L.length)
    (hns : ¬ Even (cycleSpan L a b)) {q : G.Walk (L[a]'ha) (L[b]'hb)} (heq : Even q.length) :
    Odd ((cycleArc G hL a b ha hb).length + q.length) := by
  have haodd := (even_cycleArc_length_iff_even_cycleSpan hL hLeven ha hb).not.mpr hns
  rw [Nat.even_iff] at haodd heq; rw [Nat.odd_iff]; omega

private lemma leBridge_crossed_of_internallyDisjoint {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) (hLeven : Even L.length) {i₁ i₂ j₁ j₂ : ℕ}
    (hord : CyclicOrder4 L.length i₁ i₂ j₁ j₂)
    {p₁ : G.Walk (L[i₁]'hord.1) (L[j₁]'hord.2.2.1)}
    {p₂ : G.Walk (L[i₂]'hord.2.1) (L[j₂]'hord.2.2.2.1)}
    (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂)
    (he₁ : Even p₁.length) (he₂ : Even p₂.length)
    (hdi : ∀ z ∈ p₁.support, z ∈ p₂.support →
      (z = L[i₁]'hord.1 ∨ z = L[j₁]'hord.2.2.1) ∧
      (z = L[i₂]'hord.2.1 ∨ z = L[j₂]'hord.2.2.2.1)) :
    HasCycleDivFour G := by
  have ⟨e1, _, e2, e3, _, e4⟩ := hord.pairwise_ne
  refine leBridge_crossed hL hLeven ⟨hp₁, hp₂, fun z hz1 hz2 ↦ ?_,
    i₁, j₁, i₂, j₂, hord.1, hord.2.2.1, hord.2.1, hord.2.2.2.1, rfl, rfl, rfl, rfl,
    Or.inl hord⟩ he₁ he₂
  rcases hdi z hz1 hz2 with ⟨rfl | rfl, hcd | hcd⟩
  exacts [e1 (hL.getElem_inj hord.1 hord.2.1 hcd), e2 (hL.getElem_inj hord.1 hord.2.2.2.1 hcd),
    e3.symm (hL.getElem_inj hord.2.2.1 hord.2.1 hcd),
    e4 (hL.getElem_inj hord.2.2.1 hord.2.2.2.1 hcd)]

private lemma leBridge_three_nested {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {a b u₁ v₁ u₂ v₂ : ℕ} (ha : a < L.length) (hb : b < L.length)
    (hu₁ : u₁ < L.length) (hv₁ : v₁ < L.length) (hu₂ : u₂ < L.length) (hv₂ : v₂ < L.length)
    (huv₁ : (u₁ + L.length - a) % L.length < (v₁ + L.length - a) % L.length)
    (hvb₁ : (v₁ + L.length - a) % L.length ≤ (b + L.length - a) % L.length)
    (huv₂ : (u₂ + L.length - b) % L.length < (v₂ + L.length - b) % L.length)
    (hva₂ : (v₂ + L.length - b) % L.length ≤ (a + L.length - b) % L.length)
    {pm : G.Walk (L[a]'ha) (L[b]'hb)} {p₁ : G.Walk (L[u₁]'hu₁) (L[v₁]'hv₁)}
    {p₂ : G.Walk (L[u₂]'hu₂) (L[v₂]'hv₂)}
    (hpm : IsCycleBridge G L pm) (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂)
    (hem : Even pm.length)
    (hodd₁ : Odd ((cycleArc G hL u₁ v₁ hu₁ hv₁).length + p₁.length))
    (hodd₂ : Odd ((cycleArc G hL u₂ v₂ hu₂ hv₂).length + p₂.length))
    (hdm1 : ∀ z ∈ pm.support, z ∈ p₁.support → z ∈ L)
    (hdm2 : ∀ z ∈ pm.support, z ∈ p₂.support → z ∈ L)
    (hd12 : ∀ z ∈ p₁.support, z ∈ p₂.support → z ∈ L) :
    HasCycleDivFour G := by
  have hab : a ≠ b := fun h ↦ hpm.2.2.2.2.1 (by subst h; rfl)
  obtain ⟨q₁, _, hq₁, _, hqe₁, _, hq₁S, _⟩ :=
    (isAdjustablePath_of_arc_and_bridge hL ha hu₁ hv₁ hb huv₁ hvb₁ hp₁
      hodd₁).exists_even_and_odd_path
  obtain ⟨q₂, _, hq₂, _, hqe₂, _, hq₂S, _⟩ :=
    (isAdjustablePath_of_arc_and_bridge hL hb hu₂ hv₂ ha huv₂ hva₂ hp₂
      hodd₂).exists_even_and_odd_path
  have h_arc : ∀ {s t u v : ℕ} (hs : s < L.length) (ht : t < L.length)
      (hu : u < L.length) (hv : v < L.length) {p : G.Walk (L[u]'hu) (L[v]'hv)},
      IsCycleBridge G L p → (u + L.length - s) % L.length ≤ (t + L.length - s) % L.length →
      (v + L.length - s) % L.length ≤ (t + L.length - s) % L.length →
      ∀ z ∈ p.support, z ∈ L → z ∈ (cycleArc G hL s t hs ht).support := by
    intro s t u v hs ht hu hv p hp h1 h2 z hz hzL
    exact (hp.2.2.2.2.2.2 z hz hzL).elim
      (fun h ↦ h ▸ (cycleArc_mem_support_iff G hL hs ht _).mpr ⟨u, hu, rfl, h1⟩)
      (fun h ↦ h ▸ (cycleArc_mem_support_iff G hL hs ht _).mpr ⟨v, hv, rfl, h2⟩)
  refine hasCycleDivFour_of_thetaEven hpm.2.2.2.2.1 hpm.1 hq₁ hq₂.reverse hem hqe₁
    (by simpa using hqe₂)
    (fun z hzm hz1 ↦ (hq₁S z hz1).elim
      (fun h ↦ hpm.2.2.2.2.2.2 z hzm (cycleArc_mem_list G hL ha hb h))
      (fun h ↦ hpm.2.2.2.2.2.2 z hzm (hdm1 z hzm h))) ?_
    (fun z hzm hz2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz2
      exact (hq₂S z hz2).elim
        (fun h ↦ hpm.2.2.2.2.2.2 z hzm (cycleArc_mem_list G hL hb ha h))
        (fun h ↦ hpm.2.2.2.2.2.2 z hzm (hdm2 z hzm h)))
  intro z hz1 hz2; rw [Walk.support_reverse, List.mem_reverse] at hz2
  have h1 : z ∈ (cycleArc G hL a b ha hb).support := (hq₁S z hz1).elim id fun hzp ↦
    h_arc ha hb hu₁ hv₁ hp₁ (by omega) hvb₁ z hzp
      ((hq₂S z hz2).elim (cycleArc_mem_list G hL hb ha) (hd12 z hzp))
  have h2 : z ∈ (cycleArc G hL b a hb ha).reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    exact (hq₂S z hz2).elim id fun hzq ↦
      h_arc hb ha hu₂ hv₂ hp₂ (by omega) hva₂ z hzq (cycleArc_mem_list G hL ha hb h1)
  exact cycleArc_internallyDisjoint G hL ha hb hab h1 h2

private lemma leBridge_three_parallel {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    {a₁ b₁ u₂ v₂ u₃ v₃ : ℕ} (ha₁ : a₁ < L.length) (hb₁ : b₁ < L.length)
    (hu₂ : u₂ < L.length) (hv₂ : v₂ < L.length) (hu₃ : u₃ < L.length) (hv₃ : v₃ < L.length)
    (h1 : (u₂ + L.length - a₁) % L.length < (v₂ + L.length - a₁) % L.length)
    (h2 : (v₂ + L.length - a₁) % L.length ≤ (u₃ + L.length - a₁) % L.length)
    (h3 : (u₃ + L.length - a₁) % L.length < (v₃ + L.length - a₁) % L.length)
    (h4 : (v₃ + L.length - a₁) % L.length ≤ (b₁ + L.length - a₁) % L.length)
    {p₁ : G.Walk (L[a₁]'ha₁) (L[b₁]'hb₁)} {p₂ : G.Walk (L[u₂]'hu₂) (L[v₂]'hv₂)}
    {p₃ : G.Walk (L[u₃]'hu₃) (L[v₃]'hv₃)}
    (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂) (hp₃ : IsCycleBridge G L p₃)
    (hodd₁ : Odd ((cycleArc G hL b₁ a₁ hb₁ ha₁).length + p₁.reverse.length))
    (hodd₂ : Odd ((cycleArc G hL u₂ v₂ hu₂ hv₂).length + p₂.length))
    (hodd₃ : Odd ((cycleArc G hL u₃ v₃ hu₃ hv₃).length + p₃.length))
    (hd12 : ∀ z ∈ p₁.support, z ∈ p₂.support → z ∈ L)
    (hd23 : ∀ z ∈ p₂.support, z ∈ p₃.support → z ∈ L)
    (hd13 : ∀ z ∈ p₁.support, z ∈ p₃.support → z ∈ L) :
    HasCycleDivFour G := by
  have ha₁b₁ : a₁ ≠ b₁ := fun h ↦ hp₁.2.2.2.2.1 (by subst h; rfl)
  have := cyclicDist_add_symm ha₁ hb₁ ha₁b₁; have := cyclicDist_triangle ha₁ hu₂ hv₂ (le_of_lt h1)
  have := cyclicDist_triangle ha₁ hu₂ hu₃ (by omega)
  have := cyclicDist_triangle ha₁ hu₃ hv₃ (le_of_lt h3)
  have := cyclicDist_triangle ha₁ hu₃ hb₁ (by omega)
  have := cyclicDist_triangle ha₁ hu₂ hb₁ (by omega)
  have := cyclicDist_add_symm hu₂ hb₁ (fun h ↦ by subst h; omega)
  have hR₁ := isAdjustablePath_of_arc_and_bridge hL hu₂ hu₂ hv₂ hu₃
    (by rw [cyclicDist_self]; omega) (by omega) hp₂ hodd₂
  have hR₂ := isAdjustablePath_of_arc_and_bridge hL hu₃ hu₃ hv₃ hb₁
    (by rw [cyclicDist_self]; omega) (by omega) hp₃ hodd₃
  have hR₃ := isAdjustablePath_of_arc_and_bridge hL hb₁ hb₁ ha₁ hu₂
    (by rw [cyclicDist_self]; exact cyclicDist_pos_of_ne hb₁ ha₁ ha₁b₁.symm)
    (by omega) hp₁.symm hodd₁
  have hsub : ∀ {u v t : ℕ} (hu : u < L.length) (hv : v < L.length) (ht : t < L.length)
      {p : G.Walk (L[u]'hu) (L[v]'hv)}, IsCycleBridge G L p →
      (v + L.length - u) % L.length ≤ (t + L.length - u) % L.length →
      ∀ z ∈ p.support, z ∈ L → z ∈ (cycleArc G hL u t hu ht).support :=
    fun {u _ t} hu hv ht {_} hp hle z hz hzL ↦ (hp.2.2.2.2.2.2 z hz hzL).elim
      (· ▸ Walk.start_mem_support (cycleArc G hL u t hu ht))
      (· ▸ (cycleArc_mem_support_iff G hL hu ht _).mpr ⟨_, hv, rfl, hle⟩)
  have hsub1 := hsub hu₂ hv₂ hu₃ hp₂ (by omega); have hsub2 := hsub hu₃ hv₃ hb₁ hp₃ (by omega)
  have hsub3 := hsub hb₁ ha₁ hu₂ hp₁.symm (by omega)
  have harc12 := (cycleArc_split G hL hu₂ hu₃ hb₁ (by omega)).2.2
  have harc23 := (cycleArc_split G hL hu₃ hb₁ hu₂
    (by have := cyclicDist_add_symm hu₂ hu₃ (fun h ↦ by subst h; omega); omega)).2.2
  have harc31 := (cycleArc_split G hL hb₁ hu₂ hu₃
    (by have := cyclicDist_add_symm hu₃ hb₁ (fun h ↦ by subst h; omega); omega)).2.2
  refine hasCycleDivFour_of_oddNecklace
    (fun h ↦ by have := hL.getElem_inj hu₂ hu₃ h; subst this; omega)
    (fun h ↦ by have := hL.getElem_inj hu₃ hb₁ h; subst this; omega)
    (fun h ↦ by have := hL.getElem_inj hb₁ hu₂ h; subst this; omega) ?_ ?_ ?_ hR₁ hR₂ hR₃
  · rintro z ⟨hz1, hz2⟩
    have ha1 := hz1.elim id fun h ↦ hsub1 z h (hz2.elim (cycleArc_mem_list G hL hu₃ hb₁) (hd23 z h))
    exact harc12 z ha1 (hz2.elim id fun h ↦ hsub2 z h (cycleArc_mem_list G hL hu₂ hu₃ ha1))
  · rintro z ⟨hz2, hz3⟩
    have ha2 := hz2.elim id fun h ↦
      hsub2 z h (hz3.elim (cycleArc_mem_list G hL hb₁ hu₂) fun h' ↦ hd13 z (by simpa using h') h)
    exact harc23 z ha2 (hz3.elim id fun h ↦ hsub3 z h (cycleArc_mem_list G hL hu₃ hb₁ ha2))
  · rintro z ⟨hz3, hz1⟩
    have ha3 := hz3.elim id fun h ↦
      hsub3 z h (hz1.elim (cycleArc_mem_list G hL hu₂ hu₃) fun h' ↦ hd12 z (by simpa using h) h')
    exact harc31 z ha3 (hz1.elim id fun h ↦ hsub1 z h (cycleArc_mem_list G hL hb₁ hu₂ ha3))

private lemma leBridge_three_same_arc {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {a₁ b₁ u₂ v₂ u₃ v₃ : ℕ}
    (ha₁ : a₁ < L.length) (hb₁ : b₁ < L.length) (hu₂ : u₂ < L.length) (hv₂ : v₂ < L.length)
    (hu₃ : u₃ < L.length) (hv₃ : v₃ < L.length)
    {q₁ : G.Walk (L[a₁]'ha₁) (L[b₁]'hb₁)} {q₂ : G.Walk (L[u₂]'hu₂) (L[v₂]'hv₂)}
    {q₃ : G.Walk (L[u₃]'hu₃) (L[v₃]'hv₃)}
    (hq₁ : IsCycleBridge G L q₁) (hq₂ : IsCycleBridge G L q₂) (hq₃ : IsCycleBridge G L q₃)
    (heq₁ : Even q₁.length) (heq₂ : Even q₂.length) (heq₃ : Even q₃.length)
    (hns1 : ¬ Even (cycleSpan L a₁ b₁)) (hns2 : ¬ Even (cycleSpan L u₂ v₂))
    (hns3 : ¬ Even (cycleSpan L u₃ v₃))
    (hL12 : ∀ z ∈ q₁.support, z ∈ q₂.support → z ∈ L)
    (hL13 : ∀ z ∈ q₁.support, z ∈ q₃.support → z ∈ L)
    (hdi23 : ∀ z ∈ q₂.support, z ∈ q₃.support →
      (z = L[u₂]'hu₂ ∨ z = L[v₂]'hv₂) ∧ (z = L[u₃]'hu₃ ∨ z = L[v₃]'hv₃))
    (hlt2 : (u₂ + L.length - a₁) % L.length < (v₂ + L.length - a₁) % L.length)
    (hin2 : (v₂ + L.length - a₁) % L.length ≤ (b₁ + L.length - a₁) % L.length)
    (hlt3 : (u₃ + L.length - a₁) % L.length < (v₃ + L.length - a₁) % L.length)
    (hin3 : (v₃ + L.length - a₁) % L.length ≤ (b₁ + L.length - a₁) % L.length) :
    HasCycleDivFour G := by
  wlog hle : (u₂ + L.length - a₁) % L.length ≤ (u₃ + L.length - a₁) % L.length generalizing
      u₂ v₂ hu₂ hv₂ q₂ u₃ v₃ hu₃ hv₃ q₃
  · exact this hu₃ hv₃ hu₂ hv₂ hq₃ hq₂ heq₃ heq₂ hns3 hns2 hL13 hL12
      (fun z h1 h2 ↦ (hdi23 z h2 h1).symm) hlt3 hin3 hlt2 hin2 (by omega)
  have hab₁ : a₁ ≠ b₁ := fun h ↦ hq₁.2.2.2.2.1 (by subst h; rfl)
  have hpos_ba := cyclicDist_pos_of_ne hb₁ ha₁ hab₁.symm
  have hlr23 : ∀ z ∈ q₂.support, z ∈ q₃.support → z ∈ L := fun z h1 h2 ↦
    (hdi23 z h1 h2).1.elim (fun h ↦ h ▸ List.getElem_mem hu₂) (fun h ↦ h ▸ List.getElem_mem hv₂)
  have hnest_aux : ∀ {c d e g : ℕ} (hc : c < L.length) (hd : d < L.length)
      (he : e < L.length) (hg : g < L.length)
      {s₁ : G.Walk (L[c]'hc) (L[d]'hd)} {s₂ : G.Walk (L[e]'he) (L[g]'hg)},
      IsCycleBridge G L s₁ → IsCycleBridge G L s₂ → Even s₁.length → Even s₂.length →
      ¬ Even (cycleSpan L e g) → (∀ z ∈ q₁.support, z ∈ s₁.support → z ∈ L) →
      (∀ z ∈ q₁.support, z ∈ s₂.support → z ∈ L) → (∀ z ∈ s₁.support, z ∈ s₂.support → z ∈ L) →
      (c + L.length - a₁) % L.length ≤ (e + L.length - a₁) % L.length →
      (e + L.length - a₁) % L.length < (g + L.length - a₁) % L.length →
      (g + L.length - a₁) % L.length ≤ (d + L.length - a₁) % L.length →
      (d + L.length - a₁) % L.length ≤ (b₁ + L.length - a₁) % L.length → HasCycleDivFour G := by
    intro c d e g hc hd he hg s₁ s₂ hs₁ hs₂ hes₁ hes₂ hnse h1 h2 h12 hce heg hgd hdb
    have := cyclicDist_triangle ha₁ hc he hce; have := cyclicDist_triangle ha₁ hc hg (by omega)
    have := cyclicDist_triangle ha₁ hc hd (by omega); have := cyclicDist_triangle ha₁ hd hb₁ hdb
    have := cyclicDist_add_symm hc hd (fun h ↦ hs₁.2.2.2.2.1 (by subst h; rfl))
    have := cyclicDist_add_symm ha₁ hb₁ hab₁
    have := cyclicDist_add_symm ha₁ hd (fun h ↦ by subst h; rw [cyclicDist_self] at hgd; omega)
    exact leBridge_three_nested hL hc hd he hg hb₁ ha₁ (by omega) (by omega) (by omega) (by omega)
      hs₁ hs₂ hq₁.symm hes₁ (odd_arc_add_bridge hL hLeven he hg hnse hes₂)
      (odd_arc_add_bridge hL hLeven hb₁ ha₁ (by rwa [cycleSpan_comm]) (by simpa using heq₁)) h12
      (fun z hz1 hz2 ↦ h1 z (by simpa using hz2) hz1)
      (fun z hz1 hz2 ↦ h2 z (by simpa using hz2) hz1)
  by_cases hnest : (v₃ + L.length - a₁) % L.length ≤ (v₂ + L.length - a₁) % L.length
  · exact hnest_aux hu₂ hv₂ hu₃ hv₃ hq₂ hq₃ heq₂ heq₃ hns3 hL12 hL13 hlr23 hle hlt3 hnest hin2
  · by_cases hpar : (v₂ + L.length - a₁) % L.length ≤ (u₃ + L.length - a₁) % L.length
    · exact leBridge_three_parallel hL ha₁ hb₁ hu₂ hv₂ hu₃ hv₃ hlt2 hpar hlt3 hin3 hq₁ hq₂ hq₃
        (odd_arc_add_bridge hL hLeven hb₁ ha₁ (by rwa [cycleSpan_comm]) (by simpa using heq₁))
        (odd_arc_add_bridge hL hLeven hu₂ hv₂ hns2 heq₂)
        (odd_arc_add_bridge hL hLeven hu₃ hv₃ hns3 heq₃) hL12 hlr23 hL13
    · by_cases hxeq : (u₂ + L.length - a₁) % L.length = (u₃ + L.length - a₁) % L.length
      · exact hnest_aux hu₃ hv₃ hu₂ hv₂ hq₃ hq₂ heq₃ heq₂ hns2 hL13 hL12
          (fun z h1 h2 ↦ hlr23 z h2 h1) (by omega) hlt2 (by omega) hin3
      · have := cyclicDist_triangle ha₁ hu₂ hu₃ hle
        have := cyclicDist_triangle ha₁ hu₂ hv₂ (le_of_lt hlt2)
        have := cyclicDist_triangle ha₁ hu₂ hv₃ (by omega)
        exact leBridge_crossed_of_internallyDisjoint hL hLeven
          ⟨hu₂, hu₃, hv₂, hv₃, by omega, by omega, by omega⟩ hq₂ hq₃ heq₂ heq₃ hdi23

/-- **Lemma 3(3):** Three pairwise internally-disjoint even bridges of an even
cycle produce a cycle of length divisible by $4$. -/
theorem leBridge_three_disjoint {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {x₁ y₁ x₂ y₂ x₃ y₃ : V}
    {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂} {p₃ : G.Walk x₃ y₃}
    (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂) (hp₃ : IsCycleBridge G L p₃)
    (he₁ : Even p₁.length) (he₂ : Even p₂.length) (he₃ : Even p₃.length)
    (hd12 : ∀ z ∈ p₁.support, z ∈ p₂.support → (z = x₁ ∨ z = y₁) ∧ (z = x₂ ∨ z = y₂))
    (hd23 : ∀ z ∈ p₂.support, z ∈ p₃.support → (z = x₂ ∨ z = y₂) ∧ (z = x₃ ∨ z = y₃))
    (hd13 : ∀ z ∈ p₁.support, z ∈ p₃.support → (z = x₁ ∨ z = y₁) ∧ (z = x₃ ∨ z = y₃)) :
    HasCycleDivFour G := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hp₁.2.2.1
  obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hp₁.2.2.2.1
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hp₂.2.2.1
  obtain ⟨j₂, hj₂, rfl⟩ := List.mem_iff_getElem.mp hp₂.2.2.2.1
  obtain ⟨i₃, hi₃, rfl⟩ := List.mem_iff_getElem.mp hp₃.2.2.1
  obtain ⟨j₃, hj₃, rfl⟩ := List.mem_iff_getElem.mp hp₃.2.2.2.1
  by_cases hs1 : Even (cycleSpan L i₁ j₁)
  · exact leBridge_even_span hL hLeven hp₁ he₁ hi₁ hj₁ rfl rfl hs1
  by_cases hs2 : Even (cycleSpan L i₂ j₂)
  · exact leBridge_even_span hL hLeven hp₂ he₂ hi₂ hj₂ rfl rfl hs2
  by_cases hs3 : Even (cycleSpan L i₃ j₃)
  · exact leBridge_even_span hL hLeven hp₃ he₃ hi₃ hj₃ rfl rfl hs3
  have hne_d : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length) {q : G.Walk (L[a]'ha) (L[b]'hb)},
      IsCycleBridge G L q → (a + L.length - i₁) % L.length ≠ (b + L.length - i₁) % L.length :=
    by intro _ _ ha hb _ hq h; cases cyclicDist_inj hi₁ ha hb h; exact hq.2.2.2.2.1 rfl
  wlog hlt2 : (i₂ + L.length - i₁) % L.length < (j₂ + L.length - i₁) % L.length generalizing
      i₂ j₂ hi₂ hj₂ p₂
  · exact this j₂ hj₂ i₂ hi₂ hp₂.symm (by simpa using he₂)
      (fun z h1 h2 ↦ (hd12 z h1 (by simpa using h2)).imp_right Or.symm)
      (fun z h1 h2 ↦ (hd23 z (by simpa using h1) h2).imp_left Or.symm)
      (by rwa [cycleSpan_comm]) (lt_of_le_of_ne (le_of_not_gt hlt2) (hne_d hi₂ hj₂ hp₂).symm)
  wlog hlt3 : (i₃ + L.length - i₁) % L.length < (j₃ + L.length - i₁) % L.length generalizing
      i₃ j₃ hi₃ hj₃ p₃
  · exact this j₃ hj₃ i₃ hi₃ hp₃.symm (by simpa using he₃)
      (fun z h1 h2 ↦ (hd13 z h1 (by simpa using h2)).imp_right Or.symm) (by rwa [cycleSpan_comm])
      (fun z h1 h2 ↦ (hd23 z h1 (by simpa using h2)).imp_right Or.symm)
      (lt_of_le_of_ne (le_of_not_gt hlt3) (hne_d hi₃ hj₃ hp₃).symm)
  have hL12 : ∀ z ∈ p₁.support, z ∈ p₂.support → z ∈ L := fun z h1 h2 ↦
    (hd12 z h1 h2).1.elim (· ▸ List.getElem_mem hi₁) (· ▸ List.getElem_mem hj₁)
  have hL13 : ∀ z ∈ p₁.support, z ∈ p₃.support → z ∈ L := fun z h1 h2 ↦
    (hd13 z h1 h2).1.elim (· ▸ List.getElem_mem hi₁) (· ▸ List.getElem_mem hj₁)
  have hL23 : ∀ z ∈ p₂.support, z ∈ p₃.support → z ∈ L := fun z h1 h2 ↦
    (hd23 z h1 h2).1.elim (· ▸ List.getElem_mem hi₂) (· ▸ List.getElem_mem hj₂)
  by_cases hc12 : 0 < (i₂ + L.length - i₁) % L.length ∧
      (i₂ + L.length - i₁) % L.length < (j₁ + L.length - i₁) % L.length ∧
      (j₁ + L.length - i₁) % L.length < (j₂ + L.length - i₁) % L.length
  · exact leBridge_crossed_of_internallyDisjoint hL hLeven
      ⟨hi₁, hi₂, hj₁, hj₂, hc12.1, hc12.2.1, hc12.2.2⟩ hp₁ hp₂ he₁ he₂ hd12
  by_cases hc13 : 0 < (i₃ + L.length - i₁) % L.length ∧
      (i₃ + L.length - i₁) % L.length < (j₁ + L.length - i₁) % L.length ∧
      (j₁ + L.length - i₁) % L.length < (j₃ + L.length - i₁) % L.length
  · exact leBridge_crossed_of_internallyDisjoint hL hLeven
      ⟨hi₁, hi₃, hj₁, hj₃, hc13.1, hc13.2.1, hc13.2.2⟩ hp₁ hp₃ he₁ he₃ hd13
  have hi₁j₁ : i₁ ≠ j₁ := fun h ↦ hp₁.2.2.2.2.1 (by subst h; rfl)
  have hout : ∀ {u v : ℕ} (hu : u < L.length) (hv : v < L.length) (q : G.Walk (L[u]'hu) (L[v]'hv)),
      IsCycleBridge G L q → Even q.length → ¬ Even (cycleSpan L u v) →
      (u + L.length - i₁) % L.length < (v + L.length - i₁) % L.length →
      ¬ (v + L.length - i₁) % L.length ≤ (j₁ + L.length - i₁) % L.length →
      ¬ (0 < (u + L.length - i₁) % L.length ∧
          (u + L.length - i₁) % L.length < (j₁ + L.length - i₁) % L.length ∧
          (j₁ + L.length - i₁) % L.length < (v + L.length - i₁) % L.length) →
      ∃ (u' v' : ℕ) (hu' : u' < L.length) (hv' : v' < L.length)
        (q' : G.Walk (L[u']'hu') (L[v']'hv')),
        IsCycleBridge G L q' ∧ Even q'.length ∧ ¬ Even (cycleSpan L u' v') ∧
        (∀ z, z ∈ q'.support ↔ z ∈ q.support) ∧ ((u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) ∧
        (u' + L.length - j₁) % L.length < (v' + L.length - j₁) % L.length ∧
        (v' + L.length - j₁) % L.length ≤ (i₁ + L.length - j₁) % L.length := by
    intro u v hu hv q hq hqe hns huv hnv hnc
    have := cyclicDist_add_symm hi₁ hj₁ hi₁j₁; have := Nat.mod_lt (v + L.length - i₁) hL.pos_length
    have := cyclicDist_triangle hi₁ hj₁ hv (by omega)
    by_cases hu0 : (u + L.length - i₁) % L.length = 0
    · obtain rfl : i₁ = u := (cyclicDist_eq_zero_iff hi₁ hu).mp hu0
      exact ⟨v, i₁, hv, hi₁, q.reverse, hq.symm, by simpa using hqe, by rwa [cycleSpan_comm],
        fun _ ↦ by simp, Or.inr ⟨rfl, rfl⟩, by omega, le_rfl⟩
    · have := cyclicDist_triangle hi₁ hj₁ hu (by omega)
      exact ⟨u, v, hu, hv, q, hq, hqe, hns, fun _ ↦ Iff.rfl, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
  by_cases hin2 : (j₂ + L.length - i₁) % L.length ≤ (j₁ + L.length - i₁) % L.length
  · by_cases hin3 : (j₃ + L.length - i₁) % L.length ≤ (j₁ + L.length - i₁) % L.length
    · exact leBridge_three_same_arc hL hLeven hi₁ hj₁ hi₂ hj₂ hi₃ hj₃ hp₁ hp₂ hp₃ he₁ he₂ he₃
        hs1 hs2 hs3 hL12 hL13 hd23 hlt2 hin2 hlt3 hin3
    · obtain ⟨u₃', v₃', hu₃', hv₃', q₃', hq₃', heq₃', hns3', hs3'', _, ha3, hb3⟩ :=
        hout hi₃ hj₃ p₃ hp₃ he₃ hs3 hlt3 hin3 hc13
      exact leBridge_three_nested hL hi₁ hj₁ hi₂ hj₂ hu₃' hv₃' hlt2 hin2 ha3 hb3 hp₁ hp₂ hq₃' he₁
        (odd_arc_add_bridge hL hLeven hi₂ hj₂ hs2 he₂)
        (odd_arc_add_bridge hL hLeven hu₃' hv₃' hns3' heq₃') hL12
        (fun z h1 h2 ↦ hL13 z h1 ((hs3'' z).mp h2)) (fun z h1 h2 ↦ hL23 z h1 ((hs3'' z).mp h2))
  · by_cases hin3 : (j₃ + L.length - i₁) % L.length ≤ (j₁ + L.length - i₁) % L.length
    · obtain ⟨u₂', v₂', hu₂', hv₂', q₂', hq₂', heq₂', hns2', hs2'', _, ha2, hb2⟩ :=
        hout hi₂ hj₂ p₂ hp₂ he₂ hs2 hlt2 hin2 hc12
      exact leBridge_three_nested hL hi₁ hj₁ hi₃ hj₃ hu₂' hv₂' hlt3 hin3 ha2 hb2 hp₁ hp₃ hq₂' he₁
        (odd_arc_add_bridge hL hLeven hi₃ hj₃ hs3 he₃)
        (odd_arc_add_bridge hL hLeven hu₂' hv₂' hns2' heq₂') hL13
        (fun z h1 h2 ↦ hL12 z h1 ((hs2'' z).mp h2)) (fun z h1 h2 ↦ hL23 z ((hs2'' z).mp h2) h1)
    · obtain ⟨u₂', v₂', hu₂', hv₂', q₂', hq₂', heq₂', hns2', hs2'', heq2', ha2, hb2⟩ :=
        hout hi₂ hj₂ p₂ hp₂ he₂ hs2 hlt2 hin2 hc12
      obtain ⟨u₃', v₃', hu₃', hv₃', q₃', hq₃', heq₃', hns3', hs3'', heq3', ha3, hb3⟩ :=
        hout hi₃ hj₃ p₃ hp₃ he₃ hs3 hlt3 hin3 hc13
      refine leBridge_three_same_arc hL hLeven hj₁ hi₁ hu₂' hv₂' hu₃' hv₃' hp₁.symm hq₂' hq₃'
        (by simpa using he₁) heq₂' heq₃' (by rwa [cycleSpan_comm]) hns2' hns3'
        (fun z h1 h2 ↦ hL12 z (by simpa using h1) ((hs2'' z).mp h2))
        (fun z h1 h2 ↦ hL13 z (by simpa using h1) ((hs3'' z).mp h2)) ?_ ha2 hb2 ha3 hb3
      intro z h1 h2; have h := hd23 z ((hs2'' z).mp h1) ((hs3'' z).mp h2)
      rcases heq2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases heq3' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, ⟨h.1, h.2.symm⟩, ⟨h.1.symm, h.2⟩, ⟨h.1.symm, h.2.symm⟩]

end LeBridge

/-! ### 2. Lemma 4: Crossed Bridges with an Adjustable Path -/

section LeBridgeCrossed
variable {V : Type*}

private lemma leBridgeCrossed_core {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {i₁ i₂ j₁ j₂ : ℕ} (hord : CyclicOrder4 L.length i₁ i₂ j₁ j₂)
    {p₁ : G.Walk (L[i₁]'hord.1) (L[j₁]'hord.2.2.1)}
    {p₂ : G.Walk (L[i₂]'hord.2.1) (L[j₂]'hord.2.2.2.1)} {x y : V} {S : Set V}
    (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂)
    (hdisj12 : ∀ z ∈ p₁.support, z ∉ p₂.support) (he₁ : Even p₁.length)
    (hR : IsAdjustablePath G x y S)
    (hx : x ∈ L) (hy : y ∈ p₂.support) (hyx₂ : y ≠ L[i₂]'hord.2.1) (hyy₂ : y ≠ L[j₂]'hord.2.2.2.1)
    (hSL : ∀ z ∈ S, z ∈ L → z = x) (hSp₂ : ∀ z ∈ S, z ∈ p₂.support → z = y ∨ z = x)
    (hSp₁ : ∀ z ∈ S, z ∈ p₁.support → z = x) :
    HasCycleDivFour G := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  wlog hkj : k ≠ j₁ generalizing i₁ i₂ j₁ j₂ hord p₁ p₂
  · obtain rfl : k = j₁ := not_not.mp hkj
    exact this hord.rotate.rotate hp₁.symm hp₂.symm
      (fun z h1 h2 ↦ hdisj12 z (by simpa using h1) (by simpa using h2)) (by simpa using he₁)
      (by simpa using hy) hyy₂ hyx₂ (fun z hS h2 ↦ hSp₂ z hS (by simpa using h2))
      (fun z hS h1 ↦ hSp₁ z hS (by simpa using h1)) hord.pairwise_ne.2.1.symm
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  have ⟨e12, _, e14, _, _, _⟩ := hord.pairwise_ne
  by_cases hsp1 : Even (cycleSpan L i₁ j₁)
  · exact leBridge_even_span hL hLeven hp₁ he₁ h1 h3 rfl rfl hsp1
  by_cases he₂ : Even p₂.length
  · exact leBridge_crossed hL hLeven ⟨hp₁, hp₂, hdisj12, i₁, j₁, i₂, j₂, h1, h3, h2, h4,
      rfl, rfl, rfl, rfl, Or.inl hord⟩ he₁ he₂
  obtain ⟨q₂L, q₂R, hq₂L, hq₂R, hlen₂, hsubL, hsubR, hedgeL, hedgeR, hsplit₂⟩ :=
    walk_split_at hp₂.1 hy
  have hmkAdj : ∀ {w : V} (q : G.Walk y w), q.IsPath → (∀ z ∈ q.support, z ∈ p₂.support) →
      (∀ e ∈ q.edges, e ∈ p₂.edges) → (∀ z ∈ q.support, z ∈ L → z = w) → w ∈ L →
      L[k]'hk ∉ q.support → IsAdjustableBridge G L (L[k]'hk) w (S ∪ {z | z ∈ q.support}) := by
    intro w q hq hqsub hqedge hqL hwL hxnotq
    obtain ⟨q', hq's, _, hq'p⟩ := exists_walk_deleteEdges_of_notMem q
      fun e he ↦ hp₂.2.2.2.2.2.1 e (hqedge e he)
    have hRq' := (hR.deleteEdges_cycle_of_inter_singleton hL hSL).append_path (hq'p hq)
      fun z hzS hzq' ↦ (hSp₂ z hzS (hqsub z (hq's ▸ hzq'))).resolve_right
        fun hzx ↦ hxnotq (hzx ▸ hq's ▸ hzq')
    exact ⟨by simpa [hq's] using hRq', List.getElem_mem hk, hwL, fun z hz hzL ↦
      hz.elim (fun h ↦ Or.inl (hSL z h hzL)) (fun h ↦ Or.inr (hqL z h hzL))⟩
  have hqL_L : ∀ z ∈ q₂L.support, z ∈ L → z = L[i₂]'h2 := fun z hz hzL ↦
    (hp₂.2.2.2.2.2.2 z (hsubL z hz) hzL).resolve_right fun h ↦
      hyy₂ (hsplit₂ _ (h ▸ hz) (Walk.end_mem_support q₂R)).symm
  have hqR_L : ∀ z ∈ q₂R.support, z ∈ L → z = L[j₂]'h4 := fun z hz hzL ↦
    (hp₂.2.2.2.2.2.2 z (hsubR z hz) hzL).resolve_left fun h ↦
      hyx₂ (hsplit₂ _ (Walk.start_mem_support q₂L) (h ▸ hz)).symm
  have hR_to_y2 : k ≠ j₂ → IsAdjustableBridge G L (L[k]'hk) (L[j₂]'h4)
      (S ∪ {z | z ∈ q₂R.support}) := fun hkj2 ↦
    hmkAdj q₂R hq₂R hsubR hedgeR hqR_L (List.getElem_mem h4) fun hm ↦
      hkj2 (hL.getElem_inj hk h4 (hqR_L _ hm (List.getElem_mem hk)))
  have hR_to_x2 : k ≠ i₂ → IsAdjustableBridge G L (L[k]'hk) (L[i₂]'h2)
      (S ∪ {z | z ∈ q₂L.reverse.support}) := fun hki2 ↦
    hmkAdj q₂L.reverse hq₂L.reverse (fun z hz ↦ hsubL z (by simpa using hz))
      (fun e he ↦ hedgeL e (by simpa [Walk.edges_reverse] using he))
      (fun z hz hzL ↦ hqL_L z (by simpa using hz) hzL) (List.getElem_mem h2) fun hm ↦
      hki2 (hL.getElem_inj hk h2 (hqL_L _ (by simpa using hm) (List.getElem_mem hk)))
  by_cases hki : k = i₁
  · subst hki
    by_cases h12e : Even (cycleSpan L k i₂)
    · exact leBridge_adjustable_even_span hL hLeven (hR_to_x2 e12) h1 h2 rfl rfl h12e
    by_cases h14e : Even (cycleSpan L k j₂)
    · exact leBridge_adjustable_even_span hL hLeven (hR_to_y2 e14) h1 h4 rfl rfl h14e
    have ⟨hs12, hs23, hs34, hs41⟩ := hord.cyclicDist_splits
    have ha12_o := (even_cycleArc_length_iff_even_cycleSpan hL hLeven h1 h2).not.mpr h12e
    have ha41_o := (even_cycleArc_length_iff_even_cycleSpan hL hLeven h4 h1).not.mpr
      (by rwa [cycleSpan_comm])
    have ha13_o := (even_cycleSpan_iff hLeven h1 h3).not.mp hsp1
    have ha31_o := (even_cycleSpan_iff hLeven h3 h1).not.mp (by rwa [cycleSpan_comm])
    simp only [cycleArc_length, Nat.even_iff] at ha12_o ha41_o ha13_o ha31_o
    have hodd2 : Odd (q₂L.length + q₂R.length) := by
      rw [hlen₂]; exact Nat.not_even_iff_odd.mp he₂
    obtain ⟨rE, _, hrE, _, herE, _, hSrE, _⟩ := hR.exists_even_and_odd_path
    have hno01 := hord.not_mem_arc_endpoints hL; have hno12 := hord.rotate.not_mem_arc_endpoints hL
    have hno23 := hord.rotate.rotate.not_mem_arc_endpoints hL
    have hno30 := hord.rotate.rotate.rotate.not_mem_arc_endpoints hL
    have htheta : ∀ {u v : V} (a1 : G.Walk (L[k]'h1) u) (a2 : G.Walk (L[j₁]'h3) v)
        (rA : G.Walk u y) (rB : G.Walk v y), a1.IsPath → a2.IsPath → rA.IsPath → rB.IsPath →
        Even (a1.length + rA.length) → Even (p₁.length + a2.length + rB.length) →
        (∀ z ∈ a1.support, z ∈ L) → (∀ z ∈ a2.support, z ∈ L) →
        (∀ z ∈ a1.support, z ∉ a2.support) → L[j₁]'h3 ∉ a1.support →
        L[k]'h1 ∉ a2.support → u ∉ a2.support → v ∉ a1.support →
        (∀ z ∈ rA.support, z ∈ L → z = u) → (∀ z ∈ rB.support, z ∈ L → z = v) →
        (∀ z ∈ rA.support, z ∈ rB.support → z = y) →
        (∀ z ∈ rA.support, z ∈ p₂.support) → (∀ z ∈ rB.support, z ∈ p₂.support) →
        HasCycleDivFour G := by
      intro u v a1 a2 rA rB ha1 ha2 hrA hrB he1 he2' h1L h2L hdA hb1a ha1b hu2 hv1
        hAL hBL hAB hsA hsB
      have hSp₂' : ∀ z ∈ S, z ∈ p₂.support → z = y := fun z hS h2' ↦
        (hSp₂ z hS h2').resolve_right fun h ↦ hdisj12 _ (Walk.start_mem_support p₁) (h ▸ h2')
      have hw₁ := isPath_append_of_support_inter ha1 hrA fun z h1' h2' ↦ hAL z h2' (h1L z h1')
      have hw₂ := isPath_append_of_support_inter
        (isPath_append_of_support_inter hp₁.1 ha2 fun z h1' h2' ↦
          (hp₁.2.2.2.2.2.2 z h1' (h2L z h2')).resolve_left fun h ↦ ha1b (h ▸ h2'))
        hrB fun z h1' h2' ↦ ((Walk.mem_support_append_iff _ _).mp h1').elim
          (fun hr ↦ absurd (hsB z h2') (hdisj12 z hr)) (fun ha ↦ hBL z h2' (h2L z ha))
      refine hasCycleDivFour_of_thetaEven hR.ne hw₁ hw₂ hrE
        (by simpa [Walk.length_append] using he1) (by simpa [Walk.length_append] using he2') herE
        ?_ (fun z hz2 hzE ↦ by
          simp only [Walk.mem_support_append_iff] at hz2
          rcases hz2 with (hzr1 | hza2) | hzrB
          exacts [.inl (hSp₁ z (hSrE z hzE) hzr1),
            .inl (hSL z (hSrE z hzE) (h2L z hza2)), .inr (hSp₂' z (hSrE z hzE) (hsB z hzrB))])
        (fun z hz1 hzE ↦ ((Walk.mem_support_append_iff _ _).mp hz1).elim
          (fun h ↦ .inl (hSL z (hSrE z hzE) (h1L z h)))
          (fun h ↦ .inr (hSp₂' z (hSrE z hzE) (hsA z h))))
      intro z hz1 hz2; simp only [Walk.mem_support_append_iff] at hz1 hz2
      rcases hz1 with hza1 | hzrA <;> rcases hz2 with (hzr1 | hza2) | hzrB
      exacts [.inl ((hp₁.2.2.2.2.2.2 z hzr1 (h1L z hza1)).resolve_right fun h ↦ hb1a (h ▸ hza1)),
        absurd hza2 (hdA z hza1), absurd (hBL z hzrB (h1L z hza1) ▸ hza1) hv1,
        absurd (hsA z hzrA) (hdisj12 z hzr1), absurd (hAL z hzrA (h2L z hza2) ▸ hza2) hu2,
        .inr (hAB z hzrA hzrB)]
    rcases Nat.even_or_odd q₂L.length with hrLe | hrLo
    · refine htheta (cycleArc G hL j₂ k h4 h1).reverse (cycleArc G hL i₂ j₁ h2 h3).reverse
        q₂R.reverse q₂L (cycleArc_isPath G hL _ _ _ _).reverse
        (cycleArc_isPath G hL _ _ _ _).reverse hq₂R.reverse hq₂L
        (by simp only [Walk.length_reverse, cycleArc_length, Nat.even_iff] at hrLe ⊢
            rw [Nat.odd_iff] at hodd2; omega)
        (by simp only [Walk.length_reverse, cycleArc_length, Nat.even_iff] at he₁ hrLe ⊢; omega)
        (fun z h ↦ cycleArc_mem_list G hL _ _ (by simpa using h))
        (fun z h ↦ cycleArc_mem_list G hL _ _ (by simpa using h))
        (fun z h1' h2' ↦ hord.rotate.arc_disjoint_opposite hL (by simpa using h2')
          (by simpa using h1'))
        (by simpa using hno30.2) (by simpa using hno12.2) (by simpa using hno12.1)
        (by simpa using hno30.1) (fun z h hL' ↦ hqR_L z (by simpa using h) hL') hqL_L
        (fun z h1' h2' ↦ hsplit₂ z h2' (by simpa using h1'))
        (fun z h ↦ hsubR z (by simpa using h)) hsubL
    · refine htheta (cycleArc G hL k i₂ h1 h2) (cycleArc G hL j₁ j₂ h3 h4) q₂L q₂R.reverse
        (cycleArc_isPath G hL _ _ _ _) (cycleArc_isPath G hL _ _ _ _) hq₂L hq₂R.reverse
        (by simp only [cycleArc_length, Nat.even_iff]; rw [Nat.odd_iff] at hrLo; omega)
        (by simp only [Walk.length_reverse, cycleArc_length, Nat.even_iff] at he₁ ⊢
            rw [Nat.odd_iff] at hrLo hodd2; omega)
        (fun z h ↦ cycleArc_mem_list G hL _ _ h) (fun z h ↦ cycleArc_mem_list G hL _ _ h)
        (fun z h1' h2' ↦ hord.arc_disjoint_opposite hL h1' h2') hno01.1 hno23.1 hno23.2 hno01.2
        hqL_L (fun z h hL' ↦ hqR_L z (by simpa using h) hL')
        (fun z h1' h2' ↦ hsplit₂ z h1' (by simpa using h2'))
        hsubL (fun z h ↦ hsubR z (by simpa using h))
  · have hdk_pos : 0 < (k + L.length - i₁) % L.length := cyclicDist_pos_of_ne h1 hk (Ne.symm hki)
    have hdk_ne : (k + L.length - i₁) % L.length ≠ (j₁ + L.length - i₁) % L.length := fun heq ↦
      hkj (cyclicDist_inj h1 hk h3 heq)
    have hp1_not_k : L[k]'hk ∉ p₁.support := fun hm ↦
      (hp₁.2.2.2.2.2.2 _ hm (List.getElem_mem hk)).elim
        (fun h ↦ hki (hL.getElem_inj hk h1 h)) (fun h ↦ hkj (hL.getElem_inj hk h3 h))
    rcases lt_or_gt_of_ne hdk_ne with hlt | hgt
    · have hord' : CyclicOrder4 L.length i₁ k j₁ j₂ :=
        ⟨h1, hk, h3, h4, hdk_pos, hlt, hord.2.2.2.2.2.2⟩
      exact leBridge_adjustable_crossed hL hLeven hp₁ he₁ (hR_to_y2 hord'.pairwise_ne.2.2.2.2.1)
        (fun z hz1 hzU ↦ hzU.elim (fun hzS ↦ hp1_not_k (hSp₁ z hzS hz1 ▸ hz1))
          (fun hzR ↦ hdisj12 z hz1 (hsubR z hzR))) h1 h3 hk h4 rfl rfl rfl rfl (Or.inl hord')
    · have hord' : CyclicOrder4 L.length i₁ i₂ j₁ k :=
        ⟨h1, h2, h3, hk, hord.2.2.2.2.1, hord.2.2.2.2.2.1, hgt⟩
      exact leBridge_adjustable_crossed hL hLeven hp₁ he₁
        (hR_to_x2 hord'.pairwise_ne.2.2.2.2.1.symm)
        (fun z hz1 hzU ↦ hzU.elim (fun hzS ↦ hp1_not_k (hSp₁ z hzS hz1 ▸ hz1))
          (fun hzL ↦ hdisj12 z hz1 (hsubL z (by simpa using hzL))))
        h1 h3 hk h2 rfl rfl rfl rfl (Or.inr hord')

/-- **Lemma 4 (`\label{LeBridgeCrossed}`, Figure 1):** Given an even cycle $C$, two crossed bridges
$P_1, P_2$ with $P_1$ even, and an adjustable path $R$ from an internal vertex $y$ of $P_2$ to a
vertex $x \in V(C)$ that is internally disjoint from $P_1$, $C \cup P_1 \cup P_2 \cup R$ contains
a $(0 \bmod 4)$-cycle. -/
theorem leBridgeCrossed {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {x₁ y₁ x₂ y₂ x y : V}
    {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂} {S : Set V}
    (hcross : AreCrossedBridges G L p₁ p₂) (he₁ : Even p₁.length)
    (hR : IsAdjustablePath G x y S)
    (hx : x ∈ L) (hy : y ∈ p₂.support) (hyx₂ : y ≠ x₂) (hyy₂ : y ≠ y₂)
    (hSL : ∀ z ∈ S, z ∈ L → z = x) (hSp₂ : ∀ z ∈ S, z ∈ p₂.support → z = y ∨ z = x)
    (hSp₁ : ∀ z ∈ S, z ∈ p₁.support → z = x) :
    HasCycleDivFour G := by
  rcases hcross with ⟨hp₁, hp₂, hdisj, i₁, j₁, i₂, j₂, hi₁, hj₁, hi₂, hj₂, rfl, rfl, rfl, rfl, hord⟩
  rcases hord with h1 | h2
  · exact leBridgeCrossed_core hL hLeven h1 hp₁ hp₂ hdisj he₁ hR hx hy hyx₂ hyy₂ hSL hSp₂ hSp₁
  · exact leBridgeCrossed_core hL hLeven h2 hp₁ hp₂.symm
      (fun z hz1 hz2 ↦ hdisj z hz1 (by simpa using hz2)) he₁ hR hx (by simpa using hy) hyy₂ hyx₂
      hSL (fun z hzS hz2 ↦ hSp₂ z hzS (by simpa using hz2)) hSp₁

end LeBridgeCrossed

/-! ### 3. Lemma 5: Even-Span Bridges + Adjustable Path -/

section LeBridgeAdjustablePath
variable {V : Type*}

private lemma leBridgeAdjustablePath_crossed_K33 {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) {i₁ i₂ j₁ j₂ : ℕ} (hord : CyclicOrder4 L.length i₁ i₂ j₁ j₂)
    {p₁ : G.Walk (L[i₁]'hord.1) (L[j₁]'hord.2.2.1)}
    {p₂ : G.Walk (L[i₂]'hord.2.1) (L[j₂]'hord.2.2.2.1)} {x y : V} {S : Set V}
    (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂)
    (hdisj12 : ∀ z ∈ p₁.support, z ∉ p₂.support) (hR : IsAdjustablePath G x y S)
    (hx : x ∈ p₁.support) (hxx₁ : x ≠ L[i₁]'hord.1) (hxy₁ : x ≠ L[j₁]'hord.2.2.1)
    (hy : y ∈ p₂.support) (hyx₂ : y ≠ L[i₂]'hord.2.1) (hyy₂ : y ≠ L[j₂]'hord.2.2.2.1)
    (hSL : ∀ z ∈ S, z ∉ L) (hSp₁ : ∀ z ∈ S, z ∈ p₁.support → z = x)
    (hSp₂ : ∀ z ∈ S, z ∈ p₂.support → z = y) :
    HasCycleDivFour G := by
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  have ⟨e12, e13, e14, e23, e24, e34⟩ := hord.pairwise_ne
  obtain ⟨q₁L, q₁R, hq₁L, hq₁R, _, hsub1L, hsub1R, _, _, hspl1⟩ := walk_split_at hp₁.1 hx
  obtain ⟨q₂L, q₂R, hq₂L, hq₂R, _, hsub2L, hsub2R, _, _, hspl2⟩ := walk_split_at hp₂.1 hy
  obtain ⟨r, _, hr, _, _, _, hrS, _⟩ := hR.exists_even_and_odd_path
  have hx_notL : x ∉ L := fun h ↦ (hp₁.2.2.2.2.2.2 x hx h).elim hxx₁ hxy₁
  have hy_notL : y ∉ L := fun h ↦ (hp₂.2.2.2.2.2.2 y hy h).elim hyx₂ hyy₂
  have hxy : x ≠ y := hR.ne
  let f : Fin 3 ⊕ Fin 3 → V
    | .inl 0 => L[i₁]'h1 | .inl 1 => L[j₁]'h3 | .inl 2 => y
    | .inr 0 => L[i₂]'h2 | .inr 1 => L[j₂]'h4 | .inr 2 => x
  have hf : Function.Injective f := fun a b hab ↦ by
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      dsimp only [f] at hab
    all_goals
      first
      | rfl | exact absurd (hL.getElem_inj _ _ hab) (by assumption)
      | exact absurd (hL.getElem_inj _ _ hab).symm (by assumption)
      | exact absurd (by rw [← hab]; exact List.getElem_mem _) hx_notL
      | exact absurd (by rw [hab]; exact List.getElem_mem _) hx_notL
      | exact absurd (by rw [← hab]; exact List.getElem_mem _) hy_notL
      | exact absurd (by rw [hab]; exact List.getElem_mem _) hy_notL
      | exact absurd hab hxy.symm | exact absurd hab hxy
  let Q : (a b : Fin 3) → G.Walk (f (Sum.inl a)) (f (Sum.inr b))
    | 0, 0 => cycleArc G hL i₁ i₂ h1 h2 | 0, 1 => (cycleArc G hL j₂ i₁ h4 h1).reverse
    | 0, 2 => q₁L | 1, 0 => (cycleArc G hL i₂ j₁ h2 h3).reverse
    | 1, 1 => cycleArc G hL j₁ j₂ h3 h4 | 1, 2 => q₁R.reverse
    | 2, 0 => q₂L.reverse | 2, 1 => q₂R | 2, 2 => r.reverse
  have hQ_path : ∀ a b : Fin 3, (Q a b).IsPath := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [Q] <;>
      first | exact cycleArc_isPath G hL _ _ _ _ | exact (cycleArc_isPath G hL _ _ _ _).reverse
            | exact hq₁L | exact hq₁R.reverse | exact hq₂L.reverse | exact hq₂R | exact hr.reverse
  have hno01 := hord.not_mem_arc_endpoints hL; have hno12 := hord.rotate.not_mem_arc_endpoints hL
  have hno23 := hord.rotate.rotate.not_mem_arc_endpoints hL
  have hno30 := hord.rotate.rotate.rotate.not_mem_arc_endpoints hL
  have h1L_L : ∀ z ∈ q₁L.support, z ∈ L → z = L[i₁]'h1 := fun z hz hzL ↦
    (hp₁.2.2.2.2.2.2 z (hsub1L z hz) hzL).resolve_right fun h ↦
      hxy₁ (hspl1 _ (h ▸ hz) (Walk.end_mem_support q₁R)).symm
  have h1R_L : ∀ z ∈ q₁R.support, z ∈ L → z = L[j₁]'h3 := fun z hz hzL ↦
    (hp₁.2.2.2.2.2.2 z (hsub1R z hz) hzL).resolve_left fun h ↦
      hxx₁ (hspl1 _ (Walk.start_mem_support q₁L) (h ▸ hz)).symm
  have h2L_L : ∀ z ∈ q₂L.support, z ∈ L → z = L[i₂]'h2 := fun z hz hzL ↦
    (hp₂.2.2.2.2.2.2 z (hsub2L z hz) hzL).resolve_right fun h ↦
      hyy₂ (hspl2 _ (h ▸ hz) (Walk.end_mem_support q₂R)).symm
  have h2R_L : ∀ z ∈ q₂R.support, z ∈ L → z = L[j₂]'h4 := fun z hz hzL ↦
    (hp₂.2.2.2.2.2.2 z (hsub2R z hz) hzL).resolve_left fun h ↦
      hyx₂ (hspl2 _ (Walk.start_mem_support q₂L) (h ▸ hz)).symm
  have hfwL : ∀ {u : Fin 3 ⊕ Fin 3}, f u ∈ L →
      u = .inl 0 ∨ u = .inl 1 ∨ u = .inr 0 ∨ u = .inr 1 := fun {u} hu ↦ by
    rcases u with u | u <;> fin_cases u <;> simp only [f] at hu
    exacts [.inl rfl, .inr (.inl rfl), absurd hu hy_notL, .inr (.inr (.inl rfl)),
      .inr (.inr (.inr rfl)), absurd hu hx_notL]
  have hfw_notL : ∀ {u : Fin 3 ⊕ Fin 3}, f u ∉ L → u = .inl 2 ∨ u = .inr 2 := fun {u} hu ↦ by
    rcases u with u | u <;> fin_cases u <;>
      first | exact absurd (List.getElem_mem _) hu | exact .inl rfl | exact .inr rfl
  have hQ_arc_L : ∀ (a b : Fin 3), a.val < 2 → b.val < 2 → ∀ z ∈ (Q a b).support, z ∈ L := by
    intro a b ha hb z hz
    fin_cases a <;> fin_cases b <;> try (exfalso; dsimp only at ha hb; omega)
    all_goals dsimp only [Q] at hz; try simp only [Walk.support_reverse, List.mem_reverse] at hz
    all_goals exact cycleArc_mem_list G hL _ _ hz
  have hQ_p1 : ∀ (a : Fin 3), a.val < 2 → ∀ z ∈ (Q a 2).support, z ∈ p₁.support := by
    intro a ha z hz; fin_cases a
    exacts [hsub1L z hz, hsub1R z (by simpa [Q] using hz), absurd ha (by decide)]
  have hQ_p2 : ∀ (b : Fin 3), b.val < 2 → ∀ z ∈ (Q 2 b).support, z ∈ p₂.support := by
    intro b hb z hz; fin_cases b
    exacts [hsub2L z (by simpa [Q] using hz), hsub2R z hz, absurd hb (by decide)]
  have hQ_p1_L : ∀ (a : Fin 3), a.val < 2 → ∀ z ∈ (Q a 2).support, z ∈ L → z = f (.inl a) := by
    intro a ha z hz hzL; fin_cases a
    exacts [h1L_L z hz hzL, h1R_L z (by simpa [Q] using hz) hzL, absurd ha (by decide)]
  have hQ_p2_L : ∀ (b : Fin 3), b.val < 2 → ∀ z ∈ (Q 2 b).support, z ∈ L → z = f (.inr b) := by
    intro b hb z hz hzL; fin_cases b
    exacts [h2L_L z (by simpa [Q] using hz) hzL, h2R_L z hz hzL, absurd hb (by decide)]
  have hQ_avoid : ∀ (a b : Fin 3) (w : Fin 3 ⊕ Fin 3),
      f w ∈ (Q a b).support → w = .inl a ∨ w = .inr b := by
    intro a b w hw
    fin_cases a <;> fin_cases b <;> dsimp only [Q] at hw <;>
      try simp only [Walk.support_reverse, List.mem_reverse] at hw
    · rcases hfwL (cycleArc_mem_list G hL _ _ hw) with rfl | rfl | rfl | rfl
      exacts [.inl rfl, absurd hw hno01.1, .inr rfl, absurd hw hno01.2]
    · rcases hfwL (cycleArc_mem_list G hL _ _ hw) with rfl | rfl | rfl | rfl
      exacts [.inl rfl, absurd hw hno30.2, absurd hw hno30.1, .inr rfl]
    · by_cases hL' : f w ∈ L; · exact .inl (hf (h1L_L _ hw hL'))
      rcases hfw_notL hL' with rfl | rfl; exacts [absurd hy (hdisj12 _ (hsub1L _ hw)), .inr rfl]
    · rcases hfwL (cycleArc_mem_list G hL _ _ hw) with rfl | rfl | rfl | rfl
      exacts [absurd hw hno12.2, .inl rfl, .inr rfl, absurd hw hno12.1]
    · rcases hfwL (cycleArc_mem_list G hL _ _ hw) with rfl | rfl | rfl | rfl
      exacts [absurd hw hno23.1, .inl rfl, absurd hw hno23.2, .inr rfl]
    · by_cases hL' : f w ∈ L; · exact .inl (hf (h1R_L _ hw hL'))
      rcases hfw_notL hL' with rfl | rfl; exacts [absurd hy (hdisj12 _ (hsub1R _ hw)), .inr rfl]
    · by_cases hL' : f w ∈ L; · exact .inr (hf (h2L_L _ hw hL'))
      rcases hfw_notL hL' with rfl | rfl; exacts [.inl rfl, absurd (hsub2L _ hw) (hdisj12 _ hx)]
    · by_cases hL' : f w ∈ L; · exact .inr (hf (h2R_L _ hw hL'))
      rcases hfw_notL hL' with rfl | rfl; exacts [.inl rfl, absurd (hsub2R _ hw) (hdisj12 _ hx)]
    · exact hfw_notL (hSL _ (hrS _ hw))
  have hfrom_avoid : ∀ {a₁ b₁ : Fin 3} {z : V} {w : Fin 3 ⊕ Fin 3},
      z ∈ (Q a₁ b₁).support → z = f w → z = f (.inl a₁) ∨ z = f (.inr b₁) := by
    intro a₁ b₁ z w hz1 rfl; exact (hQ_avoid a₁ b₁ w hz1).imp (congrArg f) (congrArg f)
  have hQ_disj_lt : ∀ (a₁ b₁ a₂ b₂ : Fin 3), a₁.val * 3 + b₁.val < a₂.val * 3 + b₂.val →
      ∀ z : V, z ∈ (Q a₁ b₁).support → z ∈ (Q a₂ b₂).support →
      (z = f (.inl a₁) ∨ z = f (.inr b₁)) ∧ (z = f (.inl a₂) ∨ z = f (.inr b₂)) := by
    intro a₁ b₁ a₂ b₂ hlt z hz1 hz2
    have h1 := a₁.isLt; have h2 := b₁.isLt; have h3 := a₂.isLt; have h4 := b₂.isLt
    by_cases h22 : a₂ = 2 ∧ b₂ = 2
    · rcases h22 with ⟨rfl, rfl⟩
      rw [show Q 2 2 = r.reverse from rfl, Walk.support_reverse, List.mem_reverse] at hz2
      by_cases ha1 : a₁.val < 2
      · by_cases hb1 : b₁.val < 2
        · exact absurd (hQ_arc_L a₁ b₁ ha1 hb1 z hz1) (hSL z (hrS z hz2))
        · obtain rfl : b₁ = 2 := Fin.ext (by omega)
          have hzx := hSp₁ z (hrS z hz2) (hQ_p1 a₁ ha1 z hz1); exact ⟨.inr hzx, .inr hzx⟩
      · obtain rfl : a₁ = 2 := Fin.ext (by omega)
        have hzy := hSp₂ z (hrS z hz2) (hQ_p2 b₁ (by omega) z hz1); exact ⟨.inl hzy, .inl hzy⟩
    by_cases ha2 : a₂ = 2
    · subst ha2; have hb2 : b₂.val < 2 := by have := Fin.val_ne_of_ne fun h ↦ h22 ⟨rfl, h⟩; omega
      by_cases ha1 : a₁ = 2
      · subst ha1; obtain ⟨rfl, rfl⟩ : b₁ = 0 ∧ b₂ = 1 := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        have hzy := hspl2 z (by simpa [Q] using hz1) hz2; exact ⟨.inl hzy, .inl hzy⟩
      have ha1' : a₁.val < 2 := by have := Fin.val_ne_of_ne ha1; omega
      by_cases hb1 : b₁.val < 2
      · have hzw := hQ_p2_L b₂ hb2 z hz2 (hQ_arc_L a₁ b₁ ha1' hb1 z hz1)
        exact ⟨hfrom_avoid hz1 hzw, .inr hzw⟩
      · obtain rfl : b₁ = 2 := Fin.ext (by omega)
        exact absurd (hQ_p2 b₂ hb2 z hz2) (hdisj12 z (hQ_p1 a₁ ha1' z hz1))
    have ha2' : a₂.val < 2 := by have := Fin.val_ne_of_ne ha2; omega
    have ha1' : a₁.val < 2 := by omega
    by_cases hb2 : b₂ = 2
    · subst hb2
      by_cases hb1 : b₁ = 2
      · subst hb1; obtain ⟨rfl, rfl⟩ : a₁ = 0 ∧ a₂ = 1 := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        have hzx := hspl1 z hz1 (by simpa [Q] using hz2); exact ⟨.inr hzx, .inr hzx⟩
      have hb1' : b₁.val < 2 := by have := Fin.val_ne_of_ne hb1; omega
      have hzw := hQ_p1_L a₂ ha2' z hz2 (hQ_arc_L a₁ b₁ ha1' hb1' z hz1)
      exact ⟨hfrom_avoid hz1 hzw, .inl hzw⟩
    have hb2' : b₂.val < 2 := by have := Fin.val_ne_of_ne hb2; omega
    by_cases hb1 : b₁ = 2
    · subst hb1; have hzw := hQ_p1_L a₁ ha1' z hz1 (hQ_arc_L a₂ b₂ ha2' hb2' z hz2)
      exact ⟨.inl hzw, hfrom_avoid hz2 hzw⟩
    have hb1' : b₁.val < 2 := by have := Fin.val_ne_of_ne hb1; omega
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂
    all_goals try (exfalso; dsimp only at hlt ha1' hb1' ha2' hb2'; omega)
    all_goals dsimp only [Q, f] at hz1 hz2 ⊢
    all_goals try simp only [Walk.support_reverse, List.mem_reverse] at hz1 hz2
    · have h := hord.rotate.rotate.rotate.arc_inter_adjacent hL hz2 hz1; exact ⟨.inl h, .inl h⟩
    · have h := hord.arc_inter_adjacent hL hz1 hz2; exact ⟨.inr h, .inr h⟩
    · exact absurd hz2 (fun h ↦ hord.arc_disjoint_opposite hL hz1 h)
    · exact absurd hz1 (fun h ↦ hord.rotate.arc_disjoint_opposite hL hz2 h)
    · have h := hord.rotate.rotate.arc_inter_adjacent hL hz2 hz1; exact ⟨.inr h, .inr h⟩
    · have h := hord.rotate.arc_inter_adjacent hL hz1 hz2; exact ⟨.inl h, .inl h⟩
  have hQ_disj : ∀ (a₁ b₁ a₂ b₂ : Fin 3), (a₁, b₁) ≠ (a₂, b₂) → ∀ z : V,
      z ∈ (Q a₁ b₁).support → z ∈ (Q a₂ b₂).support →
      (z = f (.inl a₁) ∨ z = f (.inr b₁)) ∧ (z = f (.inl a₂) ∨ z = f (.inr b₂)) := by
    intro a₁ b₁ a₂ b₂ hne z hz1 hz2
    have hnc : a₁.val * 3 + b₁.val ≠ a₂.val * 3 + b₂.val := fun h ↦ hne <| by
      rw [show a₁ = a₂ from Fin.ext (by omega), show b₁ = b₂ from Fin.ext (by omega)]
    rcases lt_or_gt_of_ne hnc with hlt | hgt
    exacts [hQ_disj_lt a₁ b₁ a₂ b₂ hlt z hz1 hz2, (hQ_disj_lt a₂ b₂ a₁ b₁ hgt z hz2 hz1).symm]
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hnotL : ∀ {a c : Fin 3}, ¬ K.Adj (.inl a) (.inl c) := by simp [K]
  have hnotR : ∀ {b d : Fin 3}, ¬ K.Adj (.inr b) (.inr d) := by simp [K]
  let P : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄, K.Adj u v → G.Walk (f u) (f v)
    | .inl a, .inr b, _ => Q a b | .inr b, .inl a, _ => (Q a b).reverse
    | .inl _, .inl _, h => absurd h hnotL | .inr _, .inr _, h => absurd h hnotR
  refine hasCycleDivFour_of_isTopologicalMinor_completeBipartiteGraph_fin3 ⟨f, hf, P,
    fun u v h ↦ by rcases u with a | b <;> rcases v with c | d
                   exacts [absurd h hnotL, rfl, by simp [P], absurd h hnotR],
    fun u v h ↦ by rcases u with a | b <;> rcases v with c | d
                   exacts [absurd h hnotL, hQ_path a d, (hQ_path c b).reverse, absurd h hnotR],
    fun u v h w hw ↦ by
      rcases u with a | b <;> rcases v with c | d
      exacts [absurd h hnotL, hQ_avoid a d w hw, (hQ_avoid c b w (by simpa [P] using hw)).symm,
        absurd h hnotR],
    fun u₁ v₁ u₂ v₂ h₁ h₂ hne z hz1 hz2 ↦ by
      rcases u₁ with a₁ | b₁ <;> rcases v₁ with c₁ | d₁ <;>
        (try exact absurd h₁ hnotL) <;> (try exact absurd h₁ hnotR)
      all_goals
        rcases u₂ with a₂ | b₂ <;> rcases v₂ with c₂ | d₂ <;>
          (try exact absurd h₂ hnotL) <;> (try exact absurd h₂ hnotR)
      · exact hQ_disj a₁ d₁ a₂ d₂ (fun h ↦ hne (by cases h; rfl)) z hz1 hz2
      · have h := hQ_disj a₁ d₁ c₂ b₂ (fun h ↦ hne (by cases h; exact Sym2.eq_swap)) z hz1
          (by simpa [P] using hz2); exact ⟨h.1, h.2.symm⟩
      · have h := hQ_disj c₁ b₁ a₂ d₂ (fun h ↦ hne (by cases h; exact Sym2.eq_swap)) z
          (by simpa [P] using hz1) hz2; exact ⟨h.1.symm, h.2⟩
      · have h := hQ_disj c₁ b₁ c₂ b₂ (fun h ↦ hne (by cases h; rfl)) z
          (by simpa [P] using hz1) (by simpa [P] using hz2); exact ⟨h.1.symm, h.2.symm⟩⟩

private lemma leBridgeAdjustablePath_uncrossed_No {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) (hLeven : Even L.length) {i₁ j₁ i₂ j₂ : ℕ}
    (hord : CyclicOrder4 L.length i₁ j₁ i₂ j₂)
    {p₁ : G.Walk (L[i₁]'hord.1) (L[j₁]'hord.2.1)}
    {p₂ : G.Walk (L[i₂]'hord.2.2.1) (L[j₂]'hord.2.2.2.1)} {x y : V} {S : Set V}
    (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂)
    (hdisj12 : ∀ z ∈ p₁.support, z ∉ p₂.support)
    (hspan₁ : Even (cycleSpan L i₁ j₁)) (hspan₂ : Even (cycleSpan L i₂ j₂))
    (ho₁ : Odd p₁.length) (ho₂ : Odd p₂.length) (hR : IsAdjustablePath G x y S)
    (hx : x ∈ p₁.support) (hxx₁ : x ≠ L[i₁]'hord.1) (hxy₁ : x ≠ L[j₁]'hord.2.1)
    (hy : y ∈ p₂.support) (hyx₂ : y ≠ L[i₂]'hord.2.2.1)
    (hSL : ∀ z ∈ S, z ∉ L) (hSp₁ : ∀ z ∈ S, z ∈ p₁.support → z = x)
    (hSp₂ : ∀ z ∈ S, z ∈ p₂.support → z = y) :
    HasCycleDivFour G := by
  classical
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  have hmkCyc : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length)
      {p : G.Walk (L[a]'ha) (L[b]'hb)}, IsCycleBridge G L p → Even (cycleSpan L a b) →
      Odd p.length → ((cycleArc G hL a b ha hb).append p.reverse).IsCycle ∧
        Odd ((cycleArc G hL a b ha hb).append p.reverse).length := by
    intro a b ha hb p hp hsp hop
    have hne_w : cycleArc G hL a b ha hb ≠ p := fun heq ↦ by
      have hpos_e : 0 < p.edges.length := by rw [Walk.length_edges]; have := hp.2.1; omega
      exact hp.2.2.2.2.2.1 _ (List.getElem_mem hpos_e)
        (cycleArc_edges_subset G hL ha hb (heq ▸ List.getElem_mem hpos_e))
    have hae := (even_cycleArc_length_iff_even_cycleSpan hL hLeven ha hb).mpr hsp
    refine ⟨isCycle_append_reverse_of_internallyDisjoint hp.2.2.2.2.1
      (cycleArc_isPath G hL a b ha hb) hp.1 hne_w
      (fun z hza hzp ↦ hp.2.2.2.2.2.2 z hzp (cycleArc_mem_list G hL ha hb hza)), ?_⟩
    rw [Walk.length_append, Walk.length_reverse]
    rw [Nat.even_iff] at hae; rw [Nat.odd_iff] at hop ⊢; omega
  obtain ⟨hc₁, ho_c₁⟩ := hmkCyc h1 h2 hp₁ hspan₁ ho₁
  obtain ⟨hc₂, ho_c₂⟩ := hmkCyc h3 h4 hp₂ hspan₂ ho₂
  let c₁ := (cycleArc G hL i₁ j₁ h1 h2).append p₁.reverse
  let c₂ := (cycleArc G hL i₂ j₂ h3 h4).append p₂.reverse
  have hx_c₁ : x ∈ c₁.support := (Walk.mem_support_append_iff _ _).mpr (Or.inr (by simpa using hx))
  have hy₁_c₁ : L[j₁]'h2 ∈ c₁.support :=
    (Walk.mem_support_append_iff _ _).mpr (Or.inl (Walk.end_mem_support _))
  have hy_c₂ : y ∈ c₂.support := (Walk.mem_support_append_iff _ _).mpr (Or.inr (by simpa using hy))
  have hx_notL : x ∉ L := fun h ↦ (hp₁.2.2.2.2.2.2 x hx h).elim hxx₁ hxy₁
  have hsplit13 := cycleArc_split G hL h1 h2 h3 (le_of_lt hord.2.2.2.2.2.1)
  have hR₁ : IsAdjustablePath G x (L[i₂]'h3)
      ({z | z ∈ p₁.support} ∪ {z | z ∈ (cycleArc G hL i₁ i₂ h1 h3).support}) :=
    ⟨x, L[j₁]'h2, c₁.rotate x hx_c₁, .nil, cycleArc G hL j₁ i₂ h2 h3, hc₁.rotate hx_c₁,
      by rw [Walk.length_rotate]; exact ho_c₁, (Walk.mem_support_rotate_iff _ _ _).mpr hy₁_c₁,
      .nil, cycleArc_isPath G hL j₁ i₂ h2 h3, fun _ hz _ ↦ by simpa using hz,
      fun z hza hzc ↦ ((Walk.mem_support_append_iff _ _).mp
        ((Walk.mem_support_rotate_iff _ _ _).mp hzc)).elim (hord.arc_inter_adjacent hL · hza)
        fun h ↦ (hp₁.2.2.2.2.2.2 z (by simpa using h)
          (cycleArc_mem_list G hL h2 h3 hza)).resolve_left fun he ↦
          hord.rotate.arc_disjoint_opposite hL (he ▸ hza) (Walk.end_mem_support _),
      fun _ hz1 hz2 ↦ hx_notL ((by simpa using hz1 : _ = x) ▸ cycleArc_mem_list G hL h2 h3 hz2),
      fun z hzc ↦ ((Walk.mem_support_append_iff _ _).mp
        ((Walk.mem_support_rotate_iff _ _ _).mp hzc)).elim
        (fun h ↦ .inr ((hsplit13.2.1 z).mp ((Walk.mem_support_append_iff _ _).mpr (.inl h))))
        (fun h ↦ .inl (by simpa using h)),
      fun _ hz ↦ .inl ((by simpa using hz : _ = x) ▸ hx),
      fun z hz ↦ .inr ((hsplit13.2.1 z).mp ((Walk.mem_support_append_iff _ _).mpr (.inr hz)))⟩
  have hR₂ : IsAdjustablePath G (L[i₂]'h3) y
      ({z | z ∈ p₂.support} ∪ {z | z ∈ (cycleArc G hL i₂ j₂ h3 h4).support}) :=
    ⟨L[i₂]'h3, y, c₂, .nil, .nil, hc₂, ho_c₂, hy_c₂, .nil, .nil,
      fun _ hz _ ↦ by simpa using hz, fun _ hz _ ↦ by simpa using hz,
      fun _ h1 h2 ↦ hyx₂ ((by simpa using h2 : _ = y).symm.trans (by simpa using h1)),
      fun z hzc ↦ ((Walk.mem_support_append_iff _ _).mp hzc).elim .inr
        (fun h ↦ .inl (by simpa using h)),
      fun z hz ↦ .inr (by rw [(by simpa using hz : z = L[i₂]'h3)]; exact Walk.start_mem_support _),
      fun _ hz ↦ .inl ((by simpa using hz : _ = y) ▸ hy)⟩
  refine hasCycleDivFour_of_oddNecklace
    (fun h ↦ hx_notL (by rw [h]; exact List.getElem_mem h3)) hyx₂.symm hR.ne.symm ?_
    (fun z ⟨hz2, hzS⟩ ↦ hz2.elim (hSp₂ z hzS)
      fun h ↦ absurd (cycleArc_mem_list G hL h3 h4 h) (hSL z hzS))
    (fun z ⟨hzS, hz1⟩ ↦ hz1.elim (hSp₁ z hzS)
      fun h ↦ absurd (cycleArc_mem_list G hL h1 h3 h) (hSL z hzS))
    hR₁ hR₂ hR.symm
  rintro z ⟨hz1, hz2⟩
  rcases hz1 with hzp1 | hza13 <;> rcases hz2 with hzp2 | hza2
  · exact absurd hzp2 (hdisj12 z hzp1)
  · rcases hp₁.2.2.2.2.2.2 z hzp1 (cycleArc_mem_list G hL h3 h4 hza2) with rfl | rfl
    · exact absurd (Walk.start_mem_support _) (fun h ↦ hord.arc_disjoint_opposite hL h hza2)
    · exact absurd (Walk.end_mem_support _) (fun h ↦ hord.arc_disjoint_opposite hL h hza2)
  · rcases hp₂.2.2.2.2.2.2 z hzp2 (cycleArc_mem_list G hL h1 h3 hza13) with rfl | rfl
    · rfl
    · obtain ⟨k, hk, heq, hle⟩ := (cycleArc_mem_support_iff G hL h1 h3 _).mp hza13
      obtain rfl : j₂ = k := hL.getElem_inj h4 hk heq; have := hord.2.2.2.2.2.2; omega
  · rcases (Walk.mem_support_append_iff _ _).mp ((hsplit13.2.1 z).mpr hza13) with hza1 | hza23
    · exact absurd hza2 (fun h ↦ hord.arc_disjoint_opposite hL hza1 h)
    · exact hord.rotate.arc_inter_adjacent hL hza23 hza2

/-- **Lemma 5 (`\label{LeBridgeAdjustablePath}`, Figure 2):** Two vertex-disjoint bridges of even
span on an even cycle joined between their interiors by an adjustable path avoiding the cycle
produce a cycle of length divisible by $4$. -/
theorem leBridgeAdjustablePath {G : SimpleGraph V} {L : List V} (hL : IsCycleList G L)
    (hLeven : Even L.length) {x₁ y₁ x₂ y₂ x y : V}
    {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂} {S : Set V}
    (hp₁ : IsCycleBridge G L p₁) (hp₂ : IsCycleBridge G L p₂)
    (hdisj12 : ∀ z ∈ p₁.support, z ∉ p₂.support)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : i₁ < L.length) (hj₁ : j₁ < L.length)
    (hi₂ : i₂ < L.length) (hj₂ : j₂ < L.length)
    (hx₁ : L[i₁]'hi₁ = x₁) (hy₁ : L[j₁]'hj₁ = y₁)
    (hx₂ : L[i₂]'hi₂ = x₂) (hy₂ : L[j₂]'hj₂ = y₂)
    (hspan₁ : Even (cycleSpan L i₁ j₁)) (hspan₂ : Even (cycleSpan L i₂ j₂))
    (hR : IsAdjustablePath G x y S)
    (hx : x ∈ p₁.support) (hxx₁ : x ≠ x₁) (hxy₁ : x ≠ y₁)
    (hy : y ∈ p₂.support) (hyx₂ : y ≠ x₂) (hyy₂ : y ≠ y₂)
    (hSL : ∀ z ∈ S, z ∉ L) (hSp₁ : ∀ z ∈ S, z ∈ p₁.support → z = x)
    (hSp₂ : ∀ z ∈ S, z ∈ p₂.support → z = y) :
    HasCycleDivFour G := by
  subst hx₁ hy₁ hx₂ hy₂
  have d23 : (i₂ + L.length - i₁) % L.length ≠ (j₂ + L.length - i₁) % L.length := fun h ↦
    hp₂.2.2.2.2.1 (by have := cyclicDist_inj hi₁ hi₂ hj₂ h; subst this; rfl)
  wlog h23 : (i₂ + L.length - i₁) % L.length < (j₂ + L.length - i₁) % L.length generalizing
      i₂ j₂ hi₂ hj₂ p₂
  · exact this hj₂ hi₂ (by rwa [cycleSpan_comm]) hyy₂ hyx₂ hp₂.symm (by simpa using hy)
      (fun z hS h2 ↦ hSp₂ z hS (by simpa using h2))
      (fun z h1 h2 ↦ hdisj12 z h1 (by simpa using h2)) d23.symm (by omega)
  by_cases hc1 : CyclicOrder4 L.length i₁ i₂ j₁ j₂
  · exact leBridgeAdjustablePath_crossed_K33 hL hc1 hp₁ hp₂ hdisj12 hR hx hxx₁ hxy₁ hy hyx₂ hyy₂
      hSL hSp₁ hSp₂
  by_cases he₁ : Even p₁.length
  · exact leBridge_even_span hL hLeven hp₁ he₁ hi₁ hj₁ rfl rfl hspan₁
  by_cases he₂ : Even p₂.length
  · exact leBridge_even_span hL hLeven hp₂ he₂ hi₂ hj₂ rfl rfl hspan₂
  have ho₁ : Odd p₁.length := by rw [Nat.even_iff] at he₁; rw [Nat.odd_iff]; omega
  have ho₂ : Odd p₂.length := by rw [Nat.even_iff] at he₂; rw [Nat.odd_iff]; omega
  have d1_pos := cyclicDist_pos_of_ne hi₁ hj₁ fun h ↦ hp₁.2.2.2.2.1 (by subst h; rfl)
  have d2_pos := cyclicDist_pos_of_ne hi₁ hi₂ fun h ↦
    hdisj12 _ (Walk.start_mem_support p₁) (h ▸ Walk.start_mem_support p₂)
  have d12 : (j₁ + L.length - i₁) % L.length ≠ (i₂ + L.length - i₁) % L.length := fun h ↦
    hdisj12 _ (Walk.end_mem_support p₁)
      (by have heq := cyclicDist_inj hi₁ hj₁ hi₂ h; subst heq; exact Walk.start_mem_support p₂)
  have d13 : (j₁ + L.length - i₁) % L.length ≠ (j₂ + L.length - i₁) % L.length := fun h ↦
    hdisj12 _ (Walk.end_mem_support p₁)
      (by have heq := cyclicDist_inj hi₁ hj₁ hj₂ h; subst heq; exact Walk.end_mem_support p₂)
  by_cases hlt : (j₁ + L.length - i₁) % L.length < (i₂ + L.length - i₁) % L.length
  · exact leBridgeAdjustablePath_uncrossed_No hL hLeven ⟨hi₁, hj₁, hi₂, hj₂, d1_pos, hlt, h23⟩
      hp₁ hp₂ hdisj12 hspan₁ hspan₂ ho₁ ho₂ hR hx hxx₁ hxy₁ hy hyx₂ hSL hSp₁ hSp₂
  · have hj2_lt : (j₂ + L.length - i₁) % L.length < (j₁ + L.length - i₁) % L.length := by
      by_contra hge; exact hc1 ⟨hi₁, hi₂, hj₁, hj₂, d2_pos, by omega, by omega⟩
    exact leBridgeAdjustablePath_uncrossed_No hL hLeven
      (show CyclicOrder4 L.length i₁ i₂ j₂ j₁ from
        ⟨hi₁, hi₂, hj₂, hj₁, d2_pos, h23, hj2_lt⟩).rotate.rotate.rotate
      hp₁.symm hp₂ (fun z h1 h2 ↦ hdisj12 z (by simpa using h1) h2) (by rwa [cycleSpan_comm])
      hspan₂ (by simpa using ho₁) ho₂ hR (by simpa using hx) hxy₁ hxx₁ hy hyx₂ hSL
      (fun z hS h1 ↦ hSp₁ z hS (by simpa using h1)) hSp₂

end LeBridgeAdjustablePath

/-! ### 4. Lemma 6: Two Odd Cycles Congruent Modulo $4$ -/

section LeTwoCycleBridge
variable {V : Type*}

/-- **Lemma 6(1):** Two vertex-disjoint odd cycles of equal length
modulo $4$ joined by two vertex-disjoint paths whose lengths have even sum produce a
$(0 \bmod 4)$-cycle. -/
theorem leTwoCycleBridge_disjoint {G : SimpleGraph V} {C₁ C₂ : List V}
    (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂)
    (hodd₁ : Odd C₁.length) (hodd₂ : Odd C₂.length) (hmod : C₁.length % 4 = C₂.length % 4)
    (hdisjC : ∀ z ∈ C₁, z ∉ C₂) {x₁ y₁ x₂ y₂ : V}
    {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hx₁ : x₁ ∈ C₁) (hy₁ : y₁ ∈ C₂) (hx₂ : x₂ ∈ C₁) (hy₂ : y₂ ∈ C₂)
    (h1C : ∀ z ∈ p₁.support, (z ∈ C₁ → z = x₁) ∧ (z ∈ C₂ → z = y₁))
    (h2C : ∀ z ∈ p₂.support, (z ∈ C₁ → z = x₂) ∧ (z ∈ C₂ → z = y₂))
    (hdisjP : ∀ z ∈ p₁.support, z ∉ p₂.support) (heven : Even (p₁.length + p₂.length)) :
    HasCycleDivFour G := by
  have hx12 : x₁ ≠ x₂ := fun h ↦ hdisjP x₁ p₁.start_mem_support (h ▸ p₂.start_mem_support)
  have hy12 : y₁ ≠ y₂ := fun h ↦ hdisjP y₁ p₁.end_mem_support (h ▸ p₂.end_mem_support)
  obtain ⟨q₁e, q₁o, hq₁e, hq₁o, he₁, ho₁, hs₁, hq₁eC, hq₁oC⟩ :=
    hC₁.exists_even_and_odd_arc hodd₁ hx₁ hx₂ hx12
  obtain ⟨q₂e, q₂o, hq₂e, hq₂o, he₂, ho₂, hs₂, hq₂eC, hq₂oC⟩ :=
    hC₂.exists_even_and_odd_arc hodd₂ hy₁ hy₂ hy12
  have hmk : ∀ (q₁ : G.Walk x₁ x₂) (q₂ : G.Walk y₁ y₂), q₁.IsPath → q₂.IsPath →
      (∀ z ∈ q₁.support, z ∈ C₁) → (∀ z ∈ q₂.support, z ∈ C₂) →
      4 ∣ p₁.length + q₂.length + (q₁.length + p₂.length) → HasCycleDivFour G := by
    intro q₁ q₂ hq₁ hq₂ hq1C hq2C hdvd
    have hw₁ := isPath_append_of_support_inter hp₁ hq₂ fun z hz1 hz2 ↦ (h1C z hz1).2 (hq2C z hz2)
    have hw₂ := isPath_append_of_support_inter hq₁ hp₂ fun z hz1 hz2 ↦ (h2C z hz2).1 (hq1C z hz1)
    have hdisjW : ∀ z ∈ (p₁.append q₂).support, z ∈ (q₁.append p₂).support → z = x₁ ∨ z = y₂ := by
      intro z hz1 hz2
      rcases (Walk.mem_support_append_iff p₁ q₂).mp hz1 with hzp1 | hzq2 <;>
        rcases (Walk.mem_support_append_iff q₁ p₂).mp hz2 with hzq1 | hzp2
      exacts [.inl ((h1C z hzp1).1 (hq1C z hzq1)), absurd hzp2 (hdisjP z hzp1),
        absurd (hq2C z hzq2) (hdisjC z (hq1C z hzq1)), .inr ((h2C z hzp2).2 (hq2C z hzq2))]
    have hlen2 : 2 ≤ (p₁.append q₂).length := by
      cases p₁ with | nil => exact absurd hy₁ (hdisjC x₁ hx₁) | cons _ _ =>
        cases q₂ with | nil => exact absurd rfl hy12 | cons _ _ => simp [Walk.length_append]; omega
    exact ⟨x₁, (p₁.append q₂).append (q₁.append p₂).reverse,
      isCycle_append_reverse_of_internallyDisjoint (fun h ↦ hdisjC x₁ hx₁ (by rw [h]; exact hy₂))
        hw₁ hw₂ (ne_of_two_le_length_of_internallyDisjoint hw₁ hlen2 hdisjW) hdisjW,
      by rw [Walk.length_append, Walk.length_reverse, Walk.length_append, Walk.length_append]
         exact hdvd⟩
  rw [Nat.even_iff] at heven he₁ he₂; rw [Nat.odd_iff] at hodd₁ hodd₂ ho₁ ho₂
  by_cases hd : 4 ∣ p₁.length + q₂e.length + (q₁e.length + p₂.length)
  · exact hmk q₁e q₂e hq₁e hq₂e hq₁eC hq₂eC hd
  · exact hmk q₁o q₂o hq₁o hq₂o hq₁oC hq₂oC (by omega)

/-- **Lemma 6(2):** Two odd cycles of equal length modulo $4$ sharing
a single vertex $x$ joined by an even path avoiding $x$ produce a $(0 \bmod 4)$-cycle. -/
theorem leTwoCycleBridge_one_vertex {G : SimpleGraph V} {C₁ C₂ : List V}
    (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂)
    (hodd₁ : Odd C₁.length) (hodd₂ : Odd C₂.length) (hmod : C₁.length % 4 = C₂.length % 4)
    {x : V} (hxC₁ : x ∈ C₁) (hxC₂ : x ∈ C₂) (hinterC : ∀ z ∈ C₁, z ∈ C₂ → z = x)
    {x₁ y₁ : V} {p₁ : G.Walk x₁ y₁} (hp₁ : p₁.IsPath)
    (hx₁ : x₁ ∈ C₁) (hy₁ : y₁ ∈ C₂) (hx₁x : x₁ ≠ x) (hy₁x : y₁ ≠ x)
    (h1C : ∀ z ∈ p₁.support, (z ∈ C₁ → z = x₁) ∧ (z ∈ C₂ → z = y₁))
    (heven : Even p₁.length) :
    HasCycleDivFour G := by
  have hx1y1 : x₁ ≠ y₁ := fun h ↦ hx₁x (hinterC x₁ hx₁ (h ▸ hy₁))
  obtain ⟨q₁e, q₁o, hq₁e, hq₁o, he₁, ho₁, hs₁, hq₁eC, hq₁oC⟩ :=
    hC₁.exists_even_and_odd_arc hodd₁ hx₁ hxC₁ hx₁x
  obtain ⟨q₂e, q₂o, hq₂e, hq₂o, he₂, ho₂, hs₂, hq₂eC, hq₂oC⟩ :=
    hC₂.exists_even_and_odd_arc hodd₂ hy₁ hxC₂ hy₁x
  have hmk : ∀ (q₁ : G.Walk x₁ x) (q₂ : G.Walk y₁ x), q₁.IsPath → q₂.IsPath →
      (∀ z ∈ q₁.support, z ∈ C₁) → (∀ z ∈ q₂.support, z ∈ C₂) →
      4 ∣ p₁.length + q₂.length + q₁.length → HasCycleDivFour G := by
    intro q₁ q₂ hq₁ hq₂ hq1C hq2C hdvd
    have hw₁ := isPath_append_of_support_inter hp₁ hq₂ fun z hz1 hz2 ↦ (h1C z hz1).2 (hq2C z hz2)
    have hdisjW : ∀ z ∈ (p₁.append q₂).support, z ∈ q₁.support → z = x₁ ∨ z = x := fun z hz1 hz2 ↦
      ((Walk.mem_support_append_iff p₁ q₂).mp hz1).elim
        (fun hzp1 ↦ .inl ((h1C z hzp1).1 (hq1C z hz2)))
        (fun hzq2 ↦ .inr (hinterC z (hq1C z hz2) (hq2C z hzq2)))
    have hlen2 : 2 ≤ (p₁.append q₂).length := by
      have h1 : 1 ≤ p₁.length := by cases p₁ with | nil => exact absurd rfl hx1y1 | cons _ _ => simp
      have h2 : 1 ≤ q₂.length := by cases q₂ with | nil => exact absurd rfl hy₁x | cons _ _ => simp
      rw [Walk.length_append]; omega
    exact ⟨x₁, (p₁.append q₂).append q₁.reverse,
      isCycle_append_reverse_of_internallyDisjoint hx₁x hw₁ hq₁
        (ne_of_two_le_length_of_internallyDisjoint hw₁ hlen2 hdisjW) hdisjW,
      by simpa [Walk.length_append, Walk.length_reverse] using hdvd⟩
  rw [Nat.even_iff] at heven he₁ he₂; rw [Nat.odd_iff] at hodd₁ hodd₂ ho₁ ho₂
  by_cases hd : 4 ∣ p₁.length + q₂e.length + q₁e.length
  · exact hmk q₁e q₂e hq₁e hq₂e hq₁eC hq₂eC hd
  · exact hmk q₁o q₂o hq₁o hq₂o hq₁oC hq₂oC (by omega)

/-- **Lemma 6(3):** Two vertex-disjoint odd cycles of equal length
modulo $4$ joined by three vertex-disjoint paths produce a $(0 \bmod 4)$-cycle. -/
theorem leTwoCycleBridge_three_paths {G : SimpleGraph V} {C₁ C₂ : List V}
    (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂)
    (hodd₁ : Odd C₁.length) (hodd₂ : Odd C₂.length) (hmod : C₁.length % 4 = C₂.length % 4)
    (hdisjC : ∀ z ∈ C₁, z ∉ C₂) {x₁ y₁ x₂ y₂ x₃ y₃ : V}
    {p₁ : G.Walk x₁ y₁} {p₂ : G.Walk x₂ y₂} {p₃ : G.Walk x₃ y₃}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (hx₁ : x₁ ∈ C₁) (hy₁ : y₁ ∈ C₂) (hx₂ : x₂ ∈ C₁) (hy₂ : y₂ ∈ C₂)
    (hx₃ : x₃ ∈ C₁) (hy₃ : y₃ ∈ C₂)
    (h1C : ∀ z ∈ p₁.support, (z ∈ C₁ → z = x₁) ∧ (z ∈ C₂ → z = y₁))
    (h2C : ∀ z ∈ p₂.support, (z ∈ C₁ → z = x₂) ∧ (z ∈ C₂ → z = y₂))
    (h3C : ∀ z ∈ p₃.support, (z ∈ C₁ → z = x₃) ∧ (z ∈ C₂ → z = y₃))
    (hd12 : ∀ z ∈ p₁.support, z ∉ p₂.support) (hd23 : ∀ z ∈ p₂.support, z ∉ p₃.support)
    (hd13 : ∀ z ∈ p₁.support, z ∉ p₃.support) :
    HasCycleDivFour G := by
  have hpar : Even (p₁.length + p₂.length) ∨ Even (p₂.length + p₃.length) ∨
      Even (p₁.length + p₃.length) := by simp only [Nat.even_iff]; omega
  rcases hpar with h | h | h
  exacts [leTwoCycleBridge_disjoint hC₁ hC₂ hodd₁ hodd₂ hmod hdisjC hp₁ hp₂ hx₁ hy₁ hx₂ hy₂
      h1C h2C hd12 h,
    leTwoCycleBridge_disjoint hC₁ hC₂ hodd₁ hodd₂ hmod hdisjC hp₂ hp₃ hx₂ hy₂ hx₃ hy₃
      h2C h3C hd23 h,
    leTwoCycleBridge_disjoint hC₁ hC₂ hodd₁ hodd₂ hmod hdisjC hp₁ hp₃ hx₁ hy₁ hx₃ hy₃
      h1C h3C hd13 h]

end LeTwoCycleBridge

/-! ### 5. Lemma 7: Three Odd Cycles Linked Cyclically -/

section LeThreeCycleBridge
variable {V : Type*}

/-- **Lemma 7 (`\label{LeThreeCycleBridge}`, Figure 3):** Three odd cycles of equal length modulo
$4$ pairwise intersecting at a single vertex $x$, together with three pairwise internally-disjoint
paths $P_1, P_2, P_3$ linking $C_1 \to C_2$, $C_2 \to C_3$, $C_3 \to C_1$ while avoiding the third
cycle, produce a $(0 \bmod 4)$-cycle. -/
theorem leThreeCycleBridge {G : SimpleGraph V} {C₁ C₂ C₃ : List V}
    (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂) (hC₃ : IsCycleList G C₃)
    (hodd₁ : Odd C₁.length) (hodd₂ : Odd C₂.length) (hodd₃ : Odd C₃.length)
    (hmod12 : C₁.length % 4 = C₂.length % 4) (hmod23 : C₂.length % 4 = C₃.length % 4)
    {x : V} (hxC₁ : x ∈ C₁) (hxC₂ : x ∈ C₂) (hxC₃ : x ∈ C₃)
    (hinter12 : ∀ z ∈ C₁, z ∈ C₂ → z = x) (hinter23 : ∀ z ∈ C₂, z ∈ C₃ → z = x)
    (hinter31 : ∀ z ∈ C₃, z ∈ C₁ → z = x)
    {y₁ z₂ y₂ z₃ y₃ z₁ : V}
    {p₁ : G.Walk y₁ z₂} {p₂ : G.Walk y₂ z₃} {p₃ : G.Walk y₃ z₁}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (hy₁ : y₁ ∈ C₁) (hz₂ : z₂ ∈ C₂) (hy₂ : y₂ ∈ C₂) (hz₃ : z₃ ∈ C₃) (hy₃ : y₃ ∈ C₃) (hz₁ : z₁ ∈ C₁)
    (h1av : ∀ z ∈ p₁.support, z ∉ C₃) (h2av : ∀ z ∈ p₂.support, z ∉ C₁)
    (h3av : ∀ z ∈ p₃.support, z ∉ C₂)
    (h1C : ∀ z ∈ p₁.support, (z ∈ C₁ → z = y₁) ∧ (z ∈ C₂ → z = z₂))
    (h2C : ∀ z ∈ p₂.support, (z ∈ C₂ → z = y₂) ∧ (z ∈ C₃ → z = z₃))
    (h3C : ∀ z ∈ p₃.support, (z ∈ C₃ → z = y₃) ∧ (z ∈ C₁ → z = z₁))
    (hd12 : ∀ z ∈ p₁.support, z ∈ p₂.support → (z = y₁ ∨ z = z₂) ∧ (z = y₂ ∨ z = z₃))
    (hd23 : ∀ z ∈ p₂.support, z ∈ p₃.support → (z = y₂ ∨ z = z₃) ∧ (z = y₃ ∨ z = z₁))
    (hd31 : ∀ z ∈ p₃.support, z ∈ p₁.support → (z = y₃ ∨ z = z₁) ∧ (z = y₁ ∨ z = z₂)) :
    HasCycleDivFour G := by
  have hy₁x : y₁ ≠ x := fun h ↦ h1av y₁ (Walk.start_mem_support p₁) (h ▸ hxC₃)
  have hz₂x : z₂ ≠ x := fun h ↦ h1av z₂ (Walk.end_mem_support p₁) (h ▸ hxC₃)
  have hy₂x : y₂ ≠ x := fun h ↦ h2av y₂ (Walk.start_mem_support p₂) (h ▸ hxC₁)
  have hz₃x : z₃ ≠ x := fun h ↦ h2av z₃ (Walk.end_mem_support p₂) (h ▸ hxC₁)
  have hy₃x : y₃ ≠ x := fun h ↦ h3av y₃ (Walk.start_mem_support p₃) (h ▸ hxC₂)
  have hz₁x : z₁ ≠ x := fun h ↦ h3av z₁ (Walk.end_mem_support p₃) (h ▸ hxC₂)
  have hmod31 : C₃.length % 4 = C₁.length % 4 := (hmod12.trans hmod23).symm
  by_cases he₁ : Even p₁.length
  · exact leTwoCycleBridge_one_vertex hC₁ hC₂ hodd₁ hodd₂ hmod12 hxC₁ hxC₂ hinter12 hp₁
      hy₁ hz₂ hy₁x hz₂x h1C he₁
  by_cases he₂ : Even p₂.length
  · exact leTwoCycleBridge_one_vertex hC₂ hC₃ hodd₂ hodd₃ hmod23 hxC₂ hxC₃ hinter23 hp₂
      hy₂ hz₃ hy₂x hz₃x h2C he₂
  by_cases he₃ : Even p₃.length
  · exact leTwoCycleBridge_one_vertex hC₃ hC₁ hodd₃ hodd₁ hmod31 hxC₃ hxC₁ hinter31 hp₃
      hy₃ hz₁ hy₃x hz₁x h3C he₃
  have ho₁ : Odd p₁.length := Nat.not_even_iff_odd.mp he₁
  have ho₂ : Odd p₂.length := Nat.not_even_iff_odd.mp he₂
  have ho₃ : Odd p₃.length := Nat.not_even_iff_odd.mp he₃
  have heven_arc : ∀ {Ca Cb Cc : List V} (hCa : IsCycleList G Ca) (hCc : IsCycleList G Cc),
      Odd Ca.length → Odd Cc.length → Ca.length % 4 = Cc.length % 4 →
      x ∈ Ca → x ∈ Cc → (∀ z ∈ Ca, z ∈ Cc → z = x) → (∀ z ∈ Cb, z ∈ Ca → z = x) →
      (∀ z ∈ Cb, z ∈ Cc → z = x) → ∀ {u v₁ v₂ w : V} {pa : G.Walk u v₁} {a : G.Walk v₁ v₂}
      {pb : G.Walk v₂ w}, pa.IsPath → a.IsPath → pb.IsPath → Odd pa.length → Even a.length →
      Odd pb.length → u ∈ Ca → w ∈ Cc → u ≠ x → w ≠ x → (∀ z ∈ a.support, z ∈ Cb) → x ∉ a.support →
      (∀ z ∈ pa.support, z ∉ Cc) → (∀ z ∈ pb.support, z ∉ Ca) →
      (∀ z ∈ pa.support, (z ∈ Ca → z = u) ∧ (z ∈ Cb → z = v₁)) →
      (∀ z ∈ pb.support, (z ∈ Cb → z = v₂) ∧ (z ∈ Cc → z = w)) →
      (∀ z ∈ pa.support, z ∈ pb.support → (z = u ∨ z = v₁) ∧ (z = v₂ ∨ z = w)) →
      HasCycleDivFour G := by
    intro Ca Cb Cc hCa hCc hoa hoc hmod hxA hxC hintAC hintBA hintBC u v₁ v₂ w pa a pb
      hpa ha hpb hopa hea hopb huA hwC hux hwx haB hxa haCc hbCa hpaC hpbC hdi
    have hpa_a : (pa.append a).IsPath :=
      isPath_append_of_support_inter hpa ha fun z hz1 hz2 ↦ (hpaC z hz1).2 (haB z hz2)
    have hfull : ((pa.append a).append pb).IsPath :=
      isPath_append_of_support_inter hpa_a hpb fun z hz1 hz2 ↦ by
        rcases (Walk.mem_support_append_iff pa a).mp hz1 with hza | hzb
        · rcases hdi z hza hz2 with ⟨hzu | _, hzv2 | hzw⟩
          exacts [absurd (hzu ▸ huA) (hbCa z hz2), absurd (hzu ▸ huA) (hbCa z hz2),
            hzv2, absurd (hzw ▸ hwC) (haCc z hza)]
        · exact (hpbC z hz2).1 (haB z hzb)
    refine leTwoCycleBridge_one_vertex hCa hCc hoa hoc hmod hxA hxC hintAC hfull huA hwC hux hwx
      (fun z hz ↦ ?_) (by
        simp only [Walk.length_append]
        rw [Nat.odd_iff] at hopa hopb; rw [Nat.even_iff] at hea ⊢; omega)
    simp only [Walk.mem_support_append_iff] at hz
    rcases hz with (hza | hzb) | hzc
    exacts [⟨(hpaC z hza).1, fun hzC ↦ absurd hzC (haCc z hza)⟩,
      ⟨fun hzA ↦ absurd (hintBA z (haB z hzb) hzA ▸ hzb) hxa,
        fun hzC ↦ absurd (hintBC z (haB z hzb) hzC ▸ hzb) hxa⟩,
      ⟨fun hzA ↦ absurd hzA (hbCa z hzc), (hpbC z hzc).2⟩]
  have hbr1 : ∀ {a : G.Walk z₁ y₁}, a.IsPath → Even a.length → (∀ z ∈ a.support, z ∈ C₁) →
      x ∉ a.support → HasCycleDivFour G := fun {a} ha he haC hxa ↦
    heven_arc hC₃ hC₂ hodd₃ hodd₂ hmod23.symm hxC₃ hxC₂ (fun z h1 h2 ↦ hinter23 z h2 h1)
      (fun z h1 h2 ↦ hinter31 z h2 h1) hinter12 hp₃ ha hp₁ ho₃ he ho₁ hy₃ hz₂ hy₃x hz₂x
      haC hxa h3av h1av h3C h1C hd31
  have hbr2 : ∀ {a : G.Walk z₂ y₂}, a.IsPath → Even a.length → (∀ z ∈ a.support, z ∈ C₂) →
      x ∉ a.support → HasCycleDivFour G := fun {a} ha he haC hxa ↦
    heven_arc hC₁ hC₃ hodd₁ hodd₃ hmod31.symm hxC₁ hxC₃ (fun z h1 h2 ↦ hinter31 z h2 h1)
      (fun z h1 h2 ↦ hinter12 z h2 h1) hinter23 hp₁ ha hp₂ ho₁ he ho₂ hy₁ hz₃ hy₁x hz₃x
      haC hxa h1av h2av h1C h2C hd12
  have hbr3 : ∀ {a : G.Walk z₃ y₃}, a.IsPath → Even a.length → (∀ z ∈ a.support, z ∈ C₃) →
      x ∉ a.support → HasCycleDivFour G := fun {a} ha he haC hxa ↦
    heven_arc hC₂ hC₁ hodd₂ hodd₁ hmod12.symm hxC₂ hxC₁ (fun z h1 h2 ↦ hinter12 z h2 h1)
      (fun z h1 h2 ↦ hinter23 z h2 h1) hinter31 hp₂ ha hp₃ ho₂ he ho₃ hy₂ hz₁ hy₂x hz₁x
      haC hxa h2av h3av h2C h3C hd23
  have hnil_supp : ∀ {v : V} {C : List V}, v ∈ C → ∀ z ∈ (Walk.nil (G := G) (u := v)).support,
      z ∈ C := fun hv _ hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
  by_cases h1eq : z₁ = y₁
  · subst h1eq; exact hbr1 .nil ⟨0, rfl⟩ (hnil_supp hz₁) (by simpa using hz₁x.symm)
  by_cases h2eq : z₂ = y₂
  · subst h2eq; exact hbr2 .nil ⟨0, rfl⟩ (hnil_supp hz₂) (by simpa using hz₂x.symm)
  by_cases h3eq : z₃ = y₃
  · subst h3eq; exact hbr3 .nil ⟨0, rfl⟩ (hnil_supp hz₃) (by simpa using hz₃x.symm)
  have harc : ∀ {C : List V} (hC : IsCycleList G C) {vz vy : V},
      x ∈ C → vz ∈ C → vy ∈ C → vz ≠ x → vy ≠ x → vz ≠ vy →
      ∃ (a : G.Walk vz vy) (s : G.Walk x vz),
        a.IsPath ∧ s.IsPath ∧ (∀ w ∈ a.support, w ∈ C) ∧ (∀ w ∈ s.support, w ∈ C) ∧
        x ∉ a.support ∧ vy ∉ s.support ∧ (∀ w ∈ s.support, w ∈ a.support → w = vz) := by
    intro C hC vz vy hxC hvz hvy hvzx hvyx hvzy
    obtain ⟨M, hM, ix, iz, iy, hix, hiz, hiy, _, hmem, hgx, hgz, hgy, hdz, hlt⟩ :=
      hC.exists_oriented_three hxC hvz hvy hvzx.symm hvyx.symm hvzy
    have hsp := cycleArc_split G hM hix hiz hiy (le_of_lt hlt)
    refine ⟨(cycleArc G hM iz iy hiz hiy).copy hgz hgy, (cycleArc G hM ix iz hix hiz).copy hgx hgz,
      by simp [cycleArc_isPath], by simp [cycleArc_isPath],
      fun w hw ↦ (hmem w).mp (cycleArc_mem_list G hM hiz hiy (by simpa using hw)),
      fun w hw ↦ (hmem w).mp (cycleArc_mem_list G hM hix hiz (by simpa using hw)),
      fun hxmem ↦ by
        rw [Walk.support_copy, ← hgx] at hxmem
        have := hM.getElem_inj hix hiz (hsp.2.2 _ (Walk.start_mem_support _) hxmem)
        subst this; rw [cyclicDist_self] at hdz; omega,
      fun hymem ↦ by
        rw [Walk.support_copy, ← hgy] at hymem
        obtain ⟨k, hk, heq, hle⟩ := (cycleArc_mem_support_iff G hM hix hiz _).mp hymem
        have := hM.getElem_inj hiy hk heq; subst this; omega,
      fun w hws hwa ↦ by rw [Walk.support_copy] at hws hwa; exact hgz ▸ hsp.2.2 w hws hwa⟩
  obtain ⟨a₁, s₁, ha₁, hs₁, ha₁C, hs₁C, hx_a₁, hy₁_s₁, hsa₁⟩ := harc hC₁ hxC₁ hz₁ hy₁ hz₁x hy₁x h1eq
  obtain ⟨a₂, s₂, ha₂, hs₂, ha₂C, hs₂C, hx_a₂, hy₂_s₂, hsa₂⟩ := harc hC₂ hxC₂ hz₂ hy₂ hz₂x hy₂x h2eq
  obtain ⟨a₃, s₃, ha₃, hs₃, ha₃C, hs₃C, hx_a₃, hy₃_s₃, hsa₃⟩ := harc hC₃ hxC₃ hz₃ hy₃ hz₃x hy₃x h3eq
  by_cases ha₁e : Even a₁.length; · exact hbr1 ha₁ ha₁e ha₁C hx_a₁
  by_cases ha₂e : Even a₂.length; · exact hbr2 ha₂ ha₂e ha₂C hx_a₂
  by_cases ha₃e : Even a₃.length; · exact hbr3 ha₃ ha₃e ha₃C hx_a₃
  have hq₁_path : (a₁.append p₁).IsPath :=
    isPath_append_of_support_inter ha₁ hp₁ fun z hza hzp ↦ (h1C z hzp).1 (ha₁C z hza)
  have hq₂_path : (a₂.append p₂).IsPath :=
    isPath_append_of_support_inter ha₂ hp₂ fun z hza hzp ↦ (h2C z hzp).1 (ha₂C z hza)
  have hq₃_path : (a₃.append p₃).IsPath :=
    isPath_append_of_support_inter ha₃ hp₃ fun z hza hzp ↦ (h3C z hzp).1 (ha₃C z hza)
  let f : Fin 4 → V | 0 => z₁ | 1 => z₂ | 2 => z₃ | 3 => x
  have hf : Function.Injective f := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> dsimp only [f] at huv
    all_goals
      first
      | rfl | exact absurd huv hz₁x | exact absurd huv.symm hz₁x
      | exact absurd huv hz₂x | exact absurd huv.symm hz₂x
      | exact absurd huv hz₃x | exact absurd huv.symm hz₃x
      | exact absurd (hinter12 z₁ hz₁ (huv ▸ hz₂)) hz₁x
      | exact absurd (hinter23 z₂ hz₂ (huv ▸ hz₃)) hz₂x
      | exact absurd (hinter31 z₃ hz₃ (huv ▸ hz₁)) hz₃x
  let P := mkK4Walk (f := f) (a₁.append p₁) (a₃.append p₃).reverse s₁.reverse
    (a₂.append p₂) s₂.reverse s₃.reverse
  have hpath := mkK4Walk_isPath (f := f) hq₁_path hq₃_path.reverse hs₁.reverse
    hq₂_path hs₂.reverse hs₃.reverse
  have hdisj_pp : ∀ {Ca Cc : List V} {u₁ v₁ u₂ v₂ : V} {pa : G.Walk u₁ v₁} {pb : G.Walk u₂ v₂},
      u₁ ∈ Ca → v₂ ∈ Cc → v₁ ≠ u₂ → (∀ z ∈ pa.support, z ∉ Cc) → (∀ z ∈ pb.support, z ∉ Ca) →
      (∀ z ∈ pa.support, z ∈ pb.support → (z = u₁ ∨ z = v₁) ∧ (z = u₂ ∨ z = v₂)) →
      ∀ z ∈ pa.support, z ∉ pb.support := fun hu hv hne haC hbA hd z h1 h2 ↦ by
    rcases hd z h1 h2 with ⟨rfl | rfl, rfl | rfl⟩
    exacts [hbA _ h2 hu, hbA _ h2 hu, hne rfl, haC _ h1 hv]
  have havoid := k4_havoid_of_ordered P (mkK4Walk_symm _ _ _ _ _ _)
    fun u v h hlt w hwu hwv hw ↦ by
    fin_cases u <;> fin_cases v <;> try (exfalso; revert hlt; decide)
    all_goals fin_cases w <;> (try exact absurd rfl hwu) <;> (try exact absurd rfl hwv)
    all_goals simp only [P, mkK4Walk_01, mkK4Walk_02, mkK4Walk_03, mkK4Walk_12, mkK4Walk_13,
      mkK4Walk_23, f, Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff] at hw
    all_goals
      first
      | (rcases hw with hza | hzp
         · first | exact hz₃x (hinter31 _ hz₃ (ha₁C _ hza)) | exact hx_a₁ hza
                 | exact hz₂x (hinter23 _ hz₂ (ha₃C _ hza)) | exact hx_a₃ hza
                 | exact hz₁x (hinter12 _ hz₁ (ha₂C _ hza)) | exact hx_a₂ hza
         · first | exact h1av _ hzp hz₃ | exact h1av _ hzp hxC₃
                 | exact h3av _ hzp hz₂ | exact h3av _ hzp hxC₂
                 | exact h2av _ hzp hz₁ | exact h2av _ hzp hxC₁)
      | exact hz₂x (hinter12 _ (hs₁C _ hw) hz₂) | exact hz₃x (hinter31 _ hz₃ (hs₁C _ hw))
      | exact hz₁x (hinter12 _ hz₁ (hs₂C _ hw)) | exact hz₃x (hinter23 _ (hs₂C _ hw) hz₃)
      | exact hz₁x (hinter31 _ (hs₃C _ hw) hz₁) | exact hz₂x (hinter23 _ hz₂ (hs₃C _ hw))
  have hqs_same : ∀ {Ca : List V} {va vb vc : V} {a : G.Walk va vb} {p : G.Walk vb vc}
      {s : G.Walk x va}, (∀ w ∈ s.support, w ∈ a.support → w = va) → (∀ w ∈ s.support, w ∈ Ca) →
      (∀ w ∈ p.support, w ∈ Ca → w = vb) → vb ∉ s.support →
      ∀ z ∈ (a.append p).support, z ∈ s.support → z = va := fun hsa hsC hpA hvb z h1 h2 ↦
    ((Walk.mem_support_append_iff _ _).mp h1).elim (hsa z h2)
      (fun hzp ↦ absurd (hpA z hzp (hsC z h2) ▸ h2) hvb)
  have hqq_next : ∀ {Ca Cb : List V} {u₁ v₁ u₂ v₂ w₂ : V} {a : G.Walk u₁ v₁}
      {p : G.Walk v₁ u₂} {b : G.Walk u₂ v₂} {q : G.Walk v₂ w₂},
      (∀ z ∈ Ca, z ∈ Cb → z = x) → (∀ z ∈ a.support, z ∈ Ca) → (∀ z ∈ b.support, z ∈ Cb) →
      x ∉ a.support → (∀ z ∈ q.support, z ∉ Ca) → (∀ z ∈ p.support, z ∈ Cb → z = u₂) →
      (∀ z ∈ p.support, z ∉ q.support) →
      ∀ z ∈ (a.append p).support, z ∈ (b.append q).support → z = u₂ :=
    fun hint haA hbB hxa hqA hpB hdp z h1 h2 ↦ by
      rcases (Walk.mem_support_append_iff _ _).mp h1 with ha | hp <;>
        rcases (Walk.mem_support_append_iff _ _).mp h2 with hb | hq
      exacts [absurd (hint z (haA z ha) (hbB z hb) ▸ ha) hxa,
        absurd (haA z ha) (hqA z hq), hpB z hp (hbB z hb), absurd hq (hdp z hp)]
  have hqs_next : ∀ {Ca Cb : List V} {u₁ v₁ u₂ : V} {a : G.Walk u₁ v₁} {p : G.Walk v₁ u₂}
      {s : G.Walk x u₂}, (∀ z ∈ Ca, z ∈ Cb → z = x) → (∀ z ∈ a.support, z ∈ Ca) →
      (∀ z ∈ s.support, z ∈ Cb) → x ∉ a.support → (∀ z ∈ p.support, z ∈ Cb → z = u₂) →
      ∀ z ∈ (a.append p).support, z ∈ s.support → z = u₂ := fun hint haA hsB hxa hpB z h1 h2 ↦
    ((Walk.mem_support_append_iff _ _).mp h1).elim
      (fun hza ↦ absurd (hint z (haA z hza) (hsB z h2) ▸ hza) hxa) (fun hzp ↦ hpB z hzp (hsB z h2))
  have hqs_prev : ∀ {Ca Cc : List V} {u₁ v₁ u₂ v₃ : V} {a : G.Walk u₁ v₁} {p : G.Walk v₁ u₂}
      {s : G.Walk x v₃}, (∀ z ∈ Cc, z ∈ Ca → z = x) → (∀ z ∈ a.support, z ∈ Ca) →
      (∀ z ∈ s.support, z ∈ Cc) → x ∉ a.support → (∀ z ∈ p.support, z ∉ Cc) →
      ∀ z ∈ (a.append p).support, z ∈ s.support → False := fun hint haA hsC hxa hpC z h1 h2 ↦
    ((Walk.mem_support_append_iff _ _).mp h1).elim
      (fun hza ↦ hxa (hint z (hsC z h2) (haA z hza) ▸ hza)) (fun hzp ↦ hpC z hzp (hsC z h2))
  have hdisj_all := k4_hdisj_of_ordered P (mkK4Walk_symm _ _ _ _ _ _)
    fun u₁ v₁ u₂ v₂ h₁ h₂ hlt1 hlt2 hord12 z hz1 hz2 ↦ by
    fin_cases u₁ <;> fin_cases v₁ <;> try (exfalso; revert hlt1; decide)
    all_goals (fin_cases u₂ <;> fin_cases v₂ <;> try (exfalso; revert hlt2; decide))
    all_goals try (exfalso; revert hord12; decide)
    all_goals simp only [P, mkK4Walk_01, mkK4Walk_02, mkK4Walk_03, mkK4Walk_12, mkK4Walk_13,
      mkK4Walk_23, f, Walk.support_reverse, List.mem_reverse] at hz1 hz2 ⊢
    all_goals
      first
      | (have h := hqq_next hinter31 ha₃C ha₁C hx_a₃ h1av (fun w h ↦ (h3C w h).2)
          (hdisj_pp hy₃ hz₂ h1eq h3av h1av hd31) z hz2 hz1; exact ⟨.inl h, .inl h⟩)
      | (have h := hqq_next hinter12 ha₁C ha₂C hx_a₁ h2av (fun w h ↦ (h1C w h).2)
          (hdisj_pp hy₁ hz₃ h2eq h1av h2av hd12) z hz1 hz2; exact ⟨.inr h, .inl h⟩)
      | (have h := hqq_next hinter23 ha₂C ha₃C hx_a₂ h3av (fun w h ↦ (h2C w h).2)
          (hdisj_pp hy₂ hz₁ h3eq h2av h3av hd23) z hz2 hz1; exact ⟨.inr h, .inr h⟩)
      | (have h := hqs_same hsa₁ hs₁C (fun w h ↦ (h1C w h).1) hy₁_s₁ z hz1 hz2
         exact ⟨.inl h, .inl h⟩)
      | (have h := hqs_same hsa₂ hs₂C (fun w h ↦ (h2C w h).1) hy₂_s₂ z hz1 hz2
         exact ⟨.inl h, .inl h⟩)
      | (have h := hqs_same hsa₃ hs₃C (fun w h ↦ (h3C w h).1) hy₃_s₃ z hz1 hz2
         exact ⟨.inr h, .inl h⟩)
      | (have h := hqs_next hinter12 ha₁C hs₂C hx_a₁ (fun w h ↦ (h1C w h).2) z hz1 hz2
         exact ⟨.inr h, .inl h⟩)
      | (have h := hqs_next hinter23 ha₂C hs₃C hx_a₂ (fun w h ↦ (h2C w h).2) z hz1 hz2
         exact ⟨.inr h, .inl h⟩)
      | (have h := hqs_next hinter31 ha₃C hs₁C hx_a₃ (fun w h ↦ (h3C w h).2) z hz1 hz2
         exact ⟨.inl h, .inl h⟩)
      | exact absurd hz2 (hqs_prev hinter31 ha₁C hs₃C hx_a₁ h1av z hz1)
      | exact absurd hz1 (hqs_prev hinter12 ha₂C hs₁C hx_a₂ h2av z hz2)
      | exact absurd hz2 (hqs_prev hinter23 ha₃C hs₂C hx_a₃ h3av z hz1)
      | (have h := hinter12 z (hs₁C z hz1) (hs₂C z hz2); exact ⟨.inr h, .inr h⟩)
      | (have h := hinter23 z (hs₂C z hz1) (hs₃C z hz2); exact ⟨.inr h, .inr h⟩)
      | (have h := hinter31 z (hs₃C z hz2) (hs₁C z hz1); exact ⟨.inr h, .inr h⟩)
  refine hasCycleDivFour_of_h3Even hf P (mkK4Walk_symm _ _ _ _ _ _) hpath havoid hdisj_all ?_ ?_ ?_
  all_goals
    simp only [P, mkK4Walk_01, mkK4Walk_12, mkK4Walk_20, Walk.length_reverse, Walk.length_append]
    rw [Nat.even_iff] at ha₁e ha₂e ha₃e ⊢; rw [Nat.odd_iff] at ho₁ ho₂ ho₃; omega

end LeThreeCycleBridge

/-! ### 6. Lemma 8: Three Odd Cycles with a Tripod -/

section LeThreeCyclePath
variable {V : Type*}

/-- **Lemma 8 (`\label{LeThreeCyclePath}`, Figure 4):** Three odd cycles of equal length modulo $4$
pairwise intersecting at a single vertex $x$, together with three pairwise internally-disjoint paths
from an external vertex $y$ to $C_i \setminus \{x\}$ ($i = 1, 2, 3$) internally disjoint from the
cycles, produce a $(0 \bmod 4)$-cycle. -/
theorem leThreeCyclePath {G : SimpleGraph V} {C₁ C₂ C₃ : List V}
    (hC₁ : IsCycleList G C₁) (hC₂ : IsCycleList G C₂) (hC₃ : IsCycleList G C₃)
    (hodd₁ : Odd C₁.length) (hodd₂ : Odd C₂.length) (hodd₃ : Odd C₃.length)
    (hmod12 : C₁.length % 4 = C₂.length % 4) (hmod23 : C₂.length % 4 = C₃.length % 4)
    {x y z₁ z₂ z₃ : V} (hxC₁ : x ∈ C₁) (hxC₂ : x ∈ C₂) (hxC₃ : x ∈ C₃)
    (hinter12 : ∀ w ∈ C₁, w ∈ C₂ → w = x) (hinter23 : ∀ w ∈ C₂, w ∈ C₃ → w = x)
    (hinter31 : ∀ w ∈ C₃, w ∈ C₁ → w = x)
    (hz₁ : z₁ ∈ C₁) (hz₂ : z₂ ∈ C₂) (hz₃ : z₃ ∈ C₃)
    (hz₁x : z₁ ≠ x) (hz₂x : z₂ ≠ x) (hz₃x : z₃ ≠ x)
    {p₁ : G.Walk y z₁} {p₂ : G.Walk y z₂} {p₃ : G.Walk y z₃}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (h1C : ∀ w ∈ p₁.support, (w ∈ C₁ → w = z₁) ∧ w ∉ C₂ ∧ w ∉ C₃)
    (h2C : ∀ w ∈ p₂.support, w ∉ C₁ ∧ (w ∈ C₂ → w = z₂) ∧ w ∉ C₃)
    (h3C : ∀ w ∈ p₃.support, w ∉ C₁ ∧ w ∉ C₂ ∧ (w ∈ C₃ → w = z₃))
    (hd12 : ∀ w ∈ p₁.support, w ∈ p₂.support → w = y)
    (hd23 : ∀ w ∈ p₂.support, w ∈ p₃.support → w = y)
    (hd31 : ∀ w ∈ p₃.support, w ∈ p₁.support → w = y) :
    HasCycleDivFour G := by
  have hmk : ∀ {Ca Cb : List V} (hCa : IsCycleList G Ca) (hCb : IsCycleList G Cb),
      Odd Ca.length → Odd Cb.length → Ca.length % 4 = Cb.length % 4 →
      x ∈ Ca → x ∈ Cb → (∀ w ∈ Ca, w ∈ Cb → w = x) →
      ∀ {za zb : V} {pa : G.Walk y za} {pb : G.Walk y zb}, pa.IsPath → pb.IsPath →
      za ∈ Ca → zb ∈ Cb → za ≠ x → zb ≠ x →
      (∀ w ∈ pa.support, (w ∈ Ca → w = za) ∧ w ∉ Cb) →
      (∀ w ∈ pb.support, w ∉ Ca ∧ (w ∈ Cb → w = zb)) →
      (∀ w ∈ pa.support, w ∈ pb.support → w = y) →
      Even (pa.length + pb.length) → HasCycleDivFour G := by
    intro Ca Cb hCa hCb hoa hob hmod hxA hxB hintAB za zb pa pb hpa hpb hza hzb hzax hzbx
      haC hbC hdab hev
    refine leTwoCycleBridge_one_vertex hCa hCb hoa hob hmod hxA hxB hintAB
      (isPath_append_of_support_inter hpa.reverse hpb fun w h1 h2 ↦ hdab w (by simpa using h1) h2)
      hza hzb hzax hzbx (fun w hw ↦ ((Walk.mem_support_append_iff _ _).mp hw).elim
        (fun hwa ↦ let h := haC w (by simpa using hwa); ⟨h.1, fun hB ↦ absurd hB h.2⟩)
        (fun hwb ↦ ⟨fun hA ↦ absurd hA (hbC w hwb).1, (hbC w hwb).2⟩))
      (by simpa [Walk.length_append, Walk.length_reverse] using hev)
  have hpar : Even (p₁.length + p₂.length) ∨ Even (p₂.length + p₃.length) ∨
      Even (p₃.length + p₁.length) := by simp only [Nat.even_iff]; omega
  rcases hpar with h | h | h
  · exact hmk hC₁ hC₂ hodd₁ hodd₂ hmod12 hxC₁ hxC₂ hinter12 hp₁ hp₂ hz₁ hz₂ hz₁x hz₂x
      (fun w hw ↦ ⟨(h1C w hw).1, (h1C w hw).2.1⟩) (fun w hw ↦ ⟨(h2C w hw).1, (h2C w hw).2.1⟩) hd12 h
  · exact hmk hC₂ hC₃ hodd₂ hodd₃ hmod23 hxC₂ hxC₃ hinter23 hp₂ hp₃ hz₂ hz₃ hz₂x hz₃x
      (fun w hw ↦ ⟨(h2C w hw).2.1, (h2C w hw).2.2⟩)
      (fun w hw ↦ ⟨(h3C w hw).2.1, (h3C w hw).2.2⟩) hd23 h
  · exact hmk hC₃ hC₁ hodd₃ hodd₁ (hmod12.trans hmod23).symm hxC₃ hxC₁ hinter31 hp₃ hp₁ hz₃ hz₁
      hz₃x hz₁x (fun w hw ↦ ⟨(h3C w hw).2.2, (h3C w hw).1⟩)
      (fun w hw ↦ ⟨(h1C w hw).2.2, (h1C w hw).1⟩) hd31 h

end LeThreeCyclePath

end Papers.arxiv_2312_09999
