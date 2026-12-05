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

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.CycleArcs
public import Papers.arxiv_2312_09999.GoodCutCycle
public import Papers.arxiv_2312_09999.GoodCutOneComp
public import Papers.arxiv_2312_09999.GoodCutChords
public import Papers.arxiv_2312_09999.GoodCutOneNeighbor
public import Papers.arxiv_2312_09999.GoodCutCycle6

import Papers.arxiv_2312_09999.Bridges
import Papers.arxiv_2312_09999.GoodCutHelpers
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Claim 5 Subclaim 5.6: Single Chord and One Neighbor per Part

Formalizes Subclaim 5.6 from Section 3 of
Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`), proving that the $B_1$-maximal even
$6$-cycle $C$ in $G_1$ has a chord and satisfies $|N_X(B_1)| = |N_Y(B_1)| = 1$.

## Main declarations

* `six_cycle_chord_cases`: exhaustive classification of even-span chords on a $6$-cycle.
* `clOneChordOneNeighbor`: **Subclaim 5.6** — $C$ has a chord and
  $|N_X(B_1)| = |N_Y(B_1)| = 1$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 487–501.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Six-Cycle Chord Classification and Subclaim 5.6 -/

section SubclaimOneChordOneNeighbor

private lemma swap_goodCut_components {V : Type*} {G : SimpleGraph V} {x y : V}
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D) :
    ∃ B_sw D_sw : (G.induce ({y, x}ᶜ : Set V)).ConnectedComponent,
      B_sw ≠ D_sw ∧
      compVerts G {y, x} B_sw = compVerts G {x, y} B ∧
      compVerts G {y, x} D_sw = compVerts G {x, y} D := by
  have hdisjB : Disjoint (compVerts G {x, y} B) ({y, x} : Set V) :=
    Set.disjoint_right.mpr fun z hz hB ↦ hB.1 ((Set.pair_comm y x) ▸ hz)
  have hdisjD : Disjoint (compVerts G {x, y} D) ({y, x} : Set V) :=
    Set.disjoint_right.mpr fun z hz hD ↦ hD.1 ((Set.pair_comm y x) ▸ hz)
  obtain ⟨B_sw, hB_sw⟩ := exists_comp_eq_of_adj_closed (compVerts_nonempty G {x, y} B)
    (connected_induce_compVerts G {x, y} B).preconnected hdisjB
    fun u hu v huv ↦ (mem_compVerts_or_mem_of_adj hu huv).imp_right
      fun hxy ↦ (Set.pair_comm x y) ▸ hxy
  obtain ⟨D_sw, hD_sw⟩ := exists_comp_eq_of_adj_closed (compVerts_nonempty G {x, y} D)
    (connected_induce_compVerts G {x, y} D).preconnected hdisjD
    fun u hu v huv ↦ (mem_compVerts_or_mem_of_adj hu huv).imp_right
      fun hxy ↦ (Set.pair_comm x y) ▸ hxy
  refine ⟨B_sw, D_sw, fun h ↦ ?_, hB_sw, hD_sw⟩
  obtain ⟨b₀, hb₀⟩ := compVerts_nonempty G {x, y} B
  exact Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hb₀ (hD_sw ▸ h ▸ hB_sw.symm ▸ hb₀)

/-- Exhaustive classification of chords on a $6$-cycle whose span is even: any chord of $C$
(`C.length = 6`) with even span is one of the six monochromatic pairs
`s(C[0], C[2])`, `s(C[0], C[4])`, `s(C[2], C[4])`, `s(C[1], C[3])`, `s(C[1], C[5])`,
`s(C[3], C[5])`. -/
lemma six_cycle_chord_cases {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (h6 : C.length = 6)
    {u w : V} (huC : u ∈ C) (hwC : w ∈ C) (hadj : G.Adj u w)
    (he_sp : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      G.Adj (C[i]'hi) (C[j]'hj) → s(C[i]'hi, C[j]'hj) ∉ cycleEdgeSet C →
      Even (cycleSpan C i j))
    (hnot : s(u, w) ∉ cycleEdgeSet C) :
    s(u, w) = s(C[0]'(by omega), C[2]'(by omega)) ∨
    s(u, w) = s(C[0]'(by omega), C[4]'(by omega)) ∨
    s(u, w) = s(C[2]'(by omega), C[4]'(by omega)) ∨
    s(u, w) = s(C[1]'(by omega), C[3]'(by omega)) ∨
    s(u, w) = s(C[1]'(by omega), C[5]'(by omega)) ∨
    s(u, w) = s(C[3]'(by omega), C[5]'(by omega)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huC
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwC
  have hi6 : i < 6 := by omega
  have hj6 : j < 6 := by omega
  have hij : i ≠ j := fun h ↦ hadj.ne (by subst h; rfl)
  have hsp := he_sp hi hj hadj hnot
  have hsame := (even_cycleSpan_iff_same_part hC ⟨3, by omega⟩ hi hj).mp hsp
  rw [(getElem_mem_cyclePart_iff hC hi).1, (getElem_mem_cyclePart_iff hC hj).1,
    (getElem_mem_cyclePart_iff hC hi).2, (getElem_mem_cyclePart_iff hC hj).2] at hsame
  interval_cases i <;> interval_cases j
  all_goals first
    | exact (hij rfl).elim
    | (exfalso; simp [Nat.even_iff, Nat.odd_iff] at hsame; done)
    | simp

/-- Normalized core contradiction for Subclaim 5.6 (`main.tex` lines 496–501): on a $6$-cycle $C$
with $y = C[5] \in Y$, $x \notin C$, $N_Y(B_1) = \{C[5]\}$, and $N_X(B_1) = \{C[0], C[4]\}$ or
$\{C[0], C[2]\}$, a $(0 \bmod 4)$-cycle or degree-$2$ contradiction arises. -/
private lemma clOneChordOneNeighbor_core {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (h6 : C.length = 6)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {u₀ w₀ : V} (hu₀C : u₀ ∈ C) (hw₀C : w₀ ∈ C) (hadj₀ : G.Adj u₀ w₀)
    (hnot₀ : s(u₀, w₀) ∉ cycleEdgeSet C)
    (hxC : x ∉ C) (hy5 : y = C[5]'(by omega))
    (hNY : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C = {C[5]'(by omega)})
    (hNX_cases : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C =
        {C[0]'(by omega), C[4]'(by omega)} ∨
      compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C =
        {C[0]'(by omega), C[2]'(by omega)})
    (hy_sep : ∀ b ∈ compVerts G {x, y} B, ∀ q ∈ cyclePartY C, ∀ w : G.Walk b q,
      (∀ v ∈ w.support, v ∉ cyclePartX C) → y ∈ w.support) : False := by
  classical
  have h2 := clTwoConnected hG
  have hCeven : Even C.length := ⟨3, by omega⟩
  have hij_ne : ∀ (i j : ℕ) (hi : i < C.length) (hj : j < C.length), i ≠ j →
      C[i]'hi ≠ C[j]'hj := fun i j hi hj hne h ↦ hne (hC.getElem_inj hi hj h)
  have hadjC : ∀ (i : ℕ) (hi : i < 6),
      G.Adj (C[i]'(by omega)) (C[(i + 1) % 6]'(by omega)) := fun i hi ↦ by
    simpa [h6] using hC.2.2 i (by omega)
  have h01 : G.Adj (C[0]'(by omega)) (C[1]'(by omega)) := by simpa using hadjC 0 (by decide)
  have h12 : G.Adj (C[1]'(by omega)) (C[2]'(by omega)) := by simpa using hadjC 1 (by decide)
  have h23 : G.Adj (C[2]'(by omega)) (C[3]'(by omega)) := by simpa using hadjC 2 (by decide)
  have h34 : G.Adj (C[3]'(by omega)) (C[4]'(by omega)) := by simpa using hadjC 3 (by decide)
  have h45 : G.Adj (C[4]'(by omega)) (C[5]'(by omega)) := by simpa using hadjC 4 (by decide)
  have h50 : G.Adj (C[5]'(by omega)) (C[0]'(by omega)) := by simpa using hadjC 5 (by decide)
  -- Helper: any vertex C[k] outside N_C(B₁) and outside {u₀, w₀} has degree 2 in G!
  have hdeg2_if : ∀ (k : ℕ) (hk : k < C.length),
      C[k]'hk ∉ compNeighbors G {v : V | v ∈ C} B₁ →
      C[k]'hk ≠ u₀ → C[k]'hk ≠ w₀ → G.degree (C[k]'hk) = 2 := by
    intro k hk hnN hnu hnw
    refine degree_eq_two_of_no_chord_in_cycle hC hk fun v hadj ↦ ?_
    by_contra hnot
    rcases mem_neighbors_or_chord_of_outside_edge hG B₀ hcut B D hBD hB₀sub hmax
        hC hCeven hCG1 hBsubB₁ hCmax (List.getElem_mem hk) hadj hnot with hN | ⟨hvC, h1, h2'⟩
    · exact hnN hN
    · have heq := clOneChord_unique hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
        (List.getElem_mem hk) hvC hu₀C hw₀C h1 hadj₀ h2' hnot₀
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩; exacts [hnu h, hnw h]
  have hchord_cases := six_cycle_chord_cases hC h6 hu₀C hw₀C hadj₀
    (fun hi hj hadj hnot ↦ clOneChord_even_span hG B₀ hcut B D hBD hB₀sub hmax
      hC hCeven hCG1 hBsubB₁ hCmax hi hj hadj hnot) hnot₀
  have hN_eq : ∀ {S : Set V}, compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C = S →
      compNeighbors G {v : V | v ∈ C} B₁ = S ∪ {C[5]'(by omega)} := fun {S} hS ↦ by
    rw [← hS, ← hNY]; ext v; refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    exact ((mem_C_iff_mem_X_or_Y v).mp hv.1).imp (⟨hv, ·⟩) (⟨hv, ·⟩)
  -- Helper: if {c₁, c₂} ⊆ C separates a nonempty connected set K ⊆ C \ {c₁, c₂} of size ≥ 2
  -- (or containing an odd cycle with {c₁, c₂}) from B₁ ∪ (C \ (K ∪ {c₁, c₂})), then {c₁, c₂} is a
  -- good 2-cut in G₁, forcing x ∈ {c₁, c₂} ⊆ C — contradicting hxC!
  have hgood_cut_kill : ∀ {c₁ c₂ : V} (hc₁C : c₁ ∈ C) (hc₂C : c₂ ∈ C) (hc12 : c₁ ≠ c₂)
      (K : Set V) (hK_ne : K.Nonempty) (hKC : K ⊆ {v : V | v ∈ C})
      (hK_disj : Disjoint K ({c₁, c₂} : Set V))
      (hK_closed : ∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K ∨ v ∈ ({c₁, c₂} : Set V))
      (hK_good : 2 ≤ K.ncard ∨ ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧
        ∀ z ∈ w.support, z ∈ K ∨ z = c₁ ∨ z = c₂), False := by
    intro c₁ c₂ hc₁C hc₂C hc12 K hK_ne hKC hK_disj hK_closed hK_good
    obtain ⟨b₀, hb₀B⟩ := compVerts_nonempty G {x, y} B
    have hdisjB : Disjoint (compVerts G {x, y} B) ({c₁, c₂} : Set V) :=
      Set.disjoint_right.mpr fun z hz hB ↦ (hBsubB₁ hB).1
        (hz.elim (· ▸ hc₁C) (fun h' ↦ (Set.mem_singleton_iff.mp h') ▸ hc₂C))
    obtain ⟨cB, hB_sub_cB⟩ := exists_comp_subset_of_connected (compVerts_nonempty G {x, y} B)
      (connected_induce_compVerts G {x, y} B).preconnected hdisjB
    have hb₀_not : b₀ ∉ ({c₁, c₂} : Set V) := (hB_sub_cB hb₀B).1
    have hx_not : x ∉ ({c₁, c₂} : Set V) := fun h ↦
      hxC (h.elim (· ▸ hc₁C) (fun h' ↦ (Set.mem_singleton_iff.mp h') ▸ hc₂C))
    obtain ⟨k₀, hk₀K⟩ := hK_ne
    have hk₀_not : k₀ ∉ ({c₁, c₂} : Set V) := Set.disjoint_left.mp hK_disj hk₀K
    have hK_walk : ∀ {a b : ({c₁, c₂}ᶜ : Set V)} (p : (G.induce ({c₁, c₂}ᶜ : Set V)).Walk a b),
        a.1 ∈ K → b.1 ∈ K := by
      intro a b p; induction p with
      | nil => exact id
      | @cons a' b' _ hab _ ih =>
        intro ha'; exact ih ((hK_closed a'.1 ha' b'.1 hab).resolve_right b'.2)
    have hb₀_notK : b₀ ∉ K := fun hbK ↦ (hBsubB₁ hb₀B).1 (hKC hbK)
    have htwo : IsTwoCut G c₁ c₂ := by
      refine ⟨hc12, fun hconn ↦ ?_⟩
      obtain ⟨p⟩ := hconn.preconnected ⟨k₀, hk₀_not⟩ ⟨b₀, hb₀_not⟩
      exact hb₀_notK (hK_walk p hk₀K)
    let cK := (G.induce ({c₁, c₂}ᶜ : Set V)).connectedComponentMk ⟨k₀, hk₀_not⟩
    have hcKB : cK ≠ cB := fun heq ↦ by
      have hb₀_cB : (G.induce ({c₁, c₂}ᶜ : Set V)).connectedComponentMk ⟨b₀, hb₀_not⟩ = cB :=
        (hB_sub_cB hb₀B).2
      obtain ⟨p⟩ := ConnectedComponent.exact (heq.trans hb₀_cB.symm)
      exact hb₀_notK (hK_walk p hk₀K)
    have hsub_K : K ⊆ compVerts G {c₁, c₂} cK := fun v hv ↦ by
      have hv_not : v ∉ ({c₁, c₂} : Set V) := Set.disjoint_left.mp hK_disj hv
      refine ⟨hv_not, (comp_eq_or_eq_of_isTwoCut hG htwo hcKB.symm
        ((G.induce ({c₁, c₂}ᶜ : Set V)).connectedComponentMk ⟨v, hv_not⟩)).resolve_left
          fun heq ↦ ?_⟩
      have hb₀_cB : (G.induce ({c₁, c₂}ᶜ : Set V)).connectedComponentMk ⟨b₀, hb₀_not⟩ = cB :=
        (hB_sub_cB hb₀B).2
      obtain ⟨p⟩ := ConnectedComponent.exact (heq.trans hb₀_cB.symm)
      exact hb₀_notK (hK_walk p hv)
    have hne_pair : ¬ ((c₁ = x ∧ c₂ = y) ∨ (c₁ = y ∧ c₂ = x)) := by
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> exact hxC ‹_›
    have ⟨_, _, htriv⟩ := trivial_other_comp_and_not_adj_of_isTwoCut_subset_G1 hG B₀ hcut B D hBD
      hB₀sub hmax (hCG1 c₁ hc₁C) (hCG1 c₂ hc₂C) htwo hne_pair cB hB_sub_cB
    obtain ⟨hcard1, hno_odd⟩ := htriv cK hcKB
    rcases hK_good with hK2 | ⟨v, w, hw, hodd, hsupp⟩
    · have hle := Set.ncard_le_ncard hsub_K (Set.toFinite _)
      omega
    · exact hno_odd ⟨v, w, hw, hodd, fun z hz ↦ (hsupp z hz).imp_left (hsub_K ·)⟩
  -- Every neighbor in G of C[k] outside N_C(B₁) lies on C: C[(k+5)%6], C[(k+1)%6], or a chord.
  have hnb_on_C : ∀ (k : ℕ) (hk : k < 6),
      C[k]'(by omega) ∉ compNeighbors G {v : V | v ∈ C} B₁ →
      ∀ v : V, G.Adj (C[k]'(by omega)) v →
        v = C[(k + 5) % 6]'(by omega) ∨ v = C[(k + 1) % 6]'(by omega) ∨
          s(C[k]'(by omega), v) = s(u₀, w₀) := by
    intro k hk hnN v hadj
    by_cases heC : s(C[k]'(by omega), v) ∈ cycleEdgeSet C
    · obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp heC
      have hi6 : i < 6 := by omega
      have hmod_i : (i + 1) % C.length = (i + 1) % 6 := by rw [h6]
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hk_eq, rfl⟩ | ⟨hk_eq, rfl⟩
      · obtain rfl : k = i := hC.getElem_inj (by omega) hi hk_eq
        right; left; congr 1
      · have hk_mod : k = (i + 1) % 6 := by
          have := hC.getElem_inj (by omega) (Nat.mod_lt _ hC.pos_length) hk_eq
          omega
        left
        have hi_eq : i = (k + 5) % 6 := by interval_cases i <;> omega
        subst hi_eq; rfl
    · rcases mem_neighbors_or_chord_of_outside_edge hG B₀ hcut B D hBD hB₀sub hmax
          hC hCeven hCG1 hBsubB₁ hCmax (List.getElem_mem (by omega)) hadj heC
        with hN | ⟨hvC, h1, h2'⟩
      · exact (hnN hN).elim
      · exact Or.inr (Or.inr (clOneChord_unique hG B₀ hcut B D hBD hB₀sub hmax
          hC hCeven hCG1 hBsubB₁ hCmax (List.getElem_mem (by omega)) hvC hu₀C hw₀C h1 hadj₀
          h2' hnot₀))
  rcases hNX_cases with hNX04 | hNX02
  -- Subcase 1: N_X(B₁) = {C[0], C[4]} (main.tex line 496)
  · have hN_all := hN_eq hNX04
    have hn1 : C[1]'(by omega) ∉ compNeighbors G {v : V | v ∈ C} B₁ := by
      rw [hN_all]; rintro ((h | h) | h)
      exacts [hij_ne 1 0 (by omega) (by omega) (by decide) h,
        hij_ne 1 4 (by omega) (by omega) (by decide) h,
        hij_ne 1 5 (by omega) (by omega) (by decide) h]
    have hn2 : C[2]'(by omega) ∉ compNeighbors G {v : V | v ∈ C} B₁ := by
      rw [hN_all]; rintro ((h | h) | h)
      exacts [hij_ne 2 0 (by omega) (by omega) (by decide) h,
        hij_ne 2 4 (by omega) (by omega) (by decide) h,
        hij_ne 2 5 (by omega) (by omega) (by decide) h]
    have hn3 : C[3]'(by omega) ∉ compNeighbors G {v : V | v ∈ C} B₁ := by
      rw [hN_all]; rintro ((h | h) | h)
      exacts [hij_ne 3 0 (by omega) (by omega) (by decide) h,
        hij_ne 3 4 (by omega) (by omega) (by decide) h,
        hij_ne 3 5 (by omega) (by omega) (by decide) h]
    rcases hchord_cases with hch | hch | hch | hch | hch | hch
    · -- Chord s(C[0], C[2]): {C[0], C[4]} separates K = {C[1], C[2], C[3]} (ncard = 3 ≥ 2)!
      refine hgood_cut_kill (List.getElem_mem (by omega : 0 < C.length))
        (List.getElem_mem (by omega : 4 < C.length)) (hij_ne 0 4 (by omega) (by omega) (by decide))
        {C[1]'(by omega), C[2]'(by omega), C[3]'(by omega)} ⟨_, Or.inl rfl⟩
        (by rintro _ (rfl | rfl | rfl) <;> exact List.getElem_mem _)
        (Set.disjoint_left.mpr ?_) ?_ (Or.inl ?_)
      · rintro _ (rfl | rfl | rfl) (h | h)
        exacts [hij_ne 1 0 (by omega) (by omega) (by decide) h,
          hij_ne 1 4 (by omega) (by omega) (by decide) h,
          hij_ne 2 0 (by omega) (by omega) (by decide) h,
          hij_ne 2 4 (by omega) (by omega) (by decide) h,
          hij_ne 3 0 (by omega) (by omega) (by decide) h,
          hij_ne 3 4 (by omega) (by omega) (by decide) h]
      · rintro _ (rfl | rfl | rfl) v hadj
        · rcases hnb_on_C 1 (by decide) hn1 v hadj with rfl | rfl | heq
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            exacts [(hij_ne 1 0 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 1 2 (by omega) (by omega) (by decide) h).elim]
        · rcases hnb_on_C 2 (by decide) hn2 v hadj with rfl | rfl | heq
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inr rfl))
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, rfl⟩
            exacts [(hij_ne 2 0 (by omega) (by omega) (by decide) h).elim, Or.inr (Or.inl rfl)]
        · rcases hnb_on_C 3 (by decide) hn3 v hadj with rfl | rfl | heq
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr rfl)
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            exacts [(hij_ne 3 0 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 3 2 (by omega) (by omega) (by decide) h).elim]
      · have hsub : ({C[1]'(by omega), C[2]'(by omega)} : Set V) ⊆
            {C[1]'(by omega), C[2]'(by omega), C[3]'(by omega)} := by
          rintro z (rfl | rfl) <;> simp
        calc 2 = ({C[1]'(by omega), C[2]'(by omega)} : Set V).ncard :=
              (Set.ncard_pair (hij_ne 1 2 (by omega) (by omega) (by decide))).symm
          _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    · -- Chord s(C[0], C[4]): C[1] and C[2] both have degree 2 and are adjacent!
      have hne_u : ∀ k (hk : k < C.length), k ≠ 0 → k ≠ 4 →
          C[k]'hk ≠ u₀ ∧ C[k]'hk ≠ w₀ := fun k hk hk0 hk4 ↦ by
        rw [Sym2.eq_iff] at hch
        rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hij_ne k 0 hk (by omega) hk0, hij_ne k 4 hk (by omega) hk4⟩
        · exact ⟨hij_ne k 4 hk (by omega) hk4, hij_ne k 0 hk (by omega) hk0⟩
      exact not_adj_of_degree_two hG
        (hdeg2_if 1 (by omega) hn1 (hne_u 1 (by omega) (by decide) (by decide)).1
          (hne_u 1 (by omega) (by decide) (by decide)).2)
        (hdeg2_if 2 (by omega) hn2 (hne_u 2 (by omega) (by decide) (by decide)).1
          (hne_u 2 (by omega) (by decide) (by decide)).2) h12
    · -- Chord s(C[2], C[4]): {C[0], C[4]} separates K = {C[1], C[2], C[3]}!
      refine hgood_cut_kill (List.getElem_mem (by omega : 0 < C.length))
        (List.getElem_mem (by omega : 4 < C.length)) (hij_ne 0 4 (by omega) (by omega) (by decide))
        {C[1]'(by omega), C[2]'(by omega), C[3]'(by omega)} ⟨_, Or.inl rfl⟩
        (by rintro _ (rfl | rfl | rfl) <;> exact List.getElem_mem _)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
          exacts [hij_ne 1 0 (by omega) (by omega) (by decide) h,
            hij_ne 1 4 (by omega) (by omega) (by decide) h,
            hij_ne 2 0 (by omega) (by omega) (by decide) h,
            hij_ne 2 4 (by omega) (by omega) (by decide) h,
            hij_ne 3 0 (by omega) (by omega) (by decide) h,
            hij_ne 3 4 (by omega) (by omega) (by decide) h]) ?_ (Or.inl ?_)
      · rintro _ (rfl | rfl | rfl) v hadj
        · rcases hnb_on_C 1 (by decide) hn1 v hadj with rfl | rfl | heq
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            exacts [(hij_ne 1 2 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 1 4 (by omega) (by omega) (by decide) h).elim]
        · rcases hnb_on_C 2 (by decide) hn2 v hadj with rfl | rfl | heq
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inr rfl))
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨h, _⟩
            exacts [Or.inr (Or.inr rfl), (hij_ne 2 4 (by omega) (by omega) (by decide) h).elim]
        · rcases hnb_on_C 3 (by decide) hn3 v hadj with rfl | rfl | heq
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr rfl)
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            exacts [(hij_ne 3 2 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 3 4 (by omega) (by omega) (by decide) h).elim]
      · have hsub : ({C[1]'(by omega), C[2]'(by omega)} : Set V) ⊆
            {C[1]'(by omega), C[2]'(by omega), C[3]'(by omega)} := by
          rintro z (rfl | rfl) <;> simp
        calc 2 = ({C[1]'(by omega), C[2]'(by omega)} : Set V).ncard :=
              (Set.ncard_pair (hij_ne 1 2 (by omega) (by omega) (by decide))).symm
          _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    · -- Chord s(C[1], C[3]): {C[0], C[4]} separates K = {C[1], C[2], C[3]}!
      refine hgood_cut_kill (List.getElem_mem (by omega : 0 < C.length))
        (List.getElem_mem (by omega : 4 < C.length)) (hij_ne 0 4 (by omega) (by omega) (by decide))
        {C[1]'(by omega), C[2]'(by omega), C[3]'(by omega)} ⟨_, Or.inl rfl⟩
        (by rintro _ (rfl | rfl | rfl) <;> exact List.getElem_mem _)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h
          exacts [hij_ne 1 0 (by omega) (by omega) (by decide) h,
            hij_ne 1 4 (by omega) (by omega) (by decide) h,
            hij_ne 2 0 (by omega) (by omega) (by decide) h,
            hij_ne 2 4 (by omega) (by omega) (by decide) h,
            hij_ne 3 0 (by omega) (by omega) (by decide) h,
            hij_ne 3 4 (by omega) (by omega) (by decide) h]) ?_ (Or.inl ?_)
      · rintro _ (rfl | rfl | rfl) v hadj
        · rcases hnb_on_C 1 (by decide) hn1 v hadj with rfl | rfl | heq
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨h, _⟩
            exacts [Or.inl (Or.inr (Or.inr rfl)),
              (hij_ne 1 3 (by omega) (by omega) (by decide) h).elim]
        · rcases hnb_on_C 2 (by decide) hn2 v hadj with rfl | rfl | heq
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inr rfl))
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            exacts [(hij_ne 2 1 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 2 3 (by omega) (by omega) (by decide) h).elim]
        · rcases hnb_on_C 3 (by decide) hn3 v hadj with rfl | rfl | heq
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr rfl)
          · rw [hch, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, rfl⟩
            exacts [(hij_ne 3 1 (by omega) (by omega) (by decide) h).elim, Or.inl (Or.inl rfl)]
      · have hsub : ({C[1]'(by omega), C[2]'(by omega)} : Set V) ⊆
            {C[1]'(by omega), C[2]'(by omega), C[3]'(by omega)} := by
          rintro z (rfl | rfl) <;> simp
        calc 2 = ({C[1]'(by omega), C[2]'(by omega)} : Set V).ncard :=
              (Set.ncard_pair (hij_ne 1 2 (by omega) (by omega) (by decide))).symm
          _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    · -- Chord s(C[1], C[5]): C[2] and C[3] both have degree 2 and are adjacent!
      have hne_u : ∀ k (hk : k < C.length), k ≠ 1 → k ≠ 5 →
          C[k]'hk ≠ u₀ ∧ C[k]'hk ≠ w₀ := fun k hk hk1 hk5 ↦ by
        rw [Sym2.eq_iff] at hch
        rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hij_ne k 1 hk (by omega) hk1, hij_ne k 5 hk (by omega) hk5⟩
        · exact ⟨hij_ne k 5 hk (by omega) hk5, hij_ne k 1 hk (by omega) hk1⟩
      exact not_adj_of_degree_two hG
        (hdeg2_if 2 (by omega) hn2 (hne_u 2 (by omega) (by decide) (by decide)).1
          (hne_u 2 (by omega) (by decide) (by decide)).2)
        (hdeg2_if 3 (by omega) hn3 (hne_u 3 (by omega) (by decide) (by decide)).1
          (hne_u 3 (by omega) (by decide) (by decide)).2) h23
    · -- Chord s(C[3], C[5]): C[1] and C[2] both have degree 2 and are adjacent!
      have hne_u : ∀ k (hk : k < C.length), k ≠ 3 → k ≠ 5 →
          C[k]'hk ≠ u₀ ∧ C[k]'hk ≠ w₀ := fun k hk hk3 hk5 ↦ by
        rw [Sym2.eq_iff] at hch
        rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hij_ne k 3 hk (by omega) hk3, hij_ne k 5 hk (by omega) hk5⟩
        · exact ⟨hij_ne k 5 hk (by omega) hk5, hij_ne k 3 hk (by omega) hk3⟩
      exact not_adj_of_degree_two hG
        (hdeg2_if 1 (by omega) hn1 (hne_u 1 (by omega) (by decide) (by decide)).1
          (hne_u 1 (by omega) (by decide) (by decide)).2)
        (hdeg2_if 2 (by omega) hn2 (hne_u 2 (by omega) (by decide) (by decide)).1
          (hne_u 2 (by omega) (by decide) (by decide)).2) h12
  -- Subcase 2: N_X(B₁) = {C[0], C[2]} (main.tex lines 498–501)
  · have hN_all := hN_eq hNX02
    have hn1 : C[1]'(by omega) ∉ compNeighbors G {v : V | v ∈ C} B₁ := by
      rw [hN_all]; rintro ((h | h) | h)
      exacts [hij_ne 1 0 (by omega) (by omega) (by decide) h,
        hij_ne 1 2 (by omega) (by omega) (by decide) h,
        hij_ne 1 5 (by omega) (by omega) (by decide) h]
    have hn3 : C[3]'(by omega) ∉ compNeighbors G {v : V | v ∈ C} B₁ := by
      rw [hN_all]; rintro ((h | h) | h)
      exacts [hij_ne 3 0 (by omega) (by omega) (by decide) h,
        hij_ne 3 2 (by omega) (by omega) (by decide) h,
        hij_ne 3 5 (by omega) (by omega) (by decide) h]
    have hn4 : C[4]'(by omega) ∉ compNeighbors G {v : V | v ∈ C} B₁ := by
      rw [hN_all]; rintro ((h | h) | h)
      exacts [hij_ne 4 0 (by omega) (by omega) (by decide) h,
        hij_ne 4 2 (by omega) (by omega) (by decide) h,
        hij_ne 4 5 (by omega) (by omega) (by decide) h]
    have hy_notX : y ∉ cyclePartX C := fun hX ↦
      Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC) hX
        (hy5 ▸ (getElem_mem_cyclePart_iff hC (by omega : 5 < C.length)).2.mpr ⟨2, rfl⟩)
    obtain ⟨P₁, P₂, hP₁, hP₂, hl₁, hl₂, hdP, hm₁, hm₂⟩ :=
      exists_two_paths_from_cut_to_two_part hG B₀ hcut B D hBD hB₀sub hmax
        hC hCeven hCG1 hBsubB₁ hCmax mem_C_iff_mem_X_or_Y
        (disjoint_cyclePartX_cyclePartY hC)
        (hij_ne 0 2 (by omega) (by omega) (by decide)) hNX02 hxC hy_notX hy_sep
    -- P₁xP₂ is an odd (C[0], C[2])-bridge of even span!
    let Pbr : G.Walk (C[0]'(by omega)) (C[2]'(by omega)) := P₁.reverse.append P₂
    have hPbr_path : Pbr.IsPath := isPath_append_of_support_inter hP₁.reverse hP₂
      fun z hz1 hz2 ↦ hdP z (by simpa using hz1) hz2
    have hPbr_len2 : 2 ≤ Pbr.length := by
      dsimp only [Pbr]; rw [Walk.length_append, Walk.length_reverse]; omega
    have hPbr_C : ∀ z ∈ Pbr.support, z ∈ C → z = C[0]'(by omega) ∨ z = C[2]'(by omega) := by
      intro z hz hzC
      rcases (Walk.mem_support_append_iff P₁.reverse P₂).mp hz with hz1 | hz2
      · rw [Walk.support_reverse, List.mem_reverse] at hz1
        exact Or.inl ((hm₁ z hz1).resolve_left fun h ↦ h.1.1 hzC)
      · exact Or.inr ((hm₂ z hz2).resolve_left fun h ↦ h.1.1 hzC)
    have hPbr_br : IsCycleBridge G C Pbr := IsCycleBridge.of_two_le_length hPbr_path hPbr_len2
      (List.getElem_mem (by omega)) (List.getElem_mem (by omega))
      (hij_ne 0 2 (by omega) (by omega) (by decide)) hPbr_C
    have hsp02 : Even (cycleSpan C 0 2) := by
      rw [even_cycleSpan_iff hCeven (by omega) (by omega), h6]; decide
    have hPbr_odd : Odd (P₁.length + P₂.length) := by
      by_contra hnot_odd
      have hev : Even Pbr.length := by
        dsimp only [Pbr]; rw [Walk.length_append, Walk.length_reverse]
        exact Nat.not_odd_iff_even.mp hnot_odd
      exact hG.2.1 (leBridge_even_span hC hCeven hPbr_br hev (by omega : 0 < C.length)
        (by omega : 2 < C.length) rfl rfl hsp02)
    have hR := hcut.exists_adjustablePath h2 B
    rcases hchord_cases with hch | hch | hch | hch | hch | hch
    · -- Chord s(C[0], C[2]): C[3] and C[4] both have degree 2 and are adjacent!
      have hne_u : ∀ k (hk : k < C.length), k ≠ 0 → k ≠ 2 →
          C[k]'hk ≠ u₀ ∧ C[k]'hk ≠ w₀ := fun k hk hk0 hk2 ↦ by
        rw [Sym2.eq_iff] at hch
        rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hij_ne k 0 hk (by omega) hk0, hij_ne k 2 hk (by omega) hk2⟩
        · exact ⟨hij_ne k 2 hk (by omega) hk2, hij_ne k 0 hk (by omega) hk0⟩
      exact not_adj_of_degree_two hG
        (hdeg2_if 3 (by omega) hn3 (hne_u 3 (by omega) (by decide) (by decide)).1
          (hne_u 3 (by omega) (by decide) (by decide)).2)
        (hdeg2_if 4 (by omega) hn4 (hne_u 4 (by omega) (by decide) (by decide)).1
          (hne_u 4 (by omega) (by decide) (by decide)).2) h34
    · -- Chord s(C[0], C[4]): N^o on (y = C[5], C[0], x)!
      have h04 : G.Adj (C[0]'(by omega)) (C[4]'(by omega)) := by
        rw [Sym2.eq_iff] at hch
        rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hadj₀, hadj₀.symm]
      -- 1st adjustable path: triangle C[5] - C[0] - C[4] - C[5] gives IsAdjustablePath G y C[0]
      have hy0 : G.Adj y (C[0]'(by omega)) := hy5 ▸ h50
      have h4y : G.Adj (C[4]'(by omega)) y := hy5 ▸ h45
      let tri504 : G.Walk y y := Walk.cons hy0 (Walk.cons h04 (Walk.cons h4y Walk.nil))
      have htri_cyc : tri504.IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        exact ⟨Walk.IsPath.mk' (by simp [tri504, h04.ne, h4y.ne, hy0.ne.symm]), by simp [tri504]⟩
      let S₁ : Set V := {y, C[0]'(by omega), C[4]'(by omega)}
      have hAdj1 : IsAdjustablePath G y (C[0]'(by omega)) S₁ := by
        refine ⟨y, C[0]'(by omega), tri504, Walk.nil, Walk.nil, htri_cyc, ⟨1, rfl⟩,
          by simp [tri504], Walk.IsPath.nil, Walk.IsPath.nil,
          fun _ hz _ ↦ by simpa using hz, fun _ hz _ ↦ by simpa using hz,
          fun _ hz1 hz2 ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz1 hz2
            exact hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ hz1.symm.trans hz2),
          fun z hz ↦ by
            simp only [tri504, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> simp [S₁],
          fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp [S₁],
          fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp [S₁]⟩
      -- 2nd adjustable path: odd cycle C[0]-C[1]-C[2]-P₂.reverse-x-P₁-C[0] gives
      -- IsAdjustablePath G C[0] x!
      let arc02 : G.Walk (C[0]'(by omega)) (C[2]'(by omega)) :=
        Walk.cons h01 (Walk.cons h12 Walk.nil)
      have harc02_path : arc02.IsPath := Walk.IsPath.mk' (by
        simp [arc02, hij_ne 0 1 (by omega) (by omega) (by decide),
          hij_ne 0 2 (by omega) (by omega) (by decide),
          hij_ne 1 2 (by omega) (by omega) (by decide)])
      have harc_ne_Pbr : arc02 ≠ Pbr := fun heq ↦ by
        have hx_in : x ∈ Pbr.support :=
          (Walk.mem_support_append_iff P₁.reverse P₂).mpr (Or.inr (Walk.start_mem_support P₂))
        rw [← heq] at hx_in
        simp only [arc02, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx_in
        rcases hx_in with h | h | h <;> exact hxC (h ▸ List.getElem_mem (by omega))
      have harc_disj : ∀ z ∈ arc02.support, z ∈ Pbr.support →
          z = C[0]'(by omega) ∨ z = C[2]'(by omega) := fun z hza hzp ↦ by
        simp only [arc02, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hza
        rcases hza with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact hPbr_C _ hzp (List.getElem_mem _)
        · exact Or.inr rfl
      let cyc2 : G.Walk (C[0]'(by omega)) (C[0]'(by omega)) := arc02.append Pbr.reverse
      have hcyc2 : cyc2.IsCycle := isCycle_append_reverse_of_internallyDisjoint
        (hij_ne 0 2 (by omega) (by omega) (by decide)) harc02_path hPbr_path harc_ne_Pbr harc_disj
      have hcyc2_odd : Odd cyc2.length := by
        dsimp only [cyc2, arc02, Pbr]
        simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil]
        rw [Nat.odd_iff] at hPbr_odd ⊢; omega
      have hx_cyc2 : x ∈ cyc2.support := by
        refine (Walk.mem_support_append_iff arc02 Pbr.reverse).mpr (Or.inr ?_)
        rw [Walk.support_reverse, List.mem_reverse]
        exact (Walk.mem_support_append_iff P₁.reverse P₂).mpr (Or.inr (Walk.start_mem_support P₂))
      let S₂ : Set V := {z | z ∈ cyc2.support}
      have hAdj2 : IsAdjustablePath G (C[0]'(by omega)) x S₂ :=
        ⟨C[0]'(by omega), x, cyc2, Walk.nil, Walk.nil, hcyc2, hcyc2_odd, hx_cyc2,
          Walk.IsPath.nil, Walk.IsPath.nil,
          fun _ hz _ ↦ by simpa using hz, fun _ hz _ ↦ by simpa using hz,
          fun _ hz1 hz2 ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz1 hz2
            exact hxC (hz2 ▸ hz1 ▸ List.getElem_mem (by omega : 0 < C.length)),
          fun _ hz ↦ hz,
          fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz
            exact Walk.start_mem_support cyc2,
          fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact hx_cyc2⟩
      refine hG.2.1 (hasCycleDivFour_of_oddNecklace
        (fun h ↦ hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ h))
        (fun h ↦ hxC (by rw [← h]; exact List.getElem_mem (by omega)))
        hcut.1.1 ?_ ?_ ?_ hAdj1 hAdj2 hR)
      · rintro z ⟨hz1, hz2⟩
        have hz2' : z ∈ ({C[0]'(by omega), C[1]'(by omega), C[2]'(by omega)} : Set V) ∨
            (z ∈ compVerts G {v : V | v ∈ C} B₁ ∧ z ∉ compVerts G {x, y} B ∧ z ≠ y) := by
          rcases (Walk.mem_support_append_iff arc02 Pbr.reverse).mp hz2 with hza | hzp
          · simp only [arc02, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hza
            exact Or.inl hza
          · rw [Walk.support_reverse, List.mem_reverse] at hzp
            rcases (Walk.mem_support_append_iff P₁.reverse P₂).mp hzp with hp1 | hp2
            · rw [Walk.support_reverse, List.mem_reverse] at hp1
              exact (hm₁ z hp1).symm.imp_left (Or.inl ·)
            · exact (hm₂ z hp2).symm.imp_left fun h ↦ Or.inr (Or.inr h)
        rcases hz1 with rfl | rfl | rfl
        · rcases hz2' with (h | h | h) | ⟨_, _, hny⟩
          exacts [(hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ h)).elim,
            (hij_ne 5 1 (by omega) (by omega) (by decide) (hy5 ▸ h)).elim,
            (hij_ne 5 2 (by omega) (by omega) (by decide) (hy5 ▸ h)).elim, (hny rfl).elim]
        · rfl
        · rcases hz2' with (h | h | h) | ⟨hB₁, _, _⟩
          exacts [(hij_ne 4 0 (by omega) (by omega) (by decide) h).elim,
            (hij_ne 4 1 (by omega) (by omega) (by decide) h).elim,
            (hij_ne 4 2 (by omega) (by omega) (by decide) h).elim,
            (hB₁.1 (List.getElem_mem _)).elim]
      · rintro z ⟨hz2, hz3⟩
        have hz2' : z ∈ C ∨
            (z ∈ compVerts G {v : V | v ∈ C} B₁ ∧ z ∉ compVerts G {x, y} B ∧ z ≠ y) := by
          rcases (Walk.mem_support_append_iff arc02 Pbr.reverse).mp hz2 with hza | hzp
          · simp only [arc02, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hza
            rcases hza with rfl | rfl | rfl <;> exact Or.inl (List.getElem_mem _)
          · rw [Walk.support_reverse, List.mem_reverse] at hzp
            rcases (Walk.mem_support_append_iff P₁.reverse P₂).mp hzp with hp1 | hp2
            · rw [Walk.support_reverse, List.mem_reverse] at hp1
              exact (hm₁ z hp1).symm.imp_left fun (h : z = C[0]'(by omega)) ↦
                h ▸ List.getElem_mem (by omega)
            · exact (hm₂ z hp2).symm.imp_left fun (h : z = C[2]'(by omega)) ↦
                h ▸ List.getElem_mem (by omega)
        rcases hz3 with hzB | hzx | hzy
        · rcases hz2' with hzC | ⟨_, hnB, _⟩
          exacts [((hBsubB₁ hzB).1 hzC).elim, (hnB hzB).elim]
        · exact hzx
        · rcases hz2' with hzC | ⟨_, _, hny⟩
          · -- On cyc2, the only C-vertices are C[0], C[1], C[2], so y = C[5] cannot belong.
            rcases (Walk.mem_support_append_iff arc02 Pbr.reverse).mp hz2 with hza | hzp
            · simp only [arc02, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hza
              rcases hza with h | h | h
              exacts [(hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)).elim,
                (hij_ne 5 1 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)).elim,
                (hij_ne 5 2 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)).elim]
            · rw [Walk.support_reverse, List.mem_reverse] at hzp
              rcases hPbr_C z hzp hzC with h | h
              exacts [(hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)).elim,
                (hij_ne 5 2 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)).elim]
          · exact (hny hzy).elim
      · rintro z ⟨hz3, hz1⟩
        rcases hz1 with rfl | rfl | rfl
        · rfl
        · rcases hz3 with hzB | h | h
          exacts [((hBsubB₁ hzB).1 (List.getElem_mem _)).elim,
            (hxC (h ▸ List.getElem_mem _)).elim,
            (hij_ne 0 5 (by omega) (by omega) (by decide) (h.trans hy5)).elim]
        · rcases hz3 with hzB | h | h
          exacts [((hBsubB₁ hzB).1 (List.getElem_mem _)).elim,
            (hxC (h ▸ List.getElem_mem _)).elim,
            (hij_ne 4 5 (by omega) (by omega) (by decide) (h.trans hy5)).elim]
    · -- Chord s(C[2], C[4]): {C[2], C[5]} separates K = {C[3], C[4]} (ncard = 2)!
      refine hgood_cut_kill (List.getElem_mem (by omega : 2 < C.length))
        (List.getElem_mem (by omega : 5 < C.length)) (hij_ne 2 5 (by omega) (by omega) (by decide))
        {C[3]'(by omega), C[4]'(by omega)} ⟨_, Or.inl rfl⟩
        (by rintro _ (rfl | rfl) <;> exact List.getElem_mem _)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          exacts [hij_ne 3 2 (by omega) (by omega) (by decide) h,
            hij_ne 3 5 (by omega) (by omega) (by decide) h,
            hij_ne 4 2 (by omega) (by omega) (by decide) h,
            hij_ne 4 5 (by omega) (by omega) (by decide) h]) ?_
        (Or.inl (by rw [Set.ncard_pair (hij_ne 3 4 (by omega) (by omega) (by decide))]))
      rintro _ (rfl | rfl) v hadj
      · rcases hnb_on_C 3 (by decide) hn3 v hadj with rfl | rfl | heq
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · rw [hch, Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          exacts [(hij_ne 3 2 (by omega) (by omega) (by decide) h).elim,
            (hij_ne 3 4 (by omega) (by omega) (by decide) h).elim]
      · rcases hnb_on_C 4 (by decide) hn4 v hadj with rfl | rfl | heq
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · rw [hch, Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, rfl⟩
          exacts [(hij_ne 4 2 (by omega) (by omega) (by decide) h).elim, Or.inr (Or.inl rfl)]
    · -- Chord s(C[1], C[3]): Θ^e via parity of P₁ vs P₂ (main.tex line 500)!
      have h13 : G.Adj (C[1]'(by omega)) (C[3]'(by omega)) := by
        rw [Sym2.eq_iff] at hch
        rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hadj₀, hadj₀.symm]
      obtain ⟨rE, rO, hrE, hrO, herE, horO, hrES, hrOS⟩ := hR.exists_even_and_odd_path
      rcases Nat.even_or_odd P₁.length with heP₁ | hoP₁
      · -- P₁ is even, so P₂ is odd: Θ^e between x and C[0]!
        have hoP₂ : Odd P₂.length := by
          rw [Nat.odd_iff] at hPbr_odd ⊢; rw [Nat.even_iff] at heP₁; omega
        -- Path 1: P₁ (even)
        -- Path 2: P₂ ++ C[2]-C[3]-C[1]-C[0] (odd + 3 = even!)
        let tail2 : G.Walk (C[2]'(by omega)) (C[0]'(by omega)) :=
          Walk.cons h23 (Walk.cons h13.symm (Walk.cons h01.symm Walk.nil))
        have htail2 : tail2.IsPath := Walk.IsPath.mk' (by
          simp [tail2, hij_ne 2 3 (by omega) (by omega) (by decide),
            hij_ne 2 1 (by omega) (by omega) (by decide),
            hij_ne 2 0 (by omega) (by omega) (by decide),
            hij_ne 3 1 (by omega) (by omega) (by decide),
            hij_ne 3 0 (by omega) (by omega) (by decide),
            hij_ne 1 0 (by omega) (by omega) (by decide)])
        let q₂ : G.Walk x (C[0]'(by omega)) := P₂.append tail2
        have hq₂ : q₂.IsPath := isPath_append_of_support_inter hP₂ htail2 fun z hzp hzt ↦ by
          have hzC : z ∈ C := by
            simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzt
            rcases hzt with rfl | rfl | rfl | rfl <;> exact List.getElem_mem _
          exact (hm₂ z hzp).resolve_left fun h ↦ h.1.1 hzC
        have he_q₂ : Even q₂.length := by
          dsimp only [q₂, tail2]; simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
          rw [Nat.odd_iff] at hoP₂; rw [Nat.even_iff]; omega
        -- Path 3: rO ++ (y = C[5])-C[0] (odd + 1 = even!)
        have hy0 : G.Adj y (C[0]'(by omega)) := hy5 ▸ h50
        let tail3 : G.Walk y (C[0]'(by omega)) := Walk.cons hy0 Walk.nil
        have htail3 : tail3.IsPath := Walk.IsPath.mk' (by simp [tail3, hy0.ne])
        let q₃ : G.Walk x (C[0]'(by omega)) := rO.append tail3
        have hq₃ : q₃.IsPath := isPath_append_of_support_inter hrO htail3 fun z hzr hzt ↦ by
          simp only [tail3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hzt
          refine hzt.resolve_right fun hz0 ↦ ?_
          rcases hrOS z hzr with hzB | hzx | hzy
          · exact (hBsubB₁ hzB).1 (hz0 ▸ List.getElem_mem _)
          · exact hxC (hzx ▸ hz0 ▸ List.getElem_mem _)
          · exact hy0.ne (hzy.symm.trans hz0)
        have he_q₃ : Even q₃.length := by
          dsimp only [q₃, tail3]; simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
          rw [Nat.odd_iff] at horO; rw [Nat.even_iff]; omega
        refine hG.2.1 (hasCycleDivFour_of_thetaEven
          (fun h ↦ hxC (by rw [h]; exact List.getElem_mem (by omega)))
          hP₁ hq₂ hq₃ heP₁ he_q₂ he_q₃ ?_ ?_ ?_)
        · intro z hz1 hz2
          rcases (Walk.mem_support_append_iff P₂ tail2).mp hz2 with hzp2 | hzt2
          · exact Or.inl (hdP z hz1 hzp2)
          · simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzt2
            have hzC : z ∈ C := by
              rcases hzt2 with rfl | rfl | rfl | rfl <;> exact List.getElem_mem _
            exact Or.inr ((hm₁ z hz1).resolve_left fun h ↦ h.1.1 hzC)
        · intro z hz2 hz3
          rcases (Walk.mem_support_append_iff rO tail3).mp hz3 with hzr | hzt3
          · rcases hrOS z hzr with hzB | hzx | hzy
            · exfalso
              rcases (Walk.mem_support_append_iff P₂ tail2).mp hz2 with hzp2 | hzt2
              · rcases hm₂ z hzp2 with ⟨_, hnB, _⟩ | rfl
                exacts [hnB hzB, (hBsubB₁ hzB).1 (List.getElem_mem _)]
              · simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hzt2
                rcases hzt2 with rfl | rfl | rfl | rfl <;>
                  exact (hBsubB₁ hzB).1 (List.getElem_mem _)
            · exact Or.inl hzx
            · exfalso
              rcases (Walk.mem_support_append_iff P₂ tail2).mp hz2 with hzp2 | hzt2
              · rcases hm₂ z hzp2 with ⟨_, _, hny⟩ | h
                exacts [hny hzy, hij_ne 5 2 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)]
              · simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hzt2
                rcases hzt2 with h | h | h | h
                exacts [hij_ne 5 2 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h),
                  hij_ne 5 3 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h),
                  hij_ne 5 1 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h),
                  hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)]
          · simp only [tail3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzt3
            rcases hzt3 with hzy | hz0
            · exfalso
              rcases (Walk.mem_support_append_iff P₂ tail2).mp hz2 with hzp2 | hzt2
              · rcases hm₂ z hzp2 with ⟨_, _, hny⟩ | h
                exacts [hny hzy, hij_ne 5 2 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)]
              · simp only [tail2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hzt2
                rcases hzt2 with h | h | h | h
                exacts [hij_ne 5 2 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h),
                  hij_ne 5 3 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h),
                  hij_ne 5 1 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h),
                  hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)]
            · exact Or.inr hz0
        · intro z hz1 hz3
          rcases (Walk.mem_support_append_iff rO tail3).mp hz3 with hzr | hzt3
          · rcases hrOS z hzr with hzB | hzx | hzy
            · exfalso
              rcases hm₁ z hz1 with ⟨_, hnB, _⟩ | rfl
              exacts [hnB hzB, (hBsubB₁ hzB).1 (List.getElem_mem _)]
            · exact Or.inl hzx
            · exfalso
              rcases hm₁ z hz1 with ⟨_, _, hny⟩ | h
              exacts [hny hzy, hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)]
          · simp only [tail3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzt3
            rcases hzt3 with hzy | hz0
            · exfalso
              rcases hm₁ z hz1 with ⟨_, _, hny⟩ | h
              exacts [hny hzy, hij_ne 5 0 (by omega) (by omega) (by decide) (hy5 ▸ hzy ▸ h)]
            · exact Or.inr hz0
      · -- P₁ is odd, so P₂ is even: Θ^e between x and y = C[5]!
        have heP₂ : Even P₂.length := by
          rw [Nat.odd_iff] at hPbr_odd hoP₁; rw [Nat.even_iff]; omega
        have h0y : G.Adj (C[0]'(by omega)) y := hy5 ▸ h50.symm
        have h4y : G.Adj (C[4]'(by omega)) y := hy5 ▸ h45
        -- Path 1: P₁ ++ C[0]-y (odd + 1 = even!)
        let t1 : G.Walk (C[0]'(by omega)) y := Walk.cons h0y Walk.nil
        have ht1 : t1.IsPath := Walk.IsPath.mk' (by simp [t1, h0y.ne])
        let q₁ : G.Walk x y := P₁.append t1
        have hq₁ : q₁.IsPath := isPath_append_of_support_inter hP₁ ht1 fun z hzp hzt ↦ by
          simp only [t1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hzt
          exact hzt.resolve_right fun hzy ↦
            (hm₁ z hzp).elim (fun h ↦ h.2.2 hzy) fun hz0 ↦ h0y.ne (hz0.symm.trans hzy)
        have he_q₁ : Even q₁.length := by
          dsimp only [q₁, t1]; simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
          rw [Nat.odd_iff] at hoP₁; rw [Nat.even_iff]; omega
        -- Path 2: P₂ ++ C[2]-C[1]-C[3]-C[4]-y (even + 4 = even!)
        let t2 : G.Walk (C[2]'(by omega)) y :=
          Walk.cons h12.symm (Walk.cons h13 (Walk.cons h34 (Walk.cons h4y Walk.nil)))
        have ht2 : t2.IsPath := Walk.IsPath.mk' (by
          simp [t2, hy5,
            hij_ne 2 1 (by omega) (by omega) (by decide),
            hij_ne 2 3 (by omega) (by omega) (by decide),
            hij_ne 2 4 (by omega) (by omega) (by decide),
            hij_ne 2 5 (by omega) (by omega) (by decide),
            hij_ne 1 3 (by omega) (by omega) (by decide),
            hij_ne 1 4 (by omega) (by omega) (by decide),
            hij_ne 1 5 (by omega) (by omega) (by decide),
            hij_ne 3 4 (by omega) (by omega) (by decide),
            hij_ne 3 5 (by omega) (by omega) (by decide),
            hij_ne 4 5 (by omega) (by omega) (by decide)])
        let q₂ : G.Walk x y := P₂.append t2
        have hq₂ : q₂.IsPath := isPath_append_of_support_inter hP₂ ht2 fun z hzp hzt ↦ by
          have hzC : z ∈ C := by
            simp only [t2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzt
            rcases hzt with rfl | rfl | rfl | rfl | rfl
            exacts [List.getElem_mem _, List.getElem_mem _, List.getElem_mem _, List.getElem_mem _,
              hy5 ▸ List.getElem_mem (by omega : 5 < C.length)]
          exact (hm₂ z hzp).resolve_left fun h ↦ h.1.1 hzC
        have he_q₂ : Even q₂.length := by
          dsimp only [q₂, t2]; simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
          rw [Nat.even_iff] at heP₂ ⊢; omega
        -- Path 3: rE (even)
        refine hG.2.1 (hasCycleDivFour_of_thetaEven hcut.1.1 hq₁ hq₂ hrE he_q₁ he_q₂ herE
          ?_ ?_ ?_)
        · intro z hz1 hz2
          rcases (Walk.mem_support_append_iff P₁ t1).mp hz1 with hzp1 | hzt1 <;>
            rcases (Walk.mem_support_append_iff P₂ t2).mp hz2 with hzp2 | hzt2
          · exact Or.inl (hdP z hzp1 hzp2)
          · have hzC : z ∈ C := by
              simp only [t2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hzt2
              rcases hzt2 with rfl | rfl | rfl | rfl | rfl
              exacts [List.getElem_mem _, List.getElem_mem _, List.getElem_mem _,
                List.getElem_mem _, hy5 ▸ List.getElem_mem (by omega : 5 < C.length)]
            have hz0 : z = C[0]'(by omega) := (hm₁ z hzp1).resolve_left fun h ↦ h.1.1 hzC
            subst hz0
            simp only [t2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzt2
            rcases hzt2 with h | h | h | h | h
            exacts [(hij_ne 0 2 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 0 1 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 0 3 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 0 4 (by omega) (by omega) (by decide) h).elim,
              (hij_ne 0 5 (by omega) (by omega) (by decide) (h.trans hy5)).elim]
          · simp only [t1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzt1
            rcases hzt1 with rfl | rfl
            · rcases hm₂ _ hzp2 with ⟨hB₁, _, _⟩ | h
              exacts [(hB₁.1 (List.getElem_mem _)).elim,
                (hij_ne 0 2 (by omega) (by omega) (by decide) h).elim]
            · exact Or.inr rfl
          · simp only [t1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hzt1
            rcases hzt1 with rfl | rfl
            · simp only [t2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hzt2
              rcases hzt2 with h | h | h | h | h
              exacts [(hij_ne 0 2 (by omega) (by omega) (by decide) h).elim,
                (hij_ne 0 1 (by omega) (by omega) (by decide) h).elim,
                (hij_ne 0 3 (by omega) (by omega) (by decide) h).elim,
                (hij_ne 0 4 (by omega) (by omega) (by decide) h).elim,
                (hij_ne 0 5 (by omega) (by omega) (by decide) (h.trans hy5)).elim]
            · exact Or.inr rfl
        · intro z hz2 hzr
          rcases hrES z hzr with hzB | rfl | rfl
          · exfalso
            rcases (Walk.mem_support_append_iff P₂ t2).mp hz2 with hzp2 | hzt2
            · rcases hm₂ z hzp2 with ⟨_, hnB, _⟩ | rfl
              exacts [hnB hzB, (hBsubB₁ hzB).1 (List.getElem_mem _)]
            · simp only [t2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hzt2
              rcases hzt2 with rfl | rfl | rfl | rfl | rfl
              exacts [(hBsubB₁ hzB).1 (List.getElem_mem _), (hBsubB₁ hzB).1 (List.getElem_mem _),
                (hBsubB₁ hzB).1 (List.getElem_mem _), (hBsubB₁ hzB).1 (List.getElem_mem _),
                (hBsubB₁ hzB).1 (hy5 ▸ List.getElem_mem (by omega : 5 < C.length))]
          · exact Or.inl rfl
          · exact Or.inr rfl
        · intro z hz1 hzr
          rcases hrES z hzr with hzB | rfl | rfl
          · exfalso
            rcases (Walk.mem_support_append_iff P₁ t1).mp hz1 with hzp1 | hzt1
            · rcases hm₁ z hzp1 with ⟨_, hnB, _⟩ | rfl
              exacts [hnB hzB, (hBsubB₁ hzB).1 (List.getElem_mem _)]
            · simp only [t1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hzt1
              rcases hzt1 with rfl | rfl
              exacts [(hBsubB₁ hzB).1 (List.getElem_mem _),
                (hBsubB₁ hzB).1 (hy5 ▸ List.getElem_mem (by omega : 5 < C.length))]
          · exact Or.inl rfl
          · exact Or.inr rfl
    · -- Chord s(C[1], C[5]): C[3] and C[4] both have degree 2 and are adjacent!
      have hne_u : ∀ k (hk : k < C.length), k ≠ 1 → k ≠ 5 →
          C[k]'hk ≠ u₀ ∧ C[k]'hk ≠ w₀ := fun k hk hk1 hk5 ↦ by
        rw [Sym2.eq_iff] at hch
        rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hij_ne k 1 hk (by omega) hk1, hij_ne k 5 hk (by omega) hk5⟩
        · exact ⟨hij_ne k 5 hk (by omega) hk5, hij_ne k 1 hk (by omega) hk1⟩
      exact not_adj_of_degree_two hG
        (hdeg2_if 3 (by omega) hn3 (hne_u 3 (by omega) (by decide) (by decide)).1
          (hne_u 3 (by omega) (by decide) (by decide)).2)
        (hdeg2_if 4 (by omega) hn4 (hne_u 4 (by omega) (by decide) (by decide)).1
          (hne_u 4 (by omega) (by decide) (by decide)).2) h34
    · -- Chord s(C[3], C[5]): {C[2], C[5]} separates K = {C[3], C[4]} (ncard = 2)!
      refine hgood_cut_kill (List.getElem_mem (by omega : 2 < C.length))
        (List.getElem_mem (by omega : 5 < C.length)) (hij_ne 2 5 (by omega) (by omega) (by decide))
        {C[3]'(by omega), C[4]'(by omega)} ⟨_, Or.inl rfl⟩
        (by rintro _ (rfl | rfl) <;> exact List.getElem_mem _)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          exacts [hij_ne 3 2 (by omega) (by omega) (by decide) h,
            hij_ne 3 5 (by omega) (by omega) (by decide) h,
            hij_ne 4 2 (by omega) (by omega) (by decide) h,
            hij_ne 4 5 (by omega) (by omega) (by decide) h]) ?_
        (Or.inl (by rw [Set.ncard_pair (hij_ne 3 4 (by omega) (by omega) (by decide))]))
      rintro _ (rfl | rfl) v hadj
      · rcases hnb_on_C 3 (by decide) hn3 v hadj with rfl | rfl | heq
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · rw [hch, Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨h, _⟩
          exacts [Or.inr (Or.inr rfl), (hij_ne 3 5 (by omega) (by omega) (by decide) h).elim]
      · rcases hnb_on_C 4 (by decide) hn4 v hadj with rfl | rfl | heq
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · rw [hch, Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          exacts [(hij_ne 4 3 (by omega) (by omega) (by decide) h).elim,
            (hij_ne 4 5 (by omega) (by omega) (by decide) h).elim]

/-- Asymmetric Subclaim 5.6 contradiction: $|N_X(B_1)| = 2$ and $|N_Y(B_1)| = 1$ cannot occur on
a $6$-cycle $C$ with a chord. -/
private lemma clOneChordOneNeighbor_two_X {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (h6 : C.length = 6)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {u₀ w₀ : V} (hu₀C : u₀ ∈ C) (hw₀C : w₀ ∈ C) (hadj₀ : G.Adj u₀ w₀)
    (hnot₀ : s(u₀, w₀) ∉ cycleEdgeSet C)
    (hNX2 : (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C).ncard = 2)
    (hNY1 : (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C).ncard = 1) : False := by
  classical
  have hCeven : Even C.length := ⟨3, by omega⟩
  obtain ⟨y₃, hy₃_eq⟩ := Set.ncard_eq_one.mp hNY1
  obtain ⟨u₁, u₂, hu12, hNX_eq⟩ := eq_pair_of_ncard_eq_two hNX2
  have hy₃NY : y₃ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C := hy₃_eq ▸ rfl
  have hdisjXY := disjoint_cyclePartX_cyclePartY hC
  have hspX : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ cyclePartX C → C[j]'hj ∈ cyclePartX C → Even (cycleSpan C i j) :=
    fun hi hj h1 h2 ↦ (even_cycleSpan_iff_same_part hC hCeven hi hj).mpr (Or.inl ⟨h1, h2⟩)
  have hceX : ∀ {u v : V}, u ∈ cyclePartX C → v ∈ cyclePartX C →
      s(u, v) ∉ cycleEdgeSet C :=
    fun h1 h2 ↦ not_mem_cycleEdgeSet_of_same_part hC hCeven (Or.inl ⟨h1, h2⟩)
  obtain ⟨x', hx'B₁, hx'notB, hx'_sep⟩ := exists_sep_in_G_minus_Q_of_two_mem_part
    hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
    mem_C_iff_mem_X_or_Y hdisjXY hspX hceX hu12 hNX_eq
  have hy₃_sep : ∀ b ∈ compVerts G {x, y} B, ∀ q ∈ cyclePartY C, ∀ w : G.Walk b q,
      (∀ v ∈ w.support, v ∉ cyclePartX C) → y₃ ∈ w.support := by
    intro b hbB q hqY w hwX
    have hqC : q ∈ C := (mem_C_iff_mem_X_or_Y q).mpr (Or.inr hqY)
    obtain ⟨a, t, haB₁, ht_notB₁, hat, _, hts⟩ := exists_boundary_step w
      (P := fun v ↦ v ∈ compVerts G {v : V | v ∈ C} B₁) (hBsubB₁ hbB) (fun h ↦ h.1 hqC)
    have htC : t ∈ C := (mem_compVerts_or_mem_of_adj haB₁ hat).resolve_left ht_notB₁
    have htY : t ∈ cyclePartY C := ((mem_C_iff_mem_X_or_Y t).mp htC).resolve_left (hwX t hts)
    have htNY : t ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C := ⟨⟨htC, a, haB₁, hat⟩, htY⟩
    rw [hy₃_eq, Set.mem_singleton_iff] at htNY
    exact htNY ▸ hts
  have hxy'_ne : x' ≠ y₃ := fun h ↦ hx'B₁.1 (h ▸ hy₃NY.1.1)
  have hy₃_notB : y₃ ∉ compVerts G {x, y} B := fun hB ↦ (hBsubB₁ hB).1 hy₃NY.1.1
  have hsep_BC : ∀ b ∈ compVerts G {x, y} B, ∀ c ∈ C, ∀ p : G.Walk b c,
      ∃ z ∈ p.support, z ∈ ({x', y₃} : Set V) := by
    intro b hbB c hcC p
    obtain ⟨w, q, _, hwC, hqsub, hqfirst⟩ :=
      exists_path_first_mem p (T := {v : V | v ∈ C}) ⟨c, Walk.end_mem_support p, hcC⟩
    rcases (mem_C_iff_mem_X_or_Y w).mp hwC with hwX | hwY
    · refine ⟨x', hqsub x' (hx'_sep b hbB w hwX q fun v hv hvY ↦ ?_), Or.inl rfl⟩
      have hvC : v ∈ C := (mem_C_iff_mem_X_or_Y v).mpr (Or.inr hvY)
      exact Set.disjoint_left.mp hdisjXY (hqfirst v hv hvC ▸ hwX) hvY
    · refine ⟨y₃, hqsub y₃ (hy₃_sep b hbB w hwY q fun v hv hvX ↦ ?_), Or.inr rfl⟩
      have hvC : v ∈ C := (mem_C_iff_mem_X_or_Y v).mpr (Or.inl hvX)
      exact Set.disjoint_left.mp hdisjXY hvX (hqfirst v hv hvC ▸ hwY)
  obtain ⟨_, hxy_cases⟩ := sep_B_from_C_implies hG B₀ hcut B D hBD hB₀sub hmax hC
    (by omega) hxy'_ne hx'notB hy₃_notB hsep_BC
  have hnorm_xy : ∀ {x₁ y₁ : V} (hcut₁ : IsGoodCut G x₁ y₁)
      (B_c D_c : (G.induce ({x₁, y₁}ᶜ : Set V)).ConnectedComponent), B_c ≠ D_c →
      compVerts G {x₁, y₁} B_c = compVerts G {x, y} B →
      compVerts G {x₁, y₁} D_c = compVerts G {x, y} D →
      x₁ = x' → y₁ = y₃ → False := by
    intro x₁ y₁ hcut₁ B_c D_c hBD_c hBc_eq hDc_eq hx₁ hy₁
    have hx₁C : x₁ ∉ C := hx₁ ▸ hx'B₁.1
    have hpair : ({x₁, y₁} : Set V) = {x, y} := by
      rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hx₁, hy₁]
      · rw [hx₁, hy₁, Set.pair_comm]
    have hCG1_c : ∀ v ∈ C, v ∈ compVerts G {x₁, y₁} D_c ∪ {x₁, y₁} :=
      fun v hv ↦ by simpa [hDc_eq, hpair] using hCG1 v hv
    have hBsub_c : compVerts G {x₁, y₁} B_c ⊆ compVerts G {v : V | v ∈ C} B₁ :=
      hBc_eq.symm ▸ hBsubB₁
    have hCmax_c : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
        (∀ v ∈ C', v ∈ compVerts G {x₁, y₁} D_c ∪ {x₁, y₁}) →
        ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
          compVerts G {x₁, y₁} B_c ⊆ compVerts G {v : V | v ∈ C'} B₁' →
          (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard :=
      fun C' hC' hC'ev hC'G1 B₁' hsub' ↦
        hCmax C' hC' hC'ev (fun v hv ↦ by simpa [hDc_eq, hpair] using hC'G1 v hv)
          B₁' (hBc_eq ▸ hsub')
    have hmax_c : ∀ (x'' y'' : V), IsGoodCut G x'' y'' →
        x'' ∉ compVerts G {x₀, y₀} B₀ → y'' ∉ compVerts G {x₀, y₀} B₀ →
        ∀ (B'' : (G.induce ({x'', y''}ᶜ : Set V)).ConnectedComponent),
        compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x'', y''} B'' →
        (compVerts G {x'', y''} B'').ncard ≤ (compVerts G {x₁, y₁} B_c).ncard := by
      intro x'' y'' hg hx'' hy'' B'' hsub''
      rw [hBc_eq]; exact hmax x'' y'' hg hx'' hy'' B'' hsub''
    obtain ⟨iy, hiy, hy₃_get, ho_iy⟩ := hy₃NY.2
    obtain ⟨ry, hry_eq⟩ := ho_iy
    have hry : ry < 3 := by omega
    let C₁ := C.rotate (2 * ry + 2)
    have hC₁ : IsCycleList G C₁ := hC.rotate _
    have h6_1 : C₁.length = 6 := by simp [C₁, h6]
    have hmem₁ : ∀ v : V, v ∈ C₁ ↔ v ∈ C := fun _ ↦ List.mem_rotate
    obtain ⟨hX₁, hY₁⟩ := cyclePart_rotate_even hC hCeven (⟨ry + 1, by omega⟩ : Even (2 * ry + 2))
    have hy₁_5 : y₁ = C₁[5]'(by omega) := by
      rw [hy₁, hy₃_get]; simp only [C₁, List.getElem_rotate, h6]; congr 1; omega
    have hrun_core : ∀ (C₂ : List V) (hC₂ : IsCycleList G C₂) (h6_2 : C₂.length = 6)
        (hmem₂ : ∀ v : V, v ∈ C₂ ↔ v ∈ C) (heC₂ : cycleEdgeSet C₂ = cycleEdgeSet C)
        (hX₂ : cyclePartX C₂ = cyclePartX C) (hY₂ : cyclePartY C₂ = cyclePartY C)
        (hy₂_5 : y₁ = C₂[5]'(by omega)),
        ((compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C =
            {C₂[0]'(by omega), C₂[4]'(by omega)}) ∨
          (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C =
            {C₂[0]'(by omega), C₂[2]'(by omega)})) → False := by
      intro C₂ hC₂ h6_2 hmem₂ heC₂ hX₂ hY₂ hy₂_5 hNX_2
      obtain ⟨B₁_2, hB₁_2V, hB₁_2N⟩ := transport_cycle_comp hmem₂ B₁
      have hNY_2 : compNeighbors G {v : V | v ∈ C₂} B₁_2 ∩ cyclePartY C₂ =
          {C₂[5]'(by omega)} := by rw [hB₁_2N, hY₂, hy₃_eq, ← hy₁, hy₂_5]
      have hNX_2' : compNeighbors G {v : V | v ∈ C₂} B₁_2 ∩ cyclePartX C₂ =
            {C₂[0]'(by omega), C₂[4]'(by omega)} ∨
          compNeighbors G {v : V | v ∈ C₂} B₁_2 ∩ cyclePartX C₂ =
            {C₂[0]'(by omega), C₂[2]'(by omega)} := by rwa [hB₁_2N, hX₂]
      refine clOneChordOneNeighbor_core hG B₀ hcut₁ B_c D_c hBD_c (hBc_eq ▸ hB₀sub) hmax_c
        hC₂ h6_2 (fun v hv ↦ hCG1_c v ((hmem₂ v).mp hv))
        (hB₁_2V.symm ▸ hBsub_c)
        (fun C' hC' hC'ev hC'G1 B₁' hsub' ↦ by
          rw [hB₁_2V]; exact hCmax_c C' hC' hC'ev hC'G1 B₁' hsub')
        ((hmem₂ u₀).mpr hu₀C) ((hmem₂ w₀).mpr hw₀C) hadj₀ (heC₂.symm ▸ hnot₀)
        (fun h ↦ hx₁C ((hmem₂ x₁).mp h)) hy₂_5 hNY_2 hNX_2'
        fun b hbB q hqY w hwX ↦ hy₁ ▸ hy₃_sep b (hBc_eq ▸ hbB) q (hY₂ ▸ hqY) w
          fun v hv hvX ↦ hwX v hv (hX₂ ▸ hvX)
    have hX₁_eq : cyclePartX C₁ =
        {C₁[0]'(by omega), C₁[2]'(by omega), C₁[4]'(by omega)} := by
      ext v; simp only [mem_cyclePartX_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨i, hi, heq, hei⟩ ↦ ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := hei
        have hk : k < 3 := by omega
        interval_cases k <;> simp [heq]
      · rintro (rfl | rfl | rfl)
        exacts [⟨0, by omega, rfl, ⟨0, rfl⟩⟩, ⟨2, by omega, rfl, ⟨1, rfl⟩⟩,
          ⟨4, by omega, rfl, ⟨2, rfl⟩⟩]
    have hsub_024 : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C ⊆
        {C₁[0]'(by omega), C₁[2]'(by omega), C₁[4]'(by omega)} := by
      rw [← hX₁, ← hX₁_eq]; exact Set.inter_subset_right
    have hij₁ : ∀ (i j : ℕ) (hi : i < C₁.length) (hj : j < C₁.length), i ≠ j →
        C₁[i]'hi ≠ C₁[j]'hj := fun i j hi hj hne h ↦ hne (hC₁.getElem_inj hi hj h)
    by_cases h0_in : C₁[0]'(by omega) ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C
    · by_cases h4_in : C₁[4]'(by omega) ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C
      · have hsub : ({C₁[0]'(by omega), C₁[4]'(by omega)} : Set V) ⊆
            compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C := by
          rintro z (rfl | rfl) <;> assumption
        have heq_set : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C =
            {C₁[0]'(by omega), C₁[4]'(by omega)} :=
          (Set.eq_of_subset_of_ncard_le hsub
            (by rw [Set.ncard_pair (hij₁ 0 4 (by omega) (by omega) (by decide)), hNX2])
            (Set.toFinite _)).symm
        exact hrun_core C₁ hC₁ h6_1 hmem₁ (cycleEdgeSet_rotate C _) hX₁ hY₁ hy₁_5
          (Or.inl heq_set)
      · have hsub2 : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C ⊆
            {C₁[0]'(by omega), C₁[2]'(by omega)} := fun z hz ↦ by
          rcases hsub_024 hz with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl, (h4_in hz).elim]
        have heq_set : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C =
            {C₁[0]'(by omega), C₁[2]'(by omega)} :=
          Set.eq_of_subset_of_ncard_le hsub2
            (by rw [Set.ncard_pair (hij₁ 0 2 (by omega) (by omega) (by decide)), hNX2])
            (Set.toFinite _)
        exact hrun_core C₁ hC₁ h6_1 hmem₁ (cycleEdgeSet_rotate C _) hX₁ hY₁ hy₁_5
          (Or.inr heq_set)
    · have hsub24 : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C ⊆
          {C₁[2]'(by omega), C₁[4]'(by omega)} := fun z hz ↦ by
        rcases hsub_024 hz with rfl | rfl | rfl
        exacts [(h0_in hz).elim, Or.inl rfl, Or.inr rfl]
      have heq_24 : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C =
          {C₁[2]'(by omega), C₁[4]'(by omega)} :=
        Set.eq_of_subset_of_ncard_le hsub24
          (by rw [Set.ncard_pair (hij₁ 2 4 (by omega) (by omega) (by decide)), hNX2])
          (Set.toFinite _)
      let C₂ := C₁.reverse.rotate 1
      have hC₂ : IsCycleList G C₂ := hC₁.reverse.rotate 1
      have h6_2 : C₂.length = 6 := by simp [C₂, h6_1]
      have hmem₂ : ∀ v : V, v ∈ C₂ ↔ v ∈ C := fun v ↦
        List.mem_rotate.trans (List.mem_reverse.trans (hmem₁ v))
      have heC₂ : cycleEdgeSet C₂ = cycleEdgeSet C :=
        (cycleEdgeSet_rotate _ 1).trans
          ((cycleEdgeSet_reverse C₁).trans (cycleEdgeSet_rotate C _))
      have hC₁ev : Even C₁.length := ⟨3, by omega⟩
      have hC₁rev_ev : Even C₁.reverse.length := by simpa using hC₁ev
      have hX₂ : cyclePartX C₂ = cyclePartX C :=
        (cyclePart_rotate_one hC₁.reverse hC₁rev_ev).1.trans
          ((cyclePart_reverse hC₁ev).2.trans hX₁)
      have hY₂ : cyclePartY C₂ = cyclePartY C :=
        (cyclePart_rotate_one hC₁.reverse hC₁rev_ev).2.trans
          ((cyclePart_reverse hC₁ev).1.trans hY₁)
      have hC₂_0 : C₂[0]'(by omega) = C₁[4]'(by omega) := by
        simp [C₂, List.getElem_rotate, List.getElem_reverse, h6_1]
      have hC₂_2 : C₂[2]'(by omega) = C₁[2]'(by omega) := by
        simp [C₂, List.getElem_rotate, List.getElem_reverse, h6_1]
      have hC₂_5 : C₂[5]'(by omega) = C₁[5]'(by omega) := by
        simp [C₂, List.getElem_rotate, List.getElem_reverse, h6_1]
      exact hrun_core C₂ hC₂ h6_2 hmem₂ heC₂ hX₂ hY₂ (hy₁_5.trans hC₂_5.symm)
        (Or.inr (by rw [heq_24, hC₂_0, hC₂_2, Set.pair_comm]))
  rcases hxy_cases with ⟨hx'_eq, hy₃_eq'⟩ | ⟨hx'_eq, hy₃_eq'⟩
  · exact hnorm_xy hcut B D hBD rfl rfl hx'_eq.symm hy₃_eq'.symm
  · obtain ⟨B_sw, D_sw, hBD_sw, hB_sw, hD_sw⟩ := swap_goodCut_components B D hBD
    exact hnorm_xy (IsGoodCut.symm.mp hcut) B_sw D_sw hBD_sw hB_sw hD_sw
      hx'_eq.symm hy₃_eq'.symm

/-- **Subclaim 5.6**: $C$ has a chord and
$|N_X(B_1)| = |N_Y(B_1)| = 1$. -/
theorem clOneChordOneNeighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard) :
    (∃ u₀ ∈ C, ∃ w₀ ∈ C, G.Adj u₀ w₀ ∧ s(u₀, w₀) ∉ cycleEdgeSet C) ∧
    (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C).ncard = 1 ∧
    (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C).ncard = 1 := by
  classical
  have h6 : C.length = 6 :=
    clCycle6 hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
  obtain ⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩ := clTwoNeighbor hG hcut hBD hC hCeven hCG1 hBsubB₁
  have h1N := clOneNeighbor hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
  have hchord : ∃ u₀ ∈ C, ∃ w₀ ∈ C, G.Adj u₀ w₀ ∧ s(u₀, w₀) ∉ cycleEdgeSet C := by
    by_contra hno_ch
    push Not at hno_ch
    have hSC : compNeighbors G {v : V | v ∈ C} B₁ ⊆ {v : V | v ∈ C} := fun _ hv ↦ hv.1
    have hN_split : compNeighbors G {v : V | v ∈ C} B₁ =
        (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C) ∪
        (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C) := by
      ext v; refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
      exact ((mem_C_iff_mem_X_or_Y v).mp hv.1).imp (⟨hv, ·⟩) (⟨hv, ·⟩)
    have hS_le3 : (compNeighbors G {v : V | v ∈ C} B₁).ncard ≤ 3 := by
      have hdisj : Disjoint (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C)
          (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C) :=
        (disjoint_cyclePartX_cyclePartY hC).mono Set.inter_subset_right Set.inter_subset_right
      rw [hN_split, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      rcases h1N with h1 | h1 <;> omega
    have hhit : ∀ (i : ℕ) (hi : i < C.length),
        C[i]'hi ∈ compNeighbors G {v : V | v ∈ C} B₁ ∨
          C[(i + 1) % C.length]'(Nat.mod_lt _ hC.pos_length) ∈
            compNeighbors G {v : V | v ∈ C} B₁ := fun i hi ↦ by
      obtain ⟨k, hk, hki, v, hadj, hnot⟩ :=
        degree_ne_two_edge_outside_cycle hG hC hi (Nat.mod_lt _ hC.pos_length) (hC.2.2 i hi)
      have hkS : C[k]'hk ∈ compNeighbors G {v : V | v ∈ C} B₁ := by
        rcases mem_neighbors_or_chord_of_outside_edge hG B₀ hcut B D hBD hB₀sub hmax
            hC hCeven hCG1 hBsubB₁ hCmax (List.getElem_mem hk) hadj hnot with hN | ⟨hvC, h1, h2⟩
        · exact hN
        · exact (h2 (hno_ch _ (List.getElem_mem hk) v hvC h1)).elim
      rcases hki with rfl | rfl; exacts [Or.inl hkS, Or.inr hkS]
    rcases hitting_set_even_cycle hC hCeven hSC hhit with hlt | ⟨_, hSX | hSY⟩
    · omega
    · have hNY0 : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C = ∅ := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hvN hvY
        exact Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC) (hSX ▸ hvN) hvY
      rw [hNY0, Set.ncard_empty] at hY1; omega
    · have hNX0 : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C = ∅ := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hvN hvX
        exact Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC) hvX (hSY ▸ hvN)
      rw [hNX0, Set.ncard_empty] at hX1; omega
  obtain ⟨u₀, hu₀C, w₀, hw₀C, hadj₀, hnot₀⟩ := hchord
  refine ⟨⟨u₀, hu₀C, w₀, hw₀C, hadj₀, hnot₀⟩, ?_⟩
  rcases h1N with hNX1 | hNY1
  · refine ⟨hNX1, ?_⟩
    by_contra hNY_ne1
    have hNY2 : (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C).ncard = 2 := by omega
    let C' := C.rotate 1
    have hC' : IsCycleList G C' := hC.rotate 1
    have h6' : C'.length = 6 := by simp [C', h6]
    have hmem' : ∀ v : V, v ∈ C' ↔ v ∈ C := fun _ ↦ List.mem_rotate
    obtain ⟨B₁', hB₁'V, hB₁'N⟩ := transport_cycle_comp hmem' B₁
    obtain ⟨hX', hY'⟩ := cyclePart_rotate_one hC hCeven
    exact clOneChordOneNeighbor_two_X hG B₀ hcut B D hBD hB₀sub hmax hC' h6'
      (fun v hv ↦ hCG1 v ((hmem' v).mp hv))
      (hB₁'V.symm ▸ hBsubB₁)
      (fun C'' hC'' hC''ev hC''G1 B₁'' hsub'' ↦ by
        rw [hB₁'V]; exact hCmax C'' hC'' hC''ev hC''G1 B₁'' hsub'')
      ((hmem' u₀).mpr hu₀C) ((hmem' w₀).mpr hw₀C) hadj₀
      ((cycleEdgeSet_rotate C 1).symm ▸ hnot₀)
      (by rwa [hB₁'N, hX']) (by rwa [hB₁'N, hY'])
  · refine ⟨?_, hNY1⟩
    by_contra hNX_ne1
    exact clOneChordOneNeighbor_two_X hG B₀ hcut B D hBD hB₀sub hmax hC h6 hCG1 hBsubB₁ hCmax
      hu₀C hw₀C hadj₀ hnot₀ (by omega) hNY1

end SubclaimOneChordOneNeighbor

end Papers.arxiv_2312_09999
