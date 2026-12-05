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

import Papers.arxiv_2312_09999.GoodCutHelpers
import Papers.arxiv_2312_09999.GoodCutCaseA
import Papers.arxiv_2312_09999.GoodCutComponents
import Papers.arxiv_2312_09999.GoodCutCaseBChord
import Papers.arxiv_2312_09999.Bridges
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Claim 5 Subclaim 5.1: Case B and Unique Component $B_1$

Completes Case B (`|N_C(D₁)| = 2`) and combines it with `clOneComponent_caseA` and
`caseB_chord_contradiction` to prove Subclaim 5.1 from Section 3 of
Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`): for a $B_1$-maximal even cycle $C$ in
$G_1$, every connected component of $G - C$ equals $B_1$.

## Main declarations

* `clOneComponent_caseB`: rules out any component $D_1 \ne B_1$ with $|N_C(D_1)| = 2$.
* `clOneComponent`: Subclaim 5.1, showing that $G - C$ has the unique
  connected component $B_1$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 419–447.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Case B Internal-`B₁` Path Subcase (`D₂ = B₁`) -/

section CaseBB1

private lemma three_disjoint_walks_c'_to_C_absurd {V : Type*} {G : SimpleGraph V}
    {x y : V} {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {a : V} {c' : G.Walk a a}
    (hc'B : ∀ z ∈ c'.support, z ∈ compVerts G {x, y} B ∨ z = x ∨ z = y)
    {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (ha₁ : a₁ ∈ c'.support) (ha₂ : a₂ ∈ c'.support) (ha₃ : a₃ ∈ c'.support)
    (hb₁ : b₁ ∈ C) (hb₂ : b₂ ∈ C) (hb₃ : b₃ ∈ C)
    {q₁ : G.Walk a₁ b₁} {q₂ : G.Walk a₂ b₂} {q₃ : G.Walk a₃ b₃}
    (hd12 : ∀ z ∈ q₁.support, z ∉ q₂.support) (hd13 : ∀ z ∈ q₁.support, z ∉ q₃.support)
    (hd23 : ∀ z ∈ q₂.support, z ∉ q₃.support) : False := by
  have hhit : ∀ {a₀ b₀ : V}, a₀ ∈ c'.support → b₀ ∈ C → ∀ q : G.Walk a₀ b₀,
      ∃ z ∈ q.support, z = x ∨ z = y := fun {a₀ b₀} ha hb q ↦ by
    by_cases hax : a₀ = x ∨ a₀ = y
    · exact ⟨a₀, Walk.start_mem_support q, hax⟩
    · by_cases hbx : b₀ = x ∨ b₀ = y
      · exact ⟨b₀, Walk.end_mem_support q, hbx⟩
      · have haB := (hc'B a₀ ha).resolve_right hax
        have hbD := (hCG1 b₀ hb).resolve_right hbx
        obtain ⟨u, v, hu, hv, huv, _, hvp⟩ := exists_boundary_step
          (P := fun w ↦ w ∈ compVerts G {x, y} B) q haB
          (Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD).symm hbD)
        exact ⟨v, hvp, (mem_compVerts_or_mem_of_adj hu huv).resolve_left hv⟩
  obtain ⟨z₁, hz₁q, hz₁⟩ := hhit ha₁ hb₁ q₁
  obtain ⟨z₂, hz₂q, hz₂⟩ := hhit ha₂ hb₂ q₂
  obtain ⟨z₃, hz₃q, hz₃⟩ := hhit ha₃ hb₃ q₃
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;> rcases hz₃ with rfl | rfl
  exacts [hd12 _ hz₁q hz₂q, hd12 _ hz₁q hz₂q, hd13 _ hz₁q hz₃q, hd23 _ hz₂q hz₃q,
    hd23 _ hz₂q hz₃q, hd13 _ hz₁q hz₃q, hd12 _ hz₁q hz₂q, hd12 _ hz₁q hz₂q]

private lemma exists_path_from_neighbor_to_S {V : Type*} {G : SimpleGraph V}
    {C : List V} {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    {r₀ w₀ : V} (hr₀N : r₀ ∈ compNeighbors G {v : V | v ∈ C} B₁)
    (hw₀B₁ : w₀ ∈ compVerts G {v : V | v ∈ C} B₁)
    {S : Set V} (hw₀S : w₀ ∈ S) (hr₀_notS : r₀ ∉ S) :
    ∃ (z : V) (q : G.Walk r₀ z), q.IsPath ∧ 1 ≤ q.length ∧ z ∈ S ∧
      (∀ w ∈ q.support, w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = r₀) ∧
      z ∈ compVerts G {v : V | v ∈ C} B₁ ∧
      (∀ w ∈ q.support, w ∈ C → w = r₀) ∧
      (∀ w ∈ q.support, w ∈ S → w = z) := by
  obtain ⟨_, b₀, hb₀B₁, hrb₀⟩ := hr₀N
  obtain ⟨pw⟩ := (connected_induce_compVerts G {v : V | v ∈ C} B₁).preconnected
    ⟨b₀, hb₀B₁⟩ ⟨w₀, hw₀B₁⟩
  let raw : G.Walk r₀ w₀ := Walk.cons hrb₀.symm (liftInduceWalk pw)
  have hw₀_raw : w₀ ∈ raw.support := List.mem_cons_of_mem _ (Walk.end_mem_support _)
  obtain ⟨z, q, hq, hzS, hq_sub, hq_first⟩ := exists_path_first_mem raw ⟨w₀, hw₀_raw, hw₀S⟩
  have hz_ne : z ≠ r₀ := fun h ↦ hr₀_notS (h ▸ hzS)
  have hq_len : 1 ≤ q.length := by
    cases q with | nil => exact (hz_ne rfl).elim | cons _ _ => simp
  have hqB₁ : ∀ w ∈ q.support, w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = r₀ := fun w hw ↦ by
    rcases List.mem_cons.mp (hq_sub w hw) with rfl | hw'
    · exact Or.inr rfl
    · exact Or.inl (liftInduceWalk_mem _ hw')
  have hzB₁ : z ∈ compVerts G {v : V | v ∈ C} B₁ :=
    (hqB₁ z (Walk.end_mem_support q)).resolve_right hz_ne
  exact ⟨z, q, hq, hq_len, hzS, hqB₁, hzB₁,
    fun w hw hwC ↦ (hqB₁ w hw).resolve_left fun hB ↦ hB.1 hwC, hq_first⟩

private lemma exists_mem_cycle_diff_pair {V : Type*} {G : SimpleGraph V}
    {a₁ : V} {c' : G.Walk a₁ a₁} (hc' : c'.IsCycle) (r₁ r₂ : V) :
    ∃ w₀ ∈ c'.support, w₀ ≠ r₁ ∧ w₀ ≠ r₂ := by
  classical
  have hlen : c'.support.tail.length = c'.length := by
    have := c'.length_support; cases c' <;> simp_all
  have hc3 : ({r₁, r₂} : Finset V).card < c'.support.tail.toFinset.card := by
    rw [List.toFinset_card_of_nodup hc'.support_nodup, hlen]
    have := hc'.three_le_length; have := Finset.card_le_two (a := r₁) (b := r₂); omega
  obtain ⟨w₀, hw₀_c, hw₀_nr⟩ := Finset.exists_mem_notMem_of_card_lt_card hc3
  simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₀_c hw₀_nr
  exact ⟨w₀, List.mem_of_mem_tail hw₀_c, hw₀_nr.1, hw₀_nr.2⟩

private lemma lift_adjustableBridge_disj {V : Type*} {G : SimpleGraph V}
    {C : List V} {r₁ r₂ a₁ a₂ : V} (hr₁C : r₁ ∈ C) (hr₂C : r₂ ∈ C)
    {c' : G.Walk a₁ a₁} {p₁ : G.Walk r₁ a₁} {p₂ : G.Walk a₂ r₂}
    (hc' : c'.IsCycle) (hc'odd : Odd c'.length) (ha₂ : a₂ ∈ c'.support)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (h1c : ∀ z ∈ p₁.support, z ∈ c'.support → z = a₁)
    (h2c : ∀ z ∈ p₂.support, z ∈ c'.support → z = a₂)
    (h12 : ∀ z ∈ p₁.support, z ∉ p₂.support)
    (hc'no : ∀ e ∈ c'.edges, e ∉ cycleEdgeSet C)
    (hp₁no : ∀ e ∈ p₁.edges, e ∉ cycleEdgeSet C)
    (hp₂no : ∀ e ∈ p₂.edges, e ∉ cycleEdgeSet C)
    (hS_C : ∀ z ∈ ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support} : Set V),
      z ∈ C → z = r₁ ∨ z = r₂) :
    IsAdjustableBridge G C r₁ r₂
      ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support}) := by
  obtain ⟨c'', hc''s, hc''l, _⟩ := exists_walk_deleteEdges_of_notMem c' hc'no
  obtain ⟨p₁'', hp₁''s, _, hp₁''p⟩ := exists_walk_deleteEdges_of_notMem p₁ hp₁no
  obtain ⟨p₂'', hp₂''s, _, hp₂''p⟩ := exists_walk_deleteEdges_of_notMem p₂ hp₂no
  have hc''cyc : c''.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, hc''l]
    refine ⟨?_, hc'.three_le_length⟩
    cases c'' with
    | nil => simp [Walk.length_nil] at hc''l; have := hc'.three_le_length; omega
    | cons _ rest =>
      have htail : rest.support = c'.support.tail := by simpa using congrArg List.tail hc''s
      have hrest : rest.IsPath := by rw [Walk.isPath_def, htail]; exact hc'.support_nodup
      simpa [Walk.tail_cons] using hrest
  exact ⟨⟨a₁, a₂, c'', p₁'', p₂'', hc''cyc, hc''l.symm ▸ hc'odd, hc''s.symm ▸ ha₂,
    hp₁''p hp₁, hp₂''p hp₂,
    fun z h1 h2 ↦ h1c z (hp₁''s ▸ h1) (hc''s ▸ h2),
    fun z h1 h2 ↦ h2c z (hp₂''s ▸ h1) (hc''s ▸ h2),
    fun z h1 h2 ↦ h12 z (hp₁''s ▸ h1) (hp₂''s ▸ h2),
    fun z hz ↦ .inl (.inl (hc''s ▸ hz)), fun z hz ↦ .inl (.inr (hp₁''s ▸ hz)),
    fun z hz ↦ .inr (hp₂''s ▸ hz)⟩, hr₁C, hr₂C, hS_C⟩

private lemma not_mem_cycleEdgeSet_of_walk_avoid_pair {V : Type*} {G : SimpleGraph V}
    {C : List V} (hC : IsCycleList G C) {a b : V} (w : G.Walk a b)
    (hC_eq : ∃ v₀ : V, ∀ z ∈ w.support, z ∈ C → z = v₀) :
    ∀ e ∈ w.edges, e ∉ cycleEdgeSet C := by
  obtain ⟨v₀, hv₀⟩ := hC_eq
  intro e he heC
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e
  obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp heC
  have hne : C[i]'hi ≠ C[(i + 1) % C.length]'(Nat.mod_lt _ hC.pos_length) := (hC.2.2 i hi).ne
  have huC : u ∈ C := by
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.getElem_mem _
  have hvC : v ∈ C := by
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact List.getElem_mem _
  have huv_eq : u = v := (hv₀ u (Walk.fst_mem_support_of_mem_edges w he) huC).trans
    (hv₀ v (Walk.snd_mem_support_of_mem_edges w he) hvC).symm
  rw [huv_eq, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne (h1.symm.trans h2)
  · exact hne (h2.symm.trans h1)

private lemma caseB_B1_attached {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    {D₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent} (hD₁B₁ : D₁ ≠ B₁)
    {i₁ j₁ i₂ j₂ : ℕ} (hord : CyclicOrder4 C.length i₁ j₁ i₂ j₂)
    {P₁ : G.Walk (C[i₁]'hord.1) (C[i₂]'hord.2.2.1)}
    (hP₁ : IsCycleBridge G C P₁) (heP₁ : Even P₁.length)
    (hP₁D1 : ∀ w ∈ P₁.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨
      w = C[i₁]'hord.1 ∨ w = C[i₂]'hord.2.2.1)
    (hv₂N : C[j₂]'hord.2.2.2.1 ∈ compNeighbors G {v : V | v ∈ C} B₁)
    (hnot24 : s(C[j₁]'hord.2.1, C[j₂]'hord.2.2.2.1) ∉ cycleEdgeSet C)
    {r₁ r₂ a₁ a₂ : V} {c' : G.Walk a₁ a₁} {p₁ : G.Walk r₁ a₁} {p₂ : G.Walk a₂ r₂}
    (hr₁N : r₁ ∈ compNeighbors G {v : V | v ∈ C} B₁)
    (hr₂N : r₂ ∈ compNeighbors G {v : V | v ∈ C} B₁)
    (hne : r₁ ≠ r₂) (hc' : c'.IsCycle) (hc'odd : Odd c'.length) (ha₂ : a₂ ∈ c'.support)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hc'B : ∀ z ∈ c'.support, z ∈ compVerts G {x, y} B ∨ z = x ∨ z = y)
    (h1c : ∀ z ∈ p₁.support, z ∈ c'.support → z = a₁)
    (h2c : ∀ z ∈ p₂.support, z ∈ c'.support → z = a₂)
    (h12 : ∀ z ∈ p₁.support, z ∉ p₂.support)
    (hS : ∀ z ∈ ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support} : Set V),
      z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = r₁ ∨ z = r₂)
    (hbridge : IsAdjustableBridge G C r₁ r₂
      ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support}))
    (hv₁_eq : C[j₁]'hord.2.1 = r₁) : False := by
  have ⟨e12, _, e14, e23, e24, e34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  let v₁ := C[j₁]'h2; let v₂ := C[j₂]'h4
  have hv12 : v₁ ≠ v₂ := fun h ↦ e24 (hC.getElem_inj h2 h4 h)
  have hu12 : C[i₁]'h1 ≠ v₁ := fun h ↦ e12 (hC.getElem_inj h1 h2 h)
  have hu14 : C[i₁]'h1 ≠ v₂ := fun h ↦ e14 (hC.getElem_inj h1 h4 h)
  have hu32 : C[i₂]'h3 ≠ v₁ := fun h ↦ e23 (hC.getElem_inj h2 h3 h.symm)
  have hu34 : C[i₂]'h3 ≠ v₂ := fun h ↦ e34 (hC.getElem_inj h3 h4 h)
  have hP₁nB1 : ∀ w ∈ P₁.support, w ∉ compVerts G {v : V | v ∈ C} B₁ := fun w hw hB ↦
    (hP₁D1 w hw).elim (Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁B₁) · hB)
      (fun h ↦ h.elim (fun he ↦ hB.1 (he ▸ List.getElem_mem h1))
        (fun he ↦ hB.1 (he ▸ List.getElem_mem h3)))
  have hP₁_not_v12 : ∀ z ∈ P₁.support, z ≠ v₁ ∧ z ≠ v₂ := fun z hzP ↦
    ⟨fun h ↦ (hP₁.2.2.2.2.2.2 z hzP (h ▸ List.getElem_mem h2)).elim
        (fun h1' ↦ hu12 (h1'.symm.trans h)) (fun h3' ↦ hu32 (h3'.symm.trans h)),
     fun h ↦ (hP₁.2.2.2.2.2.2 z hzP (h ▸ List.getElem_mem h4)).elim
        (fun h1' ↦ hu14 (h1'.symm.trans h)) (fun h3' ↦ hu34 (h3'.symm.trans h))⟩
  let S : Set V := {w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support}
  by_cases hr₂v₂ : r₂ = v₂
  · subst hv₁_eq hr₂v₂
    exact hG.2.1 (leBridge_adjustable_crossed hC hCeven hP₁ heP₁ hbridge
      (fun z hzP hzS ↦ (hS z hzS).elim (hP₁nB1 z hzP)
        (fun h ↦ h.elim (hP₁_not_v12 z hzP).1 (hP₁_not_v12 z hzP).2))
      h1 h3 h2 h4 rfl rfl rfl rfl (Or.inl hord))
  have hv₂_notS : v₂ ∉ S := fun hz ↦
    (hbridge.2.2.2 v₂ hz (List.getElem_mem h4)).elim
      (fun h ↦ hv12 (h.trans hv₁_eq.symm).symm) (fun h ↦ hr₂v₂ h.symm)
  obtain ⟨w₀, hw₀c, hw₀1, hw₀2⟩ := exists_mem_cycle_diff_pair hc' r₁ r₂
  have hw₀B₁ : w₀ ∈ compVerts G {v : V | v ∈ C} B₁ :=
    ((hS w₀ (.inl (.inl hw₀c))).resolve_right (by simp [hw₀1, hw₀2]))
  obtain ⟨z, q, hq, hq_len, hzS, hqB₁, hzB₁, hqC, hq_first⟩ :=
    exists_path_from_neighbor_to_S hv₂N hw₀B₁ (S := S) (.inl (.inl hw₀c)) hv₂_notS
  have hzC : z ∉ C := hzB₁.1
  have hz_ne_r1 : z ≠ r₁ := fun h ↦ hzC (h ▸ hr₁N.1)
  have hz_ne_r2 : z ≠ r₂ := fun h ↦ hzC (h ▸ hr₂N.1)
  have hP₁_not_q : ∀ w ∈ P₁.support, w ∉ q.support := fun w hwP hwq ↦
    (hqB₁ w hwq).elim (hP₁nB1 w hwP) (hP₁_not_v12 w hwP).2
  by_cases hzp₁ : z ∈ p₁.support
  · have hr₁_ne_a₁ : r₁ ≠ a₁ := by
      intro h; subst h
      have hsub : p₁.support = [r₁] := by
        cases p₁ with
        | nil => rfl
        | cons hadj rest =>
          exfalso
          have hnod := hp₁.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.1 (Walk.end_mem_support rest)
      rw [hsub, List.mem_singleton] at hzp₁
      exact hz_ne_r1 hzp₁
    have hr₁_not_c' : r₁ ∉ c'.support := fun hm ↦ hr₁_ne_a₁ (h1c r₁ (Walk.start_mem_support p₁) hm)
    have hr₁_not_p₂ : r₁ ∉ p₂.support := fun hm ↦ h12 r₁ (Walk.start_mem_support p₁) hm
    obtain ⟨p₁L, p₁R, hp₁L, hp₁R, _, hp₁L_s, hp₁R_s, _, _, hspl₁⟩ := walk_split_at hp₁ hzp₁
    have hr₁_not_p₁R : r₁ ∉ p₁R.support := fun hm ↦
      hz_ne_r1 (hspl₁ r₁ (Walk.start_mem_support p₁L) hm).symm
    let br : G.Walk v₁ v₂ := (p₁L.copy hv₁_eq.symm rfl).append q.reverse
    have hbr_path : br.IsPath := isPath_append_of_support_inter
      ((Walk.isPath_copy ..).mpr hp₁L) hq.reverse fun w hw1 hw2 ↦ by
        rw [Walk.support_copy] at hw1
        rw [Walk.support_reverse, List.mem_reverse] at hw2
        exact hq_first w hw2 (.inl (.inr (hp₁L_s w hw1)))
    have hp₁L_len : 1 ≤ p₁L.length := by
      cases p₁L with | nil => exact (hz_ne_r1 rfl).elim | cons _ _ => simp
    have hbr_len : 2 ≤ br.length := by
      simp only [br, Walk.length_append, Walk.length_copy, Walk.length_reverse]; omega
    have hbrB₁ : ∀ w ∈ br.support, w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = v₁ ∨ w = v₂ := by
      intro w hw
      rcases (Walk.mem_support_append_iff _ _).mp hw with h1' | h2'
      · rw [Walk.support_copy] at h1'
        rcases hS w (.inl (.inr (hp₁L_s w h1'))) with hB | h1e | h2e
        · exact Or.inl hB
        · exact Or.inr (Or.inl (h1e.trans hv₁_eq.symm))
        · exact (h12 w (hp₁L_s w h1') (h2e ▸ Walk.end_mem_support p₂)).elim
      · exact (hqB₁ w (by simpa using h2')).imp_right Or.inr
    have hbrC : ∀ w ∈ br.support, w ∈ C → w = v₁ ∨ w = v₂ := fun w hw hwC ↦
      (hbrB₁ w hw).resolve_left fun hB ↦ hB.1 hwC
    have hbr_bridge : IsCycleBridge G C br :=
      IsCycleBridge.of_two_le_length hbr_path hbr_len (List.getElem_mem h2) (List.getElem_mem h4)
        hv12 hbrC
    have hcross : AreCrossedBridges G C P₁ br := by
      refine ⟨hP₁, hbr_bridge, fun w hwP hwbr ↦ ?_,
        i₁, i₂, j₁, j₂, h1, h3, h2, h4, rfl, rfl, rfl, rfl, Or.inl hord⟩
      rcases hbrB₁ w hwbr with hB | h1e | h2e
      · exact hP₁nB1 w hwP hB
      · exact (hP₁_not_v12 w hwP).1 h1e
      · exact (hP₁_not_v12 w hwP).2 h2e
    let S' : Set V := {w | w ∈ c'.support} ∪ {w | w ∈ p₁R.support} ∪ {w | w ∈ p₂.support}
    have hR_adj : IsAdjustablePath G z r₂ S' :=
      ⟨a₁, a₂, c', p₁R, p₂, hc', hc'odd, ha₂, hp₁R, hp₂,
        fun w hw hwc ↦ h1c w (hp₁R_s w hw) hwc, h2c,
        fun w hw1 hw2 ↦ h12 w (hp₁R_s w hw1) hw2,
        fun w hw ↦ .inl (.inl hw), fun w hw ↦ .inl (.inr hw), fun w hw ↦ .inr hw⟩
    have hS'_sub : S' ⊆ S := by
      rintro w ((h | h) | h)
      exacts [.inl (.inl h), .inl (.inr (hp₁R_s w h)), .inr h]
    have hr₁_not_S' : r₁ ∉ S' := by
      rintro ((h | h) | h); exacts [hr₁_not_c' h, hr₁_not_p₁R h, hr₁_not_p₂ h]
    exact hG.2.1 (leBridgeCrossed hC hCeven hcross heP₁ hR_adj.symm hr₂N.1
      ((Walk.mem_support_append_iff _ _).mpr
        (Or.inl (by rw [Walk.support_copy]; exact Walk.end_mem_support p₁L)))
      (fun h ↦ hz_ne_r1 (h.trans hv₁_eq)) (fun h ↦ hzC (h ▸ List.getElem_mem h4))
      (fun w hwS' hwC ↦ (hbridge.2.2.2 w (hS'_sub hwS') hwC).resolve_left
        fun h ↦ hr₁_not_S' (h ▸ hwS'))
      (fun w hwS' hwbr ↦ by
        rcases (Walk.mem_support_append_iff _ _).mp hwbr with hw1 | hw2
        · rw [Walk.support_copy] at hw1
          rcases hwS' with (hwc | hwp1R) | hwp2
          · have hwa₁ : w = a₁ := h1c w (hp₁L_s w hw1) hwc
            have ha₁R : a₁ ∈ p₁R.support := Walk.end_mem_support p₁R
            exact Or.inl (hspl₁ w hw1 (hwa₁ ▸ ha₁R))
          · exact Or.inl (hspl₁ w hw1 hwp1R)
          · exact (h12 w (hp₁L_s w hw1) hwp2).elim
        · exact Or.inl (hq_first w (by simpa using hw2) (hS'_sub hwS')))
      (fun w hwS' hwP₁ ↦ (hS w (hS'_sub hwS')).elim (fun hB ↦ (hP₁nB1 w hwP₁ hB).elim)
        fun h ↦ h.elim (fun h1' ↦ (hr₁_not_S' (h1' ▸ hwS')).elim) id))
  · have hq_not_p₁ : ∀ w ∈ p₁.support, w ∉ q.support := fun w hwp hwq ↦
      hzp₁ (hq_first w hwq (.inl (.inr hwp)) ▸ hwp)
    have hC_nil_absurd : r₂ ∈ c'.support → ∀ (a₁' a₂' : V)
        (q₁' : G.Walk a₁' v₁) (q₂' : G.Walk a₂' v₂),
        a₁' ∈ c'.support → a₂' ∈ c'.support →
        (∀ w ∈ q₁'.support, w ∉ q₂'.support) →
        r₂ ∉ q₁'.support → r₂ ∉ q₂'.support → False := by
      intro hr₂c a₁' a₂' q₁' q₂' ha₁' ha₂' hd12' hr₂1 hr₂2
      exact three_disjoint_walks_c'_to_C_absurd hBD hCG1 hc'B ha₁' ha₂' hr₂c
        (List.getElem_mem h2) (List.getElem_mem h4) hr₂N.1
        (q₁ := q₁') (q₂ := q₂') (q₃ := Walk.nil (u := r₂))
        hd12' (fun w hw1 hw3 ↦ hr₂1 ((by simpa using hw3 : w = r₂) ▸ hw1))
        (fun w hw2 hw3 ↦ hr₂2 ((by simpa using hw3 : w = r₂) ▸ hw2))
    by_cases hzc' : z ∈ c'.support
    · by_cases hr₂c : r₂ ∈ c'.support
      · exact hC_nil_absurd hr₂c a₁ z (p₁.reverse.copy rfl hv₁_eq.symm) q.reverse
          (Walk.start_mem_support c') hzc'
          (fun w hw1 hw2 ↦ by
            rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hw1
            rw [Walk.support_reverse, List.mem_reverse] at hw2
            exact hq_not_p₁ w hw1 hw2)
          (fun hw ↦ by
            rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hw
            exact h12 r₂ hw (Walk.end_mem_support p₂))
          (fun hw ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hw
            rcases hqB₁ r₂ hw with hB | heq
            · exact hB.1 hr₂N.1
            · exact hr₂v₂ heq)
      · have hr₂_not_p₁ : r₂ ∉ p₁.support := fun hm ↦ h12 r₂ hm (Walk.end_mem_support p₂)
        have hr₂_not_q : r₂ ∉ q.support := fun hm ↦
          (hqB₁ r₂ hm).elim (fun hB ↦ hB.1 hr₂N.1) hr₂v₂
        have hz_ne_a₁ : z ≠ a₁ := fun h ↦ hzp₁ (h ▸ Walk.end_mem_support p₁)
        let S' : Set V := {w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ q.support}
        have hS'_B1 : ∀ w ∈ S', w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = v₁ ∨ w = v₂ := by
          intro w hw
          rcases hw with (hw | hw) | hw
          · exact (hS w (.inl (.inl hw))).imp_right fun h ↦
              h.elim (fun h1' ↦ .inl (h1'.trans hv₁_eq.symm))
                (fun h2' ↦ (hr₂c (h2' ▸ hw)).elim)
          · exact (hS w (.inl (.inr hw))).imp_right fun h ↦
              h.elim (fun h1' ↦ .inl (h1'.trans hv₁_eq.symm))
                (fun h2' ↦ (hr₂_not_p₁ (h2' ▸ hw)).elim)
          · exact (hqB₁ w hw).imp_right Or.inr
        have hS'_C : ∀ w ∈ S', w ∈ C → w = v₁ ∨ w = v₂ := fun w hw hwC ↦
          (hS'_B1 w hw).resolve_left fun hB ↦ hB.1 hwC
        have hS'_avoid : ∀ u ∈ S', ∀ v ∈ S', s(u, v) ∉ cycleEdgeSet C := by
          intro u hu v hv he
          have ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp he
          have hne_edge : u ≠ v := by
            have := (hC.2.2 i hi).ne
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [this, this.symm]
          have huC : u ∈ C := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.getElem_mem _
          have hvC : v ∈ C := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact List.getElem_mem _
          rcases hS'_C u hu huC with rfl | rfl <;> rcases hS'_C v hv hvC with rfl | rfl
          exacts [hne_edge rfl, hnot24 he, hnot24 (Sym2.eq_swap ▸ he), hne_edge rfl]
        have hR' : IsAdjustablePath G v₁ v₂ S' := by
          refine ⟨a₁, z, c', p₁.copy hv₁_eq.symm rfl, q.reverse, hc', hc'odd, hzc',
            (Walk.isPath_copy ..).mpr hp₁, hq.reverse,
            fun w hw hwc ↦ h1c w (by rw [Walk.support_copy] at hw; exact hw) hwc,
            fun w hw hwc ↦ hq_first w (by simpa using hw) (.inl (.inl hwc)),
            fun w hw1 hw2 ↦ by
              rw [Walk.support_copy] at hw1; rw [Walk.support_reverse, List.mem_reverse] at hw2
              exact (hq_not_p₁ w hw1 hw2).elim,
            fun w hw ↦ .inl (.inl hw),
            fun w hw ↦ by rw [Walk.support_copy] at hw; exact .inl (.inr hw),
            fun w hw ↦ by rw [Walk.support_reverse, List.mem_reverse] at hw; exact .inr hw⟩
        have hbridge' : IsAdjustableBridge G C v₁ v₂ S' :=
          ⟨hR'.deleteEdges_of_avoid hS'_avoid, List.getElem_mem h2, List.getElem_mem h4, hS'_C⟩
        exact hG.2.1 (leBridge_adjustable_crossed hC hCeven hP₁ heP₁ hbridge'
          (fun w hwP hwS' ↦ (hS'_B1 w hwS').elim (hP₁nB1 w hwP)
            (fun h ↦ h.elim (hP₁_not_v12 w hwP).1 (hP₁_not_v12 w hwP).2))
          h1 h3 h2 h4 rfl rfl rfl rfl (Or.inl hord))
    · have hzp₂ : z ∈ p₂.support := by
        rcases hzS with (h | h) | h
        · exact (hzc' h).elim
        · exact (hzp₁ h).elim
        · exact h
      obtain ⟨p₂L, p₂R, hp₂L, hp₂R, _, hp₂L_s, _, _, _, hspl₂⟩ := walk_split_at hp₂ hzp₂
      have hr₂_not_p₂L : r₂ ∉ p₂L.support := fun hm ↦
        hz_ne_r2 (hspl₂ r₂ hm (Walk.end_mem_support p₂R)).symm
      have hr₂_not_p₁ : r₂ ∉ p₁.support := fun hm ↦ h12 r₂ hm (Walk.end_mem_support p₂)
      have hr₂_not_q : r₂ ∉ q.support := fun hm ↦
        (hqB₁ r₂ hm).elim (fun hB ↦ hB.1 hr₂N.1) hr₂v₂
      have hp₂L_disj_q : ∀ w ∈ p₂L.support, w ∈ q.reverse.support → w = z := fun w hw1 hw2 ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw2
        exact hq_first w hw2 (.inr (hp₂L_s w hw1))
      let pq : G.Walk a₂ v₂ := p₂L.append q.reverse
      have hpq_path : pq.IsPath := isPath_append_of_support_inter hp₂L hq.reverse hp₂L_disj_q
      have hp₁_disj_pq : ∀ w ∈ p₁.support, w ∉ pq.support := fun w hw1 hw2 ↦ by
        rcases (Walk.mem_support_append_iff p₂L q.reverse).mp hw2 with hL' | hq'
        · exact h12 w hw1 (hp₂L_s w hL')
        · exact hq_not_p₁ w hw1 (by simpa using hq')
      by_cases hr₂c : r₂ ∈ c'.support
      · exact hC_nil_absurd hr₂c a₁ a₂ (p₁.reverse.copy rfl hv₁_eq.symm) pq
          (Walk.start_mem_support c') ha₂
          (fun w hw1 hw2 ↦ by
            rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hw1
            exact hp₁_disj_pq w hw1 hw2)
          (fun hw ↦ by
            rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hw
            exact hr₂_not_p₁ hw)
          (fun hw ↦ by
            rcases (Walk.mem_support_append_iff p₂L q.reverse).mp hw with hL' | hq'
            · exact hr₂_not_p₂L hL'
            · exact hr₂_not_q (by simpa using hq'))
      · let S' : Set V := {w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ pq.support}
        have hpq_sub : ∀ w ∈ pq.support, w ∈ p₂L.support ∨ w ∈ q.support := fun w hw ↦
          ((Walk.mem_support_append_iff p₂L q.reverse).mp hw).imp_right (by simp)
        have hS'_B1 : ∀ w ∈ S', w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = v₁ ∨ w = v₂ := by
          intro w hw
          rcases hw with (hw | hw) | hw
          · exact (hS w (.inl (.inl hw))).imp_right fun h ↦
              h.elim (fun h1' ↦ .inl (h1'.trans hv₁_eq.symm))
                (fun h2' ↦ (hr₂c (h2' ▸ hw)).elim)
          · exact (hS w (.inl (.inr hw))).imp_right fun h ↦
              h.elim (fun h1' ↦ .inl (h1'.trans hv₁_eq.symm))
                (fun h2' ↦ (hr₂_not_p₁ (h2' ▸ hw)).elim)
          · rcases hpq_sub w hw with hL' | hq'
            · exact (hS w (.inr (hp₂L_s w hL'))).imp_right fun h ↦
                h.elim (fun h1' ↦ .inl (h1'.trans hv₁_eq.symm))
                  (fun h2' ↦ (hr₂_not_p₂L (h2' ▸ hL')).elim)
            · exact (hqB₁ w hq').imp_right Or.inr
        have hS'_C : ∀ w ∈ S', w ∈ C → w = v₁ ∨ w = v₂ := fun w hw hwC ↦
          (hS'_B1 w hw).resolve_left fun hB ↦ hB.1 hwC
        have hS'_avoid : ∀ u ∈ S', ∀ v ∈ S', s(u, v) ∉ cycleEdgeSet C := by
          intro u hu v hv he
          have ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp he
          have hne_edge : u ≠ v := by
            have := (hC.2.2 i hi).ne
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [this, this.symm]
          have huC : u ∈ C := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.getElem_mem _
          have hvC : v ∈ C := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact List.getElem_mem _
          rcases hS'_C u hu huC with rfl | rfl <;> rcases hS'_C v hv hvC with rfl | rfl
          exacts [hne_edge rfl, hnot24 he, hnot24 (Sym2.eq_swap ▸ he), hne_edge rfl]
        have hpq_c' : ∀ w ∈ pq.support, w ∈ c'.support → w = a₂ := fun w hwp hwc ↦ by
          rcases hpq_sub w hwp with hL' | hq'
          · exact h2c w (hp₂L_s w hL') hwc
          · exact (hzc' (hq_first w hq' (.inl (.inl hwc)) ▸ hwc)).elim
        have hR' : IsAdjustablePath G v₁ v₂ S' := by
          refine ⟨a₁, a₂, c', p₁.copy hv₁_eq.symm rfl, pq, hc', hc'odd, ha₂,
            (Walk.isPath_copy ..).mpr hp₁, hpq_path,
            fun w hw hwc ↦ h1c w (by rw [Walk.support_copy] at hw; exact hw) hwc,
            hpq_c', fun w hw1 hw2 ↦ hp₁_disj_pq w (by rw [Walk.support_copy] at hw1; exact hw1) hw2,
            fun w hw ↦ .inl (.inl hw),
            fun w hw ↦ by rw [Walk.support_copy] at hw; exact .inl (.inr hw),
            fun w hw ↦ .inr hw⟩
        have hbridge' : IsAdjustableBridge G C v₁ v₂ S' :=
          ⟨hR'.deleteEdges_of_avoid hS'_avoid, List.getElem_mem h2, List.getElem_mem h4, hS'_C⟩
        exact hG.2.1 (leBridge_adjustable_crossed hC hCeven hP₁ heP₁ hbridge'
          (fun w hwP hwS' ↦ (hS'_B1 w hwS').elim (hP₁nB1 w hwP)
            (fun h ↦ h.elim (hP₁_not_v12 w hwP).1 (hP₁_not_v12 w hwP).2))
          h1 h3 h2 h4 rfl rfl rfl rfl (Or.inl hord))

private lemma caseB_B1_subcase {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    {D₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent} (hD₁B₁ : D₁ ≠ B₁)
    {i₁ j₁ i₂ j₂ : ℕ} (hord : CyclicOrder4 C.length i₁ j₁ i₂ j₂)
    {P₁ : G.Walk (C[i₁]'hord.1) (C[i₂]'hord.2.2.1)}
    (hP₁ : IsCycleBridge G C P₁) (heP₁ : Even P₁.length)
    (hP₁D1 : ∀ w ∈ P₁.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨
      w = C[i₁]'hord.1 ∨ w = C[i₂]'hord.2.2.1)
    (hv₁N : C[j₁]'hord.2.1 ∈ compNeighbors G {v : V | v ∈ C} B₁)
    (hv₂N : C[j₂]'hord.2.2.2.1 ∈ compNeighbors G {v : V | v ∈ C} B₁) : False := by
  classical
  have ⟨e12, _, e14, e23, e24, e34⟩ := hord.pairwise_ne
  let h1 := hord.1; let h2 := hord.2.1; let h3 := hord.2.2.1; let h4 := hord.2.2.2.1
  let v₁ := C[j₁]'h2; let v₂ := C[j₂]'h4
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ e24 (hC.getElem_inj h2 h4 h)
  have hnot24 : s(v₁, v₂) ∉ cycleEdgeSet C :=
    not_mem_cycleEdgeSet_of_two_le_arcs hC h2 h4 e24
      (by have := hord.rotate.2.2.2.2.1; have := hord.rotate.2.2.2.2.2.1; omega)
      (by have := hord.rotate.rotate.rotate.2.2.2.2.1
          have := hord.rotate.rotate.rotate.2.2.2.2.2.1; omega)
  rcases exists_adjBridge_data_or_evenPairEdge hG hcut hBD hC hCG1 hBsubB₁ with
    ⟨r₁, r₂, a₁, a₂, c', p₁, p₂, hr₁N, hr₂N, hne, hc', hc'odd, ha₂, hp₁, hp₂,
      hc'B, h1c, h2c, h12, hS, hbridge⟩ |
    ⟨_, _, hxyE, _, hN_eq, _, _, _, _⟩
  · by_cases hv₁_r₁ : v₁ = r₁
    · exact caseB_B1_attached hG hBD hC hCeven hCG1 hD₁B₁ hord hP₁ heP₁ hP₁D1 hv₂N
        hnot24 hr₁N hr₂N hne hc' hc'odd ha₂ hp₁ hp₂ hc'B h1c h2c h12 hS hbridge hv₁_r₁
    by_cases hv₁_r₂ : v₁ = r₂
    · let c'' := c'.rotate a₂ ha₂
      have hc''B : ∀ z ∈ c''.support, z ∈ compVerts G {x, y} B ∨ z = x ∨ z = y := fun z hz ↦
        hc'B z ((Walk.mem_support_rotate_iff c' a₂ ha₂).mp hz)
      have hS_sym : ∀ z ∈ ({w | w ∈ c''.support} ∪ {w | w ∈ p₂.reverse.support} ∪
          {w | w ∈ p₁.reverse.support} : Set V),
          z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = r₂ ∨ z = r₁ := fun z hz ↦ by
        rcases hz with (h | h) | h
        · exact (hS z (.inl (.inl ((Walk.mem_support_rotate_iff _ _ _).mp
            (show z ∈ c''.support from h))))).imp_right Or.symm
        · exact (hS z (.inr (by simpa using h))).imp_right Or.symm
        · exact (hS z (.inl (.inr (by simpa using h)))).imp_right Or.symm
      have hbr_sym : IsAdjustableBridge G C r₂ r₁
          ({w | w ∈ c''.support} ∪ {w | w ∈ p₂.reverse.support} ∪
            {w | w ∈ p₁.reverse.support}) := by
        have hbr := hbridge.symm
        have hset : ({w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support} : Set V) =
            {w | w ∈ c''.support} ∪ {w | w ∈ p₂.reverse.support} ∪
              {w | w ∈ p₁.reverse.support} := by
          ext z; simp only [c'', Set.mem_union, Set.mem_ofPred_eq, Walk.mem_support_rotate_iff,
            Walk.support_reverse, List.mem_reverse]; tauto
        rwa [hset] at hbr
      exact caseB_B1_attached hG hBD hC hCeven hCG1 hD₁B₁ hord hP₁ heP₁ hP₁D1 hv₂N
        hnot24 hr₂N hr₁N hne.symm (hc'.rotate ha₂) (by simpa [Walk.length_rotate] using hc'odd)
        ((Walk.mem_support_rotate_iff c' a₂ ha₂).mpr (Walk.start_mem_support c'))
        hp₂.reverse hp₁.reverse hc''B
        (fun z hz hzc ↦ h2c z (by simpa using hz) ((Walk.mem_support_rotate_iff _ _ _).mp hzc))
        (fun z hz hzc ↦ h1c z (by simpa using hz) ((Walk.mem_support_rotate_iff _ _ _).mp hzc))
        (fun z h2 h1 ↦ h12 z (by simpa using h1) (by simpa using h2))
        hS_sym hbr_sym hv₁_r₂
    let S : Set V := {w | w ∈ c'.support} ∪ {w | w ∈ p₁.support} ∪ {w | w ∈ p₂.support}
    have hv₁_notS : v₁ ∉ S := fun hz ↦
      (hbridge.2.2.2 v₁ hz (List.getElem_mem h2)).elim hv₁_r₁ hv₁_r₂
    obtain ⟨w₀, hw₀c, hw₀1, hw₀2⟩ := exists_mem_cycle_diff_pair hc' r₁ r₂
    have hw₀B₁ : w₀ ∈ compVerts G {v : V | v ∈ C} B₁ :=
      ((hS w₀ (.inl (.inl hw₀c))).resolve_right (by simp [hw₀1, hw₀2]))
    obtain ⟨z, q, hq, _, hzS, hqB₁, hzB₁, _, hq_first⟩ :=
      exists_path_from_neighbor_to_S hv₁N hw₀B₁ (S := S) (.inl (.inl hw₀c)) hv₁_notS
    have hzC : z ∉ C := hzB₁.1
    have hz_ne_r1 : z ≠ r₁ := fun h ↦ hzC (h ▸ hr₁N.1)
    have hz_ne_r2 : z ≠ r₂ := fun h ↦ hzC (h ▸ hr₂N.1)
    have hr₁_not_q : r₁ ∉ q.support := fun hm ↦
      (hqB₁ r₁ hm).elim (fun hB ↦ hB.1 hr₁N.1) (fun h ↦ hv₁_r₁ h.symm)
    have hr₂_not_q : r₂ ∉ q.support := fun hm ↦
      (hqB₁ r₂ hm).elim (fun hB ↦ hB.1 hr₂N.1) (fun h ↦ hv₁_r₂ h.symm)
    have hattach_on : ∀ {u₁ u₂ b₁ b₂ : V} {cy : G.Walk b₁ b₁} {w₁ : G.Walk u₁ b₁}
        {w₂ : G.Walk b₂ u₂} (hcy : cy.IsCycle) (hcy_odd : Odd cy.length) (hb₂ : b₂ ∈ cy.support)
        (hw₁ : w₁.IsPath) (hw₂ : w₂.IsPath)
        (hcyB : ∀ w ∈ cy.support, w ∈ compVerts G {x, y} B ∨ w = x ∨ w = y)
        (hw1c : ∀ w ∈ w₁.support, w ∈ cy.support → w = b₁)
        (hw2c : ∀ w ∈ w₂.support, w ∈ cy.support → w = b₂)
        (hw12 : ∀ w ∈ w₁.support, w ∉ w₂.support)
        (hu₁N : u₁ ∈ compNeighbors G {v : V | v ∈ C} B₁)
        (hu₂N : u₂ ∈ compNeighbors G {v : V | v ∈ C} B₁)
        (hu_ne : u₁ ≠ u₂) (hu₁_not_v1 : u₁ ≠ v₁) (hu₂_not_v1 : u₂ ≠ v₁) (hzu : z ∈ w₁.support)
        (hcyS : ∀ w ∈ cy.support, w ∈ S) (hw1S : ∀ w ∈ w₁.support, w ∈ S)
        (hw2S : ∀ w ∈ w₂.support, w ∈ S)
        (hq_not_w2 : ∀ w ∈ q.support, w ∉ w₂.support)
        (hu₁_not_w2 : u₁ ∉ w₂.support)
        (hcy_S : ∀ w ∈ cy.support, w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = u₁ ∨ w = u₂)
        (hw₁_S : ∀ w ∈ w₁.support, w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = u₁)
        (hw₂_S : ∀ w ∈ w₂.support, w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = u₂), False := by
      intro u₁ u₂ b₁ b₂ cy w₁ w₂ hcy hcy_odd hb₂ hw₁ hw₂ hcyB hw1c hw2c hw12 hu₁N hu₂N
        hu_ne hu₁_not_v1 hu₂_not_v1 hzu hcyS hw1S hw2S hq_not_w2 hu₁_not_w2 hcy_S hw₁_S hw₂_S
      obtain ⟨w₁L, w₁R, _, hw₁R, _, _, hw₁R_s, _, _, hspl₁⟩ := walk_split_at hw₁ hzu
      have hu₁_not_w₁R : u₁ ∉ w₁R.support := fun hm ↦
        (fun h : z = u₁ ↦ hzC (h ▸ hu₁N.1)) (hspl₁ u₁ (Walk.start_mem_support w₁L) hm).symm
      by_cases hu₁cy : u₁ ∈ cy.support
      · let q₁' : G.Walk b₁ v₁ := (q.append w₁R).reverse
        have hdisj_12 : ∀ w ∈ q₁'.support, w ∉ w₂.support := fun w h1' h2' ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff] at h1'
          rcases h1' with hq' | hwR'
          · exact hq_not_w2 w hq' h2'
          · exact hw12 w (hw₁R_s w hwR') h2'
        have hu₁_not_q1 : u₁ ∉ q₁'.support := fun h1' ↦ by
          rw [Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff] at h1'
          rcases h1' with hq' | hwR'
          · exact (hqB₁ u₁ hq').elim (fun hB ↦ hB.1 hu₁N.1) hu₁_not_v1
          · exact hu₁_not_w₁R hwR'
        exact three_disjoint_walks_c'_to_C_absurd hBD hCG1 hcyB hu₁cy
          (Walk.start_mem_support cy) hb₂ hu₁N.1 (List.getElem_mem h2) hu₂N.1
          (q₁ := Walk.nil (u := u₁)) (q₂ := q₁') (q₃ := w₂)
          (fun w h1' h2' ↦ hu₁_not_q1 ((by simpa using h1' : w = u₁) ▸ h2'))
          (fun w h1' h3' ↦ hu₁_not_w2 ((by simpa using h1' : w = u₁) ▸ h3'))
          hdisj_12
      · let qp : G.Walk v₁ b₁ := q.append w₁R
        have hq_disj_w₁R : ∀ w ∈ q.support, w ∈ w₁R.support → w = z := fun w hw1 hw2 ↦
          hq_first w hw1 (hw1S w (hw₁R_s w hw2))
        have hqp_path : qp.IsPath := isPath_append_of_support_inter hq hw₁R hq_disj_w₁R
        have hqp_c' : ∀ w ∈ qp.support, w ∈ cy.support → w = b₁ := fun w hw hwc ↦ by
          rcases (Walk.mem_support_append_iff q w₁R).mp hw with hq' | hwR'
          · have heqz : w = z := hq_first w hq' (hcyS w hwc)
            exact heqz.trans (hw1c z hzu (heqz ▸ hwc))
          · exact hw1c w (hw₁R_s w hwR') hwc
        have hqp_w2 : ∀ w ∈ qp.support, w ∉ w₂.support := fun w h1' h2' ↦ by
          rcases (Walk.mem_support_append_iff q w₁R).mp h1' with hq' | hwR'
          · exact hq_not_w2 w hq' h2'
          · exact hw12 w (hw₁R_s w hwR') h2'
        let S'' : Set V := {w | w ∈ cy.support} ∪ {w | w ∈ qp.support} ∪ {w | w ∈ w₂.support}
        have hS'' : ∀ w ∈ S'', w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = v₁ ∨ w = u₂ := by
          intro w hw
          rcases hw with (hw | hw) | hw
          · exact (hcy_S w hw).imp_right fun h ↦ .inr (h.resolve_left fun h1' ↦ hu₁cy (h1' ▸ hw))
          · rcases (Walk.mem_support_append_iff q w₁R).mp hw with hq' | hwR'
            · exact (hqB₁ w hq').imp_right Or.inl
            · exact (hw₁_S w (hw₁R_s w hwR')).elim Or.inl
                fun h1' ↦ (hu₁_not_w₁R (h1' ▸ hwR')).elim
          · exact (hw₂_S w hw).imp_right Or.inr
        have hS''_C : ∀ w ∈ S'', w ∈ C → w = v₁ ∨ w = u₂ := fun w hw hwC ↦
          (hS'' w hw).resolve_left fun hB ↦ hB.1 hwC
        have hcy_no := not_mem_cycleEdgeSet_of_walk_avoid_pair hC cy
          ⟨u₂, fun w hw hwC ↦ (hcy_S w hw).resolve_left (fun hB ↦ hB.1 hwC)
            |>.resolve_left fun h1' ↦ hu₁cy (h1' ▸ hw)⟩
        have hqp_no := not_mem_cycleEdgeSet_of_walk_avoid_pair hC qp
          ⟨v₁, fun w hw hwC ↦ by
            rcases (Walk.mem_support_append_iff q w₁R).mp hw with hq' | hwR'
            · exact (hqB₁ w hq').resolve_left fun hB ↦ hB.1 hwC
            · exact ((hw₁_S w (hw₁R_s w hwR')).elim (fun hB ↦ (hB.1 hwC).elim)
                fun h1' ↦ (hu₁_not_w₁R (h1' ▸ hwR')).elim)⟩
        have hw2_no := not_mem_cycleEdgeSet_of_walk_avoid_pair hC w₂
          ⟨u₂, fun w hw hwC ↦ (hw₂_S w hw).resolve_left fun hB ↦ hB.1 hwC⟩
        have hbr'' := lift_adjustableBridge_disj (List.getElem_mem h2) hu₂N.1
          hcy hcy_odd hb₂ hqp_path hw₂ hqp_c' hw2c hqp_w2 hcy_no hqp_no hw2_no hS''_C
        exact caseB_B1_attached hG hBD hC hCeven hCG1 hD₁B₁ hord hP₁ heP₁ hP₁D1 hv₂N
          hnot24 hv₁N hu₂N hu₂_not_v1.symm hcy hcy_odd hb₂ hqp_path hw₂ hcyB hqp_c' hw2c
          hqp_w2 hS'' hbr'' rfl
    by_cases hzp₁ : z ∈ p₁.support
    · exact hattach_on hc' hc'odd ha₂ hp₁ hp₂ hc'B h1c h2c h12 hr₁N hr₂N hne
        (Ne.symm hv₁_r₁) (Ne.symm hv₁_r₂) hzp₁ (fun _ h ↦ .inl (.inl h))
        (fun _ h ↦ .inl (.inr h)) (fun _ h ↦ .inr h)
        (fun w hq' hp2' ↦ h12 z hzp₁ (hq_first w hq' (.inr hp2') ▸ hp2'))
        (fun h ↦ h12 r₁ (Walk.start_mem_support p₁) h)
        (fun w h ↦ hS w (.inl (.inl h)))
        (fun w h ↦ (hS w (.inl (.inr h))).imp_right fun h' ↦
          h'.resolve_right fun h2' ↦ h12 r₂ (h2' ▸ h) (Walk.end_mem_support p₂))
        (fun w h ↦ (hS w (.inr h)).imp_right fun h' ↦
          h'.resolve_left fun h1' ↦ h12 r₁ (Walk.start_mem_support p₁) (h1' ▸ h))
    · by_cases hzp₂ : z ∈ p₂.support
      · let c'' := c'.rotate a₂ ha₂
        have hc''B : ∀ w ∈ c''.support, w ∈ compVerts G {x, y} B ∨ w = x ∨ w = y := fun w hw ↦
          hc'B w ((Walk.mem_support_rotate_iff c' a₂ ha₂).mp hw)
        have hS'' : ∀ w ∈ c''.support, w ∈ S := fun w hw ↦
          .inl (.inl ((Walk.mem_support_rotate_iff c' a₂ ha₂).mp hw))
        exact hattach_on (hc'.rotate ha₂) (by simpa [Walk.length_rotate] using hc'odd)
          ((Walk.mem_support_rotate_iff c' a₂ ha₂).mpr (Walk.start_mem_support c'))
          hp₂.reverse hp₁.reverse hc''B
          (fun w hw hwc ↦ h2c w (by simpa using hw)
            ((Walk.mem_support_rotate_iff c' a₂ ha₂).mp hwc))
          (fun w hw hwc ↦ h1c w (by simpa using hw)
            ((Walk.mem_support_rotate_iff c' a₂ ha₂).mp hwc))
          (fun w h2 h1 ↦ h12 w (by simpa using h1) (by simpa using h2))
          hr₂N hr₁N hne.symm (Ne.symm hv₁_r₂) (Ne.symm hv₁_r₁) (by simpa using hzp₂)
          hS'' (fun _ h ↦ .inr (by simpa using h)) (fun _ h ↦ .inl (.inr (by simpa using h)))
          (fun w hq' hp1' ↦ hzp₁ (hq_first w hq' (.inl (.inr (by simpa using hp1'))) ▸
            (by simpa using hp1')))
          (fun h ↦ h12 r₂ (by simpa using h) (Walk.end_mem_support p₂))
          (fun w h ↦ (hS w (.inl (.inl ((Walk.mem_support_rotate_iff _ _ _).mp h)))).imp_right
            Or.symm)
          (fun w h ↦ (hS w (.inr (by simpa using h))).imp_right fun h' ↦
            h'.resolve_left fun h1' ↦ h12 r₁ (Walk.start_mem_support p₁)
              (h1' ▸ (by simpa using h)))
          (fun w h ↦ (hS w (.inl (.inr (by simpa using h)))).imp_right fun h' ↦
            h'.resolve_right fun h2' ↦ h12 r₂ (h2' ▸ (by simpa using h))
              (Walk.end_mem_support p₂))
      · have hzc' : z ∈ c'.support := by
          rcases hzS with (h | h) | h; exacts [h, (hzp₁ h).elim, (hzp₂ h).elim]
        have hq_not_p2 : ∀ w ∈ q.support, w ∉ p₂.support := fun w hq' hp2' ↦
          hzp₂ (hq_first w hq' (.inr hp2') ▸ hp2')
        have hr₁_not_p2 : r₁ ∉ p₂.support := fun h ↦ h12 r₁ (Walk.start_mem_support p₁) h
        by_cases hr₁c : r₁ ∈ c'.support
        · exact three_disjoint_walks_c'_to_C_absurd hBD hCG1 hc'B
            hr₁c hzc' ha₂ hr₁N.1 (List.getElem_mem h2) hr₂N.1
            (q₁ := Walk.nil (u := r₁)) (q₂ := q.reverse) (q₃ := p₂)
            (fun w h1 h2 ↦ hr₁_not_q ((by simpa using h1 : w = r₁) ▸ (by simpa using h2)))
            (fun w h1 h3 ↦ hr₁_not_p2 ((by simpa using h1 : w = r₁) ▸ h3))
            (fun w h2 h3 ↦ hq_not_p2 w (by simpa using h2) h3)
        · let c'' := c'.rotate z hzc'
          have hc''B : ∀ w ∈ c''.support, w ∈ compVerts G {x, y} B ∨ w = x ∨ w = y := fun w hw ↦
            hc'B w ((Walk.mem_support_rotate_iff c' z hzc').mp hw)
          have ha₂'' : a₂ ∈ c''.support := (Walk.mem_support_rotate_iff c' z hzc').mpr ha₂
          have hq_c'' : ∀ w ∈ q.support, w ∈ c''.support → w = z := fun w hq' hwc ↦
            hq_first w hq' (.inl (.inl ((Walk.mem_support_rotate_iff c' z hzc').mp hwc)))
          have hp2_c'' : ∀ w ∈ p₂.support, w ∈ c''.support → w = a₂ := fun w hp2' hwc ↦
            h2c w hp2' ((Walk.mem_support_rotate_iff c' z hzc').mp hwc)
          let S'' : Set V := {w | w ∈ c''.support} ∪ {w | w ∈ q.support} ∪ {w | w ∈ p₂.support}
          have hS'' : ∀ w ∈ S'', w ∈ compVerts G {v : V | v ∈ C} B₁ ∨ w = v₁ ∨ w = r₂ := by
            intro w hw
            rcases hw with (hw | hw) | hw
            · have hw' := (Walk.mem_support_rotate_iff c' z hzc').mp hw
              exact (hS w (.inl (.inl hw'))).imp_right fun h ↦
                .inr (h.resolve_left fun h1' ↦ hr₁c (h1' ▸ hw'))
            · exact (hqB₁ w hw).imp_right Or.inl
            · exact (hS w (.inr hw)).imp_right fun h ↦
                .inr (h.resolve_left fun h1' ↦ hr₁_not_p2 (h1' ▸ hw))
          have hS''_C : ∀ w ∈ S'', w ∈ C → w = v₁ ∨ w = r₂ := fun w hw hwC ↦
            (hS'' w hw).resolve_left fun hB ↦ hB.1 hwC
          have hc''no := not_mem_cycleEdgeSet_of_walk_avoid_pair hC c''
            ⟨r₂, fun w hw hwC ↦ (hS'' w (.inl (.inl hw))).resolve_left (fun hB ↦ hB.1 hwC)
              |>.resolve_left fun h1' ↦ hv₁_notS (.inl (.inl
                ((Walk.mem_support_rotate_iff c' z hzc').mp (h1' ▸ hw))))⟩
          have hqno := not_mem_cycleEdgeSet_of_walk_avoid_pair hC q
            ⟨v₁, fun w hw hwC ↦ (hqB₁ w hw).resolve_left fun hB ↦ hB.1 hwC⟩
          have hp2no := not_mem_cycleEdgeSet_of_walk_avoid_pair hC p₂
            ⟨r₂, fun w hw hwC ↦ (hS w (.inr hw)).resolve_left (fun hB ↦ hB.1 hwC)
              |>.resolve_left fun h1' ↦ hr₁_not_p2 (h1' ▸ hw)⟩
          have hbr'' := lift_adjustableBridge_disj (List.getElem_mem h2) hr₂N.1
            (hc'.rotate hzc') (by simpa [Walk.length_rotate] using hc'odd) ha₂''
            hq hp₂ hq_c'' hp2_c'' hq_not_p2 hc''no hqno hp2no hS''_C
          exact caseB_B1_attached hG hBD hC hCeven hCG1 hD₁B₁ hord hP₁ heP₁ hP₁D1 hv₂N
            hnot24 hv₁N hr₂N hv₁_r₂ (hc'.rotate hzc')
            (by simpa [Walk.length_rotate] using hc'odd) ha₂'' hq hp₂ hc''B hq_c'' hp2_c''
            hq_not_p2 hS'' hbr'' rfl
  · have hv₁_xy : v₁ ∈ ({x, y} : Set V) := hN_eq ▸ hv₁N
    have hv₂_xy : v₂ ∈ ({x, y} : Set V) := hN_eq ▸ hv₂N
    rcases hv₁_xy with h1' | h1' <;> rcases hv₂_xy with h2' | h2'
    · exact (hv₁₂ (h1'.trans h2'.symm)).elim
    · exact hnot24 (h1' ▸ h2' ▸ hxyE)
    · exact hnot24 (Sym2.eq_swap ▸ h1' ▸ h2' ▸ hxyE)
    · exact (hv₁₂ (h1'.trans h2'.symm)).elim

end CaseBB1

/-! ### 2. Completion of Case B and Subclaim 5.1 -/

section ClOneComponentProof

private lemma walk_internal_in_comp {V : Type*} {G : SimpleGraph V} {C : List V}
    {v₁ v₂ : V} {q : G.Walk v₁ v₂} (hq : q.IsPath) (hqlen : 2 ≤ q.length)
    (hqC : ∀ z ∈ q.support, z ∈ C → z = v₁ ∨ z = v₂) :
    ∃ (D₂ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent),
      (∀ m, 0 < m → m < q.length → q.getVert m ∈ compVerts G {v : V | v ∈ C} D₂) ∧
      (∀ z ∈ q.support, z ∈ compVerts G {v : V | v ∈ C} D₂ ∨ z = v₁ ∨ z = v₂) ∧
      (v₁ ∈ C → v₁ ∈ compNeighbors G {v : V | v ∈ C} D₂) ∧
      (v₂ ∈ C → v₂ ∈ compNeighbors G {v : V | v ∈ C} D₂) := by
  have hint_notC : ∀ m, 0 < m → m < q.length → q.getVert m ∉ C := fun m hm0 hmlt hmC ↦ by
    rcases hqC _ (Walk.getVert_mem_support q m) hmC with h | h
    · have := hq.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) (h.trans q.getVert_zero.symm)
      omega
    · have := hq.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) (h.trans q.getVert_length.symm)
      omega
  have h1C := hint_notC 1 (by omega) (by omega)
  let D₂ := (G.induce {v : V | v ∈ C}ᶜ).connectedComponentMk ⟨q.getVert 1, h1C⟩
  have hcomp : ∀ k, 1 ≤ k → k < q.length →
      ∃ hkC : q.getVert k ∉ C,
        (G.induce {v : V | v ∈ C}ᶜ).connectedComponentMk ⟨q.getVert k, hkC⟩ = D₂ := by
    intro k hk1 hklt
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨h1C, rfl⟩
      · obtain ⟨hkC, hkeq⟩ := ih (by omega) (by omega)
        have hskC := hint_notC (k + 1) (by omega) hklt
        have hadj := q.adj_getVert_succ (i := k) (by omega)
        have hsound : (G.induce {v : V | v ∈ C}ᶜ).connectedComponentMk ⟨q.getVert (k + 1), hskC⟩ =
            (G.induce {v : V | v ∈ C}ᶜ).connectedComponentMk ⟨q.getVert k, hkC⟩ :=
          (ConnectedComponent.sound (Adj.reachable (show (G.induce {v : V | v ∈ C}ᶜ).Adj
            ⟨q.getVert k, hkC⟩ ⟨q.getVert (k + 1), hskC⟩ from hadj))).symm
        exact ⟨hskC, hsound.trans hkeq⟩
  have hin : ∀ m (hm0 : 0 < m) (hmlt : m < q.length),
      q.getVert m ∈ compVerts G {v : V | v ∈ C} D₂ := fun m hm0 hmlt ↦
    let ⟨hmC, hmeq⟩ := hcomp m hm0 hmlt; ⟨hmC, hmeq⟩
  refine ⟨D₂, hin, fun z hz ↦ ?_, fun hv₁C ↦ ?_, fun hv₂C ↦ ?_⟩
  · obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    by_cases hm0 : m = 0
    · exact .inr (.inl (hm0 ▸ q.getVert_zero))
    · by_cases hmend : m = q.length
      · exact .inr (.inr (hmend ▸ q.getVert_length))
      · exact .inl (hin m (by omega) (by omega))
  · exact ⟨hv₁C, q.getVert 1, hin 1 (by omega) (by omega),
      by simpa using (q.adj_getVert_succ (i := 0) (by omega)).symm⟩
  · have hadj := q.adj_getVert_succ (i := q.length - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q.length), Walk.getVert_length] at hadj
    exact ⟨hv₂C, q.getVert (q.length - 1), hin (q.length - 1) (by omega) (by omega), hadj⟩

private lemma ncard_two_singleton_bridge {V : Type*} [Fintype V]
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
    {D₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent} (hD₁B₁ : D₁ ≠ B₁)
    (h2N : (compNeighbors G {v : V | v ∈ C} D₁).ncard = 2) :
    ∃ (u₁ u₂ u₀ : V) (P : G.Walk u₁ u₂)
      (B' : (G.induce ({u₁, u₂}ᶜ : Set V)).ConnectedComponent),
      u₁ ∈ C ∧ u₂ ∈ C ∧ u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ ∧
      compNeighbors G {v : V | v ∈ C} D₁ = {u₁, u₂} ∧
      compVerts G {v : V | v ∈ C} D₁ = {u₀} ∧
      u₀ ∉ C ∧ P.IsPath ∧ P.length = 2 ∧ Even P.length ∧
      (∀ w ∈ P.support, w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = u₁ ∨ w = u₂) ∧
      compVerts G {x, y} B ⊆ compVerts G {u₁, u₂} B' ∧
      (∀ z ∈ compVerts G {u₁, u₂} B', z ∉ compVerts G {v : V | v ∈ C} D₁) ∧
      (∀ c ∈ C, c ≠ u₁ → c ≠ u₂ → c ∈ compVerts G {u₁, u₂} B') := by
  classical
  have h1lt : 1 < (compNeighbors G {v : V | v ∈ C} D₁).ncard := by omega
  obtain ⟨u₁, hu₁N, u₂, hu₂N, hu12⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h1lt
  have hN_eq : compNeighbors G {v : V | v ∈ C} D₁ = {u₁, u₂} :=
    (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption)
      (by rw [Set.ncard_pair hu12]; omega) (Set.toFinite _)).symm
  have hD₁D := compVerts_subset_D_of_ne_B1 hG hcut hBD hBsubB₁ hD₁B₁
  have hD₁C : ∀ v ∈ compVerts G {v : V | v ∈ C} D₁, ∀ w, G.Adj v w →
      w ∈ compVerts G {v : V | v ∈ C} D₁ ∨ w = u₁ ∨ w = u₂ := fun v hv w hvw ↦
    (mem_compVerts_or_mem_of_adj hv hvw).imp_right fun hwC ↦ by
      have hmem : w ∈ compNeighbors G {v : V | v ∈ C} D₁ := ⟨hwC, v, hv, hvw⟩
      rwa [hN_eq] at hmem
  have hnotB_C : ∀ c ∈ C, c ∉ compVerts G {x, y} B := fun c hc hB ↦
    (hCG1 c hc).elim (Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hB) hB.1
  have hcut' : IsTwoCut G u₁ u₂ := by
    refine ⟨hu12, fun hconn ↦ ?_⟩
    obtain ⟨d₀, hd₀⟩ := compVerts_nonempty G {v : V | v ∈ C} D₁
    obtain ⟨b₀, hb₀⟩ := compVerts_nonempty G {x, y} B
    have hd₀u : d₀ ∉ ({u₁, u₂} : Set V) := by
      rintro (rfl | rfl); exacts [hd₀.1 hu₁N.1, hd₀.1 hu₂N.1]
    have hb₀u : b₀ ∉ ({u₁, u₂} : Set V) := by
      rintro (h | h); exacts [hnotB_C u₁ hu₁N.1 (h ▸ hb₀), hnotB_C u₂ hu₂N.1 (h ▸ hb₀)]
    obtain ⟨pw⟩ := hconn.preconnected ⟨d₀, hd₀u⟩ ⟨b₀, hb₀u⟩
    obtain ⟨a, b, ha, hb, hab, _, hbp⟩ := exists_boundary_step
      (P := fun z ↦ z ∈ compVerts G {v : V | v ∈ C} D₁) (liftInduceWalk pw) hd₀
      (fun h ↦ Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁B₁) h (hBsubB₁ hb₀))
    rcases hD₁C a ha b hab with h1 | rfl | rfl
    · exact hb h1
    · exact liftInduceWalk_mem pw hbp (.inl rfl)
    · exact liftInduceWalk_mem pw hbp (.inr rfl)
  have hdisjB : Disjoint (compVerts G {x, y} B) ({u₁, u₂} : Set V) :=
    Set.disjoint_right.mpr fun z hz ↦ hz.elim (· ▸ hnotB_C u₁ hu₁N.1) (· ▸ hnotB_C u₂ hu₂N.1)
  obtain ⟨B', hBsubB'⟩ := exists_comp_subset_of_connected (compVerts_nonempty G {x, y} B)
    (connected_induce_compVerts G {x, y} B).preconnected hdisjB
  have hne_pair : ¬ ((u₁ = x ∧ u₂ = y) ∨ (u₁ = y ∧ u₂ = x)) := by
    have h6 := six_le_length_of_even_isCycleList hG.2.1 hC hCeven
    have hlt : ({x, y} : Finset V).card < C.toFinset.card := by
      rw [List.toFinset_card_of_nodup hC.2.1]
      have := Finset.card_le_two (a := x) (b := y); omega
    obtain ⟨c₀, hc₀C, hc₀xy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hc₀_not : c₀ ∉ ({x, y} : Set V) := by simpa using hc₀xy
    have hc₀D : c₀ ∈ compVerts G {x, y} D :=
      (hCG1 c₀ (List.mem_toFinset.mp hc₀C)).resolve_right hc₀_not
    rintro hpair
    obtain ⟨d₀, hd₀⟩ := compVerts_nonempty G {v : V | v ∈ C} D₁
    obtain ⟨pw⟩ := (connected_induce_compVerts G {x, y} D).preconnected
      ⟨d₀, hD₁D hd₀⟩ ⟨c₀, hc₀D⟩
    obtain ⟨a, b, ha, hb, hab, _, hbp⟩ := exists_boundary_step
      (P := fun z ↦ z ∈ compVerts G {v : V | v ∈ C} D₁) (liftInduceWalk pw) hd₀
      (fun h ↦ h.1 (List.mem_toFinset.mp hc₀C))
    rcases hD₁C a ha b hab with h1 | rfl | rfl
    · exact hb h1
    · have hbD := liftInduceWalk_mem pw hbp
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hbD.1 (by simp)
    · have hbD := liftInduceWalk_mem pw hbp
      rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hbD.1 (by simp)
  obtain ⟨hnot_adj, _, htriv⟩ := trivial_other_comp_and_not_adj_of_isTwoCut_subset_G1 hG B₀ hcut
    B D hBD hB₀sub hmax (hCG1 u₁ hu₁N.1) (hCG1 u₂ hu₂N.1) hcut' hne_pair B' hBsubB'
  have hdisjD₁ : Disjoint (compVerts G {v : V | v ∈ C} D₁) ({u₁, u₂} : Set V) :=
    Set.disjoint_right.mpr fun z hz hD ↦ hD.1 (hz.elim (· ▸ hu₁N.1) (· ▸ hu₂N.1))
  obtain ⟨D', hD₁subD'⟩ := exists_comp_subset_of_connected
    (compVerts_nonempty G {v : V | v ∈ C} D₁)
    (connected_induce_compVerts G {v : V | v ∈ C} D₁).preconnected hdisjD₁
  have hD'B' : D' ≠ B' := fun heq ↦ by
    subst heq
    obtain ⟨d₀, hd₀⟩ := compVerts_nonempty G {v : V | v ∈ C} D₁
    obtain ⟨b₀, hb₀⟩ := compVerts_nonempty G {x, y} B
    obtain ⟨pw⟩ :=
      (connected_induce_compVerts G {u₁, u₂} D').preconnected ⟨d₀, hD₁subD' hd₀⟩ ⟨b₀, hBsubB' hb₀⟩
    obtain ⟨a, b, ha, hb, hab, _, hbp⟩ := exists_boundary_step
      (P := fun z ↦ z ∈ compVerts G {v : V | v ∈ C} D₁) (liftInduceWalk pw) hd₀
      (fun h ↦ Set.disjoint_left.mp (disjoint_compVerts_of_ne hD₁B₁) h (hBsubB₁ hb₀))
    rcases hD₁C a ha b hab with h1 | rfl | rfl
    · exact hb h1
    · exact (liftInduceWalk_mem pw hbp).1 (.inl rfl)
    · exact (liftInduceWalk_mem pw hbp).1 (.inr rfl)
  have hD'card : (compVerts G {u₁, u₂} D').ncard = 1 := (htriv D' hD'B').1
  have hD₁_pos : 0 < (compVerts G {v : V | v ∈ C} D₁).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (compVerts_nonempty G {v : V | v ∈ C} D₁)
  have hD₁_eq_D' : compVerts G {v : V | v ∈ C} D₁ = compVerts G {u₁, u₂} D' :=
    Set.eq_of_subset_of_ncard_le hD₁subD'
      (by have := Set.ncard_le_ncard hD₁subD' (Set.toFinite _); omega) (Set.toFinite _)
  obtain ⟨u₀, hu₀_eq⟩ := Set.ncard_eq_one.mp (hD₁_eq_D'.symm ▸ hD'card :
    (compVerts G {v : V | v ∈ C} D₁).ncard = 1)
  have hu₀_in : u₀ ∈ compVerts G {v : V | v ∈ C} D₁ := by rw [hu₀_eq]; exact rfl
  have hu₁C : u₁ ∈ C := hu₁N.1
  have hu₂C : u₂ ∈ C := hu₂N.1
  obtain ⟨_, w₁, hw₁, hadj₁⟩ := hu₁N
  obtain ⟨_, w₂, hw₂, hadj₂⟩ := hu₂N
  have hw₁_eq : w₁ = u₀ := Set.mem_singleton_iff.mp (hu₀_eq ▸ hw₁)
  have hw₂_eq : w₂ = u₀ := Set.mem_singleton_iff.mp (hu₀_eq ▸ hw₂)
  have hadj₁' : G.Adj u₀ u₁ := hw₁_eq ▸ hadj₁
  have hadj₂' : G.Adj u₀ u₂ := hw₂_eq ▸ hadj₂
  let P : G.Walk u₁ u₂ := Walk.cons hadj₁'.symm (Walk.cons hadj₂' Walk.nil)
  have hP : P.IsPath := by
    simp only [P, Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    exact ⟨⟨hadj₁'.ne.symm, hu12⟩, hadj₂'.ne⟩
  refine ⟨u₁, u₂, u₀, P, B', hu₁C, hu₂C, hu12, hnot_adj, hN_eq, hu₀_eq, hu₀_in.1,
    hP, rfl, ⟨1, rfl⟩, fun w hw ↦ ?_, hBsubB', fun z hzB' hzD₁ ↦ ?_, fun c hc hcu1 hcu2 ↦ ?_⟩
  · simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inl hu₀_in
    · exact .inr (.inr rfl)
  · exact Set.disjoint_left.mp (disjoint_compVerts_of_ne hD'B') (hD₁subD' hzD₁) hzB'
  · have hc_not : c ∉ ({u₁, u₂} : Set V) := by simp [hcu1, hcu2]
    refine ⟨hc_not, (comp_eq_or_eq_of_isTwoCut hG hcut' hD'B'
      ((G.induce ({u₁, u₂}ᶜ : Set V)).connectedComponentMk ⟨c, hc_not⟩)).resolve_left fun h ↦ ?_⟩
    have hcD' : c ∈ compVerts G {u₁, u₂} D' := ⟨hc_not, h⟩
    rw [← hD₁_eq_D'] at hcD'
    exact hcD'.1 hc

/-- **Subclaim 5.1, Case B**: in the maximal-good-cut / maximal-$B_1$
even-cycle setup, no component $D_1 \ne B_1$ of $G - C$ can satisfy $|N_C(D_1)| = 2$. -/
theorem clOneComponent_caseB {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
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
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {D₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent} (hD₁B₁ : D₁ ≠ B₁)
    (h2N : (compNeighbors G {v : V | v ∈ C} D₁).ncard = 2) : False := by
  classical
  obtain ⟨u₁, u₂, u₀, P₁, B', hu₁C, hu₂C, hu12, hnot_adj12, _, hu₀D₁, _,
      hP₁, hP₁len, heP₁, hP₁D1, _, hB'notD₁, hCB'⟩ :=
    ncard_two_singleton_bridge hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hD₁B₁ h2N
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hu₁C
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hu₂C
  have hne12 : i₁ ≠ i₂ := fun h ↦ hu12 (by subst h; rfl)
  have hP₁C : ∀ w ∈ P₁.support, w ∈ C → w = C[i₁]'hi₁ ∨ w = C[i₂]'hi₂ := fun w hw hwC ↦
    (hP₁D1 w hw).resolve_left fun hD ↦ hD.1 hwC
  have hP₁br : IsCycleBridge G C P₁ :=
    IsCycleBridge.of_two_le_length hP₁ (by omega) hu₁C hu₂C hu12 hP₁C
  have hodd12 : ¬ Even (cycleSpan C i₁ i₂) := fun hev ↦
    hG.2.1 (leBridge_even_span hC hCeven hP₁br heP₁ hi₁ hi₂ rfl rfl hev)
  have hd12_2 : 2 ≤ (i₂ + C.length - i₁) % C.length := by
    have hpos := cyclicDist_pos_of_ne hi₁ hi₂ hne12
    by_contra hlt
    have h1 : (i₂ + C.length - i₁) % C.length = 1 := by omega
    have hmod : (i₁ + 1) % C.length = i₂ := by simpa [h1] using add_cyclicDist_mod hi₁ hi₂
    exact hnot_adj12 (by simpa [hmod] using hC.2.2 i₁ hi₁)
  have hd21_2 : 2 ≤ (i₁ + C.length - i₂) % C.length := by
    have hpos := cyclicDist_pos_of_ne hi₂ hi₁ hne12.symm
    by_contra hlt
    have h1 : (i₁ + C.length - i₂) % C.length = 1 := by omega
    have hmod : (i₂ + 1) % C.length = i₁ := by simpa [h1] using add_cyclicDist_mod hi₂ hi₁
    exact hnot_adj12 (by simpa [hmod] using (hC.2.2 i₂ hi₂).symm)
  have hsum12 := cyclicDist_add_symm hi₁ hi₂ hne12
  let k₁ := (i₁ + 1) % C.length
  let k₂ := (i₂ + 1) % C.length
  have hk₁ : k₁ < C.length := Nat.mod_lt _ hC.pos_length
  have hk₂ : k₂ < C.length := Nat.mod_lt _ hC.pos_length
  have hdk₁ : (k₁ + C.length - i₁) % C.length = 1 := by
    have hlt_n : 1 < C.length := by omega
    rw [show k₁ = (i₁ + 1) % C.length by rfl]
    by_cases hlast : i₁ + 1 = C.length
    · rw [hlast, Nat.mod_self, zero_add, show C.length - i₁ = 1 by omega, Nat.mod_eq_of_lt hlt_n]
    · rw [Nat.mod_eq_of_lt (by omega : i₁ + 1 < C.length),
        show i₁ + 1 + C.length - i₁ = 1 + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt_n]
  have hdk₂ : (k₂ + C.length - i₁) % C.length = (i₂ + C.length - i₁) % C.length + 1 := by
    have hlt_n : (i₂ + C.length - i₁) % C.length + 1 < C.length := by omega
    have hadd : (i₁ + ((i₂ + C.length - i₁) % C.length + 1)) % C.length = k₂ := by
      calc (i₁ + ((i₂ + C.length - i₁) % C.length + 1)) % C.length
          = ((i₁ + (i₂ + C.length - i₁) % C.length) + 1) % C.length := by rw [add_assoc]
        _ = ((i₁ + (i₂ + C.length - i₁) % C.length) % C.length + 1) % C.length :=
            (Nat.mod_add_mod _ _ _).symm
        _ = (i₂ + 1) % C.length := by rw [add_cyclicDist_mod hi₁ hi₂]
    have hk₂_mod : k₂ = if i₁ + ((i₂ + C.length - i₁) % C.length + 1) < C.length then
        i₁ + ((i₂ + C.length - i₁) % C.length + 1)
      else i₁ + ((i₂ + C.length - i₁) % C.length + 1) - C.length := by
      rw [← hadd]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [cyclicDist_eq_ite hi₁ hk₂, hk₂_mod]
    split_ifs <;> omega
  have hne_c11 : C[k₁]'hk₁ ≠ C[i₁]'hi₁ := fun h ↦ by
    have hk_eq := hC.getElem_inj hk₁ hi₁ h
    rw [hk_eq, cyclicDist_self] at hdk₁; omega
  have hne_c12 : C[k₁]'hk₁ ≠ C[i₂]'hi₂ := fun h ↦ by
    have hk_eq := hC.getElem_inj hk₁ hi₂ h
    rw [hk_eq] at hdk₁; omega
  have hne_c21 : C[k₂]'hk₂ ≠ C[i₁]'hi₁ := fun h ↦ by
    have hk_eq := hC.getElem_inj hk₂ hi₁ h
    rw [hk_eq, cyclicDist_self] at hdk₂; omega
  have hne_c22 : C[k₂]'hk₂ ≠ C[i₂]'hi₂ := fun h ↦ by
    have hk_eq := hC.getElem_inj hk₂ hi₂ h
    rw [hk_eq] at hdk₂; omega
  obtain ⟨pw⟩ := (connected_induce_compVerts G {C[i₁]'hi₁, C[i₂]'hi₂} B').preconnected
    ⟨C[k₁]'hk₁, hCB' _ (List.getElem_mem hk₁) hne_c11 hne_c12⟩
    ⟨C[k₂]'hk₂, hCB' _ (List.getElem_mem hk₂) hne_c21 hne_c22⟩
  let A : Set V := {v : V | ∃ j : ℕ, ∃ hj : j < C.length, v = C[j]'hj ∧
    0 < (j + C.length - i₁) % C.length ∧
    (j + C.length - i₁) % C.length < (i₂ + C.length - i₁) % C.length}
  let Bset : Set V := {v : V | ∃ j : ℕ, ∃ hj : j < C.length, v = C[j]'hj ∧
    (i₂ + C.length - i₁) % C.length < (j + C.length - i₁) % C.length}
  obtain ⟨v₁, v₂, q, hq, hv₁A, hv₂B, hqsub, hqA, hqB⟩ := exists_path_last_to_first
    (liftInduceWalk pw) (A := A) (B := Bset) ⟨k₁, hk₁, rfl, by omega, by omega⟩
    ⟨k₂, hk₂, rfl, by omega⟩
  obtain ⟨j₁, hj₁, rfl, hj₁_pos, hj₁_lt⟩ := hv₁A
  obtain ⟨j₂, hj₂, rfl, hj₂_gt⟩ := hv₂B
  have hord : CyclicOrder4 C.length i₁ j₁ i₂ j₂ :=
    ⟨hi₁, hj₁, hi₂, hj₂, hj₁_pos, hj₁_lt, hj₂_gt⟩
  have hqB' : ∀ z ∈ q.support, z ∈ compVerts G {C[i₁]'hi₁, C[i₂]'hi₂} B' := fun z hz ↦
    liftInduceWalk_mem pw (hqsub z hz)
  have hqC : ∀ z ∈ q.support, z ∈ C → z = C[j₁]'hj₁ ∨ z = C[j₂]'hj₂ := fun z hz hzC ↦ by
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hzC
    have hm1 : C[m]'hm ≠ C[i₁]'hi₁ := fun h ↦ (hqB' _ hz).1 (.inl h)
    have hm2 : C[m]'hm ≠ C[i₂]'hi₂ := fun h ↦ (hqB' _ hz).1 (.inr h)
    have hnem1 : m ≠ i₁ := fun h ↦ hm1 (by subst h; rfl)
    have hnem2 : m ≠ i₂ := fun h ↦ hm2 (by subst h; rfl)
    have hdp := cyclicDist_pos_of_ne hi₁ hm hnem1.symm
    have hdne : (m + C.length - i₁) % C.length ≠ (i₂ + C.length - i₁) % C.length := fun h ↦
      hnem2 (cyclicDist_inj hi₁ hm hi₂ h)
    rcases lt_or_gt_of_ne hdne with hlt | hgt
    · exact Or.inl (hqA _ hz ⟨m, hm, rfl, hdp, hlt⟩)
    · exact Or.inr (hqB _ hz ⟨m, hm, rfl, hgt⟩)
  by_cases hqlen : q.length = 1
  · have hadj_of_len_one : ∀ {u v : V} (w : G.Walk u v), w.length = 1 → G.Adj u v := by
      intro u v w hw
      cases w with
      | nil => simp at hw
      | cons hadj rest =>
        cases rest with
        | nil => exact hadj
        | cons _ _ => simp at hw
    have hadj24 : G.Adj (C[j₁]'hj₁) (C[j₂]'hj₂) := hadj_of_len_one q hqlen
    exact caseB_chord_contradiction hG hcut hBD hC hCeven hCG1 hBsubB₁ hCmax hD₁B₁ hord
      hP₁br heP₁ (by omega) hP₁D1 hodd12 hnot_adj12 hadj24
  · have hv₁₂ : C[j₁]'hj₁ ≠ C[j₂]'hj₂ := fun h ↦
      hord.pairwise_ne.2.2.2.2.1 (hC.getElem_inj hj₁ hj₂ h)
    have h2_of_ne_one : ∀ {u v : V} (w : G.Walk u v), u ≠ v → w.length ≠ 1 → 2 ≤ w.length := by
      intro u v w huv hw1
      cases w with
      | nil => exact (huv rfl).elim
      | cons _ r =>
        cases r with
        | nil => exact (hw1 rfl).elim
        | cons _ _ => simp only [Walk.length_cons]; omega
    have hqlen2 : 2 ≤ q.length := h2_of_ne_one q hv₁₂ hqlen
    have hqbr : IsCycleBridge G C q := IsCycleBridge.of_two_le_length hq hqlen2
      (List.getElem_mem hj₁) (List.getElem_mem hj₂) hv₁₂ hqC
    obtain ⟨D₂, hin, hqD₂, hv₁N, hv₂N⟩ := walk_internal_in_comp hq hqlen2 hqC
    by_cases hD₂B₁ : D₂ = B₁
    · subst hD₂B₁
      exact caseB_B1_subcase hG hcut hBD hC hCeven hCG1 hBsubB₁ hD₁B₁ hord hP₁br heP₁ hP₁D1
        (hv₁N (List.getElem_mem hj₁)) (hv₂N (List.getElem_mem hj₂))
    · have h2N₂ : (compNeighbors G {v : V | v ∈ C} D₂).ncard = 2 := by
        have h2C : 2 ≤ ({v : V | v ∈ C} : Set V).ncard := by
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
          have : Finset.univ.filter (· ∈ C) = C.toFinset := by ext z; simp
          rw [this, List.toFinset_card_of_nodup hC.2.1]; have := hC.1; omega
        have hle := two_le_ncard_compNeighbors (clTwoConnected hG) h2C D₂
        by_contra hne2
        exact clOneComponent_caseA hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁
          hCmax hD₂B₁ (by omega)
      obtain ⟨_, _, w₀, _, _, _, _, _, _, _, hw₀D₂, _, _, _, _, _, _, _, _⟩ :=
        ncard_two_singleton_bridge hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁
          hD₂B₁ h2N₂
      have hqlen_eq2 : q.length = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ q.length := by omega
        have h1 : q.getVert 1 ∈ compVerts G {v : V | v ∈ C} D₂ := hin 1 (by omega) (by omega)
        have h2 : q.getVert 2 ∈ compVerts G {v : V | v ∈ C} D₂ := hin 2 (by omega) (by omega)
        rw [hw₀D₂, Set.mem_singleton_iff] at h1 h2
        have heq12 := hq.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (h1.trans h2.symm)
        omega
      have hdisj_P₁q : ∀ z ∈ P₁.support, z ∉ q.support := fun z hzP hzq ↦ by
        rcases hP₁D1 z hzP with hzD₁ | rfl | rfl
        · exact hB'notD₁ z (hqB' z hzq) hzD₁
        · exact (hqB' _ hzq).1 (.inl rfl)
        · exact (hqB' _ hzq).1 (.inr rfl)
      exact hG.2.1 (leBridge_crossed hC hCeven
        ⟨hP₁br, hqbr, hdisj_P₁q, i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂,
          rfl, rfl, rfl, rfl, .inl hord⟩ heP₁ (by rw [hqlen_eq2]; exact ⟨1, rfl⟩))

/-- **Claim 5 Subclaim 5.1**: for a $B_1$-maximal even cycle $C$ in
$G_1$, every connected component of $G - C$ equals $B_1$. -/
theorem clOneComponent {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G)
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
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    (D₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent) : D₁ = B₁ := by
  classical
  by_contra hD₁B₁
  have h2C : 2 ≤ ({v : V | v ∈ C} : Set V).ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    have : Finset.univ.filter (· ∈ C) = C.toFinset := by ext z; simp
    rw [this, List.toFinset_card_of_nodup hC.2.1]; have := hC.1; omega
  rcases Nat.lt_or_eq_of_le (two_le_ncard_compNeighbors (clTwoConnected hG) h2C D₁) with h3 | h2
  · exact clOneComponent_caseA hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁
      hCmax hD₁B₁ h3
  · exact clOneComponent_caseB hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁
      hCmax hD₁B₁ h2.symm

end ClOneComponentProof

end Papers.arxiv_2312_09999
