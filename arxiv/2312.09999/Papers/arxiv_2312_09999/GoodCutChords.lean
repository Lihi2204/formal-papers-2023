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
import Papers.arxiv_2312_09999.GoodCutComponents
import Papers.arxiv_2312_09999.GoodCutOneComp
import Papers.arxiv_2312_09999.Bridges
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Claim 5 Subclaims 5.2–5.3

Proves Subclaims 5.2 and 5.3 from Section 3 of Győri–Li–Salia–Tompkins–Varga–Zhu
(`arXiv:2312.09999v1`) for a $B_1$-maximal even cycle $C$ in $G_1$:

* `not_exists_strict_sub_evenCycle`: no even cycle can be supported strictly inside $V(C)$.
* `clOneChord_even_span`, `clOneChord_unique`: Subclaim 5.2, showing that
  every chord of $C$ has even span and $C$ has at most one chord.
* `cyclePartX`, `cyclePartY`, `even_cycleSpan_iff_same_part`,
  `not_mem_cycleEdgeSet_of_same_part`: the bipartition $V(C) = X \cup Y$ of the even cycle $C$.
* `clTwoNeighbor`, `not_mem_part_of_two_mem_part`: Subclaim 5.3,
  $1 \le |N_X(B_1)| \le 2$ and $1 \le |N_Y(B_1)| \le 2$, and exclusion of $\{x, y\}$ from any
  part containing two neighbors of $B_1$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 449–472.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Strict Even Subcycle Exclusion and Subclaim 5.2 -/

section SubclaimOneChord

/-- By Subclaim 5.1 (`clOneComponent`) and $B_1$-maximality of $C$, no even cycle in $G$ can have
all of its vertices in $V(C)$ while avoiding at least one vertex of $C$. -/
theorem not_exists_strict_sub_evenCycle {V : Type*} [Fintype V]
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
    {C : List V} (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (hceven : Even c.length)
    (hsub : ∀ z ∈ c.support, z ∈ C) {w : V} (hwC : w ∈ C) (hw_not : w ∉ c.support) : False := by
  classical
  obtain ⟨hC', hlen', hmem'⟩ := isCycleList_of_walk_isCycle hc
  let C' := c.support.dropLast
  have hC'sub : ∀ z ∈ C', z ∈ C := fun z hz ↦ hsub z ((hmem' z).mp hz)
  have hC'G1 : ∀ z ∈ C', z ∈ compVerts G {x, y} D ∪ {x, y} := fun z hz ↦ hCG1 z (hC'sub z hz)
  have hdisj : Disjoint (compVerts G {v : V | v ∈ C} B₁) {z : V | z ∈ C'} :=
    Set.disjoint_right.mpr fun z hz hB₁ ↦ hB₁.1 (hC'sub z hz)
  obtain ⟨B₁', hB₁sub⟩ := exists_comp_subset_of_connected
    (compVerts_nonempty G {v : V | v ∈ C} B₁)
    (connected_induce_compVerts G {v : V | v ∈ C} B₁).preconnected hdisj
  have hBsub' : compVerts G {x, y} B ⊆ compVerts G {z : V | z ∈ C'} B₁' := hBsubB₁.trans hB₁sub
  have hle : (compVerts G {z : V | z ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard :=
    hCmax C' hC' (hlen'.symm ▸ hceven) hC'G1 B₁' hBsub'
  have hB₁eq : compVerts G {v : V | v ∈ C} B₁ = compVerts G {z : V | z ∈ C'} B₁' :=
    Set.eq_of_subset_of_ncard_le hB₁sub hle (Set.toFinite _)
  have hC'max : ∀ (C'' : List V), IsCycleList G C'' → Even C''.length →
      (∀ v ∈ C'', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁'' : (G.induce {v : V | v ∈ C''}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C''} B₁'' →
        (compVerts G {v : V | v ∈ C''} B₁'').ncard ≤ (compVerts G {v : V | v ∈ C'} B₁').ncard := by
    intro C'' h1 h2 h3 B₁'' h4
    rw [← hB₁eq]
    exact hCmax C'' h1 h2 h3 B₁'' h4
  have hwC' : w ∉ {z : V | z ∈ C'} := fun h ↦ hw_not ((hmem' w).mp h)
  let D' := (G.induce {z : V | z ∈ C'}ᶜ).connectedComponentMk ⟨w, hwC'⟩
  have hD'eq : D' = B₁' :=
    clOneComponent hG B₀ hcut B D hBD hB₀sub hmax hC' (hlen'.symm ▸ hceven) hC'G1 hBsub' hC'max D'
  have hwB₁' : w ∈ compVerts G {z : V | z ∈ C'} B₁' := ⟨hwC', hD'eq⟩
  rw [← hB₁eq] at hwB₁'
  exact hwB₁'.1 hwC

private lemma chord_arc_ge_two {V : Type*} {C : List V}
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length)
    (hij : i ≠ j) (hnot : s(C[i]'hi, C[j]'hj) ∉ cycleEdgeSet C) :
    2 ≤ (j + C.length - i) % C.length ∧ 2 ≤ (i + C.length - j) % C.length := by
  have h1 : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length), a ≠ b →
      s(C[a]'ha, C[b]'hb) ∉ cycleEdgeSet C → 2 ≤ (b + C.length - a) % C.length := by
    intro a b ha hb hab hneC
    have hpos := cyclicDist_pos_of_ne ha hb hab
    by_contra hlt
    have hd1 : (b + C.length - a) % C.length = 1 := by omega
    have hmod : (a + 1) % C.length = b := by simpa [hd1] using add_cyclicDist_mod ha hb
    exact hneC ((mem_cycleEdgeSet_iff_exists_getElem C _).mpr ⟨a, ha, by simp [hmod]⟩)
  exact ⟨h1 hi hj hij hnot, h1 hj hi hij.symm (Sym2.eq_swap ▸ hnot)⟩

private lemma cyclicDist_succ_mod {n i : ℕ} (hi : i < n) (h3 : 3 ≤ n) :
    ((i + 1) % n + n - i) % n = 1 := by
  have hlt : (i + 1) % n < n := Nat.mod_lt _ (by omega)
  rw [cyclicDist_eq_ite hi hlt]
  by_cases hlast : i + 1 = n
  · rw [hlast, Nat.mod_self]; split_ifs <;> omega
  · have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; split_ifs <;> omega

/-- **Subclaim 5.2, part 1**: every chord of $C$ has an even span. -/
theorem clOneChord_even_span {V : Type*} [Fintype V]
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
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length)
    (hadj : G.Adj (C[i]'hi) (C[j]'hj)) (hnot : s(C[i]'hi, C[j]'hj) ∉ cycleEdgeSet C) :
    Even (cycleSpan C i j) := by
  by_contra hodd
  have hij : i ≠ j := fun h ↦ hadj.ne (by subst h; rfl)
  obtain ⟨hd1, hd2⟩ := chord_arc_ge_two hi hj hij hnot
  let A₁ := cycleArc G hC i j hi hj
  let e : G.Walk (C[i]'hi) (C[j]'hj) := Walk.cons hadj Walk.nil
  have hA₁_odd : ¬ Even A₁.length :=
    (even_cycleArc_length_iff_even_cycleSpan hC hCeven hi hj).not.mpr hodd
  have hc_even : Even (A₁.append e.reverse).length := by
    rw [Walk.length_append, Walk.length_reverse]
    simp only [e, Walk.length_cons, Walk.length_nil]
    rw [Nat.even_iff] at hA₁_odd ⊢; omega
  have hne_ae : A₁ ≠ e := fun heq ↦ by
    have := congrArg Walk.length heq
    simp only [A₁, e, cycleArc_length, Walk.length_cons, Walk.length_nil] at this; omega
  have hc : (A₁.append e.reverse).IsCycle :=
    isCycle_append_reverse_of_internallyDisjoint hadj.ne (cycleArc_isPath G hC i j hi hj)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])) hne_ae fun z _ hze ↦ by
        simpa [e, Walk.support_cons, Walk.support_nil] using hze
  let k₀ := (j + 1) % C.length
  have hk : k₀ < C.length := Nat.mod_lt _ hC.pos_length
  have hdk : (k₀ + C.length - j) % C.length = 1 := cyclicDist_succ_mod hj hC.1
  have hk_not : C[k₀]'hk ∉ (A₁.append e.reverse).support := fun hm ↦ by
    rcases (Walk.mem_support_append_iff A₁ e.reverse).mp hm with h1 | h2
    · obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hi hj _).mp h1
      have hkm : k₀ = m := hC.getElem_inj hk hm' heq
      have hsum := cyclicDist_add_symm hi hj hij
      have htri := cyclicDist_triangle hj hk hi (by omega)
      have htri2 := cyclicDist_triangle hi hm' hj hle
      rw [← hkm] at htri2
      by_cases hki : k₀ = i
      · rw [hki] at hdk htri; omega
      · have := cyclicDist_add_symm hk hi hki; omega
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      simp only [e, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h2
      rcases h2 with hki | hkj
      · have hki' := hC.getElem_inj hk hi hki
        have htri := cyclicDist_triangle hj hk hi (by omega)
        have hsum := cyclicDist_add_symm hi hj hij
        rw [hki'] at hdk htri; omega
      · have hkj' := hC.getElem_inj hk hj hkj
        rw [hkj', cyclicDist_self] at hdk; omega
  exact not_exists_strict_sub_evenCycle hG B₀ hcut B D hBD hB₀sub hmax hCG1 hBsubB₁ hCmax
    hc hc_even (fun z hz ↦ ((Walk.mem_support_append_iff A₁ e.reverse).mp hz).elim
      (cycleArc_mem_list G hC hi hj) fun hze ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hze
        simp only [e, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hze
        rcases hze with rfl | rfl <;> exact List.getElem_mem _)
    (List.getElem_mem hk) hk_not

private lemma strict_even_cycle_of_two_chords_shared {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (hCeven : Even C.length)
    {i₀ i₁ i₂ : ℕ} (hi₀ : i₀ < C.length) (hi₁ : i₁ < C.length) (hi₂ : i₂ < C.length)
    (h01 : i₀ ≠ i₁) (h12 : i₁ ≠ i₂)
    (hlt : (i₁ + C.length - i₀) % C.length < (i₂ + C.length - i₀) % C.length)
    (hadj1 : G.Adj (C[i₀]'hi₀) (C[i₁]'hi₁)) (hadj2 : G.Adj (C[i₀]'hi₀) (C[i₂]'hi₂))
    (hnot1 : s(C[i₀]'hi₀, C[i₁]'hi₁) ∉ cycleEdgeSet C)
    (he1 : Even (cycleSpan C i₀ i₁)) (he2 : Even (cycleSpan C i₀ i₂)) :
    ∃ (v₀ : V) (c : G.Walk v₀ v₀) (w : V),
      c.IsCycle ∧ Even c.length ∧ (∀ z ∈ c.support, z ∈ C) ∧ w ∈ C ∧ w ∉ c.support := by
  obtain ⟨hd01, _⟩ := chord_arc_ge_two hi₀ hi₁ h01 hnot1
  have ha01 := (even_cycleSpan_iff hCeven hi₀ hi₁).mp he1
  have ha02 := (even_cycleSpan_iff hCeven hi₀ hi₂).mp he2
  have htri := cyclicDist_triangle hi₀ hi₁ hi₂ (le_of_lt hlt)
  let e1 : G.Walk (C[i₀]'hi₀) (C[i₁]'hi₁) := Walk.cons hadj1 Walk.nil
  let e2 : G.Walk (C[i₀]'hi₀) (C[i₂]'hi₂) := Walk.cons hadj2 Walk.nil
  let A₁₂ := cycleArc G hC i₁ i₂ hi₁ hi₂
  have h0_not_A12 : C[i₀]'hi₀ ∉ A₁₂.support := fun hm ↦ by
    obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₁ hi₂ _).mp hm
    obtain rfl : i₀ = m := hC.getElem_inj hi₀ hm' heq
    have := cyclicDist_add_symm hi₀ hi₁ h01
    have := Nat.mod_lt (i₂ + C.length - i₀) hC.pos_length; omega
  let P : G.Walk (C[i₀]'hi₀) (C[i₂]'hi₂) := e1.append A₁₂
  have hP : P.IsPath := isPath_append_of_support_inter
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj1.ne])) (cycleArc_isPath G hC i₁ i₂ hi₁ hi₂)
    fun z hz1 hz2 ↦ by
      simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz1
      exact hz1.resolve_left fun h ↦ h0_not_A12 (h ▸ hz2)
  have hPe2 : P ≠ e2 := fun heq ↦ by
    have h1_P : C[i₁]'hi₁ ∈ P.support :=
      (Walk.mem_support_append_iff e1 A₁₂).mpr (Or.inl (Walk.end_mem_support e1))
    rw [heq] at h1_P
    simp only [e2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h1_P
    exact h1_P.elim (fun h ↦ h01 (hC.getElem_inj hi₁ hi₀ h).symm)
      (fun h ↦ h12 (hC.getElem_inj hi₁ hi₂ h))
  have hc : (P.append e2.reverse).IsCycle :=
    isCycle_append_reverse_of_internallyDisjoint hadj2.ne hP
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj2.ne])) hPe2 fun z _ hze2 ↦ by
        simpa [e2, Walk.support_cons, Walk.support_nil] using hze2
  have hc_even : Even (P.append e2.reverse).length := by
    simp only [P, A₁₂, e1, e2, Walk.length_append, Walk.length_reverse, cycleArc_length,
      Walk.length_cons, Walk.length_nil]
    rw [Nat.even_iff] at ha01 ha02 ⊢; omega
  let k₀ := (i₀ + 1) % C.length
  have hk : k₀ < C.length := Nat.mod_lt _ hC.pos_length
  have hdk : (k₀ + C.length - i₀) % C.length = 1 := cyclicDist_succ_mod hi₀ hC.1
  have hk_not : C[k₀]'hk ∉ (P.append e2.reverse).support := fun hm ↦ by
    rcases (Walk.mem_support_append_iff P e2.reverse).mp hm with h1 | h2
    · rcases (Walk.mem_support_append_iff e1 A₁₂).mp h1 with h1a | h1b
      · simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h1a
        rcases h1a with heq | heq
        · have h := hC.getElem_inj hk hi₀ heq; rw [h, cyclicDist_self] at hdk; omega
        · have h := hC.getElem_inj hk hi₁ heq; rw [h] at hdk; omega
      · obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₁ hi₂ _).mp h1b
        have hkm : k₀ = m := hC.getElem_inj hk hm' heq
        have ht1 := cyclicDist_triangle hi₀ hk hi₁ (by omega)
        have ht2 := cyclicDist_triangle hi₁ hm' hi₂ hle
        rw [← hkm] at ht2
        have hsym := cyclicDist_add_symm hk hi₁ (fun h ↦ by rw [h] at hdk; omega)
        have := Nat.mod_lt (i₂ + C.length - i₀) hC.pos_length; omega
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      simp only [e2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h2
      rcases h2 with heq | heq
      · have h := hC.getElem_inj hk hi₀ heq; rw [h, cyclicDist_self] at hdk; omega
      · have h := hC.getElem_inj hk hi₂ heq; rw [h] at hdk; omega
  refine ⟨C[i₀]'hi₀, P.append e2.reverse, C[k₀]'hk, hc, hc_even, fun z hz ↦ ?_,
    List.getElem_mem hk, hk_not⟩
  rcases (Walk.mem_support_append_iff P e2.reverse).mp hz with h1 | h2
  · rcases (Walk.mem_support_append_iff e1 A₁₂).mp h1 with h1a | h1b
    · simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h1a
      rcases h1a with rfl | rfl <;> exact List.getElem_mem _
    · exact cycleArc_mem_list G hC hi₁ hi₂ h1b
  · rw [Walk.support_reverse, List.mem_reverse] at h2
    simp only [e2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h2
    rcases h2 with rfl | rfl <;> exact List.getElem_mem _

private lemma strict_even_cycle_of_quad_arcs {V : Type*} {G : SimpleGraph V} {C : List V}
    {i₁ i₂ i₃ i₄ : ℕ} (h1 : i₁ < C.length) (h2 : i₂ < C.length)
    (h3 : i₃ < C.length) (h4 : i₄ < C.length)
    (hadj1 : G.Adj (C[i₁]'h1) (C[i₂]'h2)) (hadj2 : G.Adj (C[i₃]'h3) (C[i₄]'h4))
    (A₁ : G.Walk (C[i₂]'h2) (C[i₃]'h3)) (A₂ : G.Walk (C[i₄]'h4) (C[i₁]'h1))
    (hA₁ : A₁.IsPath) (hA₂ : A₂.IsPath)
    (hA₁C : ∀ z ∈ A₁.support, z ∈ C) (hA₂C : ∀ z ∈ A₂.support, z ∈ C)
    (hdisj : ∀ z ∈ A₁.support, z ∉ A₂.support)
    (h1len : 1 ≤ A₁.length) (hev : Even (1 + A₁.length + 1 + A₂.length))
    {w : V} (hwC : w ∈ C) (hw1 : w ∉ A₁.support) (hw2 : w ∉ A₂.support) :
    ∃ (v₀ : V) (cy : G.Walk v₀ v₀) (w' : V),
      cy.IsCycle ∧ Even cy.length ∧ (∀ z ∈ cy.support, z ∈ C) ∧ w' ∈ C ∧ w' ∉ cy.support := by
  have hn1_1 : ∀ z, z = C[i₁]'h1 → z ∉ A₁.support := fun z hz hm ↦
    hdisj z hm (hz ▸ Walk.end_mem_support A₂)
  have hn4_1 : ∀ z, z = C[i₄]'h4 → z ∉ A₁.support := fun z hz hm ↦
    hdisj z hm (hz ▸ Walk.start_mem_support A₂)
  have hn2_2 : ∀ z, z = C[i₂]'h2 → z ∉ A₂.support := fun z hz hm ↦
    hdisj z (hz ▸ Walk.start_mem_support A₁) hm
  have hn3_2 : ∀ z, z = C[i₃]'h3 → z ∉ A₂.support := fun z hz hm ↦
    hdisj z (hz ▸ Walk.end_mem_support A₁) hm
  have h13_ne : C[i₁]'h1 ≠ C[i₃]'h3 := fun h ↦ hn1_1 _ h.symm (Walk.end_mem_support A₁)
  let e1 : G.Walk (C[i₁]'h1) (C[i₂]'h2) := Walk.cons hadj1 Walk.nil
  let e2 : G.Walk (C[i₃]'h3) (C[i₄]'h4) := Walk.cons hadj2 Walk.nil
  let P₁ : G.Walk (C[i₁]'h1) (C[i₃]'h3) := e1.append A₁
  let P₂ : G.Walk (C[i₁]'h1) (C[i₃]'h3) := A₂.reverse.append e2.reverse
  have hP₁ : P₁.IsPath := isPath_append_of_support_inter
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj1.ne])) hA₁ fun z hz1 hz2 ↦ by
      simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz1
      exact hz1.resolve_left fun h ↦ hn1_1 z h hz2
  have hP₂ : P₂.IsPath := isPath_append_of_support_inter hA₂.reverse
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj2.ne])).reverse fun z hz1 hz2 ↦ by
      simp only [e2, Walk.support_reverse, Walk.support_cons, Walk.support_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
        or_false] at hz2
      exact hz2.resolve_right fun h ↦ hn3_2 z h (by simpa using hz1)
  have h23_ne : C[i₂]'h2 ≠ C[i₃]'h3 := fun h ↦ by
    have hinj : (0 : ℕ) = A₁.length := hA₁.getVert_injOn
      (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp [Walk.getVert_zero, Walk.getVert_length, h])
    omega
  have hP_ne : P₁ ≠ P₂ := fun heq ↦ by
    have hm : C[i₂]'h2 ∈ P₁.support :=
      (Walk.mem_support_append_iff e1 A₁).mpr (Or.inl (Walk.end_mem_support e1))
    rw [heq] at hm
    rcases (Walk.mem_support_append_iff A₂.reverse e2.reverse).mp hm with hL | hR
    · exact hn2_2 _ rfl (by simpa using hL)
    · rw [Walk.support_reverse, List.mem_reverse] at hR
      simp only [e2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hR
      exact hR.elim h23_ne fun h ↦ hn4_1 _ h (Walk.start_mem_support A₁)
  have hP_disj : ∀ z ∈ P₁.support, z ∈ P₂.support → z = C[i₁]'h1 ∨ z = C[i₃]'h3 := by
    intro z hz1 hz2
    rcases (Walk.mem_support_append_iff e1 A₁).mp hz1 with h1L | h1R <;>
      rcases (Walk.mem_support_append_iff A₂.reverse e2.reverse).mp hz2 with h2L | h2R
    · simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h1L
      exact Or.inl (h1L.resolve_right fun h ↦ hn2_2 z h (by simpa using h2L))
    · rw [Walk.support_reverse, List.mem_reverse] at h2R
      simp only [e1, e2, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h1L h2R
      rcases h1L with rfl | rfl <;> rcases h2R with h | h
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact (h23_ne h).elim
      · exact (hn4_1 _ h (Walk.start_mem_support A₁)).elim
    · exact (hdisj z h1R (by simpa using h2L)).elim
    · rw [Walk.support_reverse, List.mem_reverse] at h2R
      simp only [e2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h2R
      exact Or.inr (h2R.resolve_right fun h ↦ hn4_1 z h h1R)
  have hcy := isCycle_append_reverse_of_internallyDisjoint h13_ne hP₁ hP₂ hP_ne hP_disj
  have hcy_even : Even (P₁.append P₂.reverse).length := by
    simp only [P₁, P₂, e1, e2, Walk.length_append, Walk.length_reverse, Walk.length_cons,
      Walk.length_nil]
    rw [Nat.even_iff] at hev ⊢; omega
  have hw_not : w ∉ (P₁.append P₂.reverse).support := fun hm ↦ by
    rcases (Walk.mem_support_append_iff P₁ P₂.reverse).mp hm with hL | hR
    · rcases (Walk.mem_support_append_iff e1 A₁).mp hL with h1L | h1R
      · simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h1L
        exact h1L.elim (fun h ↦ hw2 (h ▸ Walk.end_mem_support A₂))
          (fun h ↦ hw1 (h ▸ Walk.start_mem_support A₁))
      · exact hw1 h1R
    · rw [Walk.support_reverse, List.mem_reverse] at hR
      rcases (Walk.mem_support_append_iff A₂.reverse e2.reverse).mp hR with h2L | h2R
      · exact hw2 (by simpa using h2L)
      · rw [Walk.support_reverse, List.mem_reverse] at h2R
        simp only [e2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at h2R
        exact h2R.elim (fun h ↦ hw1 (h ▸ Walk.end_mem_support A₁))
          (fun h ↦ hw2 (h ▸ Walk.start_mem_support A₂))
  refine ⟨C[i₁]'h1, P₁.append P₂.reverse, w, hcy, hcy_even, fun z hz ↦ ?_, hwC, hw_not⟩
  rcases (Walk.mem_support_append_iff P₁ P₂.reverse).mp hz with hL | hR
  · rcases (Walk.mem_support_append_iff e1 A₁).mp hL with h1L | h1R
    · simp only [e1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h1L
      rcases h1L with rfl | rfl <;> exact List.getElem_mem _
    · exact hA₁C z h1R
  · rw [Walk.support_reverse, List.mem_reverse] at hR
    rcases (Walk.mem_support_append_iff A₂.reverse e2.reverse).mp hR with h2L | h2R
    · exact hA₂C z (by simpa using h2L)
    · rw [Walk.support_reverse, List.mem_reverse] at h2R
      simp only [e2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h2R
      rcases h2R with rfl | rfl <;> exact List.getElem_mem _

private lemma strict_even_cycle_of_two_chords_four {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (hCeven : Even C.length)
    {a b c d : ℕ} (hord : CyclicOrder4 C.length a b c d)
    (hcase : (G.Adj (C[a]'hord.1) (C[b]'hord.2.1) ∧
        G.Adj (C[c]'hord.2.2.1) (C[d]'hord.2.2.2.1) ∧
        s(C[a]'hord.1, C[b]'hord.2.1) ∉ cycleEdgeSet C ∧
        Even (cycleSpan C a b) ∧ Even (cycleSpan C c d)) ∨
      (G.Adj (C[a]'hord.1) (C[c]'hord.2.2.1) ∧
        G.Adj (C[b]'hord.2.1) (C[d]'hord.2.2.2.1) ∧
        Even (cycleSpan C a c) ∧ Even (cycleSpan C b d) ∧
        2 ≤ (c + C.length - b) % C.length)) :
    ∃ (v₀ : V) (cy : G.Walk v₀ v₀) (w : V),
      cy.IsCycle ∧ Even cy.length ∧ (∀ z ∈ cy.support, z ∈ C) ∧ w ∈ C ∧ w ∉ cy.support := by
  have ⟨eab, eac, ead, ebc, ebd, ecd⟩ := hord.pairwise_ne
  let ha := hord.1; let hb := hord.2.1; let hc := hord.2.2.1; let hd := hord.2.2.2.1
  have ⟨hs12, hs23, hs34, hs41⟩ := hord.cyclicDist_splits
  have hsum_all := hord.arc_length_sum (G := G) hC
  simp only [cycleArc_length] at hsum_all
  have hmid_miss : ∀ {x y p q : ℕ} (hx : x < C.length) (hy : y < C.length)
      (hp : p < C.length) (hq : q < C.length),
      CyclicOrder4 C.length x y p q → 2 ≤ (y + C.length - x) % C.length →
      ∃ k : ℕ, ∃ hk : k < C.length,
        C[k]'hk ∉ (cycleArc G hC y p hy hp).support ∧
        C[k]'hk ∉ (cycleArc G hC p q hp hq).support ∧
        C[k]'hk ∉ (cycleArc G hC q x hq hx).support := by
    intro x y p q hx hy hp hq hord' hd2
    let k₀ := (x + 1) % C.length
    have hk : k₀ < C.length := Nat.mod_lt _ hC.pos_length
    have hdk : (k₀ + C.length - x) % C.length = 1 := cyclicDist_succ_mod hx hC.1
    have hk_ne_x : k₀ ≠ x := fun h ↦ by rw [h, cyclicDist_self] at hdk; omega
    have hsym_kx := cyclicDist_add_symm hx hk hk_ne_x.symm
    refine ⟨k₀, hk, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
    · obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hy hp _).mp hm
      have hkm : k₀ = m := hC.getElem_inj hk hm' heq
      have ht1 := cyclicDist_triangle hx hk hy (by omega)
      have ht2 := cyclicDist_triangle hy hm' hp hle
      rw [← hkm] at ht2
      have ht3 := hord'.cyclicDist_splits.1
      have hsym := cyclicDist_add_symm hk hy (fun h ↦ by rw [h] at hdk; omega)
      have := Nat.mod_lt (p + C.length - x) hC.pos_length; omega
    · obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hp hq _).mp hm
      have hkm : k₀ = m := hC.getElem_inj hk hm' heq
      have ht1 := cyclicDist_triangle hx hk hp (by have := hord'.2.2.2.2.2.1; omega)
      have ht2 := cyclicDist_triangle hp hm' hq hle
      rw [← hkm] at ht2
      have ht3 := cyclicDist_triangle hx hp hq (le_of_lt hord'.2.2.2.2.2.2)
      have hsym := cyclicDist_add_symm hk hp (fun h ↦ by
        rw [h] at hdk; have := hord'.2.2.2.2.2.1; omega)
      have := Nat.mod_lt (q + C.length - x) hC.pos_length; omega
    · obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hq hx _).mp hm
      have hkm : k₀ = m := hC.getElem_inj hk hm' heq
      have ht1 := cyclicDist_triangle hq hm' hx hle
      rw [← hkm] at ht1
      have hxq_ne := hord'.pairwise_ne.2.2.1
      have hsym_qx := cyclicDist_add_symm hx hq hxq_ne
      have := hord'.2.2.2.2.2.1; have := hord'.2.2.2.2.2.2; omega
  rcases hcase with ⟨hadj1, hadj2, hnot1, he1, he2⟩ | ⟨hadj1, hadj2, he1, he2, hd_bc⟩
  · obtain ⟨hd_ab, _⟩ := chord_arc_ge_two ha hb eab hnot1
    obtain ⟨k, hk, hk1, _, hk3⟩ := hmid_miss ha hb hc hd hord hd_ab
    have ha_ab := (even_cycleSpan_iff hCeven ha hb).mp he1
    have ha_cd := (even_cycleSpan_iff hCeven hc hd).mp he2
    exact strict_even_cycle_of_quad_arcs ha hb hc hd hadj1 hadj2
      (cycleArc G hC b c hb hc) (cycleArc G hC d a hd ha)
      (cycleArc_isPath G hC b c hb hc) (cycleArc_isPath G hC d a hd ha)
      (fun z hz ↦ cycleArc_mem_list G hC hb hc hz)
      (fun z hz ↦ cycleArc_mem_list G hC hd ha hz)
      (fun z hz1 hz2 ↦ hord.rotate.arc_disjoint_opposite hC hz1 hz2)
      (by simp only [cycleArc_length]; exact cyclicDist_pos_of_ne hb hc ebc)
      (by simp only [cycleArc_length]; rw [Nat.even_iff] at hCeven ha_ab ha_cd ⊢; omega)
      (List.getElem_mem hk) hk1 hk3
  · obtain ⟨k, hk, hk1, _, hk3⟩ := hmid_miss hb hc hd ha hord.rotate hd_bc
    have ha_ac := (even_cycleSpan_iff hCeven ha hc).mp he1
    have ha_bd := (even_cycleSpan_iff hCeven hb hd).mp he2
    have hsplit_ac := hord.cyclicDist_splits.1
    have hsplit_bd := hord.rotate.cyclicDist_splits.1
    exact strict_even_cycle_of_quad_arcs ha hc hd hb hadj1 hadj2.symm
      (cycleArc G hC c d hc hd) (cycleArc G hC a b ha hb).reverse
      (cycleArc_isPath G hC c d hc hd) (cycleArc_isPath G hC a b ha hb).reverse
      (fun z hz ↦ cycleArc_mem_list G hC hc hd hz)
      (fun z hz ↦ cycleArc_mem_list G hC ha hb (by simpa using hz))
      (fun z hz1 hz2 ↦ hord.arc_disjoint_opposite hC (by simpa using hz2) hz1)
      (by simp only [cycleArc_length]; exact cyclicDist_pos_of_ne hc hd ecd)
      (by simp only [Walk.length_reverse, cycleArc_length]
          rw [Nat.even_iff] at hCeven ha_ac ha_bd ⊢; omega)
      (List.getElem_mem hk) hk1 (by simpa using hk3)

/-- **Subclaim 5.2, part 2**: $C$ has at most one chord. -/
theorem clOneChord_unique {V : Type*} [Fintype V]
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
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {u₁ u₂ v₁ v₂ : V} (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (hv₁ : v₁ ∈ C) (hv₂ : v₂ ∈ C)
    (hadj_u : G.Adj u₁ u₂) (hadj_v : G.Adj v₁ v₂)
    (hnot_u : s(u₁, u₂) ∉ cycleEdgeSet C) (hnot_v : s(v₁, v₂) ∉ cycleEdgeSet C) :
    s(u₁, u₂) = s(v₁, v₂) := by
  by_contra hne_ch
  have h6 := six_le_length_of_even_isCycleList hG.2.1 hC hCeven
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hu₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hu₂
  obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp hv₁
  obtain ⟨j₂, hj₂, rfl⟩ := List.mem_iff_getElem.mp hv₂
  have hiu : i₁ ≠ i₂ := fun h ↦ hadj_u.ne (by subst h; rfl)
  have hjv : j₁ ≠ j₂ := fun h ↦ hadj_v.ne (by subst h; rfl)
  have he_u := clOneChord_even_span hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
    hi₁ hi₂ hadj_u hnot_u
  have he_v := clOneChord_even_span hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
    hj₁ hj₂ hadj_v hnot_v
  have hkill : (∃ (v₀ : V) (cy : G.Walk v₀ v₀) (w : V),
      cy.IsCycle ∧ Even cy.length ∧ (∀ z ∈ cy.support, z ∈ C) ∧ w ∈ C ∧ w ∉ cy.support) →
      False := fun ⟨v₀, cy, w, hcy, hcy_even, hsub, hwC, hwnot⟩ ↦
    not_exists_strict_sub_evenCycle hG B₀ hcut B D hBD hB₀sub hmax hCG1 hBsubB₁ hCmax
      hcy hcy_even hsub hwC hwnot
  have hshared : ∀ {a b c : ℕ} (ha : a < C.length) (hb : b < C.length) (hc : c < C.length),
      a ≠ b → a ≠ c → b ≠ c → G.Adj (C[a]'ha) (C[b]'hb) → G.Adj (C[a]'ha) (C[c]'hc) →
      s(C[a]'ha, C[b]'hb) ∉ cycleEdgeSet C → s(C[a]'ha, C[c]'hc) ∉ cycleEdgeSet C →
      Even (cycleSpan C a b) → Even (cycleSpan C a c) → False := by
    intro a b c ha hb hc hab hac hbc hadj1 hadj2 hnot1 hnot2 he1 he2
    have hdne : (b + C.length - a) % C.length ≠ (c + C.length - a) % C.length := fun h ↦
      hbc (cyclicDist_inj ha hb hc h)
    rcases lt_or_gt_of_ne hdne with hlt | hgt
    · exact hkill (strict_even_cycle_of_two_chords_shared hC hCeven ha hb hc hab hbc hlt
        hadj1 hadj2 hnot1 he1 he2)
    · exact hkill (strict_even_cycle_of_two_chords_shared hC hCeven ha hc hb hac hbc.symm hgt
        hadj2 hadj1 hnot2 he2 he1)
  by_cases h11 : i₁ = j₁
  · subst h11
    have h22 : i₂ ≠ j₂ := fun h ↦ by subst h; exact hne_ch rfl
    exact hshared hi₁ hi₂ hj₂ hiu hjv h22 hadj_u hadj_v hnot_u hnot_v he_u he_v
  by_cases h12 : i₁ = j₂
  · subst h12
    have h21 : i₂ ≠ j₁ := fun h ↦ by subst h; exact hne_ch Sym2.eq_swap
    exact hshared hi₁ hi₂ hj₁ hiu hjv.symm h21 hadj_u hadj_v.symm hnot_u (Sym2.eq_swap ▸ hnot_v)
      he_u (cycleSpan_comm C j₁ i₁ ▸ he_v)
  by_cases h21 : i₂ = j₁
  · subst h21
    have h12' : i₁ ≠ j₂ := fun h ↦ by subst h; exact hne_ch Sym2.eq_swap
    exact hshared hi₂ hi₁ hj₂ hiu.symm hjv h12' hadj_u.symm hadj_v (Sym2.eq_swap ▸ hnot_u) hnot_v
      (cycleSpan_comm C i₁ i₂ ▸ he_u) he_v
  by_cases h22 : i₂ = j₂
  · subst h22
    exact hshared hi₂ hi₁ hj₁ hiu.symm hjv.symm h11 hadj_u.symm hadj_v.symm
      (Sym2.eq_swap ▸ hnot_u) (Sym2.eq_swap ▸ hnot_v)
      (cycleSpan_comm C i₁ i₂ ▸ he_u) (cycleSpan_comm C j₁ i₂ ▸ he_v)
  have hd_i2 := cyclicDist_pos_of_ne hi₁ hi₂ hiu
  have hd_j1 := cyclicDist_pos_of_ne hi₁ hj₁ h11
  have hd_j2 := cyclicDist_pos_of_ne hi₁ hj₂ h12
  have hd_ne_2j1 : (i₂ + C.length - i₁) % C.length ≠ (j₁ + C.length - i₁) % C.length := fun h ↦
    h21 (cyclicDist_inj hi₁ hi₂ hj₁ h)
  have hd_ne_2j2 : (i₂ + C.length - i₁) % C.length ≠ (j₂ + C.length - i₁) % C.length := fun h ↦
    h22 (cyclicDist_inj hi₁ hi₂ hj₂ h)
  have hd_ne_j12 : (j₁ + C.length - i₁) % C.length ≠ (j₂ + C.length - i₁) % C.length := fun h ↦
    hjv (cyclicDist_inj hi₁ hj₁ hj₂ h)
  have hcross : ∀ {a b c d : ℕ} (hord : CyclicOrder4 C.length a b c d),
      G.Adj (C[a]'hord.1) (C[c]'hord.2.2.1) → G.Adj (C[b]'hord.2.1) (C[d]'hord.2.2.2.1) →
      Even (cycleSpan C a c) → Even (cycleSpan C b d) → False := by
    intro a b c d hord hac hbd he_ac he_bd
    have hsum := hord.arc_length_sum (G := G) hC
    simp only [cycleArc_length] at hsum
    have hp1 := hord.2.2.2.2.1
    have hp2 := hord.rotate.2.2.2.2.1
    have hp3 := hord.rotate.rotate.2.2.2.2.1
    have hp4 := hord.rotate.rotate.rotate.2.2.2.2.1
    by_cases hbc2 : 2 ≤ (c + C.length - b) % C.length
    · exact hkill (strict_even_cycle_of_two_chords_four hC hCeven hord
        (Or.inr ⟨hac, hbd, he_ac, he_bd, hbc2⟩))
    by_cases hcd2 : 2 ≤ (d + C.length - c) % C.length
    · exact hkill (strict_even_cycle_of_two_chords_four hC hCeven hord.rotate
        (Or.inr ⟨hbd, hac.symm, he_bd, cycleSpan_comm C a c ▸ he_ac, hcd2⟩))
    by_cases hda2 : 2 ≤ (a + C.length - d) % C.length
    · exact hkill (strict_even_cycle_of_two_chords_four hC hCeven hord.rotate.rotate
        (Or.inr ⟨hac.symm, hbd.symm, cycleSpan_comm C a c ▸ he_ac,
          cycleSpan_comm C b d ▸ he_bd, hda2⟩))
    have hab2 : 2 ≤ (b + C.length - a) % C.length := by omega
    exact hkill (strict_even_cycle_of_two_chords_four hC hCeven hord.rotate.rotate.rotate
      (Or.inr ⟨hbd.symm, hac, cycleSpan_comm C b d ▸ he_bd, he_ac, hab2⟩))
  rcases lt_or_gt_of_ne hd_ne_j12 with hj12 | hj21
  · rcases lt_or_gt_of_ne hd_ne_2j1 with h2j1 | hj12'
    · exact hkill (strict_even_cycle_of_two_chords_four hC hCeven
        ⟨hi₁, hi₂, hj₁, hj₂, hd_i2, h2j1, hj12⟩
        (Or.inl ⟨hadj_u, hadj_v, hnot_u, he_u, he_v⟩))
    · rcases lt_or_gt_of_ne hd_ne_2j2 with h2j2 | hj22'
      · exact hcross ⟨hi₁, hj₁, hi₂, hj₂, hd_j1, hj12', h2j2⟩ hadj_u hadj_v he_u he_v
      · have hord' : CyclicOrder4 C.length i₁ j₁ j₂ i₂ := ⟨hi₁, hj₁, hj₂, hi₂, hd_j1, hj12, hj22'⟩
        exact hkill (strict_even_cycle_of_two_chords_four hC hCeven hord'.rotate
          (Or.inl ⟨hadj_v, hadj_u.symm, hnot_v, he_v, cycleSpan_comm C i₁ i₂ ▸ he_u⟩))
  · rcases lt_or_gt_of_ne hd_ne_2j2 with h2j2 | hj22'
    · exact hkill (strict_even_cycle_of_two_chords_four hC hCeven
        ⟨hi₁, hi₂, hj₂, hj₁, hd_i2, h2j2, hj21⟩
        (Or.inl ⟨hadj_u, hadj_v.symm, hnot_u, he_u, cycleSpan_comm C j₁ j₂ ▸ he_v⟩))
    · rcases lt_or_gt_of_ne hd_ne_2j1 with h2j1 | hj12'
      · exact hcross ⟨hi₁, hj₂, hi₂, hj₁, hd_j2, hj22', h2j1⟩
          hadj_u hadj_v.symm he_u (cycleSpan_comm C j₁ j₂ ▸ he_v)
      · have hord' : CyclicOrder4 C.length i₁ j₂ j₁ i₂ := ⟨hi₁, hj₂, hj₁, hi₂, hd_j2, hj21, hj12'⟩
        exact hkill (strict_even_cycle_of_two_chords_four hC hCeven hord'.rotate
          (Or.inl ⟨hadj_v.symm, hadj_u.symm, Sym2.eq_swap ▸ hnot_v,
            cycleSpan_comm C j₁ j₂ ▸ he_v, cycleSpan_comm C i₁ i₂ ▸ he_u⟩))

end SubclaimOneChord

/-! ### 2. Bipartition of $C$ and Subclaim 5.3 -/

section SubclaimTwoNeighbor

/-- Even-indexed bipartition class $X \subseteq V(C)$ of an even cycle list $C$. -/
def cyclePartX {V : Type*} (C : List V) : Set V :=
  {v : V | ∃ (i : ℕ) (hi : i < C.length), v = C[i]'hi ∧ Even i}

/-- Odd-indexed bipartition class $Y \subseteq V(C)$ of an even cycle list $C$. -/
def cyclePartY {V : Type*} (C : List V) : Set V :=
  {v : V | ∃ (i : ℕ) (hi : i < C.length), v = C[i]'hi ∧ Odd i}

lemma cyclePartX_def {V : Type*} (C : List V) :
    cyclePartX C = {v : V | ∃ (i : ℕ) (hi : i < C.length), v = C[i]'hi ∧ Even i} := rfl

lemma cyclePartY_def {V : Type*} (C : List V) :
    cyclePartY C = {v : V | ∃ (i : ℕ) (hi : i < C.length), v = C[i]'hi ∧ Odd i} := rfl

@[simp, grind =]
lemma mem_cyclePartX_iff {V : Type*} {C : List V} {v : V} :
    v ∈ cyclePartX C ↔ ∃ (i : ℕ) (hi : i < C.length), v = C[i]'hi ∧ Even i := Iff.rfl

@[simp, grind =]
lemma mem_cyclePartY_iff {V : Type*} {C : List V} {v : V} :
    v ∈ cyclePartY C ↔ ∃ (i : ℕ) (hi : i < C.length), v = C[i]'hi ∧ Odd i := Iff.rfl

/-- Every vertex of $C$ belongs to $X$ or $Y$, and conversely. -/
lemma mem_C_iff_mem_X_or_Y {V : Type*} {C : List V} (v : V) :
    v ∈ C ↔ v ∈ cyclePartX C ∨ v ∈ cyclePartY C := by
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    rcases Nat.even_or_odd i with he | ho
    · exact Or.inl ⟨i, hi, rfl, he⟩
    · exact Or.inr ⟨i, hi, rfl, ho⟩
  · rintro (⟨i, hi, rfl, _⟩ | ⟨i, hi, rfl, _⟩) <;> exact List.getElem_mem hi

/-- On a cycle list $C$, the classes $X$ and $Y$ are disjoint. -/
lemma disjoint_cyclePartX_cyclePartY {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) : Disjoint (cyclePartX C) (cyclePartY C) := by
  refine Set.disjoint_left.mpr ?_
  rintro v ⟨i, hi, rfl, hei⟩ ⟨j, hj, heq, hoj⟩
  obtain rfl : i = j := hC.getElem_inj hi hj heq
  rw [Nat.even_iff] at hei; rw [Nat.odd_iff] at hoj; omega

/-- Index-level characterization of membership in `cyclePartX` and `cyclePartY`. -/
lemma getElem_mem_cyclePart_iff {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) {i : ℕ} (hi : i < C.length) :
    (C[i]'hi ∈ cyclePartX C ↔ Even i) ∧ (C[i]'hi ∈ cyclePartY C ↔ Odd i) :=
  ⟨⟨fun ⟨_, hj, heq, he⟩ ↦ hC.getElem_inj hi hj heq ▸ he, fun he ↦ ⟨i, hi, rfl, he⟩⟩,
   ⟨fun ⟨_, hj, heq, ho⟩ ↦ hC.getElem_inj hi hj heq ▸ ho, fun ho ↦ ⟨i, hi, rfl, ho⟩⟩⟩

/-- On an even cycle list $C$, `cycleSpan C i j` is even iff $C[i]$ and $C[j]$ lie in the same
bipartition class. -/
theorem even_cycleSpan_iff_same_part {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (hCeven : Even C.length) {i j : ℕ}
    (hi : i < C.length) (hj : j < C.length) :
    Even (cycleSpan C i j) ↔
      (C[i]'hi ∈ cyclePartX C ∧ C[j]'hj ∈ cyclePartX C) ∨
        (C[i]'hi ∈ cyclePartY C ∧ C[j]'hj ∈ cyclePartY C) := by
  rw [even_cycleSpan_iff hCeven hi hj, (getElem_mem_cyclePart_iff hC hi).1,
    (getElem_mem_cyclePart_iff hC hj).1, (getElem_mem_cyclePart_iff hC hi).2,
    (getElem_mem_cyclePart_iff hC hj).2, cyclicDist_eq_ite hi hj]
  simp only [Nat.even_iff, Nat.odd_iff] at hCeven ⊢
  split_ifs <;> omega

/-- No edge of an even cycle list $C$ has both endpoints in $X$ or both in $Y$. -/
lemma not_mem_cycleEdgeSet_of_same_part {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (hCeven : Even C.length) {u v : V}
    (huv : (u ∈ cyclePartX C ∧ v ∈ cyclePartX C) ∨ (u ∈ cyclePartY C ∧ v ∈ cyclePartY C)) :
    s(u, v) ∉ cycleEdgeSet C := by
  rw [mem_cycleEdgeSet_iff_exists_getElem]
  rintro ⟨i, hi, heq⟩
  let j := (i + 1) % C.length
  have hj : j < C.length := Nat.mod_lt _ hC.pos_length
  have hpar : ¬ ((Even i ∧ Even j) ∨ (Odd i ∧ Odd j)) := by
    have hevL := Nat.even_iff.mp hCeven
    by_cases hlast : i + 1 = C.length
    · have hj0 : j = 0 := by dsimp only [j]; rw [hlast, Nat.mod_self]
      rw [hj0]; simp only [Nat.even_iff, Nat.odd_iff]; omega
    · have hj1 : j = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hj1]; simp only [Nat.even_iff, Nat.odd_iff]; omega
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hpar (huv.imp
      (fun ⟨h1, h2⟩ ↦ ⟨(getElem_mem_cyclePart_iff hC hi).1.mp h1,
        (getElem_mem_cyclePart_iff hC hj).1.mp h2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨(getElem_mem_cyclePart_iff hC hi).2.mp h1,
        (getElem_mem_cyclePart_iff hC hj).2.mp h2⟩))
  · exact hpar (huv.imp
      (fun ⟨h1, h2⟩ ↦ ⟨(getElem_mem_cyclePart_iff hC hi).1.mp h2,
        (getElem_mem_cyclePart_iff hC hj).1.mp h1⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨(getElem_mem_cyclePart_iff hC hi).2.mp h2,
        (getElem_mem_cyclePart_iff hC hj).2.mp h1⟩))

/-- Parametric upper bound (`\label{ClTwoNeighbor}`, part 1): if every two vertices of $P \subseteq
V(C)$ have even span on $C$, then $|N_C(B_1) \cap P| \le 2$. -/
lemma le_two_compNeighbors_inter_part {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent)
    {P : Set V} (hspan : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ P → C[j]'hj ∈ P → Even (cycleSpan C i j)) :
    (compNeighbors G {v : V | v ∈ C} B₁ ∩ P).ncard ≤ 2 := by
  by_contra hgt
  obtain ⟨u₁, u₂, u₃, ⟨hu₁N, hu₁P⟩, ⟨hu₂N, hu₂P⟩, ⟨hu₃N, hu₃P⟩, h12, h13, h23⟩ :=
    exists_three_distinct_of_three_le_ncard (by omega :
      3 ≤ (compNeighbors G {v : V | v ∈ C} B₁ ∩ P).ncard)
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hu₁N.1
  obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp hu₂N.1
  obtain ⟨k₃, hk₃, rfl⟩ := List.mem_iff_getElem.mp hu₃N.1
  have hk12 : k₁ ≠ k₂ := fun h ↦ h12 (by subst h; rfl)
  have hk13 : k₁ ≠ k₃ := fun h ↦ h13 (by subst h; rfl)
  have hk23 : k₂ ≠ k₃ := fun h ↦ h23 (by subst h; rfl)
  have hord_kill : ∀ {i₁ i₂ i₃ : ℕ} (hi₁ : i₁ < C.length) (hi₂ : i₂ < C.length)
      (hi₃ : i₃ < C.length),
      C[i₁]'hi₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ →
      C[i₂]'hi₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ →
      C[i₃]'hi₃ ∈ compNeighbors G {v : V | v ∈ C} B₁ →
      C[i₁]'hi₁ ∈ P → C[i₂]'hi₂ ∈ P → C[i₃]'hi₃ ∈ P →
      0 < (i₂ + C.length - i₁) % C.length →
      (i₂ + C.length - i₁) % C.length < (i₃ + C.length - i₁) % C.length → False := by
    intro i₁ i₂ i₃ hi₁ hi₂ hi₃ hN1 hN2 hN3 hP1 hP2 hP3 hd12 hd123
    have e12 : i₁ ≠ i₂ := fun h ↦ by subst h; rw [cyclicDist_self] at hd12; omega
    have e13 : i₁ ≠ i₃ := fun h ↦ by subst h; rw [cyclicDist_self] at hd123; omega
    have e23 : i₂ ≠ i₃ := fun h ↦ by subst h; omega
    have hv12 : C[i₁]'hi₁ ≠ C[i₂]'hi₂ := fun h ↦ e12 (hC.getElem_inj hi₁ hi₂ h)
    have hv13 : C[i₁]'hi₁ ≠ C[i₃]'hi₃ := fun h ↦ e13 (hC.getElem_inj hi₁ hi₃ h)
    have hv23 : C[i₂]'hi₂ ≠ C[i₃]'hi₃ := fun h ↦ e23 (hC.getElem_inj hi₂ hi₃ h)
    obtain ⟨z, π₁, π₂, π₃, hzB₁, hp₁, hp₂, hp₃, _, _, _, hs₁, hs₂, hs₃, ht12, ht13, ht23⟩ :=
      exists_tripod_in_comp B₁ hN1 hN2 hN3 hv12 hv13 hv23
    obtain ⟨⟨hd23, hd231⟩, ⟨hd31, hd312⟩⟩ := cyclicDist_shift hi₁ hi₂ hi₃ hd12 hd123
    have hsp13 := cycleArc_split G hC hi₁ hi₂ hi₃ (le_of_lt hd123)
    have hsp21 := cycleArc_split G hC hi₂ hi₃ hi₁ (le_of_lt hd231)
    have hsp32 := cycleArc_split G hC hi₃ hi₁ hi₂ (le_of_lt hd312)
    have hn3_12 : C[i₃]'hi₃ ∉ (cycleArc G hC i₁ i₂ hi₁ hi₂).support := fun hm ↦ by
      obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₁ hi₂ _).mp hm
      obtain rfl : i₃ = m := hC.getElem_inj hi₃ hm' heq; omega
    have hn1_23 : C[i₁]'hi₁ ∉ (cycleArc G hC i₂ i₃ hi₂ hi₃).support := fun hm ↦ by
      obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₂ hi₃ _).mp hm
      obtain rfl : i₁ = m := hC.getElem_inj hi₁ hm' heq; omega
    have hn2_31 : C[i₂]'hi₂ ∉ (cycleArc G hC i₃ i₁ hi₃ hi₁).support := fun hm ↦ by
      obtain ⟨m, hm', heq, hle⟩ := (cycleArc_mem_support_iff G hC hi₃ hi₁ _).mp hm
      obtain rfl : i₂ = m := hC.getElem_inj hi₂ hm' heq; omega
    let f : Fin 4 → V
      | 0 => C[i₁]'hi₁ | 1 => C[i₂]'hi₂ | 2 => C[i₃]'hi₃ | 3 => z
    have hf : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
      all_goals first
        | rfl | exact absurd hab hv12 | exact absurd hab.symm hv12
        | exact absurd hab hv13 | exact absurd hab.symm hv13
        | exact absurd hab hv23 | exact absurd hab.symm hv23
        | exact absurd (hab ▸ List.getElem_mem _) hzB₁.1
    let A₁₂ := cycleArc G hC i₁ i₂ hi₁ hi₂
    let A₂₃ := cycleArc G hC i₂ i₃ hi₂ hi₃
    let A₃₁ := cycleArc G hC i₃ i₁ hi₃ hi₁
    let K := mkK4Walk (f := f) A₁₂ A₃₁.reverse π₁.reverse A₂₃ π₂.reverse π₃.reverse
    have hK_path := mkK4Walk_isPath (f := f)
      (cycleArc_isPath G hC i₁ i₂ hi₁ hi₂) (cycleArc_isPath G hC i₃ i₁ hi₃ hi₁).reverse
      hp₁.reverse (cycleArc_isPath G hC i₂ i₃ hi₂ hi₃) hp₂.reverse hp₃.reverse
    have h1C : ∀ w ∈ π₁.support, w ∈ C → w = C[i₁]'hi₁ :=
      fun w hw hwC ↦ (hs₁ w hw).resolve_left fun hB ↦ hB.1 hwC
    have h2C : ∀ w ∈ π₂.support, w ∈ C → w = C[i₂]'hi₂ :=
      fun w hw hwC ↦ (hs₂ w hw).resolve_left fun hB ↦ hB.1 hwC
    have h3C : ∀ w ∈ π₃.support, w ∈ C → w = C[i₃]'hi₃ :=
      fun w hw hwC ↦ (hs₃ w hw).resolve_left fun hB ↦ hB.1 hwC
    have havoid := k4_havoid_of_ordered K (mkK4Walk_symm _ _ _ _ _ _)
      fun u v h hlt w hwu hwv hw ↦ by
      fin_cases u <;> fin_cases v <;> try (exfalso; revert hlt; decide)
      all_goals fin_cases w <;> (try exact absurd rfl hwu) <;> (try exact absurd rfl hwv)
      all_goals simp only [K, mkK4Walk_01, mkK4Walk_02, mkK4Walk_03, mkK4Walk_12, mkK4Walk_13,
        mkK4Walk_23, f, Walk.support_reverse, List.mem_reverse] at hw
      all_goals first
        | exact hn3_12 hw | exact hn1_23 hw | exact hn2_31 hw
        | exact hzB₁.1 (cycleArc_mem_list G hC _ _ hw)
        | exact hv12.symm (h1C _ hw (List.getElem_mem hi₂))
        | exact hv13.symm (h1C _ hw (List.getElem_mem hi₃))
        | exact hv12 (h2C _ hw (List.getElem_mem hi₁))
        | exact hv23.symm (h2C _ hw (List.getElem_mem hi₃))
        | exact hv13 (h3C _ hw (List.getElem_mem hi₁))
        | exact hv23 (h3C _ hw (List.getElem_mem hi₂))
    have hdisj := k4_hdisj_of_ordered K (mkK4Walk_symm _ _ _ _ _ _)
      fun u₁ v₁ u₂ v₂ h₁ h₂ hlt1 hlt2 hord12 w hw1 hw2 ↦ by
      fin_cases u₁ <;> fin_cases v₁ <;> try (exfalso; revert hlt1; decide)
      all_goals (fin_cases u₂ <;> fin_cases v₂ <;> try (exfalso; revert hlt2; decide))
      all_goals try (exfalso; revert hord12; decide)
      all_goals simp only [K, mkK4Walk_01, mkK4Walk_02, mkK4Walk_03, mkK4Walk_12, mkK4Walk_13,
        mkK4Walk_23, f, Walk.support_reverse, List.mem_reverse] at hw1 hw2 ⊢
      all_goals first
        | (have h := hsp32.2.2 w hw2 hw1; exact ⟨.inl h, .inl h⟩)
        | (have h := hsp13.2.2 w hw1 hw2; exact ⟨.inr h, .inl h⟩)
        | (have h := hsp21.2.2 w hw2 hw1; exact ⟨.inr h, .inr h⟩)
        | (have h := h1C w hw2 (cycleArc_mem_list G hC _ _ hw1); exact ⟨.inl h, .inl h⟩)
        | (have h := h2C w hw2 (cycleArc_mem_list G hC _ _ hw1); exact ⟨.inr h, .inl h⟩)
        | (have h := h3C w hw2 (cycleArc_mem_list G hC _ _ hw1); exact ⟨.inr h, .inl h⟩)
        | (have h := h3C w hw2 (cycleArc_mem_list G hC _ _ hw1)
           rw [h] at hw1; exact (hn3_12 hw1).elim)
        | (have h := h2C w hw2 (cycleArc_mem_list G hC _ _ hw1)
           rw [h] at hw1; exact (hn2_31 hw1).elim)
        | (have h := h1C w hw1 (cycleArc_mem_list G hC _ _ hw2)
           rw [h] at hw2; exact (hn1_23 hw2).elim)
        | (have h := ht12 w hw1 hw2; exact ⟨.inr h, .inr h⟩)
        | (have h := ht13 w hw1 hw2; exact ⟨.inr h, .inr h⟩)
        | (have h := ht23 w hw1 hw2; exact ⟨.inr h, .inr h⟩)
        | (have h := h2C w hw2 (cycleArc_mem_list G hC _ _ hw1); exact ⟨.inl h, .inl h⟩)
    refine hG.2.1 (hasCycleDivFour_of_h3Even hf K (mkK4Walk_symm _ _ _ _ _ _) hK_path havoid hdisj
      ?_ ?_ ?_)
    · exact (even_cycleArc_length_iff_even_cycleSpan hC hCeven hi₁ hi₂).mpr (hspan hi₁ hi₂ hP1 hP2)
    · exact (even_cycleArc_length_iff_even_cycleSpan hC hCeven hi₂ hi₃).mpr (hspan hi₂ hi₃ hP2 hP3)
    · have he := (even_cycleArc_length_iff_even_cycleSpan hC hCeven hi₃ hi₁).mpr
        (hspan hi₃ hi₁ hP3 hP1)
      have hlen : (K (show (completeGraph (Fin 4)).Adj 2 0 by decide)).length = A₃₁.length :=
        congrArg Walk.length ((mkK4Walk_20 (f := f) A₁₂ A₃₁.reverse π₁.reverse A₂₃ π₂.reverse
          π₃.reverse (by decide)).trans (Walk.reverse_reverse A₃₁))
      exact hlen ▸ he
  have hd2_pos := cyclicDist_pos_of_ne hk₁ hk₂ hk12
  have hd3_pos := cyclicDist_pos_of_ne hk₁ hk₃ hk13
  have hd_ne : (k₂ + C.length - k₁) % C.length ≠ (k₃ + C.length - k₁) % C.length :=
    fun h ↦ hk23 (cyclicDist_inj hk₁ hk₂ hk₃ h)
  rcases lt_or_gt_of_ne hd_ne with hlt | hgt
  · exact hord_kill hk₁ hk₂ hk₃ hu₁N hu₂N hu₃N hu₁P hu₂P hu₃P hd2_pos hlt
  · exact hord_kill hk₁ hk₃ hk₂ hu₁N hu₃N hu₂N hu₁P hu₃P hu₂P hd3_pos hgt

/-- Parametric lower bound (`\label{ClTwoNeighbor}`, part 2): if $V(C) = P \cup Q$ where $Q$ is an
independent set of $E(C)$ with pairwise even spans on $C$, then $1 \le |N_C(B_1) \cap P|$. -/
lemma one_le_compNeighbors_inter_part {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    {P Q : Set V} (hpart : ∀ v ∈ C, v ∈ P ∨ v ∈ Q)
    (hspanQ : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ Q → C[j]'hj ∈ Q → Even (cycleSpan C i j))
    (hceQ : ∀ {u v : V}, u ∈ Q → v ∈ Q → s(u, v) ∉ cycleEdgeSet C) :
    1 ≤ (compNeighbors G {v : V | v ∈ C} B₁ ∩ P).ncard := by
  by_contra hlt
  have hempty : compNeighbors G {v : V | v ∈ C} B₁ ∩ P = ∅ :=
    (Set.ncard_eq_zero (s := compNeighbors G {v : V | v ∈ C} B₁ ∩ P)).mp (by omega)
  have hsubQ : compNeighbors G {v : V | v ∈ C} B₁ ⊆ Q := fun v hv ↦
    (hpart v hv.1).resolve_left fun hvP ↦ Set.notMem_empty v (hempty ▸ ⟨hv, hvP⟩)
  rcases exists_adjBridge_data_or_evenPairEdge hG hcut hBD hC hCG1 hBsubB₁ with
    ⟨r₁, r₂, _, _, _, _, _, hr₁N, hr₂N, _, _, _, _, _, _, _, _, _, _, _, hR⟩ |
    ⟨_, _, heC, _, hN_eq, _⟩
  · obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hr₁N.1
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hr₂N.1
    exact hG.2.1 (leBridge_adjustable_even_span hC hCeven hR hi₁ hi₂ rfl rfl
      (hspanQ hi₁ hi₂ (hsubQ hr₁N) (hsubQ hr₂N)))
  · have hxQ : x ∈ Q := hsubQ (hN_eq ▸ Or.inl rfl)
    have hyQ : y ∈ Q := hsubQ (hN_eq ▸ Or.inr rfl)
    exact hceQ hxQ hyQ heC

/-- **Subclaim 5.3**: $1 \le |N_X(B_1)| \le 2$ and
$1 \le |N_Y(B_1)| \le 2$. -/
theorem clTwoNeighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁) :
    (1 ≤ (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C).ncard ∧
      (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C).ncard ≤ 2) ∧
    (1 ≤ (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C).ncard ∧
      (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C).ncard ≤ 2) := by
  have hspX : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ cyclePartX C → C[j]'hj ∈ cyclePartX C → Even (cycleSpan C i j) :=
    fun hi hj h1 h2 ↦ (even_cycleSpan_iff_same_part hC hCeven hi hj).mpr (Or.inl ⟨h1, h2⟩)
  have hspY : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ cyclePartY C → C[j]'hj ∈ cyclePartY C → Even (cycleSpan C i j) :=
    fun hi hj h1 h2 ↦ (even_cycleSpan_iff_same_part hC hCeven hi hj).mpr (Or.inr ⟨h1, h2⟩)
  have hceX : ∀ {u v : V}, u ∈ cyclePartX C → v ∈ cyclePartX C → s(u, v) ∉ cycleEdgeSet C :=
    fun h1 h2 ↦ not_mem_cycleEdgeSet_of_same_part hC hCeven (Or.inl ⟨h1, h2⟩)
  have hceY : ∀ {u v : V}, u ∈ cyclePartY C → v ∈ cyclePartY C → s(u, v) ∉ cycleEdgeSet C :=
    fun h1 h2 ↦ not_mem_cycleEdgeSet_of_same_part hC hCeven (Or.inr ⟨h1, h2⟩)
  exact ⟨⟨one_le_compNeighbors_inter_part hG hcut hBD hC hCeven hCG1 hBsubB₁
            (fun v hv ↦ (mem_C_iff_mem_X_or_Y v).mp hv) hspY hceY,
          le_two_compNeighbors_inter_part hG hC hCeven B₁ hspX⟩,
         ⟨one_le_compNeighbors_inter_part hG hcut hBD hC hCeven hCG1 hBsubB₁
            (fun v hv ↦ ((mem_C_iff_mem_X_or_Y v).mp hv).symm) hspX hceX,
          le_two_compNeighbors_inter_part hG hC hCeven B₁ hspY⟩⟩

/-- If $N_C(B_1) \cap P$ contains at least two distinct vertices of an even-span independent part
$P \subseteq V(C)$, then neither $x$ nor $y$ belongs to $P$ (`main.tex` lines 472, 494). -/
lemma not_mem_part_of_two_mem_part {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x y : V} (hcut : IsGoodCut G x y)
    {B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent} (hBD : B ≠ D)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    {P : Set V} (hPC : ∀ v ∈ P, v ∈ C)
    (hspanP : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      C[i]'hi ∈ P → C[j]'hj ∈ P → Even (cycleSpan C i j))
    (hceP : ∀ {u v : V}, u ∈ P → v ∈ P → s(u, v) ∉ cycleEdgeSet C)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ P)
    (hu₂ : u₂ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∩ P) (hu12 : u₁ ≠ u₂) :
    x ∉ P ∧ y ∉ P := by
  have haux : ∀ {a b : V} (hcut' : IsGoodCut G a b)
      (B' D' : (G.induce ({a, b}ᶜ : Set V)).ConnectedComponent), B' ≠ D' →
      (∀ v ∈ C, v ∈ compVerts G {a, b} D' ∪ {a, b}) →
      compVerts G {a, b} B' ⊆ compVerts G {v : V | v ∈ C} B₁ → a ∉ P := by
    intro a b hcut' B' D' hBD' hCG1' hBsub' haP
    have h2 := clTwoConnected hG
    have haC : a ∈ C := hPC a haP
    by_cases hbC : b ∈ C
    · obtain ⟨hB₁_eq, hN_eq⟩ := compVerts_eq_B_of_pair_mem hG hcut' hBD' hCG1' hBsub' haC hbC
      have hbP : b ∈ P := by
        have h1 : u₁ ∈ ({a, b} : Set V) := hN_eq ▸ hu₁.1
        have h2' : u₂ ∈ ({a, b} : Set V) := hN_eq ▸ hu₂.1
        rcases h1 with rfl | rfl
        · exact (h2'.resolve_left hu12.symm) ▸ hu₂.2
        · exact hu₁.2
      obtain ⟨pe, hpe, heven, h2len, hsupp⟩ := exists_evenPath_in_comp hG hcut'.1 B'
      have hpeC : ∀ z ∈ pe.support, z ∈ C → z = a ∨ z = b := fun z hz hzC ↦
        (hsupp z hz).resolve_left fun hB ↦ (hB₁_eq ▸ hB).1 hzC
      have hbr : IsCycleBridge G C pe :=
        IsCycleBridge.of_two_le_length hpe h2len haC hbC hcut'.1.1 hpeC
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp haC
      obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hbC
      exact hG.2.1 (leBridge_even_span hC hCeven hbr heven hia hib rfl rfl (hspanP hia hib haP hbP))
    · obtain ⟨u₀, huN, huP, hua⟩ :
          ∃ u₀, u₀ ∈ compNeighbors G {v : V | v ∈ C} B₁ ∧ u₀ ∈ P ∧ u₀ ≠ a := by
        by_cases h : u₁ = a
        · exact ⟨u₂, hu₂.1, hu₂.2, h ▸ hu12.symm⟩
        · exact ⟨u₁, hu₁.1, hu₁.2, h⟩
      obtain ⟨b₀, hb₀B, hbb₀⟩ := exists_adj_mem_compVerts_right h2 hcut'.1.1 B'
      have hbB₁ : b ∈ compVerts G {v : V | v ∈ C} B₁ :=
        (mem_compVerts_or_mem_of_adj (hBsub' hb₀B) hbb₀.symm).resolve_right hbC
      obtain ⟨w, hwB₁, hwu⟩ := huN.2
      obtain ⟨p_ind⟩ :=
        (connected_induce_compVerts G {v : V | v ∈ C} B₁).preconnected ⟨b, hbB₁⟩ ⟨w, hwB₁⟩
      let p_full : G.Walk b u₀ :=
        (liftInduceWalk p_ind).append (Walk.cons hwu Walk.nil)
      have hp_B1 : ∀ z ∈ p_full.support, z ∈ compVerts G {v : V | v ∈ C} B₁ ∨ z = u₀ := by
        intro z hz
        rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
        · exact Or.inl (liftInduceWalk_mem p_ind h1)
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at h2
          exact h2.imp (fun h : z = w ↦ h ▸ hwB₁) id
      let S₀ : Set V := compVerts G {a, b} B' ∪ {a, b}
      have hu_not_S₀ : u₀ ∉ S₀ := fun hS ↦ by
        rcases hS with huB | rfl | rfl
        · exact (hBsub' huB).1 huN.1
        · exact hua rfl
        · exact hbC huN.1
      obtain ⟨s, u', q, hq, hsS₀, hu'eq, hqsub, hqS₀, _⟩ := exists_path_last_to_first p_full
        (A := S₀) (B := ({u₀} : Set V)) (Or.inr (Or.inr rfl)) rfl
      have hs_not_C : s ∉ C := fun hsC ↦ by
        rcases hp_B1 s (hqsub s (Walk.start_mem_support q)) with hB₁ | rfl
        · exact hB₁.1 hsC
        · exact hu_not_S₀ hsS₀
      have hs_eq_b : s = b := by
        rcases hsS₀ with hsB | rfl | rfl
        · cases q with
          | nil => exact (hu_not_S₀ (hu'eq ▸ Or.inl hsB)).elim
          | @cons _ t _ hst r =>
            have ht_in_q : t ∈ (Walk.cons hst r).support :=
              List.mem_cons_of_mem _ (Walk.start_mem_support r)
            have ht_ne_s : t ≠ s := hst.ne.symm
            rcases mem_compVerts_or_mem_of_adj hsB hst with htB | hta | htb
            · exact (ht_ne_s (hqS₀ t ht_in_q (Or.inl htB))).elim
            · rcases hp_B1 t (hqsub t ht_in_q) with hB₁ | htu
              · exact (hB₁.1 (hta ▸ haC)).elim
              · exact (hua (htu.symm.trans hta)).elim
            · exact (ht_ne_s (hqS₀ t ht_in_q (Or.inr (Or.inr htb)))).elim
        · exact (hs_not_C haC).elim
        · rfl
      have hu'_eq : u' = u₀ := Set.mem_singleton_iff.mp hu'eq
      let q' : G.Walk b u₀ := q.copy hs_eq_b hu'_eq
      have hq' : q'.IsPath := (Walk.isPath_copy ..).mpr hq
      have hq'sub : ∀ z ∈ q'.support, z ∈ p_full.support := fun z hz ↦
        hqsub z (by dsimp only [q'] at hz; rwa [Walk.support_copy] at hz)
      have hR₀ := hcut'.exists_adjustablePath h2 B'
      have hR₁ := hR₀.append_path hq' fun z hzS hzQ ↦
        hs_eq_b ▸ hqS₀ z (by dsimp only [q'] at hzQ; rwa [Walk.support_copy] at hzQ) hzS
      have hS₁_C : ∀ z ∈ S₀ ∪ {w | w ∈ q'.support}, z ∈ C → z = a ∨ z = u₀ := by
        intro z hz hzC
        rcases hz with (hzB | rfl | rfl) | hzQ
        · exact ((hBsub' hzB).1 hzC).elim
        · exact Or.inl rfl
        · exact (hbC hzC).elim
        · exact Or.inr ((hp_B1 z (hq'sub z hzQ)).resolve_left fun hB₁ ↦ hB₁.1 hzC)
      have havoid : ∀ v₁ ∈ S₀ ∪ {w | w ∈ q'.support}, ∀ v₂ ∈ S₀ ∪ {w | w ∈ q'.support},
          s(v₁, v₂) ∉ cycleEdgeSet C := by
        intro v₁ hv₁ v₂ hv₂ he
        obtain ⟨i, hi, heq⟩ := (mem_cycleEdgeSet_iff_exists_getElem C _).mp he
        have hne_e : v₁ ≠ v₂ := by
          have := (hC.2.2 i hi).ne
          rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [this, this.symm]
        have hv₁C : v₁ ∈ C := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.getElem_mem _
        have hv₂C : v₂ ∈ C := by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact List.getElem_mem _
        rcases hS₁_C v₁ hv₁ hv₁C with rfl | rfl <;> rcases hS₁_C v₂ hv₂ hv₂C with rfl | rfl
        exacts [hne_e rfl, hceP haP huP he, hceP huP haP he, hne_e rfl]
      have hbr : IsAdjustableBridge G C a u₀ (S₀ ∪ {w | w ∈ q'.support}) :=
        ⟨hR₁.deleteEdges_of_avoid havoid, haC, huN.1, hS₁_C⟩
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp haC
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp huN.1
      exact hG.2.1 (leBridge_adjustable_even_span hC hCeven hbr hia hiu rfl rfl
        (hspanP hia hiu haP huP))
  refine ⟨haux hcut B D hBD hCG1 hBsubB₁, ?_⟩
  have hdisjB : Disjoint (compVerts G {x, y} B) ({y, x} : Set V) :=
    Set.disjoint_right.mpr fun z hz hB ↦ hB.1 ((Set.pair_comm y x) ▸ hz)
  have hdisjD : Disjoint (compVerts G {x, y} D) ({y, x} : Set V) :=
    Set.disjoint_right.mpr fun z hz hD ↦ hD.1 ((Set.pair_comm y x) ▸ hz)
  obtain ⟨B', hBeq⟩ := exists_comp_eq_of_adj_closed (compVerts_nonempty G {x, y} B)
    (connected_induce_compVerts G {x, y} B).preconnected hdisjB
    fun u hu v huv ↦ (mem_compVerts_or_mem_of_adj hu huv).imp_right
      fun hxy ↦ (Set.pair_comm x y) ▸ hxy
  obtain ⟨D', hDeq⟩ := exists_comp_eq_of_adj_closed (compVerts_nonempty G {x, y} D)
    (connected_induce_compVerts G {x, y} D).preconnected hdisjD
    fun u hu v huv ↦ (mem_compVerts_or_mem_of_adj hu huv).imp_right
      fun hxy ↦ (Set.pair_comm x y) ▸ hxy
  have hBD' : B' ≠ D' := fun h ↦ by
    obtain ⟨b₀, hb₀⟩ := compVerts_nonempty G {x, y} B
    have hbD : b₀ ∈ compVerts G {x, y} D := hDeq ▸ h ▸ hBeq.symm ▸ hb₀
    exact Set.disjoint_left.mp (disjoint_compVerts_of_ne hBD) hb₀ hbD
  exact haux (IsGoodCut.symm.mp hcut) B' D' hBD'
    (fun v hv ↦ by
      rcases hCG1 v hv with hD | hxy
      · exact Or.inl (hDeq.symm ▸ hD)
      · exact Or.inr ((Set.pair_comm x y) ▸ hxy))
    (by rw [hBeq]; exact hBsubB₁)

end SubclaimTwoNeighbor

end Papers.arxiv_2312_09999

