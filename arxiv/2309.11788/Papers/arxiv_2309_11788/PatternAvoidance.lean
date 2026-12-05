module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.MvpOutcome
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2309_11788.Defs
public import Papers.arxiv_2309_11788.Subgraphs
public import Papers.arxiv_2309_11788.BipartiteShift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Acyclic Inversion Graphs, Pattern Avoidance, and Star-Graph Fibres

This module proves Theorem 2.7 and the Section 6 star-graph
corollaries of Selig and Zhu:
- `isAcyclic_inversionGraph_iff_avoids`: `G_π` is acyclic iff `π` avoids `321` and `3412`;
- `all_oneSubgraphs_valid_of_avoids` and `avoids_of_all_oneSubgraphs_valid`: all `1`-subgraphs of
  `G_π` are valid iff `π` avoids `321` and `3412`, equivalently iff `G_π` is acyclic;
- `card_mvpFibre_eq_prod_of_isAcyclic` and `card_mvpFibre_eq_prod_of_avoids`: the exact product
  formula `|mvpFibre π| = ∏ i, (1 + |leftInv π i|)` in the acyclic / pattern-avoiding case;
- `isAcyclic_inversionGraph_bipartPerm_one_left`, `isAcyclic_inversionGraph_bipartPerm_one_right`,
  `card_mvpFibre_bipartPerm_one_left`, and `card_mvpFibre_bipartPerm_one_right`: acyclicity and
  exact MVP fibre counts `2 ^ n` and `m + 1` for the star-graph permutations `bipartPerm 1 n` and
  `bipartPerm m 1`.

All proofs use only standard Lean axioms.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 2.2 and Section 6 (`bipart^{1,n}`, `bipart^{m,1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Acyclicity of inversion graphs vs `(321, 3412)`-avoidance -/

private theorem isChordless_of_girth_eq_length {V : Type*} {G : SimpleGraph V}
    {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hg : G.girth = c.length) : c.IsChordless := by
  classical
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro u' v' hu' hv' hadj
  by_contra hnotin
  have hne : u' ≠ v' := hadj.ne
  let c' := c.rotate u' hu'
  have hc' : c'.IsCycle := hc.rotate hu'
  have hc'_len : c'.length = c.length := SimpleGraph.Walk.length_rotate c u' hu'
  have hv'' : v' ∈ c'.support := (SimpleGraph.Walk.mem_support_rotate_iff c u' hu').mpr hv'
  have hnotin' : s(u', v') ∉ c'.edges := fun h ↦
    hnotin ((c.rotate_edges u' hu').perm.mem_iff.mp h)
  let p := c'.takeUntil v' hv''
  let q := c'.dropUntil v' hv''
  have hpq : p.append q = c' := SimpleGraph.Walk.take_spec c' hv''
  have hlen : p.length + q.length = c'.length := by
    rw [← SimpleGraph.Walk.length_append, hpq]
  have hp : p.IsPath := hc'.isPath_takeUntil hv''
  have hnotin_p : s(v', u') ∉ p.edges := by
    intro h
    rw [Sym2.eq_swap] at h
    exact hnotin' (SimpleGraph.Walk.edges_takeUntil_subset_edges _ _ h)
  have hq_ge : 2 ≤ q.length := by
    generalize hq : q = q0
    rw [hq] at hpq
    cases q0 with
    | nil => exact absurd rfl hne.symm
    | cons hadj_vu q' =>
      cases q' with
      | nil =>
        have hmem_q : s(v', u') ∈ (SimpleGraph.Walk.cons hadj_vu .nil).edges := by simp
        have hmem_c' : s(v', u') ∈ c'.edges := by
          rw [← hpq, SimpleGraph.Walk.edges_append]
          exact List.mem_append_right _ hmem_q
        rw [Sym2.eq_swap] at hmem_c'
        exact absurd hmem_c' hnotin'
      | cons _ _ => simp
  have hcyc : (SimpleGraph.Walk.cons hadj.symm p).IsCycle :=
    SimpleGraph.Path.cons_isCycle ⟨p, hp⟩ hadj.symm hnotin_p
  have hg_le := hcyc.girth_le_length
  rw [SimpleGraph.Walk.length_cons, hg] at hg_le
  omega

private theorem isAcyclic_of_avoids {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412) :
    (SimpleGraph.inversionGraph π).IsAcyclic := by
  by_contra hnot
  obtain ⟨a, c₀, hc₀, hg⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot
  have hchord₀ : c₀.IsChordless := isChordless_of_girth_eq_length hc₀ hg
  let suppFin : Finset (Fin n) := c₀.support.toFinset
  have hsupp_ne : suppFin.Nonempty := ⟨a, List.mem_toFinset.mpr c₀.start_mem_support⟩
  let v₁ : Fin n := suppFin.min' hsupp_ne
  have hv₁_mem : v₁ ∈ c₀.support := List.mem_toFinset.mp (Finset.min'_mem suppFin hsupp_ne)
  let c₁ := c₀.rotate v₁ hv₁_mem
  have hc₁ : c₁.IsCycle := hc₀.rotate hv₁_mem
  have hchord₁ : c₁.IsChordless := by
    rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
    intro u v hu hv hadj
    rw [SimpleGraph.Walk.mem_support_rotate_iff] at hu hv
    exact (c₀.rotate_edges v₁ hv₁_mem).perm.mem_iff.mpr (hchord₀.mem_edges hu hv hadj)
  have hmin₁ : ∀ w ∈ c₁.support, v₁ ≤ w := by
    intro w hw
    rw [SimpleGraph.Walk.mem_support_rotate_iff] at hw
    exact Finset.min'_le suppFin w (List.mem_toFinset.mpr hw)
  have hm3 : 3 ≤ c₁.length := hc₁.three_le_length
  rcases Nat.eq_or_lt_of_le hm3 with hm_eq | hm_gt
  · have hm_len : c₁.length = 3 := hm_eq.symm
    let x := c₁.getVert 1
    let y := c₁.getVert 2
    have h01 : v₁ ≠ x := by
      simpa [SimpleGraph.Walk.getVert_zero, x] using
        hc₁.getVert_injOn'.ne (x := 0) (y := 1) (by simp) (by simp [hm_len]) (by decide)
    have h02 : v₁ ≠ y := by
      simpa [SimpleGraph.Walk.getVert_zero, y] using
        hc₁.getVert_injOn'.ne (x := 0) (y := 2) (by simp) (by simp [hm_len]) (by decide)
    have h12 : x ≠ y := by
      simpa [x, y] using
        hc₁.getVert_injOn'.ne (x := 1) (y := 2) (by simp [hm_len]) (by simp [hm_len]) (by decide)
    have hvx_lt : v₁ < x := lt_of_le_of_ne (hmin₁ x (c₁.getVert_mem_support 1)) h01
    have hvy_lt : v₁ < y := lt_of_le_of_ne (hmin₁ y (c₁.getVert_mem_support 2)) h02
    have hadj_vx : (SimpleGraph.inversionGraph π).Adj v₁ x := by
      simpa [SimpleGraph.Walk.getVert_zero, x] using c₁.adj_getVert_succ (i := 0) (by omega)
    have hadj_xy : (SimpleGraph.inversionGraph π).Adj x y := by
      simpa [x, y] using c₁.adj_getVert_succ (i := 1) (by omega)
    have hadj_yv : (SimpleGraph.inversionGraph π).Adj y v₁ := by
      have h2 := c₁.adj_getVert_succ (i := 2) (by omega)
      have h3 : c₁.getVert 3 = v₁ := by rw [← hm_len, SimpleGraph.Walk.getVert_length]
      simpa [y, h3] using h2
    have hpvx : π x < π v₁ :=
      (mem_invSet.mp ((inversionGraph_adj_iff_of_lt π hvx_lt).mp hadj_vx)).2
    have hpvy : π y < π v₁ :=
      (mem_invSet.mp ((inversionGraph_adj_iff_of_lt π hvy_lt).mp hadj_yv.symm)).2
    rw [Equiv.Perm.avoidsPattern_perm321_iff] at h321
    rcases lt_or_gt_of_ne h12 with hxy | hyx
    · have hpxy : π y < π x :=
        (mem_invSet.mp ((inversionGraph_adj_iff_of_lt π hxy).mp hadj_xy)).2
      exact h321 v₁ x y hvx_lt hxy ⟨hpxy, hpvx⟩
    · have hpyx : π x < π y :=
        (mem_invSet.mp ((inversionGraph_adj_iff_of_lt π hyx).mp hadj_xy.symm)).2
      exact h321 v₁ y x hvy_lt hyx ⟨hpyx, hpvy⟩
  · have hm4 : 4 ≤ c₁.length := hm_gt
    have hne_1_last : c₁.getVert 1 ≠ c₁.getVert (c₁.length - 1) :=
      hc₁.getVert_injOn'.ne (x := 1) (y := c₁.length - 1) (by simp; omega) (by simp) (by omega)
    have hsplit : ∃ c : (SimpleGraph.inversionGraph π).Walk v₁ v₁,
        c.IsCycle ∧ c.IsChordless ∧ (∀ w ∈ c.support, v₁ ≤ w) ∧
          4 ≤ c.length ∧ c.getVert 1 < c.getVert (c.length - 1) := by
      rcases lt_or_gt_of_ne hne_1_last with hlt | hgt
      · exact ⟨c₁, hc₁, hchord₁, hmin₁, hm4, hlt⟩
      · refine ⟨c₁.reverse, hc₁.reverse, ?_, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
          intro u v hu hv hadj
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu hv
          exact SimpleGraph.Walk.edges_reverse _ ▸
            List.mem_reverse.mpr (hchord₁.mem_edges hu hv hadj)
        · intro w hw
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
          exact hmin₁ w hw
        · simpa using hm4
        · rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.getVert_reverse _ 1,
            SimpleGraph.Walk.getVert_reverse _ (c₁.length - 1)]
          have : c₁.length - (c₁.length - 1) = 1 := by omega
          simpa [this] using hgt
    obtain ⟨c, hc, hchord, hmin, hm, h1_last⟩ := hsplit
    set v₀ := c.getVert 1
    set u₀ := c.getVert 2
    set v₂ := c.getVert (c.length - 1)
    have hv₁₀ : v₁ ≠ v₀ := by
      simpa [SimpleGraph.Walk.getVert_zero, v₀] using
        hc.getVert_injOn'.ne (x := 0) (y := 1) (by simp) (by simp; omega) (by decide)
    have hv₁u : v₁ ≠ u₀ := by
      simpa [SimpleGraph.Walk.getVert_zero, u₀] using
        hc.getVert_injOn'.ne (x := 0) (y := 2) (by simp) (by simp; omega) (by decide)
    have hv₁₂ : v₁ ≠ v₂ := by
      simpa [SimpleGraph.Walk.getVert_zero, v₂] using
        hc.getVert_injOn'.ne (x := 0) (y := c.length - 1) (by simp) (by simp) (by omega)
    have huv₀ : v₀ ≠ u₀ := by
      simpa [v₀, u₀] using
        hc.getVert_injOn'.ne (x := 1) (y := 2) (by simp; omega) (by simp; omega) (by decide)
    have huv₂ : u₀ ≠ v₂ := by
      simpa [u₀, v₂] using
        hc.getVert_injOn'.ne (x := 2) (y := c.length - 1) (by simp; omega) (by simp) (by omega)
    have hv₁₀_lt : v₁ < v₀ := lt_of_le_of_ne (hmin v₀ (c.getVert_mem_support 1)) hv₁₀
    have hv₁u_lt : v₁ < u₀ := lt_of_le_of_ne (hmin u₀ (c.getVert_mem_support 2)) hv₁u
    have hv₁₂_lt : v₁ < v₂ :=
      lt_of_le_of_ne (hmin v₂ (c.getVert_mem_support (c.length - 1))) hv₁₂
    have hadj_10 : (SimpleGraph.inversionGraph π).Adj v₁ v₀ := by
      simpa [SimpleGraph.Walk.getVert_zero, v₀] using c.adj_getVert_succ (i := 0) (by omega)
    have hadj_0u : (SimpleGraph.inversionGraph π).Adj v₀ u₀ := by
      simpa [v₀, u₀] using c.adj_getVert_succ (i := 1) (by omega)
    have hadj_21 : (SimpleGraph.inversionGraph π).Adj v₂ v₁ := by
      have h := c.adj_getVert_succ (i := c.length - 1) (by omega)
      have hlen : c.length - 1 + 1 = c.length := by omega
      rw [hlen, SimpleGraph.Walk.getVert_length] at h
      exact h
    have hpv₀₁ : π v₀ < π v₁ :=
      (mem_invSet.mp ((inversionGraph_adj_iff_of_lt π hv₁₀_lt).mp hadj_10)).2
    have hpv₂₁ : π v₂ < π v₁ :=
      (mem_invSet.mp ((inversionGraph_adj_iff_of_lt π hv₁₂_lt).mp hadj_21.symm)).2
    have hnotin_1u : s(v₁, u₀) ∉ c.edges := by
      intro hmem
      have hor := hc.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hmem
      rcases hor with h | h
      · exact huv₀ h.symm
      · exact huv₂ h
    have hnadj_1u : ¬ (SimpleGraph.inversionGraph π).Adj v₁ u₀ := fun h ↦
      hnotin_1u (hchord.mem_edges c.start_mem_support (c.getVert_mem_support 2) h)
    have hp₁u : π v₁ < π u₀ := by
      rw [inversionGraph_adj_iff_of_lt π hv₁u_lt, mem_invSet] at hnadj_1u
      have hle : π v₁ ≤ π u₀ := by
        by_contra hlt
        exact hnadj_1u ⟨hv₁u_lt, lt_of_not_ge hlt⟩
      exact lt_of_le_of_ne hle fun h ↦ hv₁u (π.injective h)
    have hnotin_02 : s(v₀, v₂) ∉ c.edges := by
      intro hmem
      rw [← c.cons_tail_eq hc.not_nil, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · have : v₁ = v₀ ∨ v₁ = v₂ := by
          have := Sym2.eq_iff.mp hhead.symm
          rcases this with ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr h
        rcases this with h | h
        · exact hv₁₀ h
        · exact hv₁₂ h
      · have hne_tail : c.tail.snd = u₀ := by
          have hsnd : ∀ {a b : Fin n} (p : (SimpleGraph.inversionGraph π).Walk a b),
              p.snd = p.getVert 1 := by
            intro a b p
            cases p <;> rfl
          rw [hsnd, SimpleGraph.Walk.getVert_tail]
        have heq := hc.isPath_tail.eq_snd_of_mem_edges htail
        rw [hne_tail] at heq
        exact huv₂ heq.symm
    have hnadj_02 : ¬ (SimpleGraph.inversionGraph π).Adj v₀ v₂ := fun h ↦
      hnotin_02 (hchord.mem_edges (c.getVert_mem_support 1)
        (c.getVert_mem_support (c.length - 1)) h)
    have hp₀₂ : π v₀ < π v₂ := by
      rw [inversionGraph_adj_iff_of_lt π h1_last, mem_invSet] at hnadj_02
      have hle : π v₀ ≤ π v₂ := by
        by_contra hlt
        exact hnadj_02 ⟨h1_last, lt_of_not_ge hlt⟩
      exact lt_of_le_of_ne hle fun h ↦ h1_last.ne (π.injective h)
    have hpu₀ : π v₀ < π u₀ := lt_trans hp₀₂ (lt_trans hpv₂₁ hp₁u)
    have hu₀₀ : u₀ < v₀ := by
      rw [SimpleGraph.inversionGraph_adj] at hadj_0u
      rcases hadj_0u with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd (lt_trans h hpu₀) (lt_irrefl _)
      · exact h
    rw [Equiv.Perm.avoidsPattern_perm3412_iff] at h3412
    exact h3412 v₁ u₀ v₀ v₂ hv₁u_lt hu₀₀ h1_last ⟨hp₀₂, hpv₂₁, hp₁u⟩

/-- **Acyclic inversion graph characterization** (Theorem 2.7):
the inversion graph `G_π` is acyclic iff `π` avoids both `321` and `3412`. -/
theorem isAcyclic_inversionGraph_iff_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (SimpleGraph.inversionGraph π).IsAcyclic ↔
      π.AvoidsPattern PatternPerm.perm321 ∧ π.AvoidsPattern PatternPerm.perm3412 := by
  constructor
  · intro hacyc
    rw [Equiv.Perm.avoidsPattern_perm321_iff, Equiv.Perm.avoidsPattern_perm3412_iff]
    refine ⟨?_, ?_⟩
    · intro i j k hij hjk ⟨hkj, hji⟩
      have hadj_ij : (SimpleGraph.inversionGraph π).Adj i j :=
        (SimpleGraph.inversionGraph_adj π i j).mpr (Or.inl ⟨hij, hji⟩)
      have hadj_jk : (SimpleGraph.inversionGraph π).Adj j k :=
        (SimpleGraph.inversionGraph_adj π j k).mpr (Or.inl ⟨hjk, hkj⟩)
      have hadj_ki : (SimpleGraph.inversionGraph π).Adj k i :=
        (SimpleGraph.inversionGraph_adj π k i).mpr (Or.inr ⟨lt_trans hij hjk, lt_trans hkj hji⟩)
      let c : (SimpleGraph.inversionGraph π).Walk i i :=
        .cons hadj_ij (.cons hadj_jk (.cons hadj_ki .nil))
      have hpath : c.tail.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have h1 : j ≠ k := ne_of_lt hjk
        have h2 : j ≠ i := ne_of_gt hij
        have h3 : k ≠ i := ne_of_gt (lt_trans hij hjk)
        simp [c, h1, h2, h3]
      exact hacyc c
        (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, by simp [c]⟩)
    · intro i j k l hij hjk hkl ⟨hkl', hli, hij'⟩
      have hadj_ik : (SimpleGraph.inversionGraph π).Adj i k :=
        (SimpleGraph.inversionGraph_adj π i k).mpr (Or.inl ⟨lt_trans hij hjk, lt_trans hkl' hli⟩)
      have hadj_kj : (SimpleGraph.inversionGraph π).Adj k j :=
        (SimpleGraph.inversionGraph_adj π k j).mpr
          (Or.inr ⟨hjk, lt_trans hkl' (lt_trans hli hij')⟩)
      have hadj_jl : (SimpleGraph.inversionGraph π).Adj j l :=
        (SimpleGraph.inversionGraph_adj π j l).mpr (Or.inl ⟨lt_trans hjk hkl, lt_trans hli hij'⟩)
      have hadj_li : (SimpleGraph.inversionGraph π).Adj l i :=
        (SimpleGraph.inversionGraph_adj π l i).mpr (Or.inr ⟨lt_trans hij (lt_trans hjk hkl), hli⟩)
      let c : (SimpleGraph.inversionGraph π).Walk i i :=
        .cons hadj_ik (.cons hadj_kj (.cons hadj_jl (.cons hadj_li .nil)))
      have hpath : c.tail.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hkj : k ≠ j := ne_of_gt hjk
        have hkl_ne : k ≠ l := ne_of_lt hkl
        have hki : k ≠ i := ne_of_gt (lt_trans hij hjk)
        have hjl_ne : j ≠ l := ne_of_lt (lt_trans hjk hkl)
        have hji : j ≠ i := ne_of_gt hij
        have hli_ne : l ≠ i := ne_of_gt (lt_trans hij (lt_trans hjk hkl))
        simp [c, hkj, hkl_ne, hki, hjl_ne, hji, hli_ne]
      exact hacyc c
        (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, by simp [c]⟩)
  · rintro ⟨h321, h3412⟩
    exact isAcyclic_of_avoids h321 h3412

/-! ### All `1`-subgraphs valid from `(321, 3412)`-avoidance -/

private theorem strictMono_prefix_of_avoids321 {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h321 : π.AvoidsPattern PatternPerm.perm321) {i j : Fin (n + 1)} (hij : i < j)
    (hj : j < π.symm 0) :
    π i < π j := by
  rw [Equiv.Perm.avoidsPattern_perm321_iff] at h321
  by_contra hle
  have hji : π j < π i := lt_of_le_of_ne (le_of_not_gt hle) fun h ↦ hij.ne (π.injective h).symm
  have h0 : π (π.symm 0) < π j := by
    rw [π.apply_symm_apply]
    exact Fin.pos_of_ne_zero fun h ↦ hj.ne (π.injective (h.trans (π.apply_symm_apply 0).symm))
  exact h321 i j (π.symm 0) hij hj ⟨h0, hji⟩

private theorem not_mem_of_snd_lt {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h321 : π.AvoidsPattern PatternPerm.perm321) {S : Finset (Fin (n + 1) × Fin (n + 1))}
    (hS : IsOneSubgraph π S) {u v : Fin (n + 1)} (hv : v < π.symm 0) :
    (u, v) ∉ S := by
  intro huv
  have hlt := hS.lt_of_mem huv
  have hgt := hS.gt_of_mem huv
  exact absurd (strictMono_prefix_of_avoids321 h321 hlt hv) (not_lt_of_gt hgt)

private theorem not_mem_of_fst_eq_symm0 {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    {S : Finset (Fin (n + 1) × Fin (n + 1))} (hS : IsOneSubgraph π S) (v : Fin (n + 1)) :
    (π.symm 0, v) ∉ S := by
  intro hv
  have hgt := hS.gt_of_mem hv
  rw [π.apply_symm_apply] at hgt
  exact Fin.not_lt_zero _ hgt

private theorem mvpParkPrefix_gap {n : ℕ} {p : Fin n → Fin n} :
    ∀ {k : ℕ} {hk : k ≤ n} {spots : Fin n → Option (Fin n)},
      Combinatorics.mvpParkPrefix p k hk = some spots →
      ∀ {u t c : Fin n}, spots u = none → u < t → spots t = some c → u < p c
  | 0, _, _, h, u, t, c, _, _, ht => by
    rw [Combinatorics.mvpParkPrefix_zero, Option.some.injEq] at h
    subst h
    cases ht
  | k + 1, hk, spots', h, u, t, c, hu, hut, ht => by
    rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at h
    obtain ⟨prev, hprev, hstep⟩ := h
    have hprev_u : prev u = none := by
      by_contra hne
      exact mvpParkPrefix_step_ne_none hstep hne hu
    rw [mvpParkStep_eq_some_iff] at hstep
    rcases hstep with ⟨_, rfl⟩ | ⟨bumped, s₀, hsp, hlt_s₀, _, hbet, rfl⟩
    · by_cases htp : t = p ⟨k, hk⟩
      · subst htp
        rw [Function.update_self, Option.some.injEq] at ht
        rcases ht with rfl
        exact hut
      · rw [Function.update_of_ne htp] at ht
        exact mvpParkPrefix_gap hprev hprev_u hut ht
    · have hu_ne_s₀ : u ≠ s₀ := fun h' ↦ by simp [h'] at hu
      have hu_ne_p : u ≠ p ⟨k, hk⟩ := fun h' ↦ by
        rw [h', Function.update_of_ne (ne_of_lt hlt_s₀), Function.update_self] at hu
        cases hu
      by_cases hts : t = s₀
      · subst hts
        rw [Function.update_self, Option.some.injEq] at ht
        rcases ht with rfl
        have hu_lt_p : u < p ⟨k, hk⟩ := by
          by_contra hge
          have hpu : p ⟨k, hk⟩ < u := lt_of_le_of_ne (le_of_not_gt hge) hu_ne_p.symm
          exact hbet u hpu hut hprev_u
        exact mvpParkPrefix_gap hprev hprev_u hu_lt_p hsp
      · rw [Function.update_of_ne hts] at ht
        by_cases htp : t = p ⟨k, hk⟩
        · subst htp
          rw [Function.update_self, Option.some.injEq] at ht
          rcases ht with rfl
          exact hut
        · rw [Function.update_of_ne htp] at ht
          exact mvpParkPrefix_gap hprev hprev_u hut ht

private def deleteZeroPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  let s₀ := π.symm 0
  let eDom : Fin n ≃ { x : Fin (n + 1) // x ≠ s₀ } := finSuccAboveEquiv s₀
  let eCod : Fin n ≃ { y : Fin (n + 1) // y ≠ 0 } := finSuccAboveEquiv 0
  let eπ : { x : Fin (n + 1) // x ≠ s₀ } ≃ { y : Fin (n + 1) // y ≠ 0 } :=
    { toFun := fun x ↦ ⟨π x.1, fun h ↦ x.2 (π.injective (h.trans (π.apply_symm_apply 0).symm))⟩
      invFun := fun y ↦ ⟨π.symm y.1, fun h ↦ y.2 (π.symm.injective h)⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.1) }
  (eDom.trans eπ).trans eCod.symm

private theorem deleteZeroPerm_succ {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (deleteZeroPerm π j).succ = π ((π.symm 0).succAbove j) := by
  have h1 := congrArg Subtype.val
    ((finSuccAboveEquiv (0 : Fin (n + 1))).apply_symm_apply
      ⟨π ((π.symm 0).succAbove j), fun h ↦ (π.symm 0).succAbove_ne j
        (π.injective (h.trans (π.apply_symm_apply 0).symm))⟩)
  change (0 : Fin (n + 1)).succAbove (deleteZeroPerm π j) = π ((π.symm 0).succAbove j) at h1
  simpa [Fin.succAbove_zero] using h1

private theorem avoids_perm321_deleteZeroPerm {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h321 : π.AvoidsPattern PatternPerm.perm321) :
    (deleteZeroPerm π).AvoidsPattern PatternPerm.perm321 := by
  rw [Equiv.Perm.avoidsPattern_perm321_iff] at h321 ⊢
  intro i j k hij hjk ⟨hkj, hji⟩
  have hs := Fin.strictMono_succAbove (π.symm 0)
  refine h321 ((π.symm 0).succAbove i) ((π.symm 0).succAbove j) ((π.symm 0).succAbove k)
    (hs hij) (hs hjk) ⟨?_, ?_⟩
  · simpa [← deleteZeroPerm_succ] using Fin.succ_lt_succ_iff.mpr hkj
  · simpa [← deleteZeroPerm_succ] using Fin.succ_lt_succ_iff.mpr hji

private theorem avoids_perm3412_deleteZeroPerm {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h3412 : π.AvoidsPattern PatternPerm.perm3412) :
    (deleteZeroPerm π).AvoidsPattern PatternPerm.perm3412 := by
  rw [Equiv.Perm.avoidsPattern_perm3412_iff] at h3412 ⊢
  intro i j k l hij hjk hkl ⟨hkl', hli, hij'⟩
  have hs := Fin.strictMono_succAbove (π.symm 0)
  refine h3412 ((π.symm 0).succAbove i) ((π.symm 0).succAbove j)
    ((π.symm 0).succAbove k) ((π.symm 0).succAbove l) (hs hij) (hs hjk) (hs hkl) ⟨?_, ?_, ?_⟩
  · simpa [← deleteZeroPerm_succ] using Fin.succ_lt_succ_iff.mpr hkl'
  · simpa [← deleteZeroPerm_succ] using Fin.succ_lt_succ_iff.mpr hli
  · simpa [← deleteZeroPerm_succ] using Fin.succ_lt_succ_iff.mpr hij'

private def liftSpot {n : ℕ} (s₀ : Fin (n + 1)) (v0 : Option (Fin (n + 1)))
    (spots' : Fin n → Option (Fin n)) : Fin (n + 1) → Option (Fin (n + 1)) :=
  s₀.insertNth v0 fun s ↦ (spots' s).map Fin.succ

private theorem liftSpot_same {n : ℕ} (s₀ : Fin (n + 1)) (v0 : Option (Fin (n + 1)))
    (spots' : Fin n → Option (Fin n)) :
    liftSpot s₀ v0 spots' s₀ = v0 := by
  simp [liftSpot]

private theorem liftSpot_succAbove {n : ℕ} (s₀ : Fin (n + 1)) (v0 : Option (Fin (n + 1)))
    (spots' : Fin n → Option (Fin n)) (s : Fin n) :
    liftSpot s₀ v0 spots' (s₀.succAbove s) = (spots' s).map Fin.succ := by
  simp [liftSpot]

private theorem update_liftSpot_succAbove {n : ℕ} (s₀ : Fin (n + 1)) (v0 : Option (Fin (n + 1)))
    (spots' : Fin n → Option (Fin n)) (s car : Fin n) :
    Function.update (liftSpot s₀ v0 spots') (s₀.succAbove s) (some car.succ) =
      liftSpot s₀ v0 (Function.update spots' s (some car)) := by
  funext t
  refine Fin.succAboveCases s₀ ?_ (fun u ↦ ?_) t
  · rw [Function.update_of_ne (s₀.succAbove_ne s).symm, liftSpot_same, liftSpot_same]
  · by_cases hus : u = s
    · subst hus
      simp [liftSpot_succAbove]
    · have hne : s₀.succAbove u ≠ s₀.succAbove s := Fin.succAbove_right_injective.ne hus
      rw [Function.update_of_ne hne, liftSpot_succAbove, liftSpot_succAbove,
        Function.update_of_ne hus]

private theorem firstFreeSpotFrom_liftSpot {n : ℕ} (s₀ : Fin (n + 1))
    (spots' : Fin n → Option (Fin n)) (pref : Fin n) :
    Combinatorics.firstFreeSpotFrom (liftSpot s₀ (some 0) spots') (s₀.succAbove pref) =
      (Combinatorics.firstFreeSpotFrom spots' pref).map s₀.succAbove := by
  cases hff : Combinatorics.firstFreeSpotFrom spots' pref with
  | none =>
    rw [Combinatorics.firstFreeSpotFrom_eq_none_iff] at hff
    rw [Option.map_none, Combinatorics.firstFreeSpotFrom_eq_none_iff]
    intro t ht
    refine Fin.succAboveCases s₀ ?_ (fun u hsu ↦ ?_) t ht
    · rw [liftSpot_same]
      simp
    · rw [liftSpot_succAbove]
      intro hmap
      exact hff u (Fin.succAbove_le_succAbove_iff.mp hsu) (Option.map_eq_none_iff.mp hmap)
  | some s =>
    rw [Combinatorics.firstFreeSpotFrom_eq_some_iff] at hff
    obtain ⟨hps, hsnone, hmin⟩ := hff
    rw [Option.map_some, Combinatorics.firstFreeSpotFrom_eq_some_iff]
    refine ⟨Fin.succAbove_le_succAbove_iff.mpr hps, ?_, fun t hpt hts ↦ ?_⟩
    · rw [liftSpot_succAbove, hsnone, Option.map_none]
    · refine Fin.succAboveCases s₀ ?_ (fun u hpu hus ↦ ?_) t hpt hts
      · rw [liftSpot_same]
        simp
      · rw [liftSpot_succAbove]
        intro hmap
        exact hmin u (Fin.succAbove_le_succAbove_iff.mp hpu)
          (Fin.succAbove_lt_succAbove_iff.mp hus) (Option.map_eq_none_iff.mp hmap)

private theorem mvpParkStep_liftSpot {n : ℕ} (s₀ : Fin (n + 1))
    (spots' : Fin n → Option (Fin n)) (car pref : Fin n) :
    Combinatorics.mvpParkStep (liftSpot s₀ (some 0) spots') car.succ (s₀.succAbove pref) =
      (Combinatorics.mvpParkStep spots' car pref).map (liftSpot s₀ (some 0)) := by
  rw [Combinatorics.mvpParkStep_def, Combinatorics.mvpParkStep_def, liftSpot_succAbove]
  cases hsp : spots' pref with
  | none => simp [update_liftSpot_succAbove]
  | some bumped =>
    simp only [Option.map_some, update_liftSpot_succAbove, firstFreeSpotFrom_liftSpot,
      Option.map_map]
    exact Option.map_congr fun u _ ↦
      update_liftSpot_succAbove s₀ (some 0) (Function.update spots' pref (some car)) u bumped

private theorem caseA_valid {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (ih : ∀ (π' : Equiv.Perm (Fin n)),
      π'.AvoidsPattern PatternPerm.perm321 →
      π'.AvoidsPattern PatternPerm.perm3412 →
      ∀ S' ∈ oneSubgraphs π', IsValidOneSubgraph π' S')
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412)
    {S : Finset (Fin (n + 1) × Fin (n + 1))} (hS : IsOneSubgraph π S)
    (hno_in : ∀ u : Fin (n + 1), (u, π.symm 0) ∉ S) :
    IsValidOneSubgraph π S := by
  let s₀ := π.symm 0
  let π' := deleteZeroPerm π
  let S' : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun e : Fin n × Fin n ↦ (s₀.succAbove e.1, s₀.succAbove e.2) ∈ S
  have hS' : IsOneSubgraph π' S' := by
    rw [isOneSubgraph_iff]
    refine ⟨fun e he ↦ ?_, fun i' ↦ ?_⟩
    · have heS : (s₀.succAbove e.1, s₀.succAbove e.2) ∈ S := (Finset.mem_filter.mp he).2
      rw [mem_invSet]
      refine ⟨Fin.succAbove_lt_succAbove_iff.mp (hS.lt_of_mem heS), ?_⟩
      have hgt := hS.gt_of_mem heS
      rw [← deleteZeroPerm_succ π e.2, ← deleteZeroPerm_succ π e.1] at hgt
      exact Fin.succ_lt_succ_iff.mp hgt
    · have himg : (S'.filter fun e ↦ e.2 = i').image
          (fun e ↦ (s₀.succAbove e.1, s₀.succAbove e.2)) ⊆
          S.filter fun e ↦ e.2 = s₀.succAbove i' := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        rcases Finset.mem_filter.mp he₀ with ⟨he₀S', he₀2⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₀S').2, congrArg s₀.succAbove he₀2⟩
      have hinj : Function.Injective (fun e : Fin n × Fin n ↦
          (s₀.succAbove e.1, s₀.succAbove e.2)) :=
        fun _ _ h ↦ Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst h))
          (Fin.succAbove_right_injective (congrArg Prod.snd h))
      calc (S'.filter fun e ↦ e.2 = i').card
          = ((S'.filter fun e ↦ e.2 = i').image
              (fun e ↦ (s₀.succAbove e.1, s₀.succAbove e.2))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (S.filter fun e ↦ e.2 = s₀.succAbove i').card := Finset.card_le_card himg
        _ ≤ 1 := (isOneSubgraph_iff.mp hS).2 (s₀.succAbove i')
  have hval' : IsValidOneSubgraph π' S' :=
    ih π' (avoids_perm321_deleteZeroPerm h321) (avoids_perm3412_deleteZeroPerm h3412)
      S' (mem_oneSubgraphs.mpr hS')
  let p := subToPF π S
  let p' := subToPF π' S'
  have hp0 : p 0 = s₀ := by
    have h0 : (0 : Fin (n + 1)) = π s₀ := (π.apply_symm_apply 0).symm
    rw [h0]
    exact subToPF_apply_of_not_mem hno_in
  have hpsucc : ∀ c' : Fin n, p c'.succ = s₀.succAbove (p' c') := by
    intro c'
    let j := π'.symm c'
    have hc' : c' = π' j := (π'.apply_symm_apply c').symm
    have hcs : c'.succ = π (s₀.succAbove j) := by
      rw [hc', deleteZeroPerm_succ]
    rw [hcs, hc']
    dsimp only [p, p']
    by_cases hex : ∃ u' : Fin n, (u', j) ∈ S'
    · obtain ⟨u', hu'⟩ := hex
      have hu'S : (s₀.succAbove u', s₀.succAbove j) ∈ S := (Finset.mem_filter.mp hu').2
      rw [subToPF_apply_of_mem hS hu'S, subToPF_apply_of_mem hS' hu']
    · push Not at hex
      have hnone : ∀ u : Fin (n + 1), (u, s₀.succAbove j) ∉ S := by
        intro u huS
        have hne : u ≠ s₀ := by
          intro h
          subst h
          exact not_mem_of_fst_eq_symm0 hS (s₀.succAbove j) huS
        obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hne
        exact hex u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩)
      rw [subToPF_apply_of_not_mem hnone, subToPF_apply_of_not_mem hex]
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      Combinatorics.mvpParkPrefix p (k + 1) (Nat.succ_le_succ hk) =
        (Combinatorics.mvpParkPrefix p' k hk).map (liftSpot s₀ (some 0)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Combinatorics.mvpParkPrefix_succ, Combinatorics.mvpParkPrefix_zero,
        Combinatorics.mvpParkPrefix_zero, Option.bind_some, Option.map_some,
        Combinatorics.mvpParkStep_def]
      dsimp only
      rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl, hp0]
      congr 1
      funext t
      refine Fin.succAboveCases s₀ ?_ (fun u ↦ ?_) t
      · simp [liftSpot_same]
      · simp [liftSpot_succAbove]
    | succ k ihk =>
      intro hk
      rw [Combinatorics.mvpParkPrefix_succ, ihk (Nat.le_of_succ_le hk),
        Combinatorics.mvpParkPrefix_succ]
      rcases Combinatorics.mvpParkPrefix p' k (Nat.le_of_succ_le hk) with _ | spots'
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        have hcar : (⟨k + 1, Nat.succ_le_succ hk⟩ : Fin (n + 1)) =
            (⟨k, hk⟩ : Fin n).succ := rfl
        rw [hcar, hpsucc ⟨k, hk⟩]
        exact mvpParkStep_liftSpot s₀ spots' ⟨k, hk⟩ (p' ⟨k, hk⟩)
  rw [isValidOneSubgraph_iff]
  refine ⟨hS, ?_⟩
  rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, Combinatorics.mvpParkProcess_def]
  have hproc' : Combinatorics.mvpParkPrefix p' n le_rfl = some fun t ↦ some (π' t) := by
    rw [← Combinatorics.mvpParkProcess_def]
    exact Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess.mp hval'.mvpOutcome?
  rw [hpref n le_rfl, hproc', Option.map_some, Option.some.injEq]
  funext s
  refine Fin.succAboveCases s₀ ?_ (fun u ↦ ?_) s
  · rw [liftSpot_same, π.apply_symm_apply 0]
  · rw [liftSpot_succAbove, Option.map_some, deleteZeroPerm_succ]

private theorem caseB_pref_lt_iff_symm_lt {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412)
    {S : Finset (Fin (n + 1) × Fin (n + 1))} (hS : IsOneSubgraph π S)
    {x : Fin (n + 1)} (hx : x < π.symm 0) {c : Fin (n + 1)} (hc : c ≠ 0) :
    subToPF π S c < x ↔ π.symm c < x ∧ subToPF π S c = π.symm c := by
  let v := π.symm c
  have hvc : c = π v := (π.apply_symm_apply c).symm
  have hvs₀ : v ≠ π.symm 0 := fun h ↦ hc (hvc.trans (congrArg π h) |>.trans (π.apply_symm_apply 0))
  constructor
  · intro hpx
    by_contra hnot
    have hxv : x ≤ v := by
      by_contra hvx
      have hvx' : v < x := lt_of_not_ge hvx
      have hnone : ∀ u : Fin (n + 1), (u, v) ∉ S :=
        fun u ↦ not_mem_of_snd_lt h321 hS (lt_trans hvx' hx)
      have hpv : subToPF π S c = v := hvc ▸ subToPF_apply_of_not_mem hnone
      exact hnot ⟨hvx', hpv⟩
    have hlt_v : subToPF π S c < v := lt_of_lt_of_le hpx hxv
    have hmem : (subToPF π S c, v) ∈ S := by
      rw [← subToPF_apply_eq_iff hS hlt_v, ← hvc]
    rcases lt_or_gt_of_ne hvs₀ with hlt₀ | hgt₀
    · exact not_mem_of_snd_lt h321 hS hlt₀ hmem
    · have h0v : π (π.symm 0) < π v := by
        rw [π.apply_symm_apply]
        exact Fin.pos_of_ne_zero (hvc ▸ hc)
      have hvp : π v < π (subToPF π S c) := hS.gt_of_mem hmem
      have hpx' : π (subToPF π S c) < π x :=
        strictMono_prefix_of_avoids321 h321 hpx hx
      rw [Equiv.Perm.avoidsPattern_perm3412_iff] at h3412
      exact h3412 (subToPF π S c) x (π.symm 0) v hpx hx hgt₀ ⟨h0v, hvp, hpx'⟩
  · rintro ⟨hvx, hpv⟩
    rwa [hpv]

private theorem caseB_pigeonhole {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412)
    {S₁ : Finset (Fin (n + 1) × Fin (n + 1))} (hS₁ : IsOneSubgraph π S₁)
    {x : Fin (n + 1)} (hx : x < π.symm 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n + 1)
    {spots' : Fin (n + 1) → Option (Fin (n + 1))}
    (hprev' : Combinatorics.mvpParkPrefix (subToPF π S₁) k (Nat.le_of_succ_le hk) = some spots')
    (hs'_0 : spots' (π.symm 0) = some 0)
    (P : Fin (n + 1) → Prop)
    (hP_upper : ∀ t, P t → t < x)
    (hP_occ : ∀ t, P t → spots' t ≠ none)
    (hP_car : P (subToPF π S₁ ⟨k, hk⟩))
    (hP_gap : ∀ t c, P t → spots' t = some c → P (subToPF π S₁ c)) :
    False := by
  classical
  let p' := subToPF π S₁
  let car : Fin (n + 1) := ⟨k, hk⟩
  let I : Finset (Fin (n + 1)) := Finset.univ.filter P
  let J : Finset (Fin (n + 1)) := Finset.univ.filter fun c ↦ P (π.symm c)
  have hJ_eq : J = I.image π := by
    ext c
    simp only [J, I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      exact ⟨π.symm c, hc, π.apply_symm_apply c⟩
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
  have hJ_card : J.card = I.card := by
    rw [hJ_eq, Finset.card_image_of_injective I π.injective]
  let f : Fin (n + 1) → Fin (n + 1) := fun t ↦ (spots' t).getD 0
  have hf_spec : ∀ t ∈ I, spots' t = some (f t) := by
    intro t ht
    have hne := hP_occ t (Finset.mem_filter.mp ht).2
    cases hsp : spots' t with
    | none => exact absurd hsp hne
    | some c => simp [f, hsp]
  have hf_inj : Set.InjOn f I := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hs₁ := hf_spec t₁ ht₁
    have hs₂ := hf_spec t₂ ht₂
    have hlt := car_lt_of_mvpParkPrefix hprev' hs₁
    obtain ⟨s, _, huniq⟩ := existsUnique_spot_of_mvpParkPrefix hprev' hlt
    exact (huniq t₁ hs₁).trans (huniq t₂ (heq ▸ hs₂)).symm
  have hf_sub : I.image f ⊆ J := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
    have hPt := (Finset.mem_filter.mp ht).2
    have hst := hf_spec t ht
    have hne0 : f t ≠ 0 := by
      intro h0
      rw [h0] at hst
      obtain ⟨s, _, huniq⟩ := existsUnique_spot_of_mvpParkPrefix hprev' (c := 0) hk1
      have hts₀ : t = π.symm 0 := (huniq t hst).trans (huniq (π.symm 0) hs'_0).symm
      exact (lt_trans (hP_upper t hPt) hx).ne hts₀
    have hPp : P (p' (f t)) := hP_gap t (f t) hPt hst
    have hlt_x : p' (f t) < x := hP_upper _ hPp
    have hsymm := (caseB_pref_lt_iff_symm_lt h321 h3412 hS₁ hx hne0).mp hlt_x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm.2 ▸ hPp⟩
  have hcar_ne0 : car ≠ 0 := Fin.ne_of_gt hk1
  have hcar_mem : car ∈ J := by
    have hlt_x : p' car < x := hP_upper _ hP_car
    have hsymm := (caseB_pref_lt_iff_symm_lt h321 h3412 hS₁ hx hcar_ne0).mp hlt_x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm.2 ▸ hP_car⟩
  have hcar_not : car ∉ I.image f := by
    intro hc
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hc
    have hlt := car_lt_of_mvpParkPrefix hprev' (hf_spec t ht)
    rw [heq] at hlt
    exact Nat.lt_irrefl k hlt
  have hsub : insert car (I.image f) ⊆ J := Finset.insert_subset_iff.mpr ⟨hcar_mem, hf_sub⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hcar_not, Finset.card_image_of_injOn hf_inj, hJ_card] at hcard
  omega

private theorem caseB_subcase1b_lt {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412)
    {S₁ : Finset (Fin (n + 1) × Fin (n + 1))} (hS₁ : IsOneSubgraph π S₁)
    {x : Fin (n + 1)} (hx : x < π.symm 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n + 1)
    {spots' : Fin (n + 1) → Option (Fin (n + 1))}
    (hprev' : Combinatorics.mvpParkPrefix (subToPF π S₁) k (Nat.le_of_succ_le hk) = some spots')
    (hs'_0 : spots' (π.symm 0) = some 0)
    (hpref_x : subToPF π S₁ ⟨k, hk⟩ < x)
    {s' bumped : Fin (n + 1)} (hsp' : spots' (subToPF π S₁ ⟨k, hk⟩) = some bumped)
    (hbet' : ∀ t, subToPF π S₁ ⟨k, hk⟩ < t → t < s' → spots' t ≠ none) :
    s' < x := by
  classical
  let p' := subToPF π S₁
  let car : Fin (n + 1) := ⟨k, hk⟩
  let pref : Fin (n + 1) := p' car
  by_contra hnot
  have hxs' : x ≤ s' := le_of_not_gt hnot
  have hocc_bet : ∀ t : Fin (n + 1), pref ≤ t → t < x → spots' t ≠ none := by
    intro t hpt htx
    rcases eq_or_lt_of_le hpt with rfl | hlt
    · simp [pref, p', car, hsp']
    · exact hbet' t hlt (lt_of_lt_of_le htx hxs')
  let U := Finset.univ.filter fun u : Fin (n + 1) ↦ u < pref ∧ spots' u = none
  by_cases hU : U.Nonempty
  · let u := U.max' hU
    have hu_mem := Finset.mem_filter.mp (Finset.max'_mem U hU)
    have hu_pref : u < pref := hu_mem.2.1
    have hu_none : spots' u = none := hu_mem.2.2
    exact caseB_pigeonhole h321 h3412 hS₁ hx hk1 hk hprev' hs'_0 (fun t ↦ u < t ∧ t < x)
      (fun _ ht ↦ ht.2)
      (fun t ⟨hut, htx⟩ ↦ by
        rcases lt_or_ge t pref with htp | hpt
        · intro htn
          have hle := Finset.le_max' U t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htp, htn⟩)
          exact not_le_of_gt hut hle
        · exact hocc_bet t hpt htx)
      ⟨hu_pref, hpref_x⟩
      (fun t c ⟨hut, htx⟩ htc ↦
        ⟨mvpParkPrefix_gap hprev' hu_none hut htc,
          lt_of_le_of_lt (pref_le_of_mvpParkPrefix hprev' htc) htx⟩)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hU
    exact caseB_pigeonhole h321 h3412 hS₁ hx hk1 hk hprev' hs'_0 (fun t ↦ t < x)
      (fun _ ht ↦ ht)
      (fun t htx ↦ by
        rcases lt_or_ge t pref with htp | hpt
        · intro htn
          exact hU t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htp, htn⟩)
        · exact hocc_bet t hpt htx)
      hpref_x
      (fun t c htx htc ↦ lt_of_le_of_lt (pref_le_of_mvpParkPrefix hprev' htc) htx)

private theorem caseB_mvpOutcome?_eq_erase {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412)
    {S : Finset (Fin (n + 1) × Fin (n + 1))} (hS : IsOneSubgraph π S)
    {u₀ : Fin (n + 1)} (hu₀ : (u₀, π.symm 0) ∈ S) :
    Combinatorics.mvpOutcome? (subToPF π S) =
      Combinatorics.mvpOutcome? (subToPF π (S.erase (u₀, π.symm 0))) := by
  let s₀ := π.symm 0
  let S₁ := S.erase (u₀, s₀)
  have hS₁ : IsOneSubgraph π S₁ := isOneSubgraph_erase hS (u₀, s₀)
  let p := subToPF π S
  let p' := subToPF π S₁
  have hpPF : Combinatorics.IsParkingFunction p := isParkingFunction_subToPF hS
  have hp'PF : Combinatorics.IsParkingFunction p' := isParkingFunction_subToPF hS₁
  have hus₀ : u₀ < s₀ := hS.lt_of_mem hu₀
  have hp0 : p 0 = u₀ := by
    have h0 : (0 : Fin (n + 1)) = π s₀ := (π.apply_symm_apply 0).symm
    rw [h0]
    exact subToPF_apply_of_mem hS hu₀
  have hno_in : ∀ u : Fin (n + 1), (u, s₀) ∉ S₁ := by
    intro u hu
    have heq : u = u₀ := hS.eq_of_mem (Finset.mem_of_mem_erase hu) hu₀
    subst heq
    exact Finset.notMem_erase _ _ hu
  have hp'0 : p' 0 = s₀ := by
    have h0 : (0 : Fin (n + 1)) = π s₀ := (π.apply_symm_apply 0).symm
    rw [h0]
    exact subToPF_apply_of_not_mem hno_in
  have hp_eq_ne : ∀ c : Fin (n + 1), c ≠ 0 → p c = p' c := by
    intro c hc
    let v := π.symm c
    have hcv : c = π v := (π.apply_symm_apply c).symm
    have hvs₀ : v ≠ s₀ := fun h ↦ hc (hcv.trans (congrArg π h) |>.trans (π.apply_symm_apply 0))
    rw [hcv]
    by_cases hex : ∃ u : Fin (n + 1), (u, v) ∈ S
    · obtain ⟨u, hu⟩ := hex
      have hu' : (u, v) ∈ S₁ := Finset.mem_erase.mpr ⟨fun h ↦ hvs₀ (congrArg Prod.snd h), hu⟩
      exact (subToPF_apply_of_mem hS hu).trans (subToPF_apply_of_mem hS₁ hu').symm
    · push Not at hex
      have hex' : ∀ u : Fin (n + 1), (u, v) ∉ S₁ := fun u hu' ↦ hex u (Finset.mem_of_mem_erase hu')
      exact (subToPF_apply_of_not_mem hex).trans (subToPF_apply_of_not_mem hex').symm
  have hinv : ∀ (d : ℕ) (hd : 1 + d ≤ n + 1)
      {spots spots' : Fin (n + 1) → Option (Fin (n + 1))},
      Combinatorics.mvpParkPrefix p (1 + d) hd = some spots →
      Combinatorics.mvpParkPrefix p' (1 + d) hd = some spots' →
      spots = spots' ∨
        ∃ x : Fin (n + 1), u₀ ≤ x ∧ x < s₀ ∧ 1 + d ≤ (π x).1 ∧
          spots x = some 0 ∧ spots' x = none ∧
          spots s₀ = none ∧ spots' s₀ = some 0 ∧
          (∀ t : Fin (n + 1), x < t → t ≤ s₀ → spots t = none) ∧
          (∀ t : Fin (n + 1), t ≠ x → t ≠ s₀ → spots t = spots' t) := by
    intro d
    induction d with
    | zero =>
      intro hd spots spots' hs hs'
      change Combinatorics.mvpParkPrefix p (0 + 1) hd = some spots at hs
      change Combinatorics.mvpParkPrefix p' (0 + 1) hd = some spots' at hs'
      rw [Combinatorics.mvpParkPrefix_succ, Combinatorics.mvpParkPrefix_zero,
        Option.bind_some, Combinatorics.mvpParkStep_def] at hs hs'
      dsimp only at hs hs'
      rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, hp0] at hs
      rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, hp'0] at hs'
      rw [Option.some.injEq] at hs hs'
      subst hs hs'
      have h1 : 1 ≤ (π u₀).1 := by
        have hne : π u₀ ≠ 0 := fun h ↦ hus₀.ne (π.injective (h.trans (π.apply_symm_apply 0).symm))
        exact Fin.pos_of_ne_zero hne
      refine Or.inr ⟨u₀, le_rfl, hus₀, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp [Function.update_of_ne (ne_of_lt hus₀)]
      · simp [Function.update_of_ne (ne_of_gt hus₀)]
      · simp
      · intro t hut _
        simp [Function.update_of_ne (ne_of_gt hut)]
      · intro t htu hts
        simp [Function.update_of_ne htu, Function.update_of_ne hts]
    | succ d ih =>
      intro hd spots spots' hs hs'
      have hkd : 1 + d ≤ n + 1 := Nat.le_of_succ_le hd
      change Combinatorics.mvpParkPrefix p ((1 + d) + 1) hd = some spots at hs
      change Combinatorics.mvpParkPrefix p' ((1 + d) + 1) hd = some spots' at hs'
      rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at hs hs'
      obtain ⟨prev, hprev, hstep⟩ := hs
      obtain ⟨prev', hprev', hstep'⟩ := hs'
      let car : Fin (n + 1) := ⟨1 + d, hd⟩
      have hcar_ne0 : car ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [car]; omega))
      have hpc : p car = p' car := hp_eq_ne car hcar_ne0
      let pref := p' car
      rw [hpc] at hstep
      rcases ih hkd hprev hprev' with rfl |
          ⟨x, hux, hxs₀, hkx, hpx_0, hpx'_none, hps₀_none, hps₀'_0, hbet_none, hagree⟩
      · exact Or.inl (Option.some.inj (hstep.symm.trans hstep'))
      · let v := π.symm car
        have hvc : car = π v := (π.apply_symm_apply car).symm
        have hvs₀ : v ≠ s₀ := fun h ↦ hcar_ne0 (hvc.trans (congrArg π h) |>.trans
          (π.apply_symm_apply 0))
        rcases lt_trichotomy pref x with hlt | heq | hgt
        · have hne_x : pref ≠ x := ne_of_lt hlt
          have hne_s₀ : pref ≠ s₀ := ne_of_lt (lt_trans hlt hxs₀)
          have hprev_eq : prev pref = prev' pref := hagree pref hne_x hne_s₀
          have hvx : v ≠ x := by
            intro hvx
            have hnone : ∀ u : Fin (n + 1), (u, x) ∉ S₁ :=
              fun u ↦ not_mem_of_snd_lt h321 hS₁ hxs₀
            have hpx : pref = x := by
              change p' car = x
              rw [hvc, hvx]
              exact subToPF_apply_of_not_mem hnone
            exact hne_x hpx
          have hkx1 : 1 + (d + 1) ≤ (π x).1 := by
            have hne : (1 + d : ℕ) ≠ (π x).1 := fun h ↦ hvx (π.injective
              (hvc.symm.trans (Fin.ext h)))
            omega
          rw [mvpParkStep_eq_some_iff] at hstep'
          rcases hstep' with ⟨hp'none, hupd'⟩ |
              ⟨bumped, s', hp'some, hlt_s', hs'_none, hbet', hupd'⟩
          · rw [mvpParkStep_eq_some_iff] at hstep
            rcases hstep with ⟨_, hupd⟩ | ⟨_, _, hcon, _⟩
            · rw [hupd, hupd']
              refine Or.inr ⟨x, hux, hxs₀, hkx1, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [Function.update_of_ne hne_x.symm, hpx_0]
              · rw [Function.update_of_ne hne_x.symm, hpx'_none]
              · rw [Function.update_of_ne hne_s₀.symm, hps₀_none]
              · rw [Function.update_of_ne hne_s₀.symm, hps₀'_0]
              · intro t hxt hts
                rw [Function.update_of_ne (ne_of_gt (lt_trans hlt hxt)), hbet_none t hxt hts]
              · intro t htx hts
                by_cases htp : t = pref
                · subst htp; simp [pref, car]
                · rw [Function.update_of_ne htp, Function.update_of_ne htp, hagree t htx hts]
            · exact absurd ((hprev_eq.symm.trans hcon).symm.trans hp'none) (by simp)
          · have hs'_x : s' < x :=
              caseB_subcase1b_lt h321 h3412 hS₁ hxs₀ (k := 1 + d) (by omega) (by omega) hprev'
                hps₀'_0 hlt hp'some hbet'
            have hs'_ne_x : s' ≠ x := ne_of_lt hs'_x
            have hs'_ne_s₀ : s' ≠ s₀ := ne_of_lt (lt_trans hs'_x hxs₀)
            have hstep_eq : Combinatorics.mvpParkStep prev car pref =
                some (Function.update (Function.update prev pref (some car)) s' (some bumped)) := by
              rw [mvpParkStep_eq_some_iff]
              refine Or.inr ⟨bumped, s', hprev_eq.trans hp'some, hlt_s',
                (hagree s' hs'_ne_x hs'_ne_s₀).trans hs'_none, fun t hpt hts' ↦ ?_, rfl⟩
              have htx : t < x := lt_trans hts' hs'_x
              rw [hagree t (ne_of_lt htx) (ne_of_lt (lt_trans htx hxs₀))]
              exact hbet' t hpt hts'
            have hspots_eq : spots =
                Function.update (Function.update prev pref (some car)) s' (some bumped) :=
              Option.some.inj (hstep.symm.trans hstep_eq)
            rw [hspots_eq, hupd']
            refine Or.inr ⟨x, hux, hxs₀, hkx1, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [Function.update_of_ne hs'_ne_x.symm, Function.update_of_ne hne_x.symm, hpx_0]
            · rw [Function.update_of_ne hs'_ne_x.symm, Function.update_of_ne hne_x.symm,
                hpx'_none]
            · rw [Function.update_of_ne hs'_ne_s₀.symm, Function.update_of_ne hne_s₀.symm,
                hps₀_none]
            · rw [Function.update_of_ne hs'_ne_s₀.symm, Function.update_of_ne hne_s₀.symm,
                hps₀'_0]
            · intro t hxt hts
              rw [Function.update_of_ne (ne_of_gt (lt_trans hs'_x hxt)),
                Function.update_of_ne (ne_of_gt (lt_trans hlt hxt)), hbet_none t hxt hts]
            · intro t htx hts
              by_cases hts' : t = s'
              · subst hts'; simp
              · rw [Function.update_of_ne hts', Function.update_of_ne hts']
                by_cases htp : t = pref
                · subst htp; simp [pref, car]
                · rw [Function.update_of_ne htp, Function.update_of_ne htp, hagree t htx hts]
        · have hx'_lt : x.1 + 1 < n + 1 := by
            have := s₀.2
            have : x.1 < s₀.1 := hxs₀
            omega
          let x' : Fin (n + 1) := ⟨x.1 + 1, hx'_lt⟩
          have hxx' : x < x' := Fin.lt_def.mpr (Nat.lt_succ_self x.1)
          have hx's₀ : x' ≤ s₀ := Fin.le_def.mpr (Nat.succ_le_of_lt hxs₀)
          have hstep'_eq : Combinatorics.mvpParkStep prev' car pref =
              some (Function.update prev' pref (some car)) := by
            rw [mvpParkStep_eq_some_iff]
            exact Or.inl ⟨heq ▸ hpx'_none, rfl⟩
          have hspots'_eq : spots' = Function.update prev' pref (some car) :=
            Option.some.inj (hstep'.symm.trans hstep'_eq)
          have hstep_eq : Combinatorics.mvpParkStep prev car pref =
              some (Function.update (Function.update prev pref (some car)) x' (some 0)) := by
            rw [mvpParkStep_eq_some_iff]
            refine Or.inr ⟨0, x', heq ▸ hpx_0, heq ▸ hxx', hbet_none x' hxx' hx's₀,
              fun t hpt htx' ↦ ?_, rfl⟩
            rw [heq] at hpt
            have h1 : x.1 < t.1 := hpt
            have h2 : t.1 < x.1 + 1 := htx'
            omega
          have hspots_eq : spots =
              Function.update (Function.update prev pref (some car)) x' (some 0) :=
            Option.some.inj (hstep.symm.trans hstep_eq)
          rw [hspots_eq, hspots'_eq]
          rcases eq_or_lt_of_le hx's₀ with hx'eq | hx'lt
          · refine Or.inl ?_
            funext t
            by_cases htx' : t = s₀
            · subst htx'
              rw [hx'eq, Function.update_self, heq,
                Function.update_of_ne (ne_of_gt hxs₀), hps₀'_0]
            · rw [hx'eq, Function.update_of_ne htx']
              by_cases htx : t = pref
              · subst htx; simp
              · rw [Function.update_of_ne htx, Function.update_of_ne htx,
                  hagree t (by rwa [← heq]) htx']
          · have hπ_lt : π x < π x' := strictMono_prefix_of_avoids321 h321 hxx' hx'lt
            have hkx1 : 1 + (d + 1) ≤ (π x').1 := by
              have : (π x).1 < (π x').1 := hπ_lt
              omega
            have hne_xx' : x ≠ x' := ne_of_lt hxx'
            have hne_xs₀ : x ≠ s₀ := ne_of_lt hxs₀
            have hne_x's₀ : x' ≠ s₀ := ne_of_lt hx'lt
            refine Or.inr ⟨x', hux.trans (le_of_lt hxx'), hx'lt, hkx1, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp
            · rw [Function.update_of_ne (by rw [heq]; exact hne_xx'.symm),
                ← hagree x' hne_xx'.symm hne_x's₀, hbet_none x' hxx' hx's₀]
            · rw [Function.update_of_ne hne_x's₀.symm,
                Function.update_of_ne (by rw [heq]; exact hne_xs₀.symm), hps₀_none]
            · rw [Function.update_of_ne (by rw [heq]; exact hne_xs₀.symm), hps₀'_0]
            · intro t hx't hts₀
              rw [Function.update_of_ne (ne_of_gt hx't),
                Function.update_of_ne (by rw [heq]; exact ne_of_gt (lt_trans hxx' hx't)),
                hbet_none t (lt_trans hxx' hx't) hts₀]
            · intro t htx' hts₀
              rw [Function.update_of_ne htx']
              by_cases htx : t = pref
              · subst htx; simp
              · rw [Function.update_of_ne htx, Function.update_of_ne htx,
                  hagree t (by rwa [← heq]) hts₀]
        · by_cases hps₀ : pref ≤ s₀
          · exfalso
            have hpref_le_v : pref ≤ v := by
              dsimp only [pref]
              rw [hvc]
              exact subToPF_apply_le hS₁ v
            have hxv : x < v := lt_of_lt_of_le hgt hpref_le_v
            have hπvx : π v < π x := by
              have hle : (π v).1 ≤ (π x).1 := by
                rw [← hvc]
                exact hkx
              exact lt_of_le_of_ne hle fun h ↦ hxv.ne (π.injective h).symm
            rcases lt_or_gt_of_ne hvs₀ with hv_lt | hv_gt
            · exact absurd (strictMono_prefix_of_avoids321 h321 hxv hv_lt) (not_lt_of_gt hπvx)
            · have hpref_lt_s₀ : pref < s₀ := by
                rcases eq_or_lt_of_le hps₀ with hpeq | hplt
                · have hp_lt_v : pref < v := lt_of_le_of_lt hps₀ hv_gt
                  have h1 : subToPF π S₁ (π v) = pref := by
                    rw [← hvc]
                  have hmem : (pref, v) ∈ S₁ := (subToPF_apply_eq_iff hS₁ hp_lt_v).mp h1
                  rw [hpeq] at hmem
                  exact absurd hmem (not_mem_of_fst_eq_symm0 hS₁ v)
                · exact hplt
              have hp_lt_v : pref < v := lt_trans hpref_lt_s₀ hv_gt
              have hmem : (pref, v) ∈ S₁ := by
                have h1 : subToPF π S₁ (π v) = pref := by
                  rw [← hvc]
                exact (subToPF_apply_eq_iff hS₁ hp_lt_v).mp h1
              have hvp : π v < π pref := hS₁.gt_of_mem hmem
              have hxp : π x < π pref := strictMono_prefix_of_avoids321 h321 hgt hpref_lt_s₀
              have h0v : π s₀ < π v := by
                rw [π.apply_symm_apply]
                exact Fin.pos_of_ne_zero (hvc ▸ hcar_ne0)
              rw [Equiv.Perm.avoidsPattern_perm3412_iff] at h3412
              exact h3412 x pref s₀ v hgt hpref_lt_s₀ hv_gt ⟨h0v, hπvx, hxp⟩
          · have hs₀_lt : s₀ < pref := lt_of_not_ge hps₀
            have hne_x : pref ≠ x := ne_of_gt hgt
            have hne_s₀ : pref ≠ s₀ := ne_of_gt hs₀_lt
            have hprev_eq : prev pref = prev' pref := hagree pref hne_x hne_s₀
            have hvx : v ≠ x := by
              have hpref_le_v : pref ≤ v := by
                dsimp only [pref]
                rw [hvc]
                exact subToPF_apply_le hS₁ v
              exact ne_of_gt (lt_of_lt_of_le hgt hpref_le_v)
            have hkx1 : 1 + (d + 1) ≤ (π x).1 := by
              have hne : (1 + d : ℕ) ≠ (π x).1 := fun h ↦ hvx (π.injective
                (hvc.symm.trans (Fin.ext h)))
              omega
            rw [mvpParkStep_eq_some_iff] at hstep'
            rcases hstep' with ⟨hp'none, hupd'⟩ |
                ⟨bumped, s', hp'some, hlt_s', hs'_none, hbet', hupd'⟩
            · rw [mvpParkStep_eq_some_iff] at hstep
              rcases hstep with ⟨_, hupd⟩ | ⟨_, _, hcon, _⟩
              · rw [hupd, hupd']
                refine Or.inr ⟨x, hux, hxs₀, hkx1, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [Function.update_of_ne hne_x.symm, hpx_0]
                · rw [Function.update_of_ne hne_x.symm, hpx'_none]
                · rw [Function.update_of_ne hne_s₀.symm, hps₀_none]
                · rw [Function.update_of_ne hne_s₀.symm, hps₀'_0]
                · intro t hxt hts
                  rw [Function.update_of_ne (ne_of_lt (lt_of_le_of_lt hts hs₀_lt)),
                    hbet_none t hxt hts]
                · intro t htx hts
                  by_cases htp : t = pref
                  · subst htp; simp [pref, car]
                  · rw [Function.update_of_ne htp, Function.update_of_ne htp, hagree t htx hts]
              · exact absurd ((hprev_eq.symm.trans hcon).symm.trans hp'none) (by simp)
            · have hs'_gt : s₀ < s' := lt_trans hs₀_lt hlt_s'
              have hs'_ne_x : s' ≠ x := ne_of_gt (lt_trans hxs₀ hs'_gt)
              have hs'_ne_s₀ : s' ≠ s₀ := ne_of_gt hs'_gt
              have hstep_eq : Combinatorics.mvpParkStep prev car pref =
                  some (Function.update (Function.update prev pref (some car)) s'
                    (some bumped)) := by
                rw [mvpParkStep_eq_some_iff]
                refine Or.inr ⟨bumped, s', hprev_eq.trans hp'some, hlt_s',
                  (hagree s' hs'_ne_x hs'_ne_s₀).trans hs'_none, fun t hpt hts' ↦ ?_, rfl⟩
                have ht_gt : s₀ < t := lt_trans hs₀_lt hpt
                rw [hagree t (ne_of_gt (lt_trans hxs₀ ht_gt)) (ne_of_gt ht_gt)]
                exact hbet' t hpt hts'
              have hspots_eq : spots =
                  Function.update (Function.update prev pref (some car)) s' (some bumped) :=
                Option.some.inj (hstep.symm.trans hstep_eq)
              rw [hspots_eq, hupd']
              refine Or.inr ⟨x, hux, hxs₀, hkx1, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [Function.update_of_ne hs'_ne_x.symm, Function.update_of_ne hne_x.symm, hpx_0]
              · rw [Function.update_of_ne hs'_ne_x.symm, Function.update_of_ne hne_x.symm,
                  hpx'_none]
              · rw [Function.update_of_ne hs'_ne_s₀.symm, Function.update_of_ne hne_s₀.symm,
                  hps₀_none]
              · rw [Function.update_of_ne hs'_ne_s₀.symm, Function.update_of_ne hne_s₀.symm,
                  hps₀'_0]
              · intro t hxt hts
                rw [Function.update_of_ne (ne_of_lt (lt_of_le_of_lt hts hs'_gt)),
                  Function.update_of_ne (ne_of_lt (lt_of_le_of_lt hts hs₀_lt)),
                  hbet_none t hxt hts]
              · intro t htx hts
                by_cases hts' : t = s'
                · subst hts'; simp
                · rw [Function.update_of_ne hts', Function.update_of_ne hts']
                  by_cases htp : t = pref
                  · subst htp; simp [pref, car]
                  · rw [Function.update_of_ne htp, Function.update_of_ne htp, hagree t htx hts]
  obtain ⟨spots_n, hsn⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF (n + 1) le_rfl)
  obtain ⟨spots'_n, hsn'⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hp'PF (n + 1) le_rfl)
  have hpref_congr : ∀ {q : Fin (n + 1) → Fin (n + 1)} {k₁ k₂ : ℕ}
      {hk₁ : k₁ ≤ n + 1} {hk₂ : k₂ ≤ n + 1}, k₁ = k₂ →
      Combinatorics.mvpParkPrefix q k₁ hk₁ = Combinatorics.mvpParkPrefix q k₂ hk₂ := by
    intro q k₁ k₂ hk₁ hk₂ h
    subst h
    rfl
  have hfin := hinv n (by omega)
    ((hpref_congr (Nat.add_comm 1 n)).trans hsn)
    ((hpref_congr (Nat.add_comm 1 n)).trans hsn')
  have hsn_eq : spots_n = spots'_n := by
    rcases hfin with heq | ⟨x, _, _, hle_x, _⟩
    · exact heq
    · have := (π x).2
      omega
  rw [Combinatorics.mvpOutcome?_def, Combinatorics.mvpOutcome?_def,
    Combinatorics.mvpParkProcess_def, Combinatorics.mvpParkProcess_def, hsn, hsn', hsn_eq]

private theorem all_oneSubgraphs_valid_of_avoids_aux :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)),
      π.AvoidsPattern PatternPerm.perm321 →
      π.AvoidsPattern PatternPerm.perm3412 →
      ∀ S ∈ oneSubgraphs π, IsValidOneSubgraph π S
  | 0, π, _, _, S, hS => by
    have hS_eq : S = ∅ := by
      ext ⟨a, _⟩
      exact Fin.elim0 a
    subst hS_eq
    exact isValidOneSubgraph_empty π
  | n + 1, π, h321, h3412, S, hS => by
    have hS1 : IsOneSubgraph π S := mem_oneSubgraphs.mp hS
    by_cases h_in : ∃ u₀ : Fin (n + 1), (u₀, π.symm 0) ∈ S
    · obtain ⟨u₀, hu₀⟩ := h_in
      have hS_erase : IsOneSubgraph π (S.erase (u₀, π.symm 0)) :=
        isOneSubgraph_erase hS1 (u₀, π.symm 0)
      have hno_in : ∀ u : Fin (n + 1), (u, π.symm 0) ∉ S.erase (u₀, π.symm 0) := by
        intro u hu
        have heq : u = u₀ := hS1.eq_of_mem (Finset.mem_of_mem_erase hu) hu₀
        subst heq
        exact Finset.notMem_erase _ _ hu
      have hval_erase : IsValidOneSubgraph π (S.erase (u₀, π.symm 0)) :=
        caseA_valid (all_oneSubgraphs_valid_of_avoids_aux n) h321 h3412 hS_erase hno_in
      rw [isValidOneSubgraph_iff]
      refine ⟨hS1, ?_⟩
      rw [caseB_mvpOutcome?_eq_erase h321 h3412 hS1 hu₀]
      exact hval_erase.mvpOutcome?
    · push Not at h_in
      exact caseA_valid (all_oneSubgraphs_valid_of_avoids_aux n) h321 h3412 hS1 h_in

/-- **Sufficiency for validity of all `1`-subgraphs** (Theorem 2.7): if `π` avoids `321` and
`3412`, then every `1`-subgraph of
`G_π` is valid. -/
theorem all_oneSubgraphs_valid_of_avoids {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412) :
    ∀ S ∈ oneSubgraphs π, IsValidOneSubgraph π S :=
  all_oneSubgraphs_valid_of_avoids_aux n π h321 h3412

/-! ### Pattern avoidance from validity of all `1`-subgraphs -/

/-- **Necessity of `(321, 3412)`-avoidance** (Theorem 2.7):
if every `1`-subgraph of `G_π` is valid, then `π` avoids `321` and `3412`. -/
theorem avoids_of_all_oneSubgraphs_valid {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : ∀ S ∈ oneSubgraphs π, IsValidOneSubgraph π S) :
    π.AvoidsPattern PatternPerm.perm321 ∧ π.AvoidsPattern PatternPerm.perm3412 := by
  rw [Equiv.Perm.avoidsPattern_perm321_iff, Equiv.Perm.avoidsPattern_perm3412_iff]
  refine ⟨?_, ?_⟩
  · intro i j k hij hjk ⟨hkj, hji⟩
    have hij_inv : (i, j) ∈ invSet π := mem_invSet.mpr ⟨hij, hji⟩
    have hjk_inv : (j, k) ∈ invSet π := mem_invSet.mpr ⟨hjk, hkj⟩
    let S : Finset (Fin n × Fin n) := {(i, j), (j, k)}
    have hS : IsOneSubgraph π S := by
      rw [isOneSubgraph_insert_iff (isOneSubgraph_singleton hjk_inv)]
      refine ⟨hij_inv, fun u hu ↦ ?_⟩
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hu
      exact absurd hu.2 (ne_of_lt hjk)
    have hp2 : IsP2Free S :=
      isP2Free_of_isValidOneSubgraph (h S (mem_oneSubgraphs.mpr hS))
    exact isP2Free_iff.mp hp2 i j k hij hjk ⟨by simp [S], by simp [S]⟩
  · intro i j k l hij hjk hkl ⟨hkl', hli, hij'⟩
    have hik_inv : (i, k) ∈ invSet π := mem_invSet.mpr ⟨lt_trans hij hjk, lt_trans hkl' hli⟩
    have hjl_inv : (j, l) ∈ invSet π := mem_invSet.mpr ⟨lt_trans hjk hkl, lt_trans hli hij'⟩
    have hil_inv : (i, l) ∈ invSet π :=
      mem_invSet.mpr ⟨lt_trans hij (lt_trans hjk hkl), hli⟩
    have hjk_inv : (j, k) ∈ invSet π :=
      mem_invSet.mpr ⟨hjk, lt_trans hkl' (lt_trans hli hij')⟩
    let S₁ : Finset (Fin n × Fin n) := {(i, k), (j, l)}
    let S₂ : Finset (Fin n × Fin n) := {(i, l), (j, k)}
    have hS₁ : IsOneSubgraph π S₁ := by
      rw [isOneSubgraph_insert_iff (isOneSubgraph_singleton hjl_inv)]
      refine ⟨hik_inv, fun u hu ↦ ?_⟩
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hu
      exact absurd hu.2 (ne_of_lt hkl)
    have hS₂ : IsOneSubgraph π S₂ := by
      rw [isOneSubgraph_insert_iff (isOneSubgraph_singleton hjk_inv)]
      refine ⟨hil_inv, fun u hu ↦ ?_⟩
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hu
      exact absurd hu.2 (ne_of_gt hkl)
    have hval₁ := (h S₁ (mem_oneSubgraphs.mpr hS₁)).mvpOutcome?
    have hval₂ := (h S₂ (mem_oneSubgraphs.mpr hS₂)).mvpOutcome?
    have hp_swap : subToPF π S₂ = subToPF π S₁ ∘ Equiv.swap (π k) (π l) := by
      funext c
      dsimp only [Function.comp_apply]
      by_cases hck : c = π k
      · subst hck
        rw [Equiv.swap_apply_left,
          subToPF_apply_of_mem hS₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          subToPF_apply_of_mem hS₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      · by_cases hcl : c = π l
        · subst hcl
          rw [Equiv.swap_apply_right,
            subToPF_apply_of_mem hS₂ (Finset.mem_insert_self _ _),
            subToPF_apply_of_mem hS₁ (Finset.mem_insert_self _ _)]
        · rw [Equiv.swap_apply_of_ne_of_ne hck hcl]
          let s := π.symm c
          have hcs : c = π s := (π.apply_symm_apply c).symm
          have hsk : s ≠ k := fun h' ↦ hck (hcs.trans (congrArg π h'))
          have hsl : s ≠ l := fun h' ↦ hcl (hcs.trans (congrArg π h'))
          have hn₁ : ∀ u : Fin n, (u, s) ∉ S₁ := by
            intro u hu
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hu
            rcases hu with ⟨_, h'⟩ | ⟨_, h'⟩ <;> [exact hsk h'; exact hsl h']
          have hn₂ : ∀ u : Fin n, (u, s) ∉ S₂ := by
            intro u hu
            simp only [S₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hu
            rcases hu with ⟨_, h'⟩ | ⟨_, h'⟩ <;> [exact hsl h'; exact hsk h']
          rw [hcs, subToPF_apply_of_not_mem hn₂, subToPF_apply_of_not_mem hn₁]
    have hinj : ∀ a ≤ π l, ∀ b ≤ π l, subToPF π S₁ a = subToPF π S₁ b → a = b := by
      have hval_le : ∀ x : Fin n, x ≤ π l →
          (x = π k ∧ subToPF π S₁ x = i) ∨
          (x = π l ∧ subToPF π S₁ x = j) ∨
          (x ≠ π k ∧ x ≠ π l ∧ subToPF π S₁ x = π.symm x ∧
            π.symm x ≠ i ∧ π.symm x ≠ j) := by
        intro x hx
        by_cases hxk : x = π k
        · exact Or.inl ⟨hxk, hxk ▸ subToPF_apply_of_mem hS₁ (by simp [S₁])⟩
        · by_cases hxl : x = π l
          · exact Or.inr (Or.inl ⟨hxl, hxl ▸ subToPF_apply_of_mem hS₁ (by simp [S₁])⟩)
          · refine Or.inr (Or.inr ⟨hxk, hxl, ?_, ?_, ?_⟩)
            · let s := π.symm x
              have hxs : x = π s := (π.apply_symm_apply x).symm
              have hsk : s ≠ k := fun h' ↦ hxk (hxs.trans (congrArg π h'))
              have hsl : s ≠ l := fun h' ↦ hxl (hxs.trans (congrArg π h'))
              have hn₁ : ∀ u : Fin n, (u, s) ∉ S₁ := by
                intro u hu
                simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hu
                rcases hu with ⟨_, h'⟩ | ⟨_, h'⟩ <;> [exact hsk h'; exact hsl h']
              conv_lhs => rw [hxs]
              exact subToPF_apply_of_not_mem hn₁
            · intro h'
              have hxi : x = π i := (π.symm_apply_eq.mp h')
              exact absurd (hxi ▸ hx) (not_le_of_gt hli)
            · intro h'
              have hxj : x = π j := (π.symm_apply_eq.mp h')
              exact absurd (hxj ▸ hx) (not_le_of_gt (lt_trans hli hij'))
      intro a ha b hb hab
      rcases hval_le a ha with ⟨rfl, ha_eq⟩ | ⟨rfl, ha_eq⟩ | ⟨_, _, ha_eq, hai, haj⟩ <;>
        rcases hval_le b hb with ⟨rfl, hb_eq⟩ | ⟨rfl, hb_eq⟩ | ⟨_, _, hb_eq, hbi, hbj⟩
      · rfl
      · exact absurd (ha_eq.symm.trans (hab.trans hb_eq)) (ne_of_lt hij)
      · exact absurd (hb_eq.symm.trans (hab.symm.trans ha_eq)) hbi
      · exact absurd (ha_eq.symm.trans (hab.trans hb_eq)) (ne_of_gt hij)
      · rfl
      · exact absurd (hb_eq.symm.trans (hab.symm.trans ha_eq)) hbj
      · exact absurd (ha_eq.symm.trans (hab.trans hb_eq)) hai
      · exact absurd (ha_eq.symm.trans (hab.trans hb_eq)) haj
      · exact π.symm.injective (ha_eq.symm.trans (hab.trans hb_eq))
    have hsw := Combinatorics.mvpOutcome?_comp_swap_of_injective_le (le_of_lt hkl') hinj
    rw [← hp_swap, hval₂, hval₁, Option.map_some, Option.some.injEq] at hsw
    have hsw1 : Equiv.swap (π k) (π l) = 1 := (mul_eq_right.mp hsw.symm)
    have hkl_eq : π l = π k := by
      have := congrArg (fun f : Equiv.Perm (Fin n) ↦ f (π k)) hsw1
      simpa using this
    exact (ne_of_lt hkl') hkl_eq.symm

/-! ### Three-way characterization and product formula (Theorem 2.7) -/

/-- **Three-way characterization** (Theorem 2.7): all
`1`-subgraphs of `G_π` are valid iff `π` avoids `321` and `3412`. -/
theorem all_oneSubgraphs_valid_iff_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∀ S ∈ oneSubgraphs π, IsValidOneSubgraph π S) ↔
      π.AvoidsPattern PatternPerm.perm321 ∧ π.AvoidsPattern PatternPerm.perm3412 :=
  ⟨avoids_of_all_oneSubgraphs_valid,
    fun ⟨h321, h3412⟩ ↦ all_oneSubgraphs_valid_of_avoids h321 h3412⟩

/-- **Acyclicity equivalence** (Theorem 2.7): all
`1`-subgraphs of `G_π` are valid iff `G_π` is acyclic. -/
theorem all_oneSubgraphs_valid_iff_isAcyclic {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∀ S ∈ oneSubgraphs π, IsValidOneSubgraph π S) ↔ (SimpleGraph.inversionGraph π).IsAcyclic :=
  (all_oneSubgraphs_valid_iff_avoids π).trans (isAcyclic_inversionGraph_iff_avoids π).symm

/-- **Exact MVP fibre product formula for acyclic inversion graphs** (Theorem 2.7). -/
theorem card_mvpFibre_eq_prod_of_isAcyclic {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : (SimpleGraph.inversionGraph π).IsAcyclic) :
    (Combinatorics.mvpFibre π).card = ∏ i : Fin n, (1 + (leftInv π i).card) := by
  have hall := (all_oneSubgraphs_valid_iff_isAcyclic π).mpr h
  have heq : validOneSubgraphs π = oneSubgraphs π :=
    Finset.Subset.antisymm (validOneSubgraphs_subset_oneSubgraphs π)
      fun S hS ↦ mem_validOneSubgraphs.mpr (hall S hS)
  rw [card_mvpFibre_eq_card_validOneSubgraphs, heq, card_oneSubgraphs]

/-- **Exact MVP fibre product formula for `(321, 3412)`-avoiding permutations** (Theorem 2.7). -/
theorem card_mvpFibre_eq_prod_of_avoids {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h321 : π.AvoidsPattern PatternPerm.perm321)
    (h3412 : π.AvoidsPattern PatternPerm.perm3412) :
    (Combinatorics.mvpFibre π).card = ∏ i : Fin n, (1 + (leftInv π i).card) :=
  card_mvpFibre_eq_prod_of_isAcyclic ((isAcyclic_inversionGraph_iff_avoids π).mpr ⟨h321, h3412⟩)

/-! ### Section 6 star-graph corollaries -/

/-- The inversion graph of `bipartPerm 1 n` (a star graph) is acyclic. -/
theorem isAcyclic_inversionGraph_bipartPerm_one_left (n : ℕ) :
    (SimpleGraph.inversionGraph (bipartPerm 1 n)).IsAcyclic := by
  rw [isAcyclic_inversionGraph_iff_avoids, Equiv.Perm.avoidsPattern_perm321_iff,
    Equiv.Perm.avoidsPattern_perm3412_iff]
  refine ⟨?_, ?_⟩
  · intro i j k hij hjk ⟨hkj, hji⟩
    have h1 := (mem_invSet_bipartPerm (m := 1) (n := n) (e := (i, j))).mp
      (mem_invSet.mpr ⟨hij, hji⟩)
    have h2 := (mem_invSet_bipartPerm (m := 1) (n := n) (e := (j, k))).mp
      (mem_invSet.mpr ⟨hjk, hkj⟩)
    dsimp only at h1 h2
    omega
  · intro i j k l hij hjk hkl ⟨hkl', hli, hij'⟩
    have h1 := (mem_invSet_bipartPerm (m := 1) (n := n) (e := (i, k))).mp
      (mem_invSet.mpr ⟨lt_trans hij hjk, lt_trans hkl' hli⟩)
    have h2 := (mem_invSet_bipartPerm (m := 1) (n := n) (e := (j, k))).mp
      (mem_invSet.mpr ⟨hjk, lt_trans hkl' (lt_trans hli hij')⟩)
    dsimp only at h1 h2
    have hij_val : i.1 < j.1 := hij
    omega

/-- The inversion graph of `bipartPerm m 1` (a star graph) is acyclic. -/
theorem isAcyclic_inversionGraph_bipartPerm_one_right (m : ℕ) :
    (SimpleGraph.inversionGraph (bipartPerm m 1)).IsAcyclic := by
  rw [isAcyclic_inversionGraph_iff_avoids, Equiv.Perm.avoidsPattern_perm321_iff,
    Equiv.Perm.avoidsPattern_perm3412_iff]
  refine ⟨?_, ?_⟩
  · intro i j k hij hjk ⟨hkj, hji⟩
    have h1 := (mem_invSet_bipartPerm (m := m) (n := 1) (e := (i, j))).mp
      (mem_invSet.mpr ⟨hij, hji⟩)
    have h2 := (mem_invSet_bipartPerm (m := m) (n := 1) (e := (j, k))).mp
      (mem_invSet.mpr ⟨hjk, hkj⟩)
    dsimp only at h1 h2
    omega
  · intro i j k l hij hjk hkl ⟨hkl', hli, _⟩
    have h1 := (mem_invSet_bipartPerm (m := m) (n := 1) (e := (i, k))).mp
      (mem_invSet.mpr ⟨lt_trans hij hjk, lt_trans hkl' hli⟩)
    have h2 := (mem_invSet_bipartPerm (m := m) (n := 1) (e := (i, l))).mp
      (mem_invSet.mpr ⟨lt_trans hij (lt_trans hjk hkl), hli⟩)
    dsimp only at h1 h2
    have hkl_val : k.1 < l.1 := hkl
    have hl_lt : l.1 < m + 1 := l.2
    omega

/-- Section 6 star-graph enumeration: `|mvpFibre (bipartPerm 1 n)| = 2 ^ n`. -/
theorem card_mvpFibre_bipartPerm_one_left (n : ℕ) :
    (Combinatorics.mvpFibre (bipartPerm 1 n)).card = 2 ^ n := by
  rw [card_mvpFibre_eq_prod_of_isAcyclic (isAcyclic_inversionGraph_bipartPerm_one_left n),
    Fin.prod_univ_add, Fin.prod_univ_one]
  have h0 : leftInv (bipartPerm 1 n) (Fin.castAdd n 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_leftInv_iff_mem_invSet, mem_invSet_bipartPerm] at hj
    exact Nat.not_succ_le_zero _ hj.2
  have hsucc : ∀ k : Fin n, leftInv (bipartPerm 1 n) (Fin.natAdd 1 k) = {0} := by
    intro k
    ext j
    rw [mem_leftInv_iff_mem_invSet, mem_invSet_bipartPerm, Finset.mem_singleton]
    simp only [Fin.val_natAdd, le_add_iff_nonneg_right, zero_le, and_true,
      Fin.ext_iff, Fin.val_zero]
    omega
  rw [h0, Finset.card_empty, Nat.add_zero, one_mul]
  calc (∏ k : Fin n, (1 + (leftInv (bipartPerm 1 n) (Fin.natAdd 1 k)).card))
      = ∏ _k : Fin n, 2 := Finset.prod_congr rfl fun k _ ↦ by rw [hsucc k, Finset.card_singleton]
    _ = 2 ^ n := Fin.prod_const n 2

/-- Section 6 star-graph enumeration: `|mvpFibre (bipartPerm m 1)| = m + 1`. -/
theorem card_mvpFibre_bipartPerm_one_right (m : ℕ) :
    (Combinatorics.mvpFibre (bipartPerm m 1)).card = m + 1 := by
  rw [card_mvpFibre_eq_prod_of_isAcyclic (isAcyclic_inversionGraph_bipartPerm_one_right m),
    Fin.prod_univ_add, Fin.prod_univ_one]
  have hlt : ∀ i : Fin m, leftInv (bipartPerm m 1) (Fin.castAdd 1 i) = ∅ := by
    intro i
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_leftInv_iff_mem_invSet, mem_invSet_bipartPerm] at hj
    exact absurd hj.2 (not_le_of_gt i.2)
  have hlast : (leftInv (bipartPerm m 1) (Fin.natAdd m 0)).card = m := by
    have heq : leftInv (bipartPerm m 1) (Fin.natAdd m 0) =
        Finset.univ.image (Fin.castAdd 1) := by
      ext j
      rw [mem_leftInv_iff_mem_invSet, mem_invSet_bipartPerm, Finset.mem_image]
      simp only [Fin.val_natAdd, Fin.val_zero, add_zero, le_refl, and_true,
        Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
      · rintro ⟨u, rfl⟩
        exact u.2
    rw [heq, Finset.card_image_of_injective _ (Fin.castAdd_injective m 1),
      Finset.card_univ, Fintype.card_fin]
  have hprod1 : (∏ i : Fin m, (1 + (leftInv (bipartPerm m 1) (Fin.castAdd 1 i)).card)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [hlt i, Finset.card_empty, Nat.add_zero]
  rw [hprod1, one_mul, hlast, Nat.add_comm]

end Papers.arxiv_2309_11788
