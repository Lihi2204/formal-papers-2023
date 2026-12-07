module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16899.Rules123

import Mathlib.Tactic.Linarith

/-!
# Combs: Definition, Uniqueness, and Packing Helpers

This module formalizes Definition 5, Proposition 2, Observation 3, and the comb packing helpers
from Section 3.2 of Dumas and Perez (2023),
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`):

* **Definition 5 (`def:comb`)**: `CombDecomp` and `IsComb`.
* **Observation 3 (`obs:combmodules`)**: `C` is a module of `G \ R` and `R` is a module of `G \ C`.
* **Proposition 2 (`prop:unique`)**: `G[C ∪ R]` is trivially perfect and the decomposition
  `(V_p, V_f, C_1, ..., C_l, R_1, ..., R_l)` is uniquely determined.
* Ordered shaft/teeth lists `CombDecomp.Clist`, `CombDecomp.Rlist`, `ReducedRule4`, and
  cardinality-sum lemmas for prefixes and suffixes.
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph

universe u

/-! ### Definition 5 (`def:comb`), Proposition 2 (`prop:unique`), Observation 3 -/

/-- **Definition 5** (`def:comb`, [DPT23]): Explicit decomposition data certifying that `(C, R)`
is a *comb* of `G` with shaft `C = ⋃ C_i`, teeth `R = ⋃ R_i`, and external neighborhoods
`V_p, V_f` (disjoint). -/
structure CombDecomp {V : Type u} (G : SimpleGraph V) (C R : Set V) where
  /-- Number of critical cliques in the shaft / teeth in `R`. -/
  l : ℕ
  /-- A comb has at least one tooth/shaft clique. -/
  hl : 1 ≤ l
  /-- Ordered partition of the shaft `C` into critical cliques of `G`. -/
  Cpart : Fin l → Set V
  /-- Ordered partition of the teeth `R` into nonempty, non-adjacent trivially perfect modules. -/
  Rpart : Fin l → Set V
  /-- External vertices adjacent to both `C` and `R`. -/
  Vp : Set V
  /-- External vertices adjacent to `C` but not to `R`. -/
  Vf : Set V
  /-- `C` and `R` are disjoint. -/
  disj_CR : Disjoint C R
  /-- The shaft `C` is a clique. -/
  C_clique : G.IsClique C
  /-- Each `C_i` is a critical clique of `G`. -/
  Cpart_crit : ∀ i, IsCriticalClique G (Cpart i)
  /-- The `C_i` are pairwise disjoint. -/
  Cpart_disj : Pairwise fun i j ↦ Disjoint (Cpart i) (Cpart j)
  /-- `C = ⋃ i, C_i`. -/
  C_eq : C = ⋃ i, Cpart i
  /-- Each tooth `R_i` is nonempty. -/
  Rpart_nonempty : ∀ i, (Rpart i).Nonempty
  /-- The teeth `R_i` are pairwise disjoint. -/
  Rpart_disj : Pairwise fun i j ↦ Disjoint (Rpart i) (Rpart j)
  /-- Distinct teeth are non-adjacent. -/
  Rpart_nonadj : ∀ {i j}, i ≠ j → ∀ u ∈ Rpart i, ∀ v ∈ Rpart j, ¬ G.Adj u v
  /-- Each tooth induces a trivially perfect graph. -/
  Rpart_tp : ∀ i, IsTriviallyPerfect (G.induce (Rpart i))
  /-- Each tooth is a module of `G`. -/
  Rpart_mod : ∀ i, G.IsModule (Rpart i)
  /-- `R = ⋃ i, R_i`. -/
  R_eq : R = ⋃ i, Rpart i
  /-- Adjacency between shaft and teeth: `C_i` is complete to `R_j` iff `i ≤ j`. -/
  adj_C_R : ∀ i, ∀ x ∈ Cpart i, ∀ j, ∀ y ∈ Rpart j, G.Adj x y ↔ i ≤ j
  /-- `V_p` and `V_f` are disjoint. -/
  disj_Vp_Vf : Disjoint Vp Vf
  /-- `V_p` is disjoint from `C ∪ R`. -/
  disj_Vp_CR : Disjoint Vp (C ∪ R)
  /-- `V_f` is disjoint from `C ∪ R`. -/
  disj_Vf_CR : Disjoint Vf (C ∪ R)
  /-- Every shaft vertex has external neighborhood `V_p ∪ V_f`. -/
  ext_C : ∀ x ∈ C, {w | w ∉ C ∪ R ∧ G.Adj x w} = Vp ∪ Vf
  /-- Every tooth vertex has external neighborhood `V_p`. -/
  ext_R : ∀ y ∈ R, {w | w ∉ C ∪ R ∧ G.Adj y w} = Vp

/-- A pair `(C, R)` is a *comb* of `G` if it admits a `CombDecomp G C R`. -/
@[expose] def IsComb {V : Type u} (G : SimpleGraph V) (C R : Set V) : Prop :=
  Nonempty (CombDecomp G C R)

theorem CombDecomp.Cpart_subset {V : Type u} {G : SimpleGraph V} {C R : Set V}
    (D : CombDecomp G C R) (i : Fin D.l) : D.Cpart i ⊆ C := fun _ hx ↦ by
  rw [D.C_eq]; exact Set.mem_iUnion.mpr ⟨i, hx⟩

theorem CombDecomp.Rpart_subset {V : Type u} {G : SimpleGraph V} {C R : Set V}
    (D : CombDecomp G C R) (i : Fin D.l) : D.Rpart i ⊆ R := fun _ hx ↦ by
  rw [D.R_eq]; exact Set.mem_iUnion.mpr ⟨i, hx⟩

/-- **Observation 3** (`obs:combmodules`): In any comb `(C, R)`, `C` is a module of `G \ R` and
`R` is a module of `G \ C`. -/
theorem obs_combmodules {V : Type u} {G : SimpleGraph V} {C R : Set V}
    (D : CombDecomp G C R) :
    (G.induce Rᶜ).IsModule (Subtype.val ⁻¹' C) ∧
    (G.induce Cᶜ).IsModule (Subtype.val ⁻¹' R) := by
  constructor
  · intro x hx u v hu hv
    have hxCR : x.1 ∉ C ∪ R := fun h ↦ h.elim hx x.2
    have h1 : x.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj u.1 w} ↔ x.1 ∈ D.Vp ∪ D.Vf := by rw [D.ext_C u.1 hu]
    have h2 : x.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj v.1 w} ↔ x.1 ∈ D.Vp ∪ D.Vf := by rw [D.ext_C v.1 hv]
    simp only [Set.mem_ofPred_eq, hxCR, not_false_eq_true, true_and] at h1 h2
    change G.Adj x.1 u.1 ↔ G.Adj x.1 v.1
    rw [adj_comm, h1, ← h2, adj_comm]
  · intro x hx u v hu hv
    have hxCR : x.1 ∉ C ∪ R := fun h ↦ h.elim x.2 hx
    have h1 : x.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj u.1 w} ↔ x.1 ∈ D.Vp := by rw [D.ext_R u.1 hu]
    have h2 : x.1 ∈ {w | w ∉ C ∪ R ∧ G.Adj v.1 w} ↔ x.1 ∈ D.Vp := by rw [D.ext_R v.1 hv]
    simp only [Set.mem_ofPred_eq, hxCR, not_false_eq_true, true_and] at h1 h2
    change G.Adj x.1 u.1 ↔ G.Adj x.1 v.1
    rw [adj_comm, h1, ← h2, adj_comm]

/-- **Proposition 2 (Part 1)** (`prop:unique`, [DPT23]): For any comb `(C, R)` of `G`, the induced
subgraph `G[C ∪ R]` is trivially perfect. -/
theorem prop_unique_isTriviallyPerfect {V : Type u} {G : SimpleGraph V} {C R : Set V}
    (D : CombDecomp G C R) : IsTriviallyPerfect (G.induce (C ∪ R)) := by
  rw [isTriviallyPerfect_iff_isP4C4Free]
  have hC_idx : ∀ x ∈ C, ∃ i : Fin D.l, x ∈ D.Cpart i := by
    intro x hx; rw [D.C_eq] at hx; exact Set.mem_iUnion.mp hx
  have hR_idx : ∀ y ∈ R, ∃ i : Fin D.l, y ∈ D.Rpart i := by
    intro y hy; rw [D.R_eq] at hy; exact Set.mem_iUnion.mp hy
  have hR_free : ∀ i, IsP4C4Free (G.induce (D.Rpart i)) := fun i ↦
    isTriviallyPerfect_iff_isP4C4Free.mp (D.Rpart_tp i)
  have hno_in_single : ∀ (i : Fin D.l) (a b c d : V),
      a ∈ D.Rpart i → b ∈ D.Rpart i → c ∈ D.Rpart i → d ∈ D.Rpart i →
      (¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d)) ∧
      (¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
          ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ a ≠ c ∧ b ≠ d)) := by
    intro i a b c d ha hb hc hd
    refine ⟨fun h ↦ (hR_free i).1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ (hR_free i).2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
        ⟨h1, h2, h3, h4, h5, h6, Subtype.coe_ne_coe.mp h7, Subtype.coe_ne_coe.mp h8⟩⟩
  have hR_adj_same : ∀ {x y : V}, x ∈ R → y ∈ R → G.Adj x y →
      ∀ {i j}, x ∈ D.Rpart i → y ∈ D.Rpart j → i = j := by
    intro x y _ _ hxy i j hx hy
    by_contra hne
    exact D.Rpart_nonadj hne x hx y hy hxy
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
    change G.Adj a b at hab; change G.Adj b c at hbc; change G.Adj c d at hcd
    change ¬ G.Adj a c at hac; change ¬ G.Adj a d at had; change ¬ G.Adj b d at hbd
    have hne_ac : a ≠ c := fun h ↦ by subst h; exact had hcd
    have hne_ad : a ≠ d := fun h ↦ by subst h; exact hac hcd.symm
    have hne_bd : b ≠ d := fun h ↦ by subst h; exact had hab
    rcases ha with haC | haR <;> rcases hb with hbC | hbR <;>
      rcases hc with hcC | hcR <;> rcases hd with hdC | hdR
    · exact hac (D.C_clique haC hcC hne_ac)
    · exact hac (D.C_clique haC hcC hne_ac)
    · exact had (D.C_clique haC hdC hne_ad)
    · obtain ⟨ic, hic⟩ := hR_idx c hcR; obtain ⟨id, hid⟩ := hR_idx d hdR
      have heq := hR_adj_same hcR hdR hcd hic hid; subst heq
      obtain ⟨ib, hib⟩ := hC_idx b hbC
      exact hbd ((D.adj_C_R ib b hib ic d hid).mpr ((D.adj_C_R ib b hib ic c hic).mp hbc))
    · exact hac (D.C_clique haC hcC hne_ac)
    · exact hac (D.C_clique haC hcC hne_ac)
    · exact had (D.C_clique haC hdC hne_ad)
    · obtain ⟨ib, hib⟩ := hR_idx b hbR; obtain ⟨ic, hic⟩ := hR_idx c hcR
      obtain ⟨id, hid⟩ := hR_idx d hdR
      have h1 := hR_adj_same hbR hcR hbc hib hic; subst h1
      have h2 := hR_adj_same hcR hdR hcd hic hid; subst h2
      obtain ⟨ia, hia⟩ := hC_idx a haC
      exact hac ((D.adj_C_R ia a hia ib c hic).mpr ((D.adj_C_R ia a hia ib b hib).mp hab))
    · exact hbd (D.C_clique hbC hdC hne_bd)
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨id, hid⟩ := hR_idx d hdR
      obtain ⟨ib, hib⟩ := hC_idx b hbC; obtain ⟨ic, hic⟩ := hC_idx c hcC
      have hba : ib ≤ ia := (D.adj_C_R ib b hib ia a hia).mp hab.symm
      have hcd' : ic ≤ id := (D.adj_C_R ic c hic id d hid).mp hcd
      rcases le_total ia id with hle | hle
      · exact hbd ((D.adj_C_R ib b hib id d hid).mpr (hba.trans hle))
      · exact hac ((D.adj_C_R ic c hic ia a hia).mpr (hcd'.trans hle)).symm
    · exact hbd (D.C_clique hbC hdC hne_bd)
    · obtain ⟨ic, hic⟩ := hR_idx c hcR; obtain ⟨id, hid⟩ := hR_idx d hdR
      have heq := hR_adj_same hcR hdR hcd hic hid; subst heq
      obtain ⟨ib, hib⟩ := hC_idx b hbC
      exact hbd ((D.adj_C_R ib b hib ic d hid).mpr ((D.adj_C_R ib b hib ic c hic).mp hbc))
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ib, hib⟩ := hR_idx b hbR
      have heq := hR_adj_same haR hbR hab hia hib; subst heq
      obtain ⟨ic, hic⟩ := hC_idx c hcC
      exact hac ((D.adj_C_R ic c hic ia a hia).mpr ((D.adj_C_R ic c hic ia b hib).mp hbc.symm)).symm
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ib, hib⟩ := hR_idx b hbR
      have heq := hR_adj_same haR hbR hab hia hib; subst heq
      obtain ⟨ic, hic⟩ := hC_idx c hcC
      exact hac ((D.adj_C_R ic c hic ia a hia).mpr ((D.adj_C_R ic c hic ia b hib).mp hbc.symm)).symm
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ib, hib⟩ := hR_idx b hbR
      obtain ⟨ic, hic⟩ := hR_idx c hcR
      have h1 := hR_adj_same haR hbR hab hia hib; subst h1
      have h2 := hR_adj_same hbR hcR hbc hib hic; subst h2
      obtain ⟨id, hid⟩ := hC_idx d hdC
      exact hbd ((D.adj_C_R id d hid ia b hib).mpr ((D.adj_C_R id d hid ia c hic).mp hcd.symm)).symm
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ib, hib⟩ := hR_idx b hbR
      obtain ⟨ic, hic⟩ := hR_idx c hcR; obtain ⟨id, hid⟩ := hR_idx d hdR
      have h1 := hR_adj_same haR hbR hab hia hib; subst h1
      have h2 := hR_adj_same hbR hcR hbc hib hic; subst h2
      have h3 := hR_adj_same hcR hdR hcd hic hid; subst h3
      exact (hno_in_single ia a b c d hia hib hic hid).1 ⟨hab, hbc, hcd, hac, had, hbd⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
    change G.Adj a b at hab; change G.Adj b c at hbc; change G.Adj c d at hcd
    change G.Adj d a at hda; change ¬ G.Adj a c at hac; change ¬ G.Adj b d at hbd
    have hne_ac' : a ≠ c := Subtype.coe_ne_coe.mpr hne_ac
    have hne_bd' : b ≠ d := Subtype.coe_ne_coe.mpr hne_bd
    rcases ha with haC | haR <;> rcases hb with hbC | hbR <;>
      rcases hc with hcC | hcR <;> rcases hd with hdC | hdR
    · exact hac (D.C_clique haC hcC hne_ac')
    · exact hac (D.C_clique haC hcC hne_ac')
    · exact hbd (D.C_clique hbC hdC hne_bd')
    · obtain ⟨ic, hic⟩ := hR_idx c hcR; obtain ⟨id, hid⟩ := hR_idx d hdR
      have heq := hR_adj_same hcR hdR hcd hic hid; subst heq
      obtain ⟨ib, hib⟩ := hC_idx b hbC
      exact hbd ((D.adj_C_R ib b hib ic d hid).mpr ((D.adj_C_R ib b hib ic c hic).mp hbc))
    · exact hac (D.C_clique haC hcC hne_ac')
    · exact hac (D.C_clique haC hcC hne_ac')
    · obtain ⟨ib, hib⟩ := hR_idx b hbR; obtain ⟨ic, hic⟩ := hR_idx c hcR
      have heq := hR_adj_same hbR hcR hbc hib hic; subst heq
      obtain ⟨ia, hia⟩ := hC_idx a haC
      exact hac ((D.adj_C_R ia a hia ib c hic).mpr ((D.adj_C_R ia a hia ib b hib).mp hab))
    · obtain ⟨ib, hib⟩ := hR_idx b hbR; obtain ⟨ic, hic⟩ := hR_idx c hcR
      obtain ⟨id, hid⟩ := hR_idx d hdR
      have h1 := hR_adj_same hbR hcR hbc hib hic; subst h1
      have h2 := hR_adj_same hcR hdR hcd hic hid; subst h2
      obtain ⟨ia, hia⟩ := hC_idx a haC
      exact hac ((D.adj_C_R ia a hia ib c hic).mpr ((D.adj_C_R ia a hia ib b hib).mp hab))
    · exact hbd (D.C_clique hbC hdC hne_bd')
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨id, hid⟩ := hR_idx d hdR
      have heq := hR_adj_same haR hdR hda.symm hia hid; subst heq
      obtain ⟨ib, hib⟩ := hC_idx b hbC
      exact hbd ((D.adj_C_R ib b hib ia d hid).mpr ((D.adj_C_R ib b hib ia a hia).mp hab.symm))
    · exact hbd (D.C_clique hbC hdC hne_bd')
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ic, hic⟩ := hR_idx c hcR
      obtain ⟨id, hid⟩ := hR_idx d hdR
      have h1 := hR_adj_same haR hdR hda.symm hia hid
      have h2 := hR_adj_same hcR hdR hcd hic hid
      rw [h1] at hia
      obtain ⟨ib, hib⟩ := hC_idx b hbC
      exact hbd ((D.adj_C_R ib b hib id d hid).mpr ((D.adj_C_R ib b hib id a hia).mp hab.symm))
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ib, hib⟩ := hR_idx b hbR
      have heq := hR_adj_same haR hbR hab hia hib; subst heq
      obtain ⟨ic, hic⟩ := hC_idx c hcC
      exact hac ((D.adj_C_R ic c hic ia a hia).mpr ((D.adj_C_R ic c hic ia b hib).mp hbc.symm)).symm
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ib, hib⟩ := hR_idx b hbR
      obtain ⟨id, hid⟩ := hR_idx d hdR
      have h1 := hR_adj_same haR hbR hab hia hib; subst h1
      have h2 := hR_adj_same haR hdR hda.symm hia hid; subst h2
      obtain ⟨ic, hic⟩ := hC_idx c hcC
      exact hac ((D.adj_C_R ic c hic ia a hia).mpr ((D.adj_C_R ic c hic ia b hib).mp hbc.symm)).symm
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ib, hib⟩ := hR_idx b hbR
      obtain ⟨ic, hic⟩ := hR_idx c hcR
      have h1 := hR_adj_same haR hbR hab hia hib; subst h1
      have h2 := hR_adj_same hbR hcR hbc hib hic; subst h2
      obtain ⟨id, hid⟩ := hC_idx d hdC
      exact hbd ((D.adj_C_R id d hid ia b hib).mpr ((D.adj_C_R id d hid ia c hic).mp hcd.symm)).symm
    · obtain ⟨ia, hia⟩ := hR_idx a haR; obtain ⟨ib, hib⟩ := hR_idx b hbR
      obtain ⟨ic, hic⟩ := hR_idx c hcR; obtain ⟨id, hid⟩ := hR_idx d hdR
      have h1 := hR_adj_same haR hbR hab hia hib; subst h1
      have h2 := hR_adj_same hbR hcR hbc hib hic; subst h2
      have h3 := hR_adj_same hcR hdR hcd hic hid; subst h3
      exact (hno_in_single ia a b c d hia hib hic hid).2
        ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac', hne_bd'⟩

/-- **Proposition 2 (Part 2)** (`prop:unique`, [DPT23]): The sets `V_p` and `V_f`, and the
ordered partitions `(C_1, ..., C_l)` and `(R_1, ..., R_l)` of a comb `(C, R)` are uniquely
determined. -/
theorem prop_unique_decomp {V : Type u} {G : SimpleGraph V} {C R : Set V}
    (D₁ D₂ : CombDecomp G C R) :
    D₁.Vp = D₂.Vp ∧ D₁.Vf = D₂.Vf ∧
    ∃ (heq : D₁.l = D₂.l),
      (∀ i : Fin D₁.l, D₁.Cpart i = D₂.Cpart (i.cast heq)) ∧
      (∀ i : Fin D₁.l, D₁.Rpart i = D₂.Rpart (i.cast heq)) := by
  have hVp : D₁.Vp = D₂.Vp := by
    obtain ⟨y, hy⟩ := D₁.Rpart_nonempty ⟨0, D₁.hl⟩
    have hyR : y ∈ R := D₁.Rpart_subset _ hy
    rw [← D₁.ext_R y hyR, D₂.ext_R y hyR]
  have hVf : D₁.Vf = D₂.Vf := by
    obtain ⟨x, hx⟩ := (D₁.Cpart_crit ⟨0, D₁.hl⟩).1
    have hxC : x ∈ C := D₁.Cpart_subset _ hx
    have hunion : D₁.Vp ∪ D₁.Vf = D₂.Vp ∪ D₂.Vf := by
      rw [← D₁.ext_C x hxC, D₂.ext_C x hxC]
    ext w
    constructor
    · intro hw
      have hw' : w ∈ D₂.Vp ∪ D₂.Vf := hunion ▸ Or.inr hw
      exact hw'.resolve_left fun h ↦ Set.disjoint_left.mp D₁.disj_Vp_Vf (hVp ▸ h) hw
    · intro hw
      have hw' : w ∈ D₁.Vp ∪ D₁.Vf := hunion.symm ▸ Or.inr hw
      exact hw'.resolve_left fun h ↦ Set.disjoint_left.mp D₂.disj_Vp_Vf (hVp.symm ▸ h) hw
  have hC_nbr : ∀ (D : CombDecomp G C R) (i : Fin D.l) (x : V), x ∈ D.Cpart i →
      {y ∈ R | G.Adj x y} = ⋃ (j : Fin D.l) (_ : i ≤ j), D.Rpart j := by
    intro D i x hx
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hyR, hxy⟩
      rw [D.R_eq] at hyR
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyR
      exact ⟨j, (D.adj_C_R i x hx j y hj).mp hxy, hj⟩
    · rintro ⟨j, hij, hj⟩
      exact ⟨D.Rpart_subset j hj, (D.adj_C_R i x hx j y hj).mpr hij⟩
  have hC_strict : ∀ (D : CombDecomp G C R) {i₁ i₂ : Fin D.l} {x₁ x₂ : V},
      x₁ ∈ D.Cpart i₁ → x₂ ∈ D.Cpart i₂ →
      ({y ∈ R | G.Adj x₂ y} ⊂ {y ∈ R | G.Adj x₁ y} ↔ i₁ < i₂) := by
    intro D i₁ i₂ x₁ x₂ hx₁ hx₂
    rw [hC_nbr D i₁ x₁ hx₁, hC_nbr D i₂ x₂ hx₂]
    constructor
    · intro hss
      by_contra hnot
      have hle : i₂ ≤ i₁ := le_of_not_gt hnot
      have hsub : (⋃ (j : Fin D.l) (_ : i₁ ≤ j), D.Rpart j) ⊆
          ⋃ (j : Fin D.l) (_ : i₂ ≤ j), D.Rpart j := by
        intro y hy
        simp only [Set.mem_iUnion, exists_prop] at hy ⊢
        rcases hy with ⟨j, hj, hyj⟩
        exact ⟨j, hle.trans hj, hyj⟩
      exact hss.not_subset hsub
    · intro hlt
      refine ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Set.mem_iUnion, exists_prop] at hy ⊢
        rcases hy with ⟨j, hj, hyj⟩
        exact ⟨j, (le_of_lt hlt).trans hj, hyj⟩
      · obtain ⟨y, hy⟩ := D.Rpart_nonempty i₁
        have hy1 : y ∈ ⋃ (j : Fin D.l) (_ : i₁ ≤ j), D.Rpart j :=
          Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨le_rfl, hy⟩⟩
        have hy2 := hsub hy1
        simp only [Set.mem_iUnion, exists_prop] at hy2
        rcases hy2 with ⟨j, hij, hyj⟩
        have heq : i₁ = j := by
          by_contra hne; exact Set.disjoint_left.mp (D.Rpart_disj hne) hy hyj
        subst heq; exact absurd hij (not_le_of_gt hlt)
  have hmatch : ∀ i : Fin D₁.l, ∃ j : Fin D₂.l, D₁.Cpart i = D₂.Cpart j := by
    intro i
    obtain ⟨x, hx⟩ := (D₁.Cpart_crit i).1
    have hxC : x ∈ C := D₁.Cpart_subset i hx
    rw [D₂.C_eq] at hxC
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxC
    refine ⟨j, ?_⟩
    obtain ⟨u₁, hu₁⟩ := isCriticalClique_iff_exists_eq.mp (D₁.Cpart_crit i)
    obtain ⟨u₂, hu₂⟩ := isCriticalClique_iff_exists_eq.mp (D₂.Cpart_crit j)
    have h1 : TrueTwinEq G u₁ x := by rw [hu₁] at hx; exact hx
    have h2 : TrueTwinEq G u₂ x := by rw [hu₂] at hj; exact hj
    ext w
    rw [hu₁, hu₂]
    exact ⟨fun h ↦ h2.trans (h1.symm.trans h), fun h ↦ h1.trans (h2.symm.trans h)⟩
  choose φ hφ using hmatch
  have hmatch_rev : ∀ j : Fin D₂.l, ∃ i : Fin D₁.l, D₂.Cpart j = D₁.Cpart i := by
    intro j
    obtain ⟨x, hx⟩ := (D₂.Cpart_crit j).1
    have hxC : x ∈ C := D₂.Cpart_subset j hx
    rw [D₁.C_eq] at hxC
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxC
    refine ⟨i, ?_⟩
    obtain ⟨u₁, hu₁⟩ := isCriticalClique_iff_exists_eq.mp (D₁.Cpart_crit i)
    obtain ⟨u₂, hu₂⟩ := isCriticalClique_iff_exists_eq.mp (D₂.Cpart_crit j)
    have h1 : TrueTwinEq G u₁ x := by rw [hu₁] at hi; exact hi
    have h2 : TrueTwinEq G u₂ x := by rw [hu₂] at hx; exact hx
    ext w
    rw [hu₁, hu₂]
    exact ⟨fun h ↦ h1.trans (h2.symm.trans h), fun h ↦ h2.trans (h1.symm.trans h)⟩
  have hφ_strict : StrictMono φ := by
    intro i₁ i₂ hlt
    obtain ⟨x₁, hx₁⟩ := (D₁.Cpart_crit i₁).1
    obtain ⟨x₂, hx₂⟩ := (D₁.Cpart_crit i₂).1
    have hss := (hC_strict D₁ hx₁ hx₂).mpr hlt
    exact (hC_strict D₂ (hφ i₁ ▸ hx₁) (hφ i₂ ▸ hx₂)).mp hss
  have hφ_surj : Function.Surjective φ := by
    intro j
    obtain ⟨i, hi⟩ := hmatch_rev j
    refine ⟨i, ?_⟩
    by_contra hne
    obtain ⟨x, hx⟩ := (D₂.Cpart_crit j).1
    have hx1 : x ∈ D₂.Cpart (φ i) := hφ i ▸ hi ▸ hx
    exact Set.disjoint_left.mp (D₂.Cpart_disj hne) hx1 hx
  have hbij : Function.Bijective φ := ⟨hφ_strict.injective, hφ_surj⟩
  have hl_eq : D₁.l = D₂.l := by
    have := Fintype.card_of_bijective hbij
    simpa using this
  have hφ_eq : ∀ i : Fin D₁.l, φ i = i.cast hl_eq := by
    intro i
    have hcard_lt : ∀ a : Fin D₁.l, a.val ≤ (φ a).val := by
      intro a
      induction h : a.val generalizing a with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm : m < D₁.l := by omega
        have hlt : (⟨m, hm⟩ : Fin D₁.l) < a := by simp [Fin.lt_def, h]
        have h1 := ih ⟨m, hm⟩ rfl
        have h2 : (φ ⟨m, hm⟩).val < (φ a).val := hφ_strict hlt
        omega
    let e : Fin D₁.l ≃ Fin D₂.l := Equiv.ofBijective φ hbij
    have he_inv_strict : StrictMono e.symm := by
      intro b₁ b₂ hlt
      by_contra hnot
      have hle : e.symm b₂ ≤ e.symm b₁ := le_of_not_gt hnot
      have hle' : e (e.symm b₂) ≤ e (e.symm b₁) := hφ_strict.monotone hle
      rw [e.apply_symm_apply, e.apply_symm_apply] at hle'
      exact not_le_of_gt hlt hle'
    have hcard_lt_inv : ∀ b : Fin D₂.l, b.val ≤ (e.symm b).val := by
      intro b
      induction h : b.val generalizing b with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm : m < D₂.l := by omega
        have hlt : (⟨m, hm⟩ : Fin D₂.l) < b := by simp [Fin.lt_def, h]
        have h1 := ih ⟨m, hm⟩ rfl
        have h2 : (e.symm ⟨m, hm⟩).val < (e.symm b).val := he_inv_strict hlt
        omega
    have hle1 := hcard_lt i
    have hle2 := hcard_lt_inv (φ i)
    have hback : e.symm (φ i) = i := e.symm_apply_apply i
    rw [hback] at hle2
    exact Fin.ext (le_antisymm hle2 hle1)
  refine ⟨hVp, hVf, hl_eq, fun i ↦ (hφ i).trans (by rw [hφ_eq i]), fun i ↦ ?_⟩
  ext y
  have hmem_iff : ∀ (D : CombDecomp G C R) (k : Fin D.l),
      y ∈ D.Rpart k ↔ y ∈ R ∧
        (∀ x ∈ D.Cpart k, G.Adj x y) ∧
        (∀ k' : Fin D.l, k < k' → ∀ x ∈ D.Cpart k', ¬ G.Adj x y) := by
    intro D k
    constructor
    · intro hyk
      refine ⟨D.Rpart_subset k hyk, fun x hx ↦ (D.adj_C_R k x hx k y hyk).mpr le_rfl,
        fun k' hlt x hx hadj ↦ not_le_of_gt hlt ((D.adj_C_R k' x hx k y hyk).mp hadj)⟩
    · rintro ⟨hyR, h1, h2⟩
      rw [D.R_eq] at hyR
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyR
      obtain ⟨xk, hxk⟩ := (D.Cpart_crit k).1
      have hkj : k ≤ j := (D.adj_C_R k xk hxk j y hj).mp (h1 xk hxk)
      have hjk : ¬ k < j := by
        intro hlt
        obtain ⟨xj, hxj⟩ := (D.Cpart_crit j).1
        exact h2 j hlt xj hxj ((D.adj_C_R j xj hxj j y hj).mpr le_rfl)
      have heq : k = j := le_antisymm hkj (le_of_not_gt hjk)
      exact heq ▸ hj
  rw [hmem_iff D₁ i, hmem_iff D₂ (i.cast hl_eq)]
  have hC_eq_all : ∀ k : Fin D₁.l, D₁.Cpart k = D₂.Cpart (k.cast hl_eq) :=
    fun k ↦ (hφ k).trans (by rw [hφ_eq k])
  constructor
  · rintro ⟨hyR, h1, h2⟩
    refine ⟨hyR, fun x hx ↦ h1 x (hC_eq_all i ▸ hx), fun k' hlt x hx ↦ ?_⟩
    let k₁ : Fin D₁.l := k'.cast hl_eq.symm
    have hk'eq : k' = k₁.cast hl_eq := by ext; rfl
    rw [hk'eq] at hlt hx
    have hlt' : i < k₁ := hlt
    exact h2 k₁ hlt' x (hC_eq_all k₁ ▸ hx)
  · rintro ⟨hyR, h1, h2⟩
    refine ⟨hyR, fun x hx ↦ h1 x (hC_eq_all i ▸ hx), fun k' hlt x hx ↦ ?_⟩
    have hlt' : i.cast hl_eq < k'.cast hl_eq := hlt
    exact h2 (k'.cast hl_eq) hlt' x (hC_eq_all k' ▸ hx)

/-! ### Ordered shaft/teeth lists and packing cardinality helpers -/

/-- Ordered list of critical cliques of a comb's shaft as `Finset V`. -/
@[expose] noncomputable def CombDecomp.Clist {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) : List (Finset V) := by
  classical
  exact (List.finRange D.l).map fun i ↦ Finset.univ.filter (· ∈ D.Cpart i)

/-- Ordered list of teeth of a comb as `Finset V`. -/
@[expose] noncomputable def CombDecomp.Rlist {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) : List (Finset V) := by
  classical
  exact (List.finRange D.l).map fun i ↦ Finset.univ.filter (· ∈ D.Rpart i)

theorem CombDecomp.length_Clist {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) : D.Clist.length = D.l := by
  simp [CombDecomp.Clist]

theorem CombDecomp.length_Rlist {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) : D.Rlist.length = D.l := by
  simp [CombDecomp.Rlist]

theorem CombDecomp.card_getElem_Clist {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) (i : ℕ) (hi : i < D.Clist.length) :
    D.Clist[i].card = (D.Cpart ⟨i, D.length_Clist ▸ hi⟩).ncard := by
  classical
  simp only [CombDecomp.Clist, List.getElem_map, List.getElem_finRange]
  rw [← Set.ncard_coe_finset]
  exact congrArg Set.ncard (by ext x; simp)

theorem CombDecomp.card_getElem_Rlist {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) (i : ℕ) (hi : i < D.Rlist.length) :
    D.Rlist[i].card = (D.Rpart ⟨i, D.length_Rlist ▸ hi⟩).ncard := by
  classical
  simp only [CombDecomp.Rlist, List.getElem_map, List.getElem_finRange]
  rw [← Set.ncard_coe_finset]
  exact congrArg Set.ncard (by ext x; simp)

theorem CombDecomp.map_card_Clist {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) :
    D.Clist.map Finset.card = (List.finRange D.l).map fun i ↦ (D.Cpart i).ncard := by
  refine List.ext_getElem (by simp [D.length_Clist]) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange]
  exact D.card_getElem_Clist i (by simpa using hi1)

theorem CombDecomp.map_card_Rlist {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) :
    D.Rlist.map Finset.card = (List.finRange D.l).map fun i ↦ (D.Rpart i).ncard := by
  refine List.ext_getElem (by simp [D.length_Rlist]) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange]
  exact D.card_getElem_Rlist i (by simpa using hi1)

/-- An instance is *reduced under Rule 4* if for every comb `(C, R)` and any disjoint
`(2k + 1)`-packings `p_a` of `Clist` and `p_b` of `Clist.reverse`, there is nothing strictly
between them (`p_a + p_b = D.l`). -/
@[expose] def ReducedRule4 {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ {C R : Set V} (D : CombDecomp G C R) (pa pb : ℕ),
    IsRPacking D.Clist (2 * k + 1) pa →
    IsRPacking D.Clist.reverse (2 * k + 1) pb →
    pa + pb ≤ D.l → pa + pb = D.l

/-- Helper: sum of sizes of the first `p` parts in a pairwise-disjoint indexed family. -/
theorem sum_map_card_take_family {V : Type u} [Fintype V] {l : ℕ}
    (P : Fin l → Set V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (p : ℕ) (_hp : p ≤ l) :
    ((((List.finRange l).map fun i ↦
        @Finset.filter V (· ∈ P i) (Classical.decPred _) Finset.univ).take p).map Finset.card).sum =
      (⋃ (i : Fin l) (_ : i.val < p), P i).ncard := by
  classical
  have h1 : (((List.finRange l).map fun i ↦
        @Finset.filter V (· ∈ P i) (Classical.decPred _) Finset.univ).take p).map Finset.card =
      ((List.finRange l).take p).map fun i ↦ (Finset.univ.filter (· ∈ P i)).card := by
    rw [← List.map_take, List.map_map]; rfl
  rw [h1]
  let idx : Finset (Fin l) := Finset.univ.filter fun i : Fin l ↦ i.val < p
  have hnodup : ((List.finRange l).take p).Nodup := (List.nodup_finRange l).take
  have htoFinset : ((List.finRange l).take p).toFinset = idx := by
    ext i
    simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro hi
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
      have hklen : k < p := by
        have := List.length_take_le p (List.finRange l)
        omega
      simp only [List.getElem_take, List.getElem_finRange] at hget
      rw [← hget]; exact hklen
    · intro hi
      refine List.mem_of_getElem (i := i.val) (h := by simp; omega) ?_
      simp
  rw [← List.sum_toFinset _ hnodup, htoFinset, ← Finset.card_biUnion]
  · rw [← Set.ncard_coe_finset]
    congr 1; ext v
    simp [idx]
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact Set.disjoint_left.mp (hdisj hne)
      (Finset.mem_filter.mp hvi).2 (Finset.mem_filter.mp hvj).2

/-- Helper: sum of sizes of the last `p` parts in a pairwise-disjoint indexed family. -/
theorem sum_map_card_take_reverse_family {V : Type u} [Fintype V] {l : ℕ}
    (P : Fin l → Set V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (p : ℕ) (hp : p ≤ l) :
    (((((List.finRange l).map fun i ↦
        @Finset.filter V (· ∈ P i) (Classical.decPred _) Finset.univ).reverse).take p).map
        Finset.card).sum =
      (⋃ (i : Fin l) (_ : l - p ≤ i.val), P i).ncard := by
  classical
  have h1 : ((((List.finRange l).map fun i ↦
        @Finset.filter V (· ∈ P i) (Classical.decPred _) Finset.univ).reverse).take p).map
        Finset.card =
      (((List.finRange l).reverse).take p).map fun i ↦ (Finset.univ.filter (· ∈ P i)).card := by
    rw [← List.map_reverse, ← List.map_take, List.map_map]; rfl
  rw [h1]
  let idx : Finset (Fin l) := Finset.univ.filter fun i : Fin l ↦ l - p ≤ i.val
  have hnodup : (((List.finRange l).reverse).take p).Nodup :=
    (List.nodup_reverse.mpr (List.nodup_finRange l)).take
  have htoFinset : (((List.finRange l).reverse).take p).toFinset = idx := by
    ext i
    simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro hi
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
      have hklen : k < p := by
        have := List.length_take_le p (List.finRange l).reverse
        omega
      simp only [List.getElem_take, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange] at hget
      have hval : i.val = l - 1 - k := congrArg Fin.val hget.symm
      omega
    · intro hi
      refine List.mem_of_getElem (i := l - 1 - i.val) (h := by simp; omega) ?_
      simp only [List.getElem_take, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange]
      ext; simp; omega
  rw [← List.sum_toFinset _ hnodup, htoFinset, ← Finset.card_biUnion]
  · rw [← Set.ncard_coe_finset]
    congr 1; ext v
    simp [idx]
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact Set.disjoint_left.mp (hdisj hne)
      (Finset.mem_filter.mp hvi).2 (Finset.mem_filter.mp hvj).2

theorem CombDecomp.sum_map_card_Clist_take {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) (p : ℕ) (hp : p ≤ D.l) :
    ((D.Clist.take p).map Finset.card).sum =
      (⋃ (i : Fin D.l) (_ : i.val < p), D.Cpart i).ncard := by
  classical
  simpa [CombDecomp.Clist] using sum_map_card_take_family D.Cpart D.Cpart_disj p hp

theorem CombDecomp.sum_map_card_Clist_reverse_take {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) (p : ℕ) (hp : p ≤ D.l) :
    ((D.Clist.reverse.take p).map Finset.card).sum =
      (⋃ (i : Fin D.l) (_ : D.l - p ≤ i.val), D.Cpart i).ncard := by
  classical
  simpa [CombDecomp.Clist] using sum_map_card_take_reverse_family D.Cpart D.Cpart_disj p hp

theorem CombDecomp.sum_map_card_Rlist_take {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) (p : ℕ) (hp : p ≤ D.l) :
    ((D.Rlist.take p).map Finset.card).sum =
      (⋃ (i : Fin D.l) (_ : i.val < p), D.Rpart i).ncard := by
  classical
  simpa [CombDecomp.Rlist] using sum_map_card_take_family D.Rpart D.Rpart_disj p hp

theorem CombDecomp.sum_map_card_Rlist_reverse_take {V : Type u} [Fintype V] {G : SimpleGraph V}
    {C R : Set V} (D : CombDecomp G C R) (p : ℕ) (hp : p ≤ D.l) :
    ((D.Rlist.reverse.take p).map Finset.card).sum =
      (⋃ (i : Fin D.l) (_ : D.l - p ≤ i.val), D.Rpart i).ncard := by
  classical
  simpa [CombDecomp.Rlist] using sum_map_card_take_reverse_family D.Rpart D.Rpart_disj p hp

end Papers.arxiv_2306_16899

end
