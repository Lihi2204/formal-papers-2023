module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MacKenzie Carr, Eun-Kyung Cho, Nicholas
   Crawford, Vesna Iršič, Leilani Pai, Rebecca Robinson, "On the interval coloring impropriety
   of graphs", arXiv:2312.14881, https://arxiv.org/abs/2312.14881. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.K4MinorFree
public import PaperLib.Combinatorics.GraphMinor.PumpkinBlock
public import PaperLib.Combinatorics.IntervalEdgeColoring.ImproprietyBounds
public import PaperLib.Combinatorics.IntervalEdgeColoring.ImproprietyPillar
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian

import Mathlib.Tactic.Abel
import Papers.arxiv_2312_14881.Defs
import Papers.arxiv_2312_14881.Preliminaries

/-!
# Interval Coloring Impropriety of Outerplanar Graphs (`arXiv:2312.14881`, Section 5)

Formalizes Section 5 (`May_30_Interval_Coloring.tex:793-888`) of `arXiv:2312.14881v1`:
- Degree-`2` structural lemma on `2`-connected outerplanar graphs,
- Minimal-counterexample `2`-connectedness reduction (Claim 1 inside `\label{thm:D5}`),
- Main outerplanar bound `μ_int(G) ≤ ⌈Δ(G) / 5⌉` for `Δ(G) ≥ 6`,
- Consequence `μ_int(G) ≤ 2` for outerplanar graphs with `Δ(G) ≤ 10`,
- Casselgren--Petrosyan bound `μ_int(G) ≤ ⌈Δ(G) / 4⌉ + 1`,
- Conditional consequence of `SimpleGraph.OuterplanarImproperIntervalConjecture` and odd-cycle
  sharpness (`μ_int(C_{2k+1}) = 2`).

## Source correspondence

Corresponds to Section 5 (`May_30_Interval_Coloring.tex:793-888`) of `arXiv:2312.14881v1`:
- `\label{lem:2con}` (`May_30_Interval_Coloring.tex:812-823`):
  `exists_deg_two_adj_deg_le_four_of_isOuterplanar`,
  `exists_deg_two_triangle_deg_le_four_of_isOuterplanar`.
- `\label{thm:D5}` and Claim 1 (`May_30_Interval_Coloring.tex:825-887`):
  `intervalColoringImpropriety_le_of_not_isVertexConnected_two`,
  `intervalColoringImpropriety_le_ceil_fifth_of_isOuterplanar`.
- `\label{conj:outerplanar}` (`May_30_Interval_Coloring.tex:802-810`):
  `intervalColoringImpropriety_le_two_of_outerplanarConjecture`,
  `intervalColoringImpropriety_le_two_of_isOuterplanar_of_maxDegree_le_ten`,
  `sharpness_outerplanarConjecture_odd_cycle`.
- `\label{thm:D4}` (`May_30_Interval_Coloring.tex:798-800`):
  `intervalColoringImpropriety_le_ceil_fourth_add_one_of_isOuterplanar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

/-! ### Light `2`-vertices in `2`-connected outerplanar graphs -/

section TwoConnectedLemma

private lemma adj_add_one_of_noncrossingInterval_close {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {H : SimpleGraph (Fin m)} (hNI : H.IsNoncrossingInterval)
    (hclose : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) (i : Fin m) :
    H.Adj i (i + 1) := by
  have h1val : (1 : Fin m).val = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  let zeroFin : Fin m := ⟨0, by omega⟩
  let lastFin : Fin m := ⟨m - 1, by omega⟩
  have hclose' : H.Adj lastFin zeroFin := hclose.symm
  by_cases hi : i.val + 1 < m
  · have heq : i + 1 = ⟨i.val + 1, hi⟩ := Fin.ext (by
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hi])
    rw [heq]
    exact hNI.adj_succ i hi
  · have hi_last : i = lastFin := Fin.ext (by dsimp [lastFin]; omega)
    have h1_zero : lastFin + 1 = zeroFin := Fin.ext (by
      rw [Fin.val_add, h1val]
      dsimp [lastFin, zeroFin]
      rw [show m - 1 + 1 = m by omega, Nat.mod_self])
    rw [hi_last, h1_zero]
    exact hclose'

private lemma pred_ne_succ_fin {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    i - 1 ≠ i + 1 := by
  intro heq
  have hsub : (i + 1) - (i - 1) = (1 : Fin m) + 1 := by abel
  have hzero : (1 : Fin m) + 1 = 0 := by rw [← hsub, heq, sub_self]
  have h1val : (1 : Fin m).val = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval := congrArg Fin.val hzero
  rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
  omega

/-- Every finite `2`-vertex-connected outerplanar graph `G` has a vertex `v` of degree `2`
adjacent to a vertex `u` of degree at most `4`. -/
theorem exists_deg_two_adj_deg_le_four_of_isOuterplanar
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    ∃ v u : V, G.degree v = 2 ∧ G.Adj v u ∧ G.degree u ≤ 4 := by
  classical
  have hcard_enat : 3 ≤ ENat.card V := (isVertexConnected_two_iff_isBiconnected.mp h2).1
  rw [ENat.card_eq_coe_natCard] at hcard_enat
  have hm3 : 3 ≤ Nat.card V := by exact_mod_cast hcard_enat
  have hne_zero : NeZero (Nat.card V) := ⟨by omega⟩
  have hm_fintype : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  obtain ⟨e, -, hNI, hclose⟩ := hO.exists_noncrossingInterval_equiv_of_isVertexConnected h2 v₀
  let H : SimpleGraph (Fin (Nat.card V)) := G.comap e.toEmbedding
  let iso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hH_out : H.IsOuterplanar := iso.isOuterplanar_iff.mpr hO
  have hH_k4 : H.IsK4MinorFree := hH_out.not_isMinor_completeGraph_fin4
  have hadj_succ : ∀ i : Fin (Nat.card V), H.Adj i (i + 1) :=
    adj_add_one_of_noncrossingInterval_close hm3 hNI hclose
  have hadj_pred : ∀ i : Fin (Nat.card V), H.Adj i (i - 1) := fun i ↦ by
    have h := hadj_succ (i - 1)
    rw [sub_add_cancel] at h
    exact h.symm
  have hpair_sub : ∀ i : Fin (Nat.card V),
      ({i - 1, i + 1} : Finset (Fin (Nat.card V))) ⊆ H.neighborFinset i := by
    intro i x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact hadj_pred i
    · exact hadj_succ i
  have hdeg_ge2 : ∀ i : Fin (Nat.card V), 2 ≤ H.degree i := fun i ↦ by
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_pair (pred_ne_succ_fin hm3 i)]
    exact Finset.card_le_card (hpair_sub i)
  have hnb_of_deg2 : ∀ v : Fin (Nat.card V),
      H.degree v = 2 → H.neighborFinset v = {v - 1, v + 1} := by
    intro v hv
    refine (Finset.eq_of_subset_of_card_le (hpair_sub v) ?_).symm
    rw [H.card_neighborFinset_eq_degree, hv, Finset.card_pair (pred_ne_succ_fin hm3 v)]
  by_contra hno
  push Not at hno
  have hH_ge5 : ∀ v u : Fin (Nat.card V), H.degree v = 2 → H.Adj v u → 5 ≤ H.degree u := by
    intro v u hv hvu
    have hGv : G.degree (iso v) = 2 := by rw [iso.degree_eq]; exact hv
    have hGu : 4 < G.degree (iso u) := hno (iso v) (iso u) hGv (iso.map_adj_iff.mpr hvu)
    rw [iso.degree_eq] at hGu
    omega
  have hex_deg2 : ∃ v : Fin (Nat.card V), H.degree v = 2 := by
    by_cases hm4 : 4 ≤ Nat.card V
    · obtain ⟨v, hv⟩ := hH_k4.exists_degree_le_two (by simpa using hm4)
      have hv2 := hdeg_ge2 v
      exact ⟨v, by omega⟩
    · have h0_le2 : H.degree ⟨0, by omega⟩ ≤ 2 := by
        have hlt := H.degree_lt_card_verts ⟨0, by omega⟩
        simp only [Fintype.card_fin] at hlt
        omega
      have h0_ge2 := hdeg_ge2 ⟨0, by omega⟩
      exact ⟨⟨0, by omega⟩, by omega⟩
  obtain ⟨v₁, hv₁⟩ := hex_deg2
  let u₁ : Fin (Nat.card V) := v₁ + 1
  have hu₁_deg5 : 5 ≤ H.degree u₁ := hH_ge5 v₁ u₁ hv₁ (hadj_succ v₁)
  let Sc : Set (Fin (Nat.card V)) := {v : Fin (Nat.card V) | H.degree v ≠ 2}
  have hu₁_Sc : u₁ ∈ Sc := by
    change H.degree u₁ ≠ 2
    omega
  have hSc_deg3 : ∀ x : Sc, 3 ≤ (H.induce Sc).degree x := by
    intro x
    have hx_not2 : H.degree x.1 ≠ 2 := x.2
    have hx_ge2 := hdeg_ge2 x.1
    by_cases hexS : ∃ y : Fin (Nat.card V), H.Adj x.1 y ∧ H.degree y = 2
    · obtain ⟨y₀, hxy₀, hy₀⟩ := hexS
      have hx_ge5 : 5 ≤ H.degree x.1 := hH_ge5 y₀ x.1 hy₀ hxy₀.symm
      have hsub : H.neighborFinset x.1 ⊆
          ({x.1 - 1, x.1 + 1} : Finset (Fin (Nat.card V))) ∪
            ((H.induce Sc).neighborFinset x).map (Function.Embedding.subtype _) := by
        intro y hy
        have hxy : H.Adj x.1 y := (H.mem_neighborFinset x.1 y).mp hy
        rw [Finset.mem_union]
        by_cases hy2 : H.degree y = 2
        · left
          have hx_in : x.1 ∈ ({y - 1, y + 1} : Finset (Fin (Nat.card V))) :=
            hnb_of_deg2 y hy2 ▸ (H.mem_neighborFinset y x.1).mpr hxy.symm
          rw [Finset.mem_insert, Finset.mem_singleton] at hx_in ⊢
          rcases hx_in with hx1 | hx2
          · right
            rw [hx1, sub_add_cancel]
          · left
            rw [hx2, add_sub_cancel_right]
        · right
          rw [Finset.mem_map]
          exact ⟨⟨y, hy2⟩, ((H.induce Sc).mem_neighborFinset x ⟨y, hy2⟩).mpr hxy, rfl⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [H.card_neighborFinset_eq_degree, Finset.card_map,
        (H.induce Sc).card_neighborFinset_eq_degree,
        Finset.card_pair (pred_ne_succ_fin hm3 x.1)] at hcard
      omega
    · push Not at hexS
      have hsub : H.neighborFinset x.1 ⊆
          ((H.induce Sc).neighborFinset x).map (Function.Embedding.subtype _) := by
        intro y hy
        have hxy : H.Adj x.1 y := (H.mem_neighborFinset x.1 y).mp hy
        have hy_not2 : y ∈ Sc := hexS y hxy
        rw [Finset.mem_map]
        exact ⟨⟨y, hy_not2⟩, ((H.induce Sc).mem_neighborFinset x ⟨y, hy_not2⟩).mpr hxy, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [H.card_neighborFinset_eq_degree, Finset.card_map,
        (H.induce Sc).card_neighborFinset_eq_degree] at hcard
      omega
  have hSc_card4 : 4 ≤ Fintype.card Sc := by
    let u' : Sc := ⟨u₁, hu₁_Sc⟩
    have hu'_deg3 := hSc_deg3 u'
    have hlt := (H.induce Sc).degree_lt_card_verts u'
    omega
  obtain ⟨z, hz_le2⟩ := (hH_k4.induce Sc).exists_degree_le_two hSc_card4
  have hz_ge3 := hSc_deg3 z
  omega

/-- If `G` is a finite `2`-vertex-connected outerplanar graph in which every `2`-vertex lies on a
`3`-cycle, then `G` has a `2`-vertex `v` on a `3`-cycle `vuw` with `G.degree u ≤ 4`. -/
theorem exists_deg_two_triangle_deg_le_four_of_isOuterplanar
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2)
    (h3cyc : ∀ v : V, G.degree v = 2 → ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    ∃ v u w : V, G.degree v = 2 ∧ G.Adj v u ∧ G.Adj v w ∧ G.Adj u w ∧ G.degree u ≤ 4 := by
  classical
  obtain ⟨v, u, hv2, hvu, hu4⟩ := exists_deg_two_adj_deg_le_four_of_isOuterplanar hO h2
  obtain ⟨a, b, hva, hvb, hab⟩ := h3cyc v hv2
  have hNcard : (G.neighborFinset v).card = 2 := by
    rw [G.card_neighborFinset_eq_degree, hv2]
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have hN_eq : G.neighborFinset v = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [hNcard, Finset.card_pair hab.ne]
  have hu_mem : u ∈ ({a, b} : Finset V) := hN_eq ▸ (G.mem_neighborFinset v u).mpr hvu
  rw [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with hua | hub
  · subst hua
    exact ⟨v, u, b, hv2, hva, hvb, hab, hu4⟩
  · subst hub
    exact ⟨v, u, a, hv2, hvb, hva, hab.symm, hu4⟩

end TwoConnectedLemma

/-! ### Graph surgery helpers and main `⌈Δ(G) / 5⌉` outerplanar theorem -/

section MainOuterplanarBound

private lemma degree_eq_ncard_neighborSet {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (w : W) :
    H.degree w = (H.neighborSet w).ncard := by
  change (H.neighborFinset w).card = (H.neighborSet w).ncard
  rw [← Set.ncard_coe_finset, H.coe_neighborFinset]

private lemma ncard_neighborSet_induce_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (U : Set V) (u : U) :
    ((G.induce U).neighborSet u).ncard ≤ (G.neighborSet u.1).ncard := by
  rw [← Subtype.coe_injective.injOn.ncard_image]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨w, hw, rfl⟩
  exact hw

private lemma ncard_neighborSet_induce_ne_add_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} {u : {x : V | x ≠ v}} (hadj : G.Adj v u.1) :
    ((G.induce {x : V | x ≠ v}).neighborSet u).ncard + 1 = (G.neighborSet u.1).ncard := by
  have himg :
      Subtype.val '' (G.induce {x : V | x ≠ v}).neighborSet u = G.neighborSet u.1 \ {v} := by
    ext y
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Set.mem_sdiff, Set.mem_singleton_iff,
      Subtype.exists]
    exact ⟨fun ⟨w, hw, huw, hwy⟩ ↦ ⟨hwy ▸ huw, hwy ▸ hw⟩, fun ⟨huy, hyv⟩ ↦ ⟨y, hyv, huy, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  exact Set.ncard_sdiff_singleton_add_one hadj.symm (Set.toFinite _)

private lemma natCard_subtype_ne_lt {V : Type*} [Finite V] (v : V) :
    Nat.card {x : V | x ≠ v} < Nat.card V := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h ↦ h (Set.mem_univ v) rfl⟩ Set.finite_univ

/-- Reduction of Claim 1: if a finite nonempty graph `G` on at least `3` vertices is not
`2`-vertex-connected and every induced subgraph on strictly fewer vertices has interval coloring
impropriety at most `k`, then `G.intervalColoringImpropriety ≤ k`. -/
theorem intervalColoringImpropriety_le_of_not_isVertexConnected_two
    {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hcard3 : 3 ≤ Nat.card V) (hnot2 : ¬ G.IsVertexConnected 2)
    (hsub : ∀ U : Set V, Nat.card U < Nat.card V →
      (G.induce U).intervalColoringImpropriety ≤ k) :
    G.intervalColoringImpropriety ≤ k := by
  have hne : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
  have hnot_bi : ¬ G.IsBiconnected := fun hbi ↦ hnot2 <| by
    rw [isVertexConnected_two_iff_isBiconnected]
    refine ⟨?_, hbi⟩
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcard3
  obtain ⟨U₁, U₂, v, hcov, hinter, hno_adj, hc₁, hc₂⟩ :=
    exists_separation_of_not_isBiconnected hnot_bi
  exact (intervalColoringImpropriety_le_max_of_separation hcov hinter hno_adj).trans
    (max_le (hsub U₁ hc₁) (hsub U₂ hc₂))

private def addChordGraph {W : Type*} (H : SimpleGraph W) (a b : W) : SimpleGraph W where
  Adj x y := H.Adj x y ∨ (x ≠ y ∧ s(x, y) = s(a, b))
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inl h.symm)
    fun ⟨hne, he⟩ ↦ Or.inr ⟨hne.symm, Sym2.eq_swap.trans he⟩⟩
  loopless := ⟨fun x h ↦ h.elim (H.loopless.irrefl x) fun ⟨hne, _⟩ ↦ hne rfl⟩

private noncomputable def addChordInduceNeIso {V : Type*} (G : SimpleGraph V) (v : V)
    (a b : {x : V | x ≠ v}) (hvb : G.Adj v b.1)
    (hv_nb : ∀ z : {x : V | x ≠ v}, G.Adj v z.1 → z = a ∨ z = b) :
    addChordGraph (G.induce {x : V | x ≠ v}) a b ≃g G.contractEdge s(v, a.1) := by
  classical
  refine
    { toFun := fun x ↦ contractProj s(v, a.1) x.1
      invFun := Quotient.lift
        (fun x ↦ if hx : x = v then a else ⟨x, hx⟩) ?_
      left_inv := fun x ↦ by
        rw [contractProj_def, Quotient.lift_mk]; simp [show x.1 ≠ v from x.2]
      right_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c; rw [Quotient.lift_mk]
        by_cases hxv : x = v <;>
          simp only [hxv, ↓reduceDIte, ← contractProj_def, contractProj_eq_iff]
        exact Or.inr Sym2.eq_swap
      map_rel_iff' := ?_ }
  · rintro x y (rfl | hpair)
    · rfl
    · rcases Sym2.eq_iff.mp hpair with ⟨hxv, hya⟩ | ⟨hxa, hyv⟩
      · have hyv : y ≠ v := fun h ↦ a.2 (hya.symm.trans h)
        simp only [hxv, hyv, ↓reduceDIte]; exact Subtype.ext hya.symm
      · have hxv : x ≠ v := fun h ↦ a.2 (hxa.symm.trans h)
        simp only [hxv, hyv, ↓reduceDIte]; exact Subtype.ext hxa
  · intro x y
    have hproj : contractProj s(v, a.1) x.1 = contractProj s(v, a.1) y.1 ↔ x = y := by
      rw [contractProj_eq_iff]
      refine ⟨fun h ↦ h.elim Subtype.ext fun hpair ↦ ?_, fun h ↦ Or.inl (congrArg Subtype.val h)⟩
      rcases Sym2.eq_iff.mp hpair with ⟨hxv, _⟩ | ⟨_, hyv⟩ <;>
        first | exact False.elim (x.2 hxv) | exact False.elim (y.2 hyv)
    change (G.contractEdge s(v, a.1)).Adj (contractProj s(v, a.1) x.1)
      (contractProj s(v, a.1) y.1) ↔ (addChordGraph (G.induce {x : V | x ≠ v}) a b).Adj x y
    rw [contractEdge_adj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hcne, p, q, hpq, hp, hq⟩
      have hxne : x ≠ y := fun h ↦ hcne (hproj.mpr h)
      have hcases : ∀ {z : {x : V | x ≠ v}} {r : V},
          contractProj s(v, a.1) r = contractProj s(v, a.1) z.1 → r = z.1 ∨ (r = v ∧ z = a) := by
        intro z r hr; rcases contractProj_eq_iff.mp hr with rfl | hpair
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨hrv, hza⟩ | ⟨_, hzv⟩ <;>
            first | exact Or.inr ⟨hrv, Subtype.ext hza⟩ | exact False.elim (z.2 hzv)
      rcases hcases hp with rfl | ⟨rfl, rfl⟩ <;> rcases hcases hq with rfl | ⟨rfl, rfl⟩
      · exact Or.inl hpq
      · exact (hv_nb x hpq.symm).elim (fun h ↦ False.elim (hxne h))
          fun hxb ↦ Or.inr ⟨hxne, by rw [hxb, Sym2.eq_swap]⟩
      · exact (hv_nb y hpq).elim (fun h ↦ False.elim (hxne h.symm))
          fun hyb ↦ Or.inr ⟨hxne, by rw [hyb]⟩
      · exact False.elim (hpq.ne rfl)
    · rintro (hxy | ⟨hxne, hpair⟩)
      · exact ⟨(hproj.not).mpr hxy.ne, x.1, y.1, hxy, rfl, rfl⟩
      · rcases Sym2.eq_iff.mp hpair with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact ⟨(hproj.not).mpr hxne, v, b.1, hvb,
            contractProj_eq_iff.mpr (Or.inr (by rw [hxa])), by rw [hyb]⟩
        · exact ⟨(hproj.not).mpr hxne, b.1, v, hvb.symm,
            by rw [hxb], contractProj_eq_iff.mpr (Or.inr (by rw [hya]))⟩

private lemma ncard_neighborSet_addChord_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} {u w : {x : V | x ≠ v}}
    (huw_not : ¬ G.Adj u.1 w.1) (hu : G.Adj v u.1) (hw : G.Adj v w.1)
    (z : {x : V | x ≠ v}) :
    ((addChordGraph (G.induce {x : V | x ≠ v}) u w).neighborSet z).ncard ≤
      (G.neighborSet z.1).ncard := by
  let H₀ := G.induce {x : V | x ≠ v}
  let H' := addChordGraph H₀ u w
  by_cases hzu : z = u
  · have hsub : H'.neighborSet z ⊆ insert w (H₀.neighborSet z) := by
      intro y hy
      rw [Set.mem_insert_iff, H₀.mem_neighborSet]
      rcases hy with hy0 | ⟨hne, hpair⟩
      · exact Or.inr hy0
      · rw [hzu] at hpair
        rcases Sym2.eq_iff.mp hpair with ⟨_, hyw⟩ | ⟨huz, hyu⟩
        · exact Or.inl hyw
        · exact False.elim (hne (hzu.trans hyu.symm))
    have hw_not : w ∉ H₀.neighborSet z := fun hw0 ↦ huw_not (hzu ▸ hw0)
    have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_insert_of_notMem hw_not (Set.toFinite _)).le
    have hdeg := ncard_neighborSet_induce_ne_add_one (u := z) (hzu.symm ▸ hu)
    exact hc.trans_eq hdeg
  · by_cases hzw : z = w
    · have hsub : H'.neighborSet z ⊆ insert u (H₀.neighborSet z) := by
        intro y hy
        rw [Set.mem_insert_iff, H₀.mem_neighborSet]
        rcases hy with hy0 | ⟨hne, hpair⟩
        · exact Or.inr hy0
        · rw [hzw] at hpair
          rcases Sym2.eq_iff.mp hpair with ⟨hwu, _⟩ | ⟨_, hyu⟩
          · exact False.elim (hzu (hzw.trans hwu))
          · exact Or.inl hyu
      have hu_not : u ∉ H₀.neighborSet z := fun hu0 ↦ by
        have hwu : G.Adj z.1 u.1 := hu0
        exact huw_not (hzw ▸ hwu.symm)
      have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_insert_of_notMem hu_not (Set.toFinite _)).le
      have hdeg := ncard_neighborSet_induce_ne_add_one (u := z) (hzw.symm ▸ hw)
      exact hc.trans_eq hdeg
    · have hsub : H'.neighborSet z ⊆ H₀.neighborSet z := by
        intro y hy
        rcases hy with hy0 | ⟨_, hpair⟩
        · exact hy0
        · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact False.elim (hzu h1)
          · exact False.elim (hzw h1)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (ncard_neighborSet_induce_le {x : V | x ≠ v} z)

private noncomputable def nonTriangleEdgeLabeling {V : Type*} {G : SimpleGraph V} {v : V}
    {u w : {x : V | x ≠ v}} (hne : u ≠ w)
    (C' : (addChordGraph (G.induce {x : V | x ≠ v}) u w).EdgeLabeling ℕ) :
    G.EdgeLabeling ℕ := by
  classical
  let huw_adj : (addChordGraph (G.induce {x : V | x ≠ v}) u w).Adj u w := Or.inr ⟨hne, rfl⟩
  let x₀ : ℕ := C'.get u w huw_adj
  refine EdgeLabeling.mk
    (fun a b hab ↦
      if ha : a = v then x₀
      else if hb : b = v then x₀
      else C'.get ⟨a, ha⟩ ⟨b, hb⟩ (Or.inl hab))
    (fun a b hab ↦ ?_)
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact False.elim (hab.ne (ha.trans hb.symm))
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, ↓reduceDIte]
    exact C'.get_comm _ _ _

private lemma nonTriangleEdgeLabeling_get_left {V : Type*} {G : SimpleGraph V} {v : V}
    {u w : {x : V | x ≠ v}} (hne : u ≠ w)
    (C' : (addChordGraph (G.induce {x : V | x ≠ v}) u w).EdgeLabeling ℕ)
    (b : V) (hab : G.Adj v b) :
    (nonTriangleEdgeLabeling hne C').get v b hab = C'.get u w (Or.inr ⟨hne, rfl⟩) := by
  classical
  change (if ha : v = v then _ else _) = _
  simp

private lemma nonTriangleEdgeLabeling_get_right {V : Type*} {G : SimpleGraph V} {v : V}
    {u w : {x : V | x ≠ v}} (hne : u ≠ w)
    (C' : (addChordGraph (G.induce {x : V | x ≠ v}) u w).EdgeLabeling ℕ)
    (a : V) (hab : G.Adj a v) :
    (nonTriangleEdgeLabeling hne C').get a v hab = C'.get u w (Or.inr ⟨hne, rfl⟩) := by
  classical
  have ha : a ≠ v := hab.ne
  change (if ha' : a = v then _ else if hb : v = v then _ else _) = _
  simp [ha]

private lemma nonTriangleEdgeLabeling_get_ne {V : Type*} {G : SimpleGraph V} {v : V}
    {u w : {x : V | x ≠ v}} (hne : u ≠ w)
    (C' : (addChordGraph (G.induce {x : V | x ≠ v}) u w).EdgeLabeling ℕ)
    {a b : V} (ha : a ≠ v) (hb : b ≠ v) (hab : G.Adj a b) :
    (nonTriangleEdgeLabeling hne C').get a b hab = C'.get ⟨a, ha⟩ ⟨b, hb⟩ (Or.inl hab) := by
  classical
  change (if ha' : a = v then _ else if hb' : b = v then _ else _) = _
  simp [ha, hb]

private lemma extend_non_triangle_deg_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {v : V} {u w : {x : V | x ≠ v}} (hne : u ≠ w)
    (hu : G.Adj v u.1) (hw : G.Adj v w.1) (huw_not : ¬ G.Adj u.1 w.1)
    (honly : ∀ y : V, G.Adj v y → y = u.1 ∨ y = w.1)
    {k : ℕ} (hk2 : 2 ≤ k)
    {C' : (addChordGraph (G.induce {x : V | x ≠ v}) u w).EdgeLabeling ℕ}
    (hC' : (addChordGraph (G.induce {x : V | x ≠ v}) u w).IsImproperIntervalColoring k C') :
    G.intervalColoringImpropriety ≤ k := by
  classical
  let H' := addChordGraph (G.induce {x : V | x ≠ v}) u w
  have huw_adj : H'.Adj u w := Or.inr ⟨hne, rfl⟩
  let C := nonTriangleEdgeLabeling hne C'
  refine intervalColoringImpropriety_le (C := C) ⟨fun y ↦ ?_, fun y c ↦ ?_⟩
  · by_cases hyv : y = v
    · subst hyv
      rw [Set.ordConnected_def]
      rintro c₁ ⟨z₁, hz₁, rfl⟩ c₂ ⟨z₂, hz₂, rfl⟩ z ⟨hz1, hz2⟩
      dsimp only [C] at hz1 hz2 ⊢
      rw [nonTriangleEdgeLabeling_get_left] at hz1 hz2
      have heq : z = C'.get u w huw_adj := le_antisymm hz2 hz1
      exact ⟨z₁, hz₁, (nonTriangleEdgeLabeling_get_left hne C' z₁ hz₁).trans heq.symm⟩
    · let y' : {x : V | x ≠ v} := ⟨y, hyv⟩
      have hset_eq : C.incidentColorSet y = C'.incidentColorSet y' := by
        ext c
        simp only [EdgeLabeling.mem_incidentColorSet_iff]
        constructor
        · rintro ⟨z, hyz, rfl⟩
          by_cases hzv : z = v
          · have hyz' : G.Adj y v := hzv ▸ hyz
            have hcol : C.get y z hyz = C'.get u w huw_adj := by
              subst hzv
              exact nonTriangleEdgeLabeling_get_right hne C' y hyz
            rw [hcol]
            rcases honly y hyz'.symm with hyu | hyw
            · have hy'u : y' = u := Subtype.ext hyu
              have hadj1 : H'.Adj y' w := hy'u.symm ▸ huw_adj
              refine ⟨w, hadj1, ?_⟩
              simp [hy'u]
            · have hy'w : y' = w := Subtype.ext hyw
              have hadj2 : H'.Adj y' u := hy'w.symm ▸ huw_adj.symm
              refine ⟨u, hadj2, ?_⟩
              have hcomm : C'.get w u huw_adj.symm = C'.get u w huw_adj := by
                rw [C'.get_comm]
              simpa [hy'w] using hcomm
          · rw [nonTriangleEdgeLabeling_get_ne hne C' hyv hzv hyz]
            exact ⟨⟨z, hzv⟩, Or.inl hyz, rfl⟩
        · rintro ⟨z', hyz', rfl⟩
          rcases hyz' with hyz0 | ⟨hne_yz, hpair⟩
          · have hyz_G : G.Adj y z'.1 := hyz0
            exact ⟨z'.1, hyz_G, nonTriangleEdgeLabeling_get_ne hne C' hyv z'.2 hyz_G⟩
          · rcases Sym2.eq_iff.mp hpair with ⟨hyu, hzw⟩ | ⟨hyw, hzu⟩
            · have hy_adj : G.Adj y v := (congrArg Subtype.val hyu ▸ hu).symm
              refine ⟨v, hy_adj, ?_⟩
              rw [nonTriangleEdgeLabeling_get_right hne C' y hy_adj]
              simp [hyu, hzw]
            · have hy_adj : G.Adj y v := (congrArg Subtype.val hyw ▸ hw).symm
              refine ⟨v, hy_adj, ?_⟩
              rw [nonTriangleEdgeLabeling_get_right hne C' y hy_adj]
              have hcomm : C'.get u w huw_adj = C'.get w u huw_adj.symm := by
                rw [C'.get_comm]
              simpa [hyw, hzu] using hcomm
      rw [hset_eq]
      exact hC'.ordConnected_incidentColorSet y'
  · refine ⟨C.finite_incidentColorNeighbors_of_finite y c, ?_⟩
    by_cases hyv : y = v
    · subst hyv
      have hsub : C.incidentColorNeighbors y c ⊆ ({u.1, w.1} : Set V) := by
        intro z hz
        obtain ⟨hyz, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
        exact honly z hyz
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]; omega))
    · let y' : {x : V | x ≠ v} := ⟨y, hyv⟩
      let φ : {x : V | x ≠ v} → V := fun z' ↦
        if y' = u ∧ z' = w then v
        else if y' = w ∧ z' = u then v
        else z'.1
      have hφ_inj : Set.InjOn φ (C'.incidentColorNeighbors y' c) := by
        intro z₁ _ z₂ _ hfeq
        dsimp only [φ] at hfeq
        split_ifs at hfeq with h1a h2a h2b h1b h2c h2d
        · exact h1a.2.trans h2a.2.symm
        · exact False.elim (hne (h1a.1.symm.trans h2b.1))
        · exact False.elim (z₂.2 hfeq.symm)
        · exact False.elim (hne (h2c.1.symm.trans h1b.1))
        · exact h1b.2.trans h2d.2.symm
        · exact False.elim (z₂.2 hfeq.symm)
        · exact False.elim (z₁.2 hfeq)
        · exact False.elim (z₁.2 hfeq)
        · exact Subtype.ext hfeq
      have hsub : C.incidentColorNeighbors y c ⊆ φ '' C'.incidentColorNeighbors y' c := by
        intro z hz
        obtain ⟨hyz, hcz⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hz
        by_cases hzv : z = v
        · have hyz' : G.Adj y v := hzv ▸ hyz
          have hcz' : C'.get u w huw_adj = c := by
            subst hzv
            rwa [nonTriangleEdgeLabeling_get_right] at hcz
          rcases honly y hyz'.symm with hyu | hyw
          · have hy'u : y' = u := Subtype.ext hyu
            have hadj_yw : H'.Adj y' w := hy'u.symm ▸ huw_adj
            refine ⟨w, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hadj_yw, ?_⟩, ?_⟩
            · simpa [hy'u] using hcz'
            · dsimp only [φ]; simp [hy'u, hzv]
          · have hy'w : y' = w := Subtype.ext hyw
            have hadj_yu : H'.Adj y' u := hy'w.symm ▸ huw_adj.symm
            refine ⟨u, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨hadj_yu, ?_⟩, ?_⟩
            · have hcomm : C'.get w u huw_adj.symm = c := by
                rw [C'.get_comm]
                exact hcz'
              simpa [hy'w] using hcomm
            · dsimp only [φ]; simp [hy'w, hne.symm, hzv]
        · rw [nonTriangleEdgeLabeling_get_ne hne C' hyv hzv hyz] at hcz
          let z' : {x : V | x ≠ v} := ⟨z, hzv⟩
          refine ⟨z', EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨Or.inl hyz, hcz⟩, ?_⟩
          dsimp only [φ]
          have h1 : ¬ (y' = u ∧ z' = w) := fun ⟨hy1, hz1⟩ ↦
            huw_not (by simpa [← Subtype.coe_inj.mpr hy1, ← Subtype.coe_inj.mpr hz1] using hyz)
          have h2 : ¬ (y' = w ∧ z' = u) := fun ⟨hy1, hz1⟩ ↦
            huw_not (by
              simpa [← Subtype.coe_inj.mpr hy1, ← Subtype.coe_inj.mpr hz1] using hyz.symm)
          simp [h1, h2, z']
      calc
        (C.incidentColorNeighbors y c).ncard
            ≤ (φ '' C'.incidentColorNeighbors y' c).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = (C'.incidentColorNeighbors y' c).ncard := hφ_inj.ncard_image
        _ ≤ k := hC'.ncard_incidentColorNeighbors_le y' c

private lemma exists_light_color_u_step {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {k : ℕ} (hk2 : 2 ≤ k) {C₀ : H.EdgeLabeling ℕ}
    (hC₀ : H.IsImproperIntervalColoring k C₀) {u w : V} (huw : H.Adj u w)
    (hdeg_u : H.degree u ≤ 3) :
    let x : ℤ := (C₀.get u w huw : ℤ)
    let S : Set ℤ := (Nat.cast : ℕ → ℤ) '' C₀.incidentColorSet u
    (∃ cu : ℤ, (cu = x ∨ cu = x + 1) ∧ Set.OrdConnected (insert cu S) ∧
        intColorMult C₀ u cu < k) ∧
      (∃ cu : ℤ, (cu = x + 1 ∨ cu = x + 2) ∧ Set.OrdConnected (insert cu S) ∧
        intColorMult C₀ u cu < k) ∧
      (∃ cu : ℤ, (cu = x - 1 ∨ cu = x) ∧ Set.OrdConnected (insert cu S) ∧
        intColorMult C₀ u cu < k) ∧
      (∃ cu : ℤ, (cu = x - 2 ∨ cu = x - 1) ∧ Set.OrdConnected (insert cu S) ∧
        intColorMult C₀ u cu < k) := by
  classical
  let c₀ : ℕ := C₀.get u w huw
  let x : ℤ := (c₀ : ℤ)
  let S : Set ℤ := (Nat.cast : ℕ → ℤ) '' C₀.incidentColorSet u
  have hxS : x ∈ S := ⟨c₀, C₀.mem_incidentColorSet_of_adj huw, rfl⟩
  have hS_ord : Set.OrdConnected S := by
    rw [Set.ordConnected_def]
    rintro _ ⟨a : ℕ, ha, rfl⟩ _ ⟨b : ℕ, hb, rfl⟩ z ⟨hza, hzb⟩
    lift z to ℕ using by omega
    exact ⟨z, (hC₀.ordConnected_incidentColorSet u).out ha hb
      ⟨by exact_mod_cast hza, by exact_mod_cast hzb⟩, rfl⟩
  have hx_pos : 1 ≤ intColorMult C₀ u x := by
    dsimp only [x]
    rw [intColorMult_natCast]
    exact (Set.ncard_pos (C₀.finite_incidentColorNeighbors_of_finite u c₀)).mpr
      ⟨w, EdgeLabeling.mem_incidentColorNeighbors_iff.mpr ⟨huw, rfl⟩⟩
  have hsum_pos := sum_intColorMult_le_degree C₀ u {x, x + 1, x + 2}
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)] at hsum_pos
  have hsum_neg := sum_intColorMult_le_degree C₀ u {x - 2, x - 1, x}
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)] at hsum_neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h0 : intColorMult C₀ u x < k
    · exact ⟨x, Or.inl rfl, ordConnected_insert_of_mem_step hS_ord hxS (Or.inr (Or.inl rfl)), h0⟩
    · exact ⟨x + 1, Or.inr rfl,
        ordConnected_insert_of_mem_step hS_ord hxS (Or.inr (Or.inr rfl)), by omega⟩
  · by_cases h1 : intColorMult C₀ u (x + 1) < k
    · exact ⟨x + 1, Or.inl rfl,
        ordConnected_insert_of_mem_step hS_ord hxS (Or.inr (Or.inr rfl)), h1⟩
    · have hx1S : x + 1 ∈ S := mem_image_incidentColorSet_of_pos_intColorMult (by omega)
      exact ⟨x + 2, Or.inr rfl,
        ordConnected_insert_of_mem_step hS_ord hx1S (Or.inr (Or.inr (by ring))), by omega⟩
  · by_cases h0 : intColorMult C₀ u x < k
    · exact ⟨x, Or.inr rfl, ordConnected_insert_of_mem_step hS_ord hxS (Or.inr (Or.inl rfl)), h0⟩
    · exact ⟨x - 1, Or.inl rfl,
        ordConnected_insert_of_mem_step hS_ord hxS (Or.inl rfl), by omega⟩
  · by_cases hm1 : intColorMult C₀ u (x - 1) < k
    · exact ⟨x - 1, Or.inr rfl,
        ordConnected_insert_of_mem_step hS_ord hxS (Or.inl rfl), hm1⟩
    · have hxm1S : x - 1 ∈ S := mem_image_incidentColorSet_of_pos_intColorMult (by omega)
      exact ⟨x - 2, Or.inl rfl,
        ordConnected_insert_of_mem_step hS_ord hxm1S (Or.inl (by ring)), by omega⟩

private lemma outerplanar_step_triangle_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} (hd6 : 6 ≤ d) (hdeg : ∀ z : V, (G.neighborSet z).ncard ≤ d)
    {v u w : V} (hv2 : (G.neighborSet v).ncard = 2)
    (hu : G.Adj v u) (hw : G.Adj v w) (huw : G.Adj u w)
    (hu4 : (G.neighborSet u).ncard ≤ 4)
    (hH_imp : (G.induce {z : V | z ≠ v}).intervalColoringImpropriety ≤ (d + 4) / 5) :
    G.intervalColoringImpropriety ≤ (d + 4) / 5 := by
  classical
  let k : ℕ := (d + 4) / 5
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have h5k : d ≤ 5 * k := by dsimp [k]; omega
  have hne_uw : u ≠ w := huw.ne
  have hsub_N : ({u, w} : Set V) ⊆ G.neighborSet v := by
    rintro z (rfl | rfl) <;> assumption
  have hN_eq : G.neighborSet v = {u, w} := by
    refine (Set.eq_of_subset_of_ncard_le hsub_N ?_ (Set.toFinite _)).symm
    rw [hv2, Set.ncard_pair hne_uw]
  have honly : ∀ y : V, G.Adj v y → y = u ∨ y = w := fun y hy ↦ by
    have hmem : y ∈ ({u, w} : Set V) := hN_eq ▸ hy
    exact hmem
  let H := G.induce {z : V | z ≠ v}
  let _ : Fintype {z : V | z ≠ v} := Fintype.ofFinite _
  obtain ⟨C₀, hC₀⟩ := (H.intervalColoringImpropriety_le_iff k).mp hH_imp
  let u' : {z : V | z ≠ v} := ⟨u, hu.symm.ne⟩
  let w' : {z : V | z ≠ v} := ⟨w, hw.symm.ne⟩
  have huw' : H.Adj u' w' := huw
  have hu'_deg3 : H.degree u' ≤ 3 := by
    rw [degree_eq_ncard_neighborSet]
    have h : (H.neighborSet u').ncard + 1 = (G.neighborSet u).ncard :=
      ncard_neighborSet_induce_ne_add_one (u := u') hu
    omega
  have hw'_deg : H.degree w' < 5 * k := by
    rw [degree_eq_ncard_neighborSet]
    have h : (H.neighborSet w').ncard + 1 = (G.neighborSet w).ncard :=
      ncard_neighborSet_induce_ne_add_one (u := w') hw
    have hw_le := hdeg w
    omega
  let x : ℤ := (C₀.get u' w' huw' : ℤ)
  let Sw : Set ℤ := (Nat.cast : ℕ → ℤ) '' C₀.incidentColorSet w'
  have hxSw : x ∈ Sw := by
    refine ⟨C₀.get w' u' huw'.symm, C₀.mem_incidentColorSet_of_adj huw'.symm, ?_⟩
    dsimp only [x]
    rw [C₀.get_comm]
  have hSw_ord : Set.OrdConnected Sw := by
    rw [Set.ordConnected_def]
    rintro _ ⟨a : ℕ, ha, rfl⟩ _ ⟨b : ℕ, hb, rfl⟩ z ⟨hza, hzb⟩
    lift z to ℕ using by omega
    exact ⟨z, (hC₀.ordConnected_incidentColorSet w').out ha hb
      ⟨by exact_mod_cast hza, by exact_mod_cast hzb⟩, rfl⟩
  obtain ⟨⟨cu01, hcu01, hord01, hmult01⟩, ⟨cu12, hcu12, hord12, hmult12⟩,
    ⟨cum10, hcum10, hordm10, hmultm10⟩, ⟨cum21, hcum21, hordm21, hmultm21⟩⟩ :=
    exists_light_color_u_step hk2 hC₀ huw' hu'_deg3
  have hsum_w := sum_intColorMult_le_degree C₀ w' {x - 2, x - 1, x, x + 1, x + 2}
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_pair (by omega)] at hsum_w
  by_cases hwx0 : intColorMult C₀ w' x < k
  · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne_uw honly hC₀
      cu01 x (by rcases hcu01 with rfl | rfl <;> exact ⟨by omega, by omega⟩)
      (fun _ ↦ hk2) (by omega) hord01
      (ordConnected_insert_of_mem_step hSw_ord hxSw (Or.inr (Or.inl rfl)))
      (ncard_lt_of_intColorMult_lt hmult01) (ncard_lt_of_intColorMult_lt hwx0)
  · by_cases hwx1 : intColorMult C₀ w' (x + 1) < k
    · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne_uw honly hC₀
        cu01 (x + 1) (by rcases hcu01 with rfl | rfl <;> exact ⟨by omega, by omega⟩)
        (fun _ ↦ hk2) (by omega) hord01
        (ordConnected_insert_of_mem_step hSw_ord hxSw (Or.inr (Or.inr rfl)))
        (ncard_lt_of_intColorMult_lt hmult01) (ncard_lt_of_intColorMult_lt hwx1)
    · have hx1Sw : x + 1 ∈ Sw := mem_image_incidentColorSet_of_pos_intColorMult (by omega)
      by_cases hwx2 : intColorMult C₀ w' (x + 2) < k
      · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne_uw honly hC₀
          cu12 (x + 2) (by rcases hcu12 with rfl | rfl <;> exact ⟨by omega, by omega⟩)
          (fun _ ↦ hk2) (by omega) hord12
          (ordConnected_insert_of_mem_step hSw_ord hx1Sw (Or.inr (Or.inr (by ring))))
          (ncard_lt_of_intColorMult_lt hmult12) (ncard_lt_of_intColorMult_lt hwx2)
      · by_cases hwxm1 : intColorMult C₀ w' (x - 1) < k
        · exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne_uw honly
            hC₀ cum10 (x - 1)
            (by rcases hcum10 with rfl | rfl <;> exact ⟨by omega, by omega⟩)
            (fun _ ↦ hk2) (by omega) hordm10
            (ordConnected_insert_of_mem_step hSw_ord hxSw (Or.inl rfl))
            (ncard_lt_of_intColorMult_lt hmultm10) (ncard_lt_of_intColorMult_lt hwxm1)
        · have hxm1Sw : x - 1 ∈ Sw :=
            mem_image_incidentColorSet_of_pos_intColorMult (by omega)
          have hwxm2 : intColorMult C₀ w' (x - 2) < k := by omega
          exact intervalColoringImpropriety_le_of_extend_deg_two v u w hu hw hne_uw honly
            hC₀ cum21 (x - 2)
            (by rcases hcum21 with rfl | rfl <;> exact ⟨by omega, by omega⟩)
            (fun _ ↦ hk2) (by omega) hordm21
            (ordConnected_insert_of_mem_step hSw_ord hxm1Sw (Or.inl (by ring)))
            (ncard_lt_of_intColorMult_lt hmultm21) (ncard_lt_of_intColorMult_lt hwxm2)

private lemma outerplanar_bound_ncard :
    ∀ (n : ℕ) {V : Type*} (G : SimpleGraph V) [Finite V] (d : ℕ),
      Nat.card V ≤ n → G.IsOuterplanar → 6 ≤ d →
      (∀ z : V, (G.neighborSet z).ncard ≤ d) →
        G.intervalColoringImpropriety ≤ (d + 4) / 5
  | 0, V, G, _, d, hn, _, hd6, _ => by
      have hle5 : ∀ z : V, (G.neighborSet z).ncard ≤ 5 := fun z ↦ by
        have hc := Set.ncard_le_ncard (Set.subset_univ (G.neighborSet z)) Set.finite_univ
        rw [Set.ncard_univ] at hc
        omega
      have h2 := intervalColoringImpropriety_le_two_of_forall_ncard_neighborSet_le_five hle5
      omega
  | m + 1, V, G, _, d, hn, hO, hd6, hdeg => by
      classical
      by_cases hlt_m : Nat.card V ≤ m
      · exact outerplanar_bound_ncard m G d hlt_m hO hd6 hdeg
      by_cases hle5 : ∀ z : V, (G.neighborSet z).ncard ≤ 5
      · have h2 := intervalColoringImpropriety_le_two_of_forall_ncard_neighborSet_le_five hle5
        omega
      push Not at hle5
      obtain ⟨v₀, hv₀6⟩ := hle5
      have hcard7 : 7 ≤ Nat.card V := by
        have hsub : insert v₀ (G.neighborSet v₀) ⊆ Set.univ := Set.subset_univ _
        have hnot : v₀ ∉ G.neighborSet v₀ := G.loopless.irrefl v₀
        have hc := Set.ncard_le_ncard hsub Set.finite_univ
        rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_univ] at hc
        omega
      by_cases h2 : G.IsVertexConnected 2
      · let _ : Fintype V := Fintype.ofFinite V
        by_cases hnon3 : ∃ v : V, (G.neighborSet v).ncard = 2 ∧
            ¬ ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
        · obtain ⟨v, hv2, hnot_tri⟩ := hnon3
          obtain ⟨u, w, hne_uw, hN⟩ := Set.ncard_eq_two.mp hv2
          have hu : G.Adj v u := (G.mem_neighborSet v u).mp (hN ▸ Set.mem_insert u {w})
          have hw : G.Adj v w :=
            (G.mem_neighborSet v w).mp (hN ▸ Set.mem_insert_of_mem u (Set.mem_singleton w))
          have honly : ∀ y : V, G.Adj v y → y = u ∨ y = w := fun y hy ↦ by
            have hmem : y ∈ ({u, w} : Set V) := hN ▸ hy
            exact hmem
          have huw_not : ¬ G.Adj u w := fun huw ↦ hnot_tri ⟨u, w, hu, hw, huw⟩
          let u' : {x : V | x ≠ v} := ⟨u, hu.symm.ne⟩
          let w' : {x : V | x ≠ v} := ⟨w, hw.symm.ne⟩
          have hne_u'w' : u' ≠ w' := fun h ↦ hne_uw (congrArg Subtype.val h)
          have honly' : ∀ z : {x : V | x ≠ v}, G.Adj v z.1 → z = u' ∨ z = w' := fun z hz ↦
            (honly z.1 hz).elim (fun h ↦ Or.inl (Subtype.ext h))
              (fun h ↦ Or.inr (Subtype.ext h))
          let H' := addChordGraph (G.induce {x : V | x ≠ v}) u' w'
          have hH'_out : H'.IsOuterplanar :=
            hO.of_isMinor ((addChordInduceNeIso G v u' w' hw honly').isMinor_congr_left.mpr
              hu.isMinor_contractEdge)
          have hlt_v := natCard_subtype_ne_lt v
          have hH'_imp : H'.intervalColoringImpropriety ≤ (d + 4) / 5 :=
            outerplanar_bound_ncard m H' d (by omega) hH'_out hd6 fun z ↦
              (ncard_neighborSet_addChord_le huw_not hu hw z).trans (hdeg z.1)
          obtain ⟨C', hC'⟩ := (H'.intervalColoringImpropriety_le_iff ((d + 4) / 5)).mp hH'_imp
          exact extend_non_triangle_deg_two hne_u'w' hu hw huw_not honly (by omega) hC'
        · have h3cyc : ∀ v : V, G.degree v = 2 → ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
            intro v hv2
            rw [degree_eq_ncard_neighborSet] at hv2
            by_contra hnot
            exact hnon3 ⟨v, hv2, hnot⟩
          obtain ⟨v, u, w, hv2, hu, hw, huw, hu4⟩ :=
            exists_deg_two_triangle_deg_le_four_of_isOuterplanar hO h2 h3cyc
          rw [degree_eq_ncard_neighborSet] at hv2 hu4
          have hlt_v := natCard_subtype_ne_lt v
          have hH_imp : (G.induce {z : V | z ≠ v}).intervalColoringImpropriety ≤ (d + 4) / 5 :=
            outerplanar_bound_ncard m (G.induce {z : V | z ≠ v}) d (by omega)
              (hO.induce _) hd6 fun z ↦
                (ncard_neighborSet_induce_le {z : V | z ≠ v} z).trans (hdeg z.1)
          exact outerplanar_step_triangle_ncard hd6 hdeg hv2 hu hw huw hu4 hH_imp
      · exact intervalColoringImpropriety_le_of_not_isVertexConnected_two (by omega) h2
          fun U hUlt ↦ outerplanar_bound_ncard m (G.induce U) d (by omega) (hO.induce U) hd6
            fun u ↦ (ncard_neighborSet_induce_le U u).trans (hdeg u.1)

/-- **Main Outerplanar Impropriety Theorem**: every finite outerplanar simple graph `G` with
`6 ≤ G.maxDegree` has interval coloring impropriety at most `(G.maxDegree + 4) / 5`
(`⌈Δ(G) / 5⌉`). -/
theorem intervalColoringImpropriety_le_ceil_fifth_of_isOuterplanar
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hO : G.IsOuterplanar) (hΔ : 6 ≤ G.maxDegree) :
    G.intervalColoringImpropriety ≤ (G.maxDegree + 4) / 5 :=
  outerplanar_bound_ncard (Nat.card V) G G.maxDegree le_rfl hO hΔ fun z ↦ by
    rw [← degree_eq_ncard_neighborSet]
    exact G.degree_le_maxDegree z

/-- Every finite outerplanar simple graph `G` with `G.maxDegree ≤ 10` satisfies
`G.intervalColoringImpropriety ≤ 2`. -/
theorem intervalColoringImpropriety_le_two_of_isOuterplanar_of_maxDegree_le_ten
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hO : G.IsOuterplanar) (hΔ : G.maxDegree ≤ 10) :
    G.intervalColoringImpropriety ≤ 2 := by
  by_cases h5 : G.maxDegree ≤ 5
  · exact intervalColoringImpropriety_le_two_of_maxDegree_le_five h5
  · have h := intervalColoringImpropriety_le_ceil_fifth_of_isOuterplanar hO (by omega)
    omega

/-- **Casselgren--Petrosyan Outerplanar Bound**: every finite outerplanar simple graph `G`
satisfies `G.intervalColoringImpropriety ≤ (G.maxDegree + 3) / 4 + 1` (`⌈Δ(G) / 4⌉ + 1`). -/
theorem intervalColoringImpropriety_le_ceil_fourth_add_one_of_isOuterplanar
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hO : G.IsOuterplanar) :
    G.intervalColoringImpropriety ≤ (G.maxDegree + 3) / 4 + 1 := by
  by_cases h0 : G.maxDegree = 0
  · rw [h0, intervalColoringImpropriety_eq_zero_iff.mpr (G.maxDegree_eq_zero_iff.mp h0)]
    omega
  · by_cases h5 : G.maxDegree ≤ 5
    · have h2 := intervalColoringImpropriety_le_two_of_maxDegree_le_five h5
      omega
    · have h := intervalColoringImpropriety_le_ceil_fifth_of_isOuterplanar hO (by omega)
      omega

/-- Conditional consequence of `SimpleGraph.OuterplanarImproperIntervalConjecture`. -/
theorem intervalColoringImpropriety_le_two_of_outerplanarConjecture.{u}
    {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconj : OuterplanarImproperIntervalConjecture.{u}) (hO : G.IsOuterplanar) :
    G.intervalColoringImpropriety ≤ 2 :=
  hconj G hO

/-- Odd-cycle sharpness for outerplanar graphs: for every odd `n ≥ 3`, `cycleGraph n` is
outerplanar and has interval coloring impropriety `2`. -/
theorem sharpness_outerplanarConjecture_odd_cycle {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).IsOuterplanar ∧ (cycleGraph n).intervalColoringImpropriety = 2 :=
  ⟨isOuterplanar_cycleGraph n, intervalColoringImpropriety_cycleGraph_of_odd hn hodd⟩

end MainOuterplanarBound

end Papers.arxiv_2312_14881
