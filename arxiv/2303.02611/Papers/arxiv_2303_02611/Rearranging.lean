module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Keusch, "A solution to the 1-2-3
   conjecture", arXiv:2303.02611, https://arxiv.org/abs/2303.02611, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeightColoring
public import Papers.arxiv_2303_02611.Preparations
import PaperLib.Combinatorics.SimpleGraph.EdgeLabelingGlue
import Papers.arxiv_2303_02611.BipartiteWeighting
import Papers.arxiv_2303_02611.DesignatedWeighting

/-!
# Cycle-Rearranging Base Situation for $3$-Edge-Weightings

Formalizes the third base situation from Ralph Keusch, *A Solution to the 1-2-3 Conjecture*
(`arXiv:2303.02611`), under standard Lean axioms:

1. **Subtype-induced rearranging theorem (`exists_edgeWeighting_of_rearranging_induce`)**:
   given a vertex `v₀`, a good `R`-`B`-partition of `G[V \ {v₀}]`, a unique neighbor `u₀ ∈ R` of
   `v₀`, and a non-trivial simple path `p` in `G[V \ {v₀}](R, B)` avoiding `u₀` whose endpoints
   lie in `N(v₀) ∩ B`, the graph `G` admits a vertex-coloring `3`-edge-weighting.
2. **Ambient-subset rearranging theorem (`exists_edgeWeighting_of_rearranging`)**: equivalent
   formulation stated for ambient vertex subsets `R, B ⊆ {v₀}ᶜ` and a path in `G.between R B`.
3. **Concrete `[Nontrivial]` witness (`exists_edgeWeighting_rearranging_witness_fin5`)**: explicit
   instantiation on a `5`-vertex graph with `R = {1, 3}`, `B = {0, 2}`, `v₀ = 4`, `u₀ = 1`, and
   the path `0 - 3 - 2` avoiding `u₀`.
-/

public section

namespace Papers.arxiv_2303_02611

open SimpleGraph

/-! ### 1. Bipartite Path Parity and Decomposition Helpers -/

section Helpers

private lemma getVert_mem_iff_of_isBipartiteWith {V : Type*} {H : SimpleGraph V} {B R : Set V}
    (hBR : H.IsBipartiteWith B R) {u w : V} (p : H.Walk u w) (hu : u ∈ B) :
    ∀ i ≤ p.length, (p.getVert i ∈ B ↔ Even i) ∧ (p.getVert i ∈ R ↔ Odd i) := by
  have hfwd : ∀ j ≤ p.length, (Even j → p.getVert j ∈ B) ∧ (Odd j → p.getVert j ∈ R) := by
    intro j hj; induction j with
    | zero => exact ⟨fun _ ↦ by simpa using hu, fun ho ↦ False.elim (Nat.not_odd_zero ho)⟩
    | succ k ih =>
      obtain ⟨hBe, hRo⟩ := ih (Nat.le_of_succ_le hj); have hstep := hBR.2 (p.adj_getVert_succ hj)
      refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
      · have hkR := hRo (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he))
        exact hstep.elim (fun h ↦ False.elim (Set.disjoint_left.mp hBR.1 h.1 hkR)) (·.2)
      · have hkB := hBe (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho))
        exact hstep.elim (·.2) (fun h ↦ False.elim (Set.disjoint_left.mp hBR.1 hkB h.1))
  intro i hi; obtain ⟨hBe, hRo⟩ := hfwd i hi
  refine ⟨⟨fun hB ↦ ?_, hBe⟩, ⟨fun hR ↦ ?_, hRo⟩⟩
  · exact Classical.byContradiction fun hne ↦
      Set.disjoint_left.mp hBR.1 hB (hRo (Nat.not_even_iff_odd.mp hne))
  · exact Classical.byContradiction fun hno ↦
      Set.disjoint_left.mp hBR.1 (hBe (Nat.not_odd_iff_even.mp hno)) hR

private lemma even_length_and_two_le_of_bipartite_path {V : Type*} {H : SimpleGraph V}
    {B R : Set V} (hBR : H.IsBipartiteWith B R) {u w : V} (p : H.Walk u w)
    (hp : p.IsPath) (hp_nontriv : ¬ p.Nil) (hu : u ∈ B) (hw : w ∈ B) :
    Even p.length ∧ 2 ≤ p.length ∧ u ≠ w := by
  have heven : Even p.length := by
    have hiff := (getVert_mem_iff_of_isBipartiteWith hBR p hu p.length le_rfl).1
    rw [Walk.getVert_length] at hiff; exact hiff.mp hw
  have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hp_nontriv
  have htwo : 2 ≤ p.length := by obtain ⟨m, hm⟩ := heven; omega
  refine ⟨heven, htwo, fun h ↦ ?_⟩
  have h0 : (0 : ℕ) = p.length := hp.getVert_injOn (by simp) (by simp)
    (by simpa [Walk.getVert_zero, Walk.getVert_length] using h)
  omega

private lemma balanced_step_spec {a b : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3)
    (hsum : a + b ∈ ({3, 4, 5} : Set ℕ)) :
    let d : ℤ := if a < 3 ∧ 1 < b then 1 else -1
    (d = 1 ∨ d = -1) ∧ 1 ≤ (a : ℤ) + d ∧ (a : ℤ) + d ≤ 3 ∧ 1 ≤ (b : ℤ) - d ∧ (b : ℤ) - d ≤ 3 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsum; dsimp only; split_ifs <;> omega

private lemma intCast_inducedWeight_sub_eq_sum_ite {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Finite G.edgeSet] (ω ω' : G.EdgeLabeling ℕ) (S : Finset G.edgeSet)
    (hS : ∀ e : G.edgeSet, e ∉ S → ω' e = ω e) (v : V) :
    ((G.inducedWeight ω' v : ℕ) : ℤ) - ((G.inducedWeight ω v : ℕ) : ℤ) =
      ∑ e ∈ S, if v ∈ e.1 then ((ω' e : ℤ) - (ω e : ℤ)) else 0 := by
  classical
  let T := (Set.toFinite {e : G.edgeSet | e.1 ∈ G.incidenceSet v}).toFinset
  have hcast : ∀ f : G.EdgeLabeling ℕ,
      ((G.inducedWeight f v : ℕ) : ℤ) = ∑ e ∈ T, ((f : G.edgeSet → ℕ) e : ℤ) := fun f ↦ by
    rw [inducedWeight_def]; exact Nat.cast_sum T (f : G.edgeSet → ℕ)
  rw [hcast ω', hcast ω, ← Finset.sum_sub_distrib, ← Finset.sum_filter]
  refine (Finset.sum_subset (fun e he ↦ ?_) (fun e he heS ↦ ?_)).symm
  · rw [Finset.mem_filter] at he; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ⟨e.2, he.2⟩
  · rw [hS e (fun hm ↦ heS (Finset.mem_filter.mpr ⟨hm, ((Set.Finite.mem_toFinset _).mp he).2⟩)),
      sub_self]

private lemma inducedWeight_between_singleton_of_adj {V : Type*} {G : SimpleGraph V} {v₀ : V}
    [Finite (G.between {v₀} ({v₀}ᶜ : Set V)).edgeSet]
    (ω₂ : (G.between {v₀} ({v₀}ᶜ : Set V)).EdgeLabeling ℕ) {x : V} (hx : G.Adj v₀ x) :
    (G.between {v₀} ({v₀}ᶜ : Set V)).inducedWeight ω₂ x =
      ω₂ ⟨s(v₀, x), (G.between {v₀} ({v₀}ᶜ : Set V)).mem_edgeSet.mpr
        ⟨hx, Or.inl ⟨rfl, hx.ne.symm⟩⟩⟩ := by
  classical
  let G₂ := G.between {v₀} ({v₀}ᶜ : Set V)
  let e₀ : G₂.edgeSet := ⟨s(v₀, x), G₂.mem_edgeSet.mpr ⟨hx, Or.inl ⟨rfl, hx.ne.symm⟩⟩⟩
  have hfin : (Set.toFinite {e : G₂.edgeSet | e.1 ∈ G₂.incidenceSet x}).toFinset = {e₀} := by
    ext e; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨e₀.2, Sym2.mem_mk_right v₀ x⟩⟩
    rintro ⟨_, hxe⟩; obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hxe
    have hxy := (between_adj.mp (G₂.mem_edgeSet.mp (hy ▸ e.2))).2
    have hy0 : y = v₀ := hxy.elim (fun h ↦ False.elim (hx.ne h.1.symm)) (·.2)
    exact Subtype.ext (by rw [hy, hy0, Sym2.eq_swap])
  rw [inducedWeight_def, hfin]; exact Finset.sum_singleton (ω₂ : G₂.edgeSet → ℕ) e₀

private lemma inducedWeight_between_singleton_of_not_adj {V : Type*} {G : SimpleGraph V} {v₀ : V}
    [Finite (G.between {v₀} ({v₀}ᶜ : Set V)).edgeSet]
    (ω₂ : (G.between {v₀} ({v₀}ᶜ : Set V)).EdgeLabeling ℕ) {x : V} (hxv : x ≠ v₀)
    (hx : ¬ G.Adj v₀ x) : (G.between {v₀} ({v₀}ᶜ : Set V)).inducedWeight ω₂ x = 0 :=
  inducedWeight_eq_zero_of_forall_not_adj ω₂ fun _ hxy ↦
    (between_adj.mp hxy).2.elim (fun h ↦ hxv h.1) (fun h ↦ hx (h.2 ▸ hxy.1.symm))

private lemma eq_sup_sup_of_goodRBPartition {V : Type*} [Finite V] {G : SimpleGraph V} {v₀ : V}
    {R B : Set ({v₀}ᶜ : Set V)} (hRB : IsGoodRBPartition (G.induce ({v₀}ᶜ : Set V)) R B) :
    let G₁ := (G.induce (Subtype.val '' B)).spanningCoe
    let G₂ := G.between {v₀} ({v₀}ᶜ : Set V)
    let G₃ := ((G.induce ({v₀}ᶜ : Set V)).between R B).spanningCoe
    G = (G₁ ⊔ G₂) ⊔ G₃ ∧
      Disjoint G₁.edgeSet G₂.edgeSet ∧ Disjoint (G₁ ⊔ G₂).edgeSet G₃.edgeSet := by
  dsimp only; obtain ⟨hR_sub, hB_sub, hdisj_RB, hunion_RB, hR_indep, -, -⟩ := hRB.induce_image
  have hG₃ : ∀ u v : V, ((G.induce ({v₀}ᶜ : Set V)).between R B).spanningCoe.Adj u v ↔
      G.Adj u v ∧ ((u ∈ Subtype.val '' R ∧ v ∈ Subtype.val '' B) ∨
        (u ∈ Subtype.val '' B ∧ v ∈ Subtype.val '' R)) := fun u v ↦ by
    rw [map_adj]; constructor
    · rintro ⟨u', v', huv, hu', hv'⟩; rw [between_adj, induce_adj] at huv
      have hu : (u' : V) = u := hu'; have hv : (v' : V) = v := hv'
      exact ⟨hu ▸ hv ▸ huv.1, huv.2.imp (fun h ↦ ⟨⟨u', h.1, hu⟩, ⟨v', h.2, hv⟩⟩)
        (fun h ↦ ⟨⟨u', h.1, hu⟩, ⟨v', h.2, hv⟩⟩)⟩
    · rintro ⟨huv, ⟨⟨u', huR, rfl⟩, ⟨v', hvB, rfl⟩⟩ | ⟨⟨u', huB, rfl⟩, ⟨v', hvR, rfl⟩⟩⟩
      · exact ⟨u', v', ⟨huv, Or.inl ⟨huR, hvB⟩⟩, rfl, rfl⟩
      · exact ⟨u', v', ⟨huv, Or.inr ⟨huB, hvR⟩⟩, rfl, rfl⟩
  have hG₁ : ∀ u v : V, (G.induce (Subtype.val '' B)).spanningCoe.Adj u v ↔
      G.Adj u v ∧ u ∈ Subtype.val '' B ∧ v ∈ Subtype.val '' B := fun u v ↦ by
    rw [map_adj]; refine ⟨?_, fun ⟨huv, hu, hv⟩ ↦ ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, rfl, rfl⟩⟩
    rintro ⟨u', v', huv, hu', hv'⟩; have hu : (u' : V) = u := hu'; have hv : (v' : V) = v := hv'
    exact ⟨hu ▸ hv ▸ huv, hu ▸ u'.2, hv ▸ v'.2⟩
  refine ⟨?_, Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_, Set.disjoint_left.mpr fun e he₁₂ he₃ ↦ ?_⟩
  · ext u v; simp only [sup_adj, hG₁, between_adj, hG₃, Set.mem_singleton_iff, Set.mem_compl_iff]
    refine ⟨fun huv ↦ ?_, by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
    by_cases hu0 : u = v₀
    · exact Or.inl (Or.inr ⟨huv, Or.inl ⟨hu0, fun hv0 ↦ huv.ne (hu0.trans hv0.symm)⟩⟩)
    · by_cases hv0 : v = v₀
      · exact Or.inl (Or.inr ⟨huv, Or.inr ⟨hu0, hv0⟩⟩)
      · rcases (hunion_RB.symm ▸ hu0 : u ∈ Subtype.val '' R ∪ Subtype.val '' B) with huR | huB <;>
          rcases (hunion_RB.symm ▸ hv0 : v ∈ Subtype.val '' R ∪ Subtype.val '' B) with hvR | hvB
        · exact False.elim (hR_indep huR hvR huv.ne huv)
        · exact Or.inr ⟨huv, Or.inl ⟨huR, hvB⟩⟩
        · exact Or.inr ⟨huv, Or.inr ⟨huB, hvR⟩⟩
        · exact Or.inl (Or.inl ⟨huv, huB, hvB⟩)
  · induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, hG₁] at he₁; rw [mem_edgeSet, between_adj] at he₂
    exact he₂.2.elim (fun h ↦ hB_sub he₁.2.1 h.1) (fun h ↦ hB_sub he₁.2.2 h.2)
  · induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, sup_adj, hG₁, between_adj] at he₁₂; rw [mem_edgeSet, hG₃] at he₃
    rcases he₁₂ with ⟨_, huB, hvB⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact he₃.2.elim (fun h ↦ Set.disjoint_left.mp hdisj_RB h.1 huB)
        (fun h ↦ Set.disjoint_left.mp hdisj_RB h.2 hvB)
    · exact he₃.2.elim (fun h ↦ hR_sub h.1 rfl) (fun h ↦ hB_sub h.1 rfl)
    · exact he₃.2.elim (fun h ↦ hB_sub h.2 rfl) (fun h ↦ hR_sub h.2 rfl)

private lemma even_sum_of_all_odd {α : Type*} (s : Finset α) (g : α → ℕ)
    (hodd : ∀ x ∈ s, Odd (g x)) : Even (∑ x ∈ s, g x) ↔ Even s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ⟨k, hk⟩ := hodd a (Finset.mem_insert_self a t)
    have ht := ih (fun x hx ↦ hodd x (Finset.mem_insert_of_mem hx))
    simp only [Nat.even_iff] at ht ⊢; omega

end Helpers

/-! ### 2. Cycle-Rearranging Base Situation -/

section RearrangingCore

/-- **Cycle-Rearranging Base Situation (Subtype-Induced Form).**
If `v₀ : V`, `(R, B)` is a good `R`-`B`-partition of `G[V \ {v₀}]`, `u₀ ∈ R` is the unique red
neighbor of `v₀`, and `p` is a non-trivial simple path in `G[V \ {v₀}](R, B)` avoiding `u₀` with
both endpoints in `N(v₀) ∩ B`, then `G` admits a vertex-coloring `3`-edge-weighting. -/
theorem exists_edgeWeighting_of_rearranging_induce {V : Type*} [Finite V]
    {G : SimpleGraph V} {v₀ : V} {R B : Set ({v₀}ᶜ : Set V)}
    (hRB : IsGoodRBPartition (G.induce ({v₀}ᶜ : Set V)) R B)
    {u₀ : ({v₀}ᶜ : Set V)} (hu₀ : G.neighborSet v₀ ∩ (Subtype.val '' R) = {u₀.1})
    {v₁ vₖ : ({v₀}ᶜ : Set V)} (hv₁ : v₁.1 ∈ G.neighborSet v₀ ∧ v₁ ∈ B)
    (hvₖ : vₖ.1 ∈ G.neighborSet v₀ ∧ vₖ ∈ B)
    (p : ((G.induce ({v₀}ᶜ : Set V)).between R B).Walk v₁ vₖ)
    (hp : p.IsPath) (hp_nontriv : ¬ p.Nil) (hu₀_notMem : u₀ ∉ p.support) :
    G.HasVertexColoringWeighting 3 := by
  classical
  let B_V : Set V := Subtype.val '' B; let R_V : Set V := Subtype.val '' R
  let G_B := G.induce B_V; let G₁ := G_B.spanningCoe
  let G₂ := G.between {v₀} ({v₀}ᶜ : Set V)
  let G₃ := ((G.induce ({v₀}ᶜ : Set V)).between R B).spanningCoe
  let dRB : ({v₀}ᶜ : Set V) → ℕ := fun x ↦
    (((G.induce ({v₀}ᶜ : Set V)).between R B).neighborSet x).ncard
  obtain ⟨hR_sub, hB_sub, hdisj_RB, hunion_RB, hR_indep, -, -⟩ := hRB.induce_image
  obtain ⟨hsup_G, hdisj₁₂, hdisj₁₂_₃⟩ := eq_sup_sup_of_goodRBPartition hRB
  have hu₀_mem : u₀.1 ∈ G.neighborSet v₀ ∧ u₀ ∈ R := by
    have hmem : u₀.1 ∈ G.neighborSet v₀ ∩ R_V := by rw [hu₀]; rfl
    obtain ⟨h1, ⟨x, hxR, hxeq⟩⟩ := hmem; exact ⟨h1, Subtype.ext hxeq ▸ hxR⟩
  -- Step 1: apply designated coloring / weighting to `G[B]`
  let h : B_V → ℕ := fun v ↦ 2 * dRB ⟨v.1, hB_sub v.2⟩ + if G.Adj v₀ v.1 then 2 else 0
  have hh : ∀ v : B_V, Even (h v) := fun v ↦ by
    dsimp only [h]; split_ifs
    · exact (even_two_mul _).add ⟨1, rfl⟩
    · rw [add_zero]; exact even_two_mul _
  obtain ⟨ω₁, f, hω₁_bdd', hf_odd, hf_proper, hf_diff⟩ :=
    exists_odd_designated_coloring_and_edgeWeighting G_B h hh
  have hω₁_bdd : ω₁.IsKWeighting 3 := EdgeLabeling.isKWeighting_iff.mpr hω₁_bdd'
  let s₁ : B_V → ℕ := G_B.inducedWeight ω₁
  let β : ∀ x ∈ B, ℤ := fun x hx ↦
    (f ⟨x.1, ⟨x, hx, rfl⟩⟩ : ℤ) - (s₁ ⟨x.1, ⟨x, hx, rfl⟩⟩ : ℤ) - 2 * (dRB x : ℤ)
  have hβ_mem : ∀ (x : ({v₀}ᶜ : Set V)) (hx : x ∈ B), G.Adj v₀ x.1 → β x hx = 1 ∨ β x hx = 3 := by
    intro x hx hadj; have hd := hf_diff ⟨x.1, ⟨x, hx, rfl⟩⟩
    have hsub : (⟨x.1, hB_sub ⟨x, hx, rfl⟩⟩ : ({v₀}ᶜ : Set V)) = x := Subtype.ext rfl
    dsimp only [h] at hd
    rw [hsub, ite_eq_left_iff.mpr fun hn ↦ absurd hadj hn, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hd
    dsimp only [β, s₁]; omega
  wlog hβ_ord : β v₁ hv₁.2 = β vₖ hvₖ.2 ∨ (β v₁ hv₁.2 = 3 ∧ β vₖ hvₖ.2 = 1)
    generalizing v₁ vₖ p with Hwlog
  · refine Hwlog hvₖ hv₁ p.reverse hp.reverse ?_
      (by simpa [Walk.support_reverse] using hu₀_notMem) ?_
    · rw [Walk.not_nil_iff_lt_length, Walk.length_reverse]
      exact Walk.not_nil_iff_lt_length.mp hp_nontriv
    · rcases hβ_mem v₁ hv₁.2 hv₁.1 with h1 | h1 <;> rcases hβ_mem vₖ hvₖ.2 hvₖ.1 with h2 | h2
      · exact Or.inl (h2.trans h1.symm)
      · exact Or.inr ⟨h2, h1⟩
      · exact False.elim (hβ_ord (Or.inr ⟨h1, h2⟩))
      · exact Or.inl (h2.trans h1.symm)
  have hBR : ((G.induce ({v₀}ᶜ : Set V)).between R B).IsBipartiteWith B R :=
    hRB.isBipartiteWith_between
  obtain ⟨hL_even, hL_two, hv₁_ne_vₖ⟩ :=
    even_length_and_two_le_of_bipartite_path hBR p hp hp_nontriv hv₁.2 hvₖ.2
  have hdeg_pos : ∀ x : ({v₀}ᶜ : Set V), 1 ≤ dRB x := fun x ↦ by
    have ⟨y, hyx⟩ : ∃ y : ({v₀}ᶜ : Set V), y ≠ x :=
      if hx1 : x = v₁ then ⟨vₖ, fun h1 ↦ hv₁_ne_vₖ (hx1.symm.trans h1.symm)⟩
      else ⟨v₁, fun h1 ↦ hx1 h1.symm⟩
    obtain ⟨q⟩ := hRB.between_connected x y
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨q.snd, q.adj_snd fun hnil ↦ by cases hnil; exact hyx rfl⟩)
  have hu₀_ne_v₁ : u₀ ≠ v₁ := fun h1 ↦ Set.disjoint_left.mp hRB.disjoint hu₀_mem.2 (h1 ▸ hv₁.2)
  have hu₀_ne_vₖ : u₀ ≠ vₖ := fun h1 ↦ Set.disjoint_left.mp hRB.disjoint hu₀_mem.2 (h1 ▸ hvₖ.2)
  -- Step 2: define `caseB`, `R'`, and `ω₂` on edges incident to `v₀`
  let caseB : Prop := β v₁ hv₁.2 = 3 ∧ β vₖ hvₖ.2 = 1
  let R' : Set ({v₀}ᶜ : Set V) := if caseB then {u₀} else ∅
  have hR'_sub : R' ⊆ R := by
    dsimp only [R']; split_ifs; exacts [Set.singleton_subset_iff.mpr hu₀_mem.2, Set.empty_subset R]
  let ω₂ : G₂.EdgeLabeling ℕ := fun e ↦
    if caseB ∧ (e.1 = s(v₀, u₀.1) ∨ e.1 = s(v₀, v₁.1)) then 3 else 2
  have hω₂_bdd : ω₂.IsKWeighting 3 :=
    EdgeLabeling.isKWeighting_iff.mpr fun e ↦ by dsimp only [ω₂]; split_ifs <;> omega
  have hω₂_wt_adj : ∀ x : ({v₀}ᶜ : Set V), G.Adj v₀ x.1 →
      G₂.inducedWeight ω₂ x.1 = if caseB ∧ (x = u₀ ∨ x = v₁) then 3 else 2 := by
    intro x hx; rw [inducedWeight_between_singleton_of_adj ω₂ hx]; dsimp only [ω₂]
    have hiff : (s(v₀, x.1) = s(v₀, u₀.1) ∨ s(v₀, x.1) = s(v₀, v₁.1)) ↔ (x = u₀ ∨ x = v₁) := by
      simp only [Sym2.eq_iff, true_and]; refine ⟨?_, by rintro (rfl | rfl) <;> simp⟩
      rintro ((h1 | ⟨h1, _⟩) | (h1 | ⟨h1, _⟩))
      · exact Or.inl (Subtype.ext h1)
      · exact False.elim (u₀.2 h1.symm)
      · exact Or.inr (Subtype.ext h1)
      · exact False.elim (v₁.2 h1.symm)
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 ⟨h1.1, hiff.mp h1.2⟩)
    · exact False.elim (h1 ⟨h2.1, hiff.mpr h2.2⟩)
    · rfl
  have hω₂_v₀_even : Even (G₂.inducedWeight ω₂ v₀) := by
    rw [even_inducedWeight_iff_even_ncard]; by_cases hcb : caseB
    · let e_u : G₂.edgeSet := ⟨s(v₀, u₀.1), G₂.mem_edgeSet.mpr ⟨hu₀_mem.1, Or.inl ⟨rfl, u₀.2⟩⟩⟩
      let e_v : G₂.edgeSet := ⟨s(v₀, v₁.1), G₂.mem_edgeSet.mpr ⟨hv₁.1, Or.inl ⟨rfl, v₁.2⟩⟩⟩
      have hset : {e : G₂.edgeSet | v₀ ∈ (e : Sym2 V) ∧ Odd (ω₂ e)} = {e_u, e_v} := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ω₂]
        refine ⟨fun ⟨_, ho⟩ ↦ ?_, ?_⟩
        · split_ifs at ho with hc
          · exact hc.2.imp Subtype.ext Subtype.ext
          · exact False.elim ((by decide : ¬ Odd 2) ho)
        · rintro (rfl | rfl)
          · exact ⟨Sym2.mem_mk_left _ _,
              by rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hcb, Or.inl rfl⟩ hn]; decide⟩
          · exact ⟨Sym2.mem_mk_left _ _,
              by rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hcb, Or.inr rfl⟩ hn]; decide⟩
      have hne : e_u ≠ e_v := fun h1 ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h1)).elim
        (fun h3 ↦ hu₀_ne_v₁ (Subtype.ext h3.2)) (fun h3 ↦ v₁.2 h3.1.symm)
      rw [hset, Set.ncard_pair hne]; exact ⟨1, rfl⟩
    · have hset : {e : G₂.edgeSet | v₀ ∈ (e : Sym2 V) ∧ Odd (ω₂ e)} = ∅ := by
        ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, ω₂]
        rintro ⟨_, ho⟩; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.1 hcb] at ho
        exact (by decide : ¬ Odd 2) ho
      rw [hset, Set.ncard_empty]; exact ⟨0, rfl⟩
  -- Step 3: define `α` and apply `exists_bipartite_target_edgeWeighting_with_path`
  let α : ({v₀}ᶜ : Set V) → ℕ := fun x ↦
    if hx : x ∈ B then f ⟨x.1, ⟨x, hx, rfl⟩⟩ - s₁ ⟨x.1, ⟨x, hx, rfl⟩⟩ - G₂.inducedWeight ω₂ x.1
    else 0
  have hα_spec : ∀ (x : ({v₀}ᶜ : Set V)) (hx : x ∈ B),
      s₁ ⟨x.1, ⟨x, hx, rfl⟩⟩ + G₂.inducedWeight ω₂ x.1 + α x = f ⟨x.1, ⟨x, hx, rfl⟩⟩ ∧
      (if caseB ∧ x = v₁ then α x = 2 * dRB x
      else α x = 2 * dRB x - 1 ∨ α x = 2 * dRB x + 1) := by
    intro x hx; have hd_pos := hdeg_pos x; have hdiff := hf_diff ⟨x.1, ⟨x, hx, rfl⟩⟩
    have hsub : (⟨x.1, hB_sub ⟨x, hx, rfl⟩⟩ : ({v₀}ᶜ : Set V)) = x := Subtype.ext rfl
    dsimp only [h] at hdiff; rw [hsub, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hdiff
    have hx_ne_u₀ : x ≠ u₀ := fun h1 ↦ Set.disjoint_left.mp hRB.disjoint hu₀_mem.2 (h1 ▸ hx)
    have hαx : α x = f ⟨x.1, ⟨x, hx, rfl⟩⟩ - s₁ ⟨x.1, ⟨x, hx, rfl⟩⟩ - G₂.inducedWeight ω₂ x.1 := by
      dsimp only [α]; simp only [hx, ↓reduceDIte]
    rw [hαx]; by_cases hadj : G.Adj v₀ x.1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hadj hn] at hdiff
      have hω₂_x := hω₂_wt_adj x hadj; split_ifs with hcbx
      · have hβx : β x hx = 3 := hcbx.2 ▸ hcbx.1.1; dsimp only [β] at hβx
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hcbx.1, Or.inr hcbx.2⟩ hn] at hω₂_x
        rw [hω₂_x]; dsimp only [s₁] at *; omega
      · rw [ite_eq_right_iff.mpr fun (hc : caseB ∧ (x = u₀ ∨ x = v₁)) ↦
          absurd (hc.2.elim (fun h1 ↦ False.elim (hx_ne_u₀ h1)) (fun h1 ↦ ⟨hc.1, h1⟩)) hcbx]
          at hω₂_x
        rw [hω₂_x]; dsimp only [s₁] at *; omega
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hadj] at hdiff
      have hω₂_x := inducedWeight_between_singleton_of_not_adj ω₂ x.2 hadj
      have hncb : ¬ (caseB ∧ x = v₁) := fun hc ↦ hadj (hc.2 ▸ hv₁.1)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hncb, hω₂_x]; dsimp only [s₁] at *; omega
  have hα_range : ∀ x ∈ B, (α x : ℤ) ∈
      ({2 * (dRB x : ℤ) - 1, 2 * (dRB x : ℤ), 2 * (dRB x : ℤ) + 1} : Set ℤ) := by
    intro x hx; have hspec := (hα_spec x hx).2; have hd := hdeg_pos x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; split_ifs at hspec
    · exact Or.inr (Or.inl (by omega))
    · exact hspec.elim (fun h1 ↦ Or.inl (by omega)) (fun h1 ↦ Or.inr (Or.inr (by omega)))
  have hα_even : Even (R'.ncard + ∑ x ∈ (Set.toFinite B).toFinset, α x) := by
    have hB_even : Even (Set.toFinite B).toFinset.card := by
      have hnc : B.ncard = (Set.toFinite B).toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hnc ▸ hRB.even_ncard
    by_cases hcb : caseB
    · have hR'_card : R'.ncard = 1 := by simp [R', hcb]
      have hv₁_fin : v₁ ∈ (Set.toFinite B).toFinset := (Set.Finite.mem_toFinset _).mpr hv₁.2
      rw [hR'_card, ← Finset.add_sum_erase _ _ hv₁_fin]
      have hα₁ : α v₁ = 2 * dRB v₁ := by
        have hs := (hα_spec v₁ hv₁.2).2; simp only [hcb, and_self, ↓reduceIte] at hs; exact hs
      have herase : ¬ Even (∑ x ∈ (Set.toFinite B).toFinset.erase v₁, α x) := by
        rw [even_sum_of_all_odd]
        · rw [Finset.card_erase_of_mem hv₁_fin]; have hpos := Finset.card_pos.mpr ⟨v₁, hv₁_fin⟩
          obtain ⟨m, hm⟩ := hB_even; simp only [Nat.even_iff]; omega
        · intro x hx; have hxB := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hx)
          have hs := (hα_spec x hxB).2; have hd := hdeg_pos x
          simp only [Finset.ne_of_mem_erase hx, and_false, ↓reduceIte] at hs
          rcases hs with h1 | h1 <;> rw [Nat.odd_iff] <;> omega
      rw [Nat.even_iff] at herase ⊢; omega
    · have hR'_card : R'.ncard = 0 := by simp [R', hcb]
      rw [hR'_card, zero_add, even_sum_of_all_odd]
      · exact hB_even
      · intro x hx; have hxB := (Set.Finite.mem_toFinset _).mp hx
        have hs := (hα_spec x hxB).2; have hd := hdeg_pos x
        simp only [hcb, false_and, ↓reduceIte] at hs
        rcases hs with h1 | h1 <;> rw [Nat.odd_iff] <;> omega
  obtain ⟨ω₃, hω₃_bdd, hω₃_Reven, hω₃_Rodd, hω₃_B, hω₃_start, hω₃_mid, hω₃_end⟩ :=
    exists_bipartite_target_edgeWeighting_with_path hRB.between_connected hBR hα_range hR'_sub
      hα_even p hp hL_two hv₁.2 hvₖ.2
  -- Step 4: glue `ω₁`, `ω₂`, `ω₃` into `ω` on `G`
  let ω₁₂ : (G₁ ⊔ G₂).EdgeLabeling ℕ := EdgeLabeling.glue rfl hdisj₁₂ ω₁.liftSpanningCoe ω₂
  let ω : G.EdgeLabeling ℕ := EdgeLabeling.glue hsup_G hdisj₁₂_₃ ω₁₂ ω₃.liftSpanningCoe
  have hω_bdd : ω.IsKWeighting 3 := by
    rw [EdgeLabeling.isKWeighting_glue_iff, EdgeLabeling.isKWeighting_glue_iff,
      EdgeLabeling.isKWeighting_liftSpanningCoe_iff, EdgeLabeling.isKWeighting_liftSpanningCoe_iff]
    exact ⟨⟨hω₁_bdd, hω₂_bdd⟩, hω₃_bdd⟩
  have hω_wt : ∀ v : V, G.inducedWeight ω v = G₁.inducedWeight ω₁.liftSpanningCoe v +
      G₂.inducedWeight ω₂ v + G₃.inducedWeight ω₃.liftSpanningCoe v := fun v ↦ by
    rw [inducedWeight_glue hsup_G hdisj₁₂_₃ ω₁₂ ω₃.liftSpanningCoe v,
      inducedWeight_glue rfl hdisj₁₂ ω₁.liftSpanningCoe ω₂ v]
  have hω_B : ∀ (x : ({v₀}ᶜ : Set V)) (hx : x ∈ B),
      G.inducedWeight ω x.1 = f ⟨x.1, ⟨x, hx, rfl⟩⟩ := fun x hx ↦ by
    rw [hω_wt, inducedWeight_liftSpanningCoe_of_mem ω₁ (⟨x, hx, rfl⟩ : x.1 ∈ B_V),
      inducedWeight_liftSpanningCoe_of_mem ω₃ x.2,
      show (⟨x.1, x.2⟩ : ({v₀}ᶜ : Set V)) = x from Subtype.ext rfl, hω₃_B x hx]
    exact (hα_spec x hx).1
  have hω_R_even : ∀ x ∈ R, Even (G.inducedWeight ω x.1) := by
    intro x hx
    have hx_notB : x.1 ∉ B_V := fun hmem ↦ Set.disjoint_left.mp hdisj_RB ⟨x, hx, rfl⟩ hmem
    rw [hω_wt, inducedWeight_liftSpanningCoe_of_notMem ω₁ hx_notB, zero_add,
      inducedWeight_liftSpanningCoe_of_mem ω₃ x.2,
      show (⟨x.1, x.2⟩ : ({v₀}ᶜ : Set V)) = x from Subtype.ext rfl]
    by_cases hxu : x = u₀
    · rw [hxu, hω₂_wt_adj u₀ hu₀_mem.1]; have huR : u₀ ∈ R := hxu ▸ hx
      by_cases hcb : caseB
      · simp only [hcb, true_or, and_self, ↓reduceIte]
        obtain ⟨k, hk⟩ := hω₃_Rodd u₀ (by simp [R', hcb]); exact ⟨k + 2, by omega⟩
      · simp only [hcb, false_and, ↓reduceIte]
        obtain ⟨k, hk⟩ := hω₃_Reven u₀ ⟨huR, by simp [R', hcb]⟩; exact ⟨k + 1, by omega⟩
    · have hna : ¬ G.Adj v₀ x.1 := fun hadj ↦ by
        have hmem : x.1 ∈ G.neighborSet v₀ ∩ R_V := ⟨hadj, ⟨x, hx, rfl⟩⟩
        rw [hu₀, Set.mem_singleton_iff] at hmem; exact hxu (Subtype.ext hmem)
      rw [inducedWeight_between_singleton_of_not_adj ω₂ x.2 hna, zero_add]
      exact hω₃_Reven x ⟨hx, by dsimp only [R']; split_ifs <;> simp [hxu]⟩
  have hω_v₀_eq : G.inducedWeight ω v₀ = G₂.inducedWeight ω₂ v₀ := by
    rw [hω_wt, inducedWeight_liftSpanningCoe_of_notMem ω₁ (fun hmem ↦ hB_sub hmem rfl),
      inducedWeight_liftSpanningCoe_of_notMem ω₃ (fun hmem ↦ hmem rfl), zero_add, add_zero]
  have hcoloring : ∀ ω' : G.EdgeLabeling ℕ, ω'.IsKWeighting 3 →
      (∀ (x : ({v₀}ᶜ : Set V)) (hx : x ∈ B), G.inducedWeight ω' x.1 = f ⟨x.1, ⟨x, hx, rfl⟩⟩) →
      (∀ x ∈ R, Even (G.inducedWeight ω' x.1)) → Even (G.inducedWeight ω' v₀) →
      G.inducedWeight ω' v₀ ≠ G.inducedWeight ω' u₀.1 → G.HasVertexColoringWeighting 3 := by
    intro ω' hbdd hB' hR' hv₀' hne_vu
    have hside_v₀ : ∀ y : V, G.Adj v₀ y → G.inducedWeight ω' v₀ ≠ G.inducedWeight ω' y := by
      intro y hxy heq
      rcases (hunion_RB.symm ▸ hxy.ne.symm : y ∈ R_V ∪ B_V) with ⟨yr, hyr, rfl⟩ | ⟨yb, hyb, rfl⟩
      · have hmem : yr.1 ∈ G.neighborSet v₀ ∩ R_V := ⟨hxy, ⟨yr, hyr, rfl⟩⟩
        rw [hu₀, Set.mem_singleton_iff] at hmem; exact hne_vu (Subtype.ext hmem ▸ heq)
      · rw [hB' yb hyb] at heq; exact Nat.not_even_iff_odd.mpr (hf_odd _) (heq ▸ hv₀')
    refine hasVertexColoringWeighting_iff_inducedWeight.mpr ⟨ω', hbdd, fun x y hxy heq ↦ ?_⟩
    by_cases hx0 : x = v₀
    · exact hside_v₀ y (hx0 ▸ hxy) (hx0 ▸ heq)
    · by_cases hy0 : y = v₀
      · exact hside_v₀ x (hy0 ▸ hxy.symm) (hy0 ▸ heq.symm)
      · rcases (hunion_RB.symm ▸ hx0 : x ∈ R_V ∪ B_V) with ⟨xr, hxr, rfl⟩ | ⟨xb, hxb, rfl⟩ <;>
          rcases (hunion_RB.symm ▸ hy0 : y ∈ R_V ∪ B_V) with ⟨yr, hyr, rfl⟩ | ⟨yb, hyb, rfl⟩
        · exact hR_indep ⟨xr, hxr, rfl⟩ ⟨yr, hyr, rfl⟩ hxy.ne hxy
        · rw [hB' yb hyb] at heq; exact Nat.not_even_iff_odd.mpr (hf_odd _) (heq ▸ hR' xr hxr)
        · rw [hB' xb hxb] at heq; exact Nat.not_even_iff_odd.mpr (hf_odd _) (heq.symm ▸ hR' yr hyr)
        · rw [hB' xb hxb, hB' yb hyb] at heq
          exact hf_proper (u := ⟨xb.1, ⟨xb, hxb, rfl⟩⟩) (v := ⟨yb.1, ⟨yb, hyb, rfl⟩⟩) hxy heq
  by_cases hconf : G.inducedWeight ω v₀ = G.inducedWeight ω u₀.1
  swap
  · exact hcoloring ω hω_bdd hω_B hω_R_even (hω_v₀_eq ▸ hω₂_v₀_even) hconf
  -- Step 5: resolve conflict `s_ω(v₀) = s_ω(u₀)` along the cycle `v₀ - v₁ - ... - vₖ - v₀`
  let eStart₀ : G.edgeSet := ⟨s(v₀, v₁.1), G.mem_edgeSet.mpr hv₁.1⟩
  let eEnd₀ : G.edgeSet := ⟨s(v₀, vₖ.1), G.mem_edgeSet.mpr hvₖ.1⟩
  let pEdgeH : Fin p.length → ((G.induce ({v₀}ᶜ : Set V)).between R B).edgeSet := fun j ↦
    ⟨s(p.getVert j.1, p.getVert (j.1 + 1)),
      ((G.induce ({v₀}ᶜ : Set V)).between R B).mem_edgeSet.mpr (p.adj_getVert_succ j.2)⟩
  let pEdge : Fin p.length → G.edgeSet := fun j ↦
    ⟨s((p.getVert j.1).1, (p.getVert (j.1 + 1)).1), G.mem_edgeSet.mpr (p.adj_getVert_succ j.2).1⟩
  have hpEdge_inj : Function.Injective pEdge := fun j₁ j₂ heq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact Fin.ext (hp.getVert_injOn (by simp [j₁.2.le]) (by simp [j₂.2.le]) (Subtype.ext ha))
    · have h1 := hp.getVert_injOn (by simp [j₁.2.le]) (by simp [Nat.succ_le_of_lt j₂.2])
        (Subtype.ext ha)
      have h2 := hp.getVert_injOn (by simp [Nat.succ_le_of_lt j₁.2]) (by simp [j₂.2.le])
        (Subtype.ext hb)
      omega
  have heStart_ne_eEnd : eStart₀ ≠ eEnd₀ := fun heq ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
      (fun h1 ↦ hv₁_ne_vₖ (Subtype.ext h1.2)) (fun h1 ↦ vₖ.2 h1.1.symm)
  have hv₀_notMem_pEdge : ∀ j : Fin p.length, v₀ ∉ (pEdge j).1 := fun j hmem ↦
    (Sym2.mem_iff.mp hmem).elim (fun h1 ↦ (p.getVert j.1).2 h1.symm)
      (fun h1 ↦ (p.getVert (j.1 + 1)).2 h1.symm)
  have heStart_ne_pEdge : ∀ j : Fin p.length, eStart₀ ≠ pEdge j :=
    fun j heq ↦ hv₀_notMem_pEdge j (heq ▸ Sym2.mem_mk_left v₀ v₁.1)
  have heEnd_ne_pEdge : ∀ j : Fin p.length, eEnd₀ ≠ pEdge j :=
    fun j heq ↦ hv₀_notMem_pEdge j (heq ▸ Sym2.mem_mk_left v₀ vₖ.1)
  have hω_eStart : ω eStart₀ = if caseB then 3 else 2 := by
    let e₂ : G₂.edgeSet := ⟨s(v₀, v₁.1), G₂.mem_edgeSet.mpr ⟨hv₁.1, Or.inl ⟨rfl, v₁.2⟩⟩⟩
    have heq : eStart₀ = (Hom.ofLE (hsup_G ▸ le_sup_left)).mapEdgeSet
        ((Hom.ofLE le_sup_right).mapEdgeSet e₂) := Subtype.ext rfl
    rw [heq]; dsimp only [ω, ω₁₂]; rw [EdgeLabeling.glue_apply_left, EdgeLabeling.glue_apply_right]
    dsimp only [ω₂, e₂]; by_cases hcb : caseB <;> simp [hcb]
  have hω_eEnd : ω eEnd₀ = 2 := by
    let e₂ : G₂.edgeSet := ⟨s(v₀, vₖ.1), G₂.mem_edgeSet.mpr ⟨hvₖ.1, Or.inl ⟨rfl, vₖ.2⟩⟩⟩
    have heq : eEnd₀ = (Hom.ofLE (hsup_G ▸ le_sup_left)).mapEdgeSet
        ((Hom.ofLE le_sup_right).mapEdgeSet e₂) := Subtype.ext rfl
    rw [heq]; dsimp only [ω, ω₁₂]; rw [EdgeLabeling.glue_apply_left, EdgeLabeling.glue_apply_right]
    dsimp only [ω₂, e₂]; refine ite_eq_right_iff.mpr fun ⟨_, h1⟩ ↦ False.elim ?_
    rcases h1 with h1 | h1 <;> rw [Sym2.eq_iff] at h1
    · exact h1.elim (fun h2 ↦ hu₀_ne_vₖ (Subtype.ext h2.2.symm)) (fun h2 ↦ u₀.2 h2.1.symm)
    · exact h1.elim (fun h2 ↦ hv₁_ne_vₖ (Subtype.ext h2.2.symm)) (fun h2 ↦ v₁.2 h2.1.symm)
  have hω_pEdge : ∀ j : Fin p.length, ω (pEdge j) = ω₃ (pEdgeH j) := fun j ↦ by
    have heq : pEdge j = (Hom.ofLE (hsup_G ▸ le_sup_right : G₃ ≤ G)).mapEdgeSet
        ((Embedding.spanningCoe ((G.induce ({v₀}ᶜ : Set V)).between R B)).mapEdgeSet (pEdgeH j)) :=
      Subtype.ext rfl
    rw [heq]; dsimp only [ω]; rw [EdgeLabeling.glue_apply_right, EdgeLabeling.liftSpanningCoe_apply]
  -- Signed deltas parameterized by blue vertices along `p`
  let d₀ : ℤ := if β v₁ hv₁.2 = 3 ∧ β vₖ hvₖ.2 = 3 then 1 else -1
  let dBlue : ℕ → ℤ := fun m ↦
    if m = 0 then d₀ else if hm : m < p.length then
      if ω₃ (pEdgeH ⟨m - 1, by omega⟩) < 3 ∧ 1 < ω₃ (pEdgeH ⟨m, hm⟩) then 1 else -1
    else -d₀
  let dPath : Fin p.length → ℤ := fun j ↦ if Even j.1 then -dBlue j.1 else dBlue (j.1 + 1)
  have hd₀_pm : d₀ = 1 ∨ d₀ = -1 := by dsimp only [d₀]; split_ifs <;> simp
  have hdPath_pm : ∀ j : Fin p.length, dPath j = 1 ∨ dPath j = -1 := fun j ↦ by
    dsimp only [dPath, dBlue]; split_ifs <;> rcases hd₀_pm with h1 | h1 <;> simp [h1]
  have hstart_end_bdd :
      1 ≤ (ω eStart₀ : ℤ) + d₀ ∧ (ω eStart₀ : ℤ) + d₀ ≤ 3 ∧
      1 ≤ (ω eEnd₀ : ℤ) + d₀ ∧ (ω eEnd₀ : ℤ) + d₀ ≤ 3 ∧
      1 ≤ (ω (pEdge ⟨0, by omega⟩) : ℤ) - d₀ ∧ (ω (pEdge ⟨0, by omega⟩) : ℤ) - d₀ ≤ 3 ∧
      1 ≤ (ω (pEdge ⟨p.length - 1, by omega⟩) : ℤ) - d₀ ∧
        (ω (pEdge ⟨p.length - 1, by omega⟩) : ℤ) - d₀ ≤ 3 := by
    have h0_eq : pEdgeH ⟨0, by omega⟩ = ⟨s(v₁, p.snd),
        ((G.induce ({v₀}ᶜ : Set V)).between R B).mem_edgeSet.mpr (p.adj_snd hp_nontriv)⟩ :=
      Subtype.ext (by simp [pEdgeH, Walk.getVert_zero])
    have hL_eq : pEdgeH ⟨p.length - 1, by omega⟩ = ⟨s(p.penultimate, vₖ),
        ((G.induce ({v₀}ᶜ : Set V)).between R B).mem_edgeSet.mpr (p.adj_penultimate hp_nontriv)⟩ :=
      Subtype.ext (by simp [pEdgeH, show p.length - 1 + 1 = p.length by omega, Walk.getVert_length])
    have hω0_bdd := EdgeLabeling.isKWeighting_iff.mp hω₃_bdd (pEdgeH ⟨0, by omega⟩)
    have hωL_bdd := EdgeLabeling.isKWeighting_iff.mp hω₃_bdd (pEdgeH ⟨p.length - 1, by omega⟩)
    have hst := hω₃_start (p.adj_snd hp_nontriv); have hen := hω₃_end (p.adj_penultimate hp_nontriv)
    rw [hω_pEdge, hω_pEdge, h0_eq, hL_eq]; rw [h0_eq] at hω0_bdd; rw [hL_eq] at hωL_bdd
    have hα₁_val : (α v₁ : ℤ) = 2 * (dRB v₁ : ℤ) + β v₁ hv₁.2 - (if caseB then 3 else 2) := by
      have h1 := congrArg (Nat.cast (R := ℤ)) (hα_spec v₁ hv₁.2).1
      have h2 := hω₂_wt_adj v₁ hv₁.1; simp only [or_true, and_true] at h2; rw [h2] at h1
      push_cast at h1; dsimp only [β]; split_ifs at h1 ⊢ <;> omega
    have hαₖ_val : (α vₖ : ℤ) = 2 * (dRB vₖ : ℤ) + β vₖ hvₖ.2 - 2 := by
      have h1 := congrArg (Nat.cast (R := ℤ)) (hα_spec vₖ hvₖ.2).1; have h2 := hω₂_wt_adj vₖ hvₖ.1
      have hnot : ¬ (caseB ∧ (vₖ = u₀ ∨ vₖ = v₁)) :=
        fun ⟨_, h3⟩ ↦ h3.elim (fun h4 ↦ hu₀_ne_vₖ h4.symm) (fun h4 ↦ hv₁_ne_vₖ h4.symm)
      simp only [hnot, ↓reduceIte] at h2; rw [h2] at h1; push_cast at h1; dsimp only [β]; omega
    dsimp only [dRB] at hα₁_val hαₖ_val; rw [hω_eStart, hω_eEnd]
    rcases hβ_ord with heq | ⟨h1, h2⟩
    · rcases hβ_mem v₁ hv₁.2 hv₁.1 with h1 | h1
      · have h2 : β vₖ hvₖ.2 = 1 := heq.symm.trans h1; have hncb : ¬ caseB := fun hc ↦ by omega
        have hd0 : d₀ = -1 := by dsimp only [d₀]; split_ifs <;> omega
        simp only [hncb, ↓reduceIte] at hα₁_val ⊢; rw [hd0]; split_ifs at hst hen <;> omega
      · have h2 : β vₖ hvₖ.2 = 3 := heq.symm.trans h1; have hncb : ¬ caseB := fun hc ↦ by omega
        have hd0 : d₀ = 1 := by dsimp only [d₀]; split_ifs <;> omega
        simp only [hncb, ↓reduceIte] at hα₁_val ⊢; rw [hd0]; split_ifs at hst hen <;> omega
    · have hcb : caseB := ⟨h1, h2⟩; have hd0 : d₀ = -1 := by dsimp only [d₀]; split_ifs <;> omega
      simp only [hcb, ↓reduceIte] at hα₁_val ⊢; rw [hd0]; split_ifs at hst hen <;> omega
  have hmid_spec : ∀ (m : ℕ) (hm0 : 0 < m) (hmL : m < p.length), Even m →
      1 ≤ (ω₃ (pEdgeH ⟨m - 1, by omega⟩) : ℤ) + dBlue m ∧
        (ω₃ (pEdgeH ⟨m - 1, by omega⟩) : ℤ) + dBlue m ≤ 3 ∧
      1 ≤ (ω₃ (pEdgeH ⟨m, hmL⟩) : ℤ) - dBlue m ∧
        (ω₃ (pEdgeH ⟨m, hmL⟩) : ℤ) - dBlue m ≤ 3 := by
    intro m hm0 hmL hm_ev
    have hmB := (getVert_mem_iff_of_isBipartiteWith hBR p hv₁.2 m (by omega)).1.mpr hm_ev
    have hprev : ((G.induce ({v₀}ᶜ : Set V)).between R B).Adj (p.getVert (m - 1)) (p.getVert m) :=
      by simpa [Nat.sub_add_cancel hm0] using p.adj_getVert_succ (show m - 1 < p.length by omega)
    have hnext := p.adj_getVert_succ hmL; have hsum := hω₃_mid m hm0 hmL hmB hprev hnext
    have ha_eq : (⟨s(p.getVert (m - 1), p.getVert m), hprev⟩ :
        ((G.induce ({v₀}ᶜ : Set V)).between R B).edgeSet) =
        pEdgeH ⟨m - 1, by omega⟩ := Subtype.ext (by simp [pEdgeH, Nat.sub_add_cancel hm0])
    have hb_eq : (⟨s(p.getVert m, p.getVert (m + 1)), hnext⟩ :
        ((G.induce ({v₀}ᶜ : Set V)).between R B).edgeSet) = pEdgeH ⟨m, hmL⟩ := Subtype.ext rfl
    rw [ha_eq, hb_eq] at hsum
    have ha_b := EdgeLabeling.isKWeighting_iff.mp hω₃_bdd (pEdgeH ⟨m - 1, by omega⟩)
    have hb_b := EdgeLabeling.isKWeighting_iff.mp hω₃_bdd (pEdgeH ⟨m, hmL⟩)
    have hspec := balanced_step_spec ha_b.1 ha_b.2 hb_b.1 hb_b.2 hsum
    have hd_eq : dBlue m =
        if ω₃ (pEdgeH ⟨m - 1, by omega⟩) < 3 ∧ 1 < ω₃ (pEdgeH ⟨m, hmL⟩) then 1 else -1 := by
      dsimp only [dBlue]; simp [show m ≠ 0 by omega, hmL]
    rw [hd_eq]; exact hspec.2
  have hpEdge_bdd : ∀ j : Fin p.length,
      1 ≤ (ω (pEdge j) : ℤ) + dPath j ∧ (ω (pEdge j) : ℤ) + dPath j ≤ 3 := by
    intro ⟨j, hjL⟩; by_cases h0 : j = 0
    · subst h0; dsimp only [dPath, dBlue]; simp only [Even.zero, ↓reduceIte]
      exact ⟨hstart_end_bdd.2.2.2.2.1, hstart_end_bdd.2.2.2.2.2.1⟩
    · by_cases hL1 : j = p.length - 1
      · subst hL1
        have hne : ¬ Even (p.length - 1) := by obtain ⟨m, hm⟩ := hL_even; rw [Nat.even_iff]; omega
        dsimp only [dPath, dBlue]; simp only [hne, ↓reduceIte, show p.length - 1 + 1 = p.length
          by omega, show p.length ≠ 0 by omega, lt_irrefl, ↓reduceDIte]
        exact ⟨hstart_end_bdd.2.2.2.2.2.2.1, hstart_end_bdd.2.2.2.2.2.2.2⟩
      · by_cases hev : Even j
        · have hs := hmid_spec j (by omega) hjL hev
          dsimp only [dPath]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hev hn, hω_pEdge ⟨j, hjL⟩]
          have h1 := hs.2.2.1; have h2 := hs.2.2.2; omega
        · have hmL : j + 1 < p.length := by omega
          have hs := hmid_spec (j + 1) (by omega) hmL (Nat.even_add_one.mpr hev)
          dsimp only [dPath]; rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hev, hω_pEdge ⟨j, hjL⟩]
          have hidx : (⟨j + 1 - 1, by omega⟩ : Fin p.length) = ⟨j, hjL⟩ := Fin.ext (by simp)
          rw [hidx] at hs; exact ⟨hs.1, hs.2.1⟩
  -- Construct `ω'` and prove the one-shot vertex-weight difference formula
  let δ : G.edgeSet → ℤ := fun e ↦
    if e = eStart₀ ∨ e = eEnd₀ then d₀
    else if hex : ∃ j : Fin p.length, e = pEdge j then dPath hex.choose else 0
  have hδ_eStart : δ eStart₀ = d₀ := by simp [δ]
  have hδ_eEnd : δ eEnd₀ = d₀ := by simp [δ]
  have hδ_pEdge : ∀ j : Fin p.length, δ (pEdge j) = dPath j := fun j ↦ by
    have hne : ¬ (pEdge j = eStart₀ ∨ pEdge j = eEnd₀) :=
      fun h1 ↦ h1.elim (fun h2 ↦ heStart_ne_pEdge j h2.symm) (fun h2 ↦ heEnd_ne_pEdge j h2.symm)
    have hex : ∃ j' : Fin p.length, pEdge j = pEdge j' := ⟨j, rfl⟩
    dsimp only [δ]; simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg dPath (hpEdge_inj hex.choose_spec).symm
  let ω' : G.EdgeLabeling ℕ := fun e ↦ ((ω e : ℤ) + δ e).toNat
  have hω'_spec : ∀ e : G.edgeSet, (1 ≤ ω' e ∧ ω' e ≤ 3) ∧ ((ω' e : ℤ) - (ω e : ℤ) = δ e) := by
    intro e; have hrange : 1 ≤ (ω e : ℤ) + δ e ∧ (ω e : ℤ) + δ e ≤ 3 := by
      by_cases hs : e = eStart₀
      · subst hs; rw [hδ_eStart]; exact ⟨hstart_end_bdd.1, hstart_end_bdd.2.1⟩
      · by_cases he : e = eEnd₀
        · subst he; rw [hδ_eEnd]; exact ⟨hstart_end_bdd.2.2.1, hstart_end_bdd.2.2.2.1⟩
        · by_cases hpj : ∃ j : Fin p.length, e = pEdge j
          · obtain ⟨j, rfl⟩ := hpj; rw [hδ_pEdge j]; exact hpEdge_bdd j
          · have h0 : δ e = 0 := by dsimp only [δ]; simp [hs, he, hpj]
            have hb := EdgeLabeling.isKWeighting_iff.mp hω_bdd e; rw [h0, add_zero]; omega
    dsimp only [ω']; omega
  have hω'_bdd : ω'.IsKWeighting 3 :=
    EdgeLabeling.isKWeighting_iff.mpr fun e ↦ (hω'_spec e).1
  let S : Finset G.edgeSet := insert eStart₀ (insert eEnd₀ (Finset.univ.image pEdge))
  have hdiff_v : ∀ v : V,
      ((G.inducedWeight ω' v : ℕ) : ℤ) - ((G.inducedWeight ω v : ℕ) : ℤ) =
        (if v ∈ eStart₀.1 then d₀ else 0) + (if v ∈ eEnd₀.1 then d₀ else 0) +
          ∑ j : Fin p.length, if v ∈ (pEdge j).1 then dPath j else 0 := by
    intro v; have hS_compl : ∀ e : G.edgeSet, e ∉ S → ω' e = ω e := fun e he ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        not_or, not_exists] at he
      have hnp : ¬ ∃ j : Fin p.length, e = pEdge j := fun ⟨j, hj⟩ ↦ he.2.2 j hj.symm
      have h0 : δ e = 0 := by dsimp only [δ]; simp [he.1, he.2.1, hnp]
      have hsub := (hω'_spec e).2; rw [h0] at hsub; omega
    rw [intCast_inducedWeight_sub_eq_sum_ite ω ω' S hS_compl v]
    have hcongr : ∑ e ∈ S, (if v ∈ e.1 then (ω' e : ℤ) - (ω e : ℤ) else 0) =
        ∑ e ∈ S, if v ∈ e.1 then δ e else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by rw [(hω'_spec e).2]
    have he1_nm : eStart₀ ∉ insert eEnd₀ (Finset.univ.image pEdge) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨heStart_ne_eEnd, fun j h1 ↦ heStart_ne_pEdge j h1.symm⟩
    have he2_nm : eEnd₀ ∉ Finset.univ.image pEdge := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j h1 ↦ heEnd_ne_pEdge j h1.symm
    rw [hcongr]; dsimp only [S]; rw [Finset.sum_insert he1_nm, Finset.sum_insert he2_nm,
      Finset.sum_image (fun _ _ _ _ h1 ↦ hpEdge_inj h1), hδ_eStart, hδ_eEnd]
    simp only [hδ_pEdge, add_assoc]
  have hmem_pEdge : ∀ (i : ℕ) (_ : i ≤ p.length) (j : Fin p.length),
      (p.getVert i).1 ∈ (pEdge j).1 ↔ j.1 = i ∨ j.1 + 1 = i := by
    intro i hi j; simp only [pEdge, Sym2.mem_iff]
    refine ⟨?_, fun h1 ↦ h1.elim (fun h2 ↦ Or.inl (by rw [h2])) (fun h2 ↦ Or.inr (by rw [h2]))⟩
    rintro (h1 | h1)
    · exact Or.inl (hp.getVert_injOn (by simp [j.2.le]) (by simp [hi]) (Subtype.ext h1.symm))
    · exact Or.inr (hp.getVert_injOn (by simp [Nat.succ_le_of_lt j.2]) (by simp [hi])
        (Subtype.ext h1.symm))
  -- Evaluate weight shifts at `v₀`, off `p.support`, and along `p.support`
  have hv₀_diff : ((G.inducedWeight ω' v₀ : ℕ) : ℤ) - ((G.inducedWeight ω v₀ : ℕ) : ℤ) =
      2 * d₀ := by
    rw [hdiff_v v₀]
    have h0 : ∑ j : Fin p.length, (if v₀ ∈ (pEdge j).1 then dPath j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hm ↦ False.elim (hv₀_notMem_pEdge j hm)
    rw [h0, ite_eq_left_iff.mpr (fun hm ↦ False.elim (hm (Sym2.mem_mk_left _ _))),
      ite_eq_left_iff.mpr (fun hm ↦ False.elim (hm (Sym2.mem_mk_left _ _)))]; ring
  have hoff_cycle : ∀ x : ({v₀}ᶜ : Set V), x ∉ p.support →
      G.inducedWeight ω' x.1 = G.inducedWeight ω x.1 := by
    intro x hx; have hd := hdiff_v x.1
    have hns : x.1 ∉ eStart₀.1 := fun hm ↦
      (Sym2.mem_iff.mp hm).elim x.2 (fun h1 ↦ hx (Subtype.ext h1 ▸ p.start_mem_support))
    have hne : x.1 ∉ eEnd₀.1 := fun hm ↦
      (Sym2.mem_iff.mp hm).elim x.2 (fun h1 ↦ hx (Subtype.ext h1 ▸ p.end_mem_support))
    have hnp : ∀ j : Fin p.length, x.1 ∉ (pEdge j).1 := fun j hm ↦
      (Sym2.mem_iff.mp hm).elim (fun h1 ↦ hx (Subtype.ext h1 ▸ p.getVert_mem_support j.1))
        (fun h1 ↦ hx (Subtype.ext h1 ▸ p.getVert_mem_support (j.1 + 1)))
    simp only [hns, hne, hnp, ↓reduceIte, Finset.sum_const_zero, add_zero] at hd; omega
  have hp_vert_diff : ∀ (i : ℕ) (hi : i ≤ p.length),
      (Even i → G.inducedWeight ω' (p.getVert i).1 = G.inducedWeight ω (p.getVert i).1) ∧
      (Odd i → (Even (G.inducedWeight ω' (p.getVert i).1) ↔
        Even (G.inducedWeight ω (p.getVert i).1))) := by
    intro i hi; have hd := hdiff_v (p.getVert i).1
    have hp_sum : ∑ j : Fin p.length, (if (p.getVert i).1 ∈ (pEdge j).1 then dPath j else 0) =
        (if h0 : 0 < i then dPath ⟨i - 1, by omega⟩ else 0) +
          (if hL : i < p.length then dPath ⟨i, hL⟩ else 0) := by
      have hs1 : ∑ j : Fin p.length, (if (p.getVert i).1 ∈ (pEdge j).1 then dPath j else 0) =
          ∑ j : Fin p.length, ((if j.1 + 1 = i then dPath j else 0) +
            (if j.1 = i then dPath j else 0)) := Finset.sum_congr rfl fun j _ ↦ by
        simp only [hmem_pEdge i hi j]
        by_cases ha : j.1 = i <;> by_cases hb : j.1 + 1 = i <;> simp [ha, hb]
      rw [hs1, Finset.sum_add_distrib]; congr 1
      · split_ifs with h0
        · rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
          · simp [Nat.sub_add_cancel h0]
          · intro ⟨j, hjL⟩ _ hne; refine ite_eq_right_iff.mpr fun hm ↦ False.elim (hne ?_)
            exact Fin.ext (by dsimp only at hm ⊢; omega)
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
        · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hm ↦ by omega
      · split_ifs with hL
        · rw [Finset.sum_eq_single ⟨i, hL⟩]
          · simp
          · intro ⟨j, hjL⟩ _ hne; refine ite_eq_right_iff.mpr fun hm ↦ False.elim (hne ?_)
            dsimp only at hm; exact Fin.ext hm
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
        · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hm ↦ by have := j.2; omega
    rw [hp_sum] at hd; by_cases hi0 : i = 0
    · subst hi0; refine ⟨fun _ ↦ ?_, fun ho ↦ False.elim (Nat.not_odd_zero ho)⟩
      rw [Walk.getVert_zero] at hd ⊢
      have h1 : v₁.1 ∈ eStart₀.1 := Sym2.mem_mk_right _ _
      have h2 : v₁.1 ∉ eEnd₀.1 := fun hm ↦
        (Sym2.mem_iff.mp hm).elim v₁.2 (fun h3 ↦ hv₁_ne_vₖ (Subtype.ext h3))
      simp only [h1, h2, ↓reduceIte, lt_irrefl, ↓reduceDIte, show 0 < p.length by omega,
        add_zero, zero_add] at hd
      dsimp only [dPath, dBlue] at hd; simp only [Even.zero, ↓reduceIte] at hd; omega
    · by_cases hiL : i = p.length
      · subst hiL
        refine ⟨fun _ ↦ ?_, fun ho ↦ False.elim (Nat.not_odd_iff_even.mpr hL_even ho)⟩
        rw [Walk.getVert_length] at hd ⊢
        have h1 : vₖ.1 ∉ eStart₀.1 := fun hm ↦
          (Sym2.mem_iff.mp hm).elim vₖ.2 (fun h3 ↦ hv₁_ne_vₖ (Subtype.ext h3.symm))
        have h2 : vₖ.1 ∈ eEnd₀.1 := Sym2.mem_mk_right _ _
        simp only [h1, h2, ↓reduceIte, show 0 < p.length by omega, lt_irrefl, ↓reduceDIte,
          zero_add, add_zero] at hd
        have hne : ¬ Even (p.length - 1) := by obtain ⟨m, hm⟩ := hL_even; rw [Nat.even_iff]; omega
        dsimp only [dPath, dBlue] at hd; simp only [hne, ↓reduceIte,
          show p.length - 1 + 1 = p.length by omega, show p.length ≠ 0 by omega, lt_irrefl,
          ↓reduceDIte] at hd; omega
      · have hi_gt : 0 < i := by omega
        have hi_lt : i < p.length := by omega
        have h1 : (p.getVert i).1 ∉ eStart₀.1 := fun hm ↦
          (Sym2.mem_iff.mp hm).elim (p.getVert i).2 fun h3 ↦ hi0 <|
            hp.getVert_injOn (by simp [hi]) (by simp)
              (by simpa [Walk.getVert_zero] using Subtype.ext h3)
        have h2 : (p.getVert i).1 ∉ eEnd₀.1 := fun hm ↦
          (Sym2.mem_iff.mp hm).elim (p.getVert i).2 fun h3 ↦ hiL <|
            hp.getVert_injOn (by simp [hi]) (by simp)
              (by simpa [Walk.getVert_length] using Subtype.ext h3)
        simp only [h1, h2, ↓reduceIte, hi_gt, hi_lt, ↓reduceDIte, zero_add] at hd
        refine ⟨fun hev ↦ ?_, fun _ ↦ ?_⟩
        · have hne_prev : ¬ Even (i - 1) := by obtain ⟨m, hm⟩ := hev; rw [Nat.even_iff]; omega
          dsimp only [dPath] at hd
          rw [ite_eq_right_iff.mpr (fun h3 ↦ absurd h3 hne_prev),
            ite_eq_left_iff.mpr (fun h3 ↦ absurd hev h3), Nat.sub_add_cancel hi_gt] at hd; omega
        · rcases hdPath_pm ⟨i - 1, by omega⟩ with h3 | h3 <;>
            rcases hdPath_pm ⟨i, hi_lt⟩ with h4 | h4 <;> simp only [Nat.even_iff] <;> omega
  refine hcoloring ω' hω'_bdd ?_ ?_ ?_ ?_
  · intro x hxB; by_cases hxp : x ∈ p.support
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
      rw [(hp_vert_diff i hi).1 ((getVert_mem_iff_of_isBipartiteWith hBR p hv₁.2 i hi).1.mp hxB),
        hω_B _ hxB]
    · rw [hoff_cycle x hxp, hω_B x hxB]
  · intro x hxR; by_cases hxp : x ∈ p.support
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
      exact ((hp_vert_diff i hi).2
        ((getVert_mem_iff_of_isBipartiteWith hBR p hv₁.2 i hi).2.mp hxR)).mpr (hω_R_even _ hxR)
    · rw [hoff_cycle x hxp]; exact hω_R_even x hxR
  · obtain ⟨m, hm⟩ := hω_v₀_eq ▸ hω₂_v₀_even; rw [Nat.even_iff]; omega
  · rw [hoff_cycle u₀ hu₀_notMem, ← hconf]; rcases hd₀_pm with hd0 | hd0 <;> omega

private lemma mem_union_of_mem_support_between {V : Type*} {G : SimpleGraph V} {R B : Set V}
    {u w : V} (p : (G.between R B).Walk u w) (hp : ¬ p.Nil) : ∀ x ∈ p.support, x ∈ R ∪ B := by
  induction p with
  | nil => exact False.elim (hp Walk.Nil.nil)
  | @cons a b c h q ih =>
    have hab : a ∈ R ∪ B ∧ b ∈ R ∪ B := (between_adj.mp h).2.elim
      (fun h1 ↦ ⟨Or.inl h1.1, Or.inr h1.2⟩) (fun h1 ↦ ⟨Or.inr h1.1, Or.inl h1.2⟩)
    intro x hx; rw [Walk.support_cons, List.mem_cons] at hx; rcases hx with rfl | hxq
    · exact hab.1
    · cases q with
      | nil => simp only [Walk.support_nil, List.mem_singleton] at hxq; exact hxq ▸ hab.2
      | cons h' q' => exact ih (fun hn ↦ by cases hn) x hxq

/-- **Cycle-Rearranging Base Situation (Ambient-Subset Form).**
Given disjoint subsets `R, B ⊆ {v₀}ᶜ` forming a good `R`-`B`-partition of `G[V \ {v₀}]`, a unique
neighbor `u₀` of `v₀` in `R`, and a non-trivial simple path `p` in `G.between R B` avoiding `u₀`
with both endpoints in `N(v₀) ∩ B`, the graph `G` admits a vertex-coloring `3`-edge-weighting. -/
theorem exists_edgeWeighting_of_rearranging {V : Type*} [Finite V]
    {G : SimpleGraph V} {v₀ u₀ : V} {R B : Set V}
    (hRB_sub : R ∪ B ⊆ ({v₀}ᶜ : Set V))
    (hRB : IsGoodRBPartition (G.induce ({v₀}ᶜ : Set V))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B))
    (hu₀ : G.neighborSet v₀ ∩ R = {u₀})
    {v₁ vₖ : V} (hv₁ : v₁ ∈ G.neighborSet v₀ ∩ B) (hvₖ : vₖ ∈ G.neighborSet v₀ ∩ B)
    (p : (G.between R B).Walk v₁ vₖ)
    (hp : p.IsPath) (hp_nontriv : ¬ p.Nil) (hu₀_notMem : u₀ ∉ p.support) :
    G.HasVertexColoringWeighting 3 := by
  have hR_sub : R ⊆ ({v₀}ᶜ : Set V) := Set.subset_union_left.trans hRB_sub
  have hB_sub : B ⊆ ({v₀}ᶜ : Set V) := Set.subset_union_right.trans hRB_sub
  have hu₀_mem : u₀ ∈ G.neighborSet v₀ ∩ R := by rw [hu₀]; rfl
  let u₀' : ({v₀}ᶜ : Set V) := ⟨u₀, hR_sub hu₀_mem.2⟩
  let v₁' : ({v₀}ᶜ : Set V) := ⟨v₁, hB_sub hv₁.2⟩; let vₖ' : ({v₀}ᶜ : Set V) := ⟨vₖ, hB_sub hvₖ.2⟩
  let p_ind : ((G.between R B).induce ({v₀}ᶜ : Set V)).Walk v₁' vₖ' :=
    p.induce _ fun x hx ↦ hRB_sub (mem_union_of_mem_support_between p hp_nontriv x hx)
  let φ : (G.between R B).induce ({v₀}ᶜ : Set V) →g
      (G.induce ({v₀}ᶜ : Set V)).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) :=
    ⟨id, fun h ↦ by simpa [between_adj] using h⟩
  let p' : ((G.induce ({v₀}ᶜ : Set V)).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)).Walk
      v₁' vₖ' := p_ind.map φ
  have hsupp_map : p'.support.map Subtype.val = p.support := by
    have h1 : p'.support = p_ind.support := by simp [p', Walk.support_map, φ]
    rw [h1, Walk.support_induce]; simp
  have hp' : p'.IsPath := by
    rw [Walk.isPath_def]; exact List.Nodup.of_map Subtype.val (hsupp_map ▸ hp.support_nodup)
  have hp'_nn : ¬ p'.Nil := by
    rw [Walk.not_nil_iff_lt_length]; have h1 := congrArg List.length hsupp_map
    rw [List.length_map, Walk.length_support, Walk.length_support] at h1
    rw [Nat.add_right_cancel h1]; exact Walk.not_nil_iff_lt_length.mp hp_nontriv
  have hu₀'_notMem : u₀' ∉ p'.support := fun hmem ↦
    hu₀_notMem (hsupp_map ▸ List.mem_map.mpr ⟨u₀', hmem, rfl⟩)
  have hu₀' : G.neighborSet v₀ ∩ (Subtype.val '' (Subtype.val ⁻¹' R : Set ({v₀}ᶜ : Set V))) =
      {u₀'.1} := by rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hR_sub]; exact hu₀
  exact exists_edgeWeighting_of_rearranging_induce hRB hu₀' ⟨hv₁.1, hv₁.2⟩ ⟨hvₖ.1, hvₖ.2⟩
    p' hp' hp'_nn hu₀'_notMem

end RearrangingCore

/-! ### 3. Concrete `[Nontrivial]` Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness for `exists_edgeWeighting_of_rearranging` on a `5`-vertex
graph with `R = {1, 3}`, `B = {0, 2}`, `v₀ = 4`, `u₀ = 1`, and the path `0 - 3 - 2` avoiding
`u₀`. -/
theorem exists_edgeWeighting_rearranging_witness_fin5 :
    (SimpleGraph.fromRel fun a b : Fin 5 ↦
      (a = 4 ∧ (b = 0 ∨ b = 1 ∨ b = 2)) ∨
      ((a = 0 ∨ a = 2) ∧ (b = 1 ∨ b = 3))).HasVertexColoringWeighting 3 := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 4 ∧ (b = 0 ∨ b = 1 ∨ b = 2)) ∨ ((a = 0 ∨ a = 2) ∧ (b = 1 ∨ b = 3))
  have hadj : ∀ a b : Fin 5, G.Adj a b ↔ a ≠ b ∧
      (((a = 4 ∧ (b = 0 ∨ b = 1 ∨ b = 2)) ∨ ((a = 0 ∨ a = 2) ∧ (b = 1 ∨ b = 3))) ∨
       ((b = 4 ∧ (a = 0 ∨ a = 1 ∨ a = 2)) ∨ ((b = 0 ∨ b = 2) ∧ (a = 1 ∨ a = 3)))) :=
    fun a b ↦ by simp [G, fromRel_adj]
  let R : Set (Fin 5) := {1, 3}; let B : Set (Fin 5) := {0, 2}
  have hRB_sub : R ∪ B ⊆ ({(4 : Fin 5)}ᶜ : Set (Fin 5)) := fun x hx ↦ by
    simp only [R, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> decide
  have hRB : IsGoodRBPartition (G.induce ({(4 : Fin 5)}ᶜ : Set (Fin 5)))
      (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) := by
    rw [isGoodRBPartition_induce_iff (Set.subset_union_left.trans hRB_sub)
      (Set.subset_union_right.trans hRB_sub)]
    refine ⟨Set.disjoint_left.mpr fun x hxR hxB ↦ ?_, ?_, fun x hx y hy hxy hxy_adj ↦ ?_,
      Connected.mk fun x y ↦ ?_, ?_⟩
    · simp only [R, B, Set.mem_insert_iff, Set.mem_singleton_iff] at hxR hxB
      rcases hxR with rfl | rfl <;> rcases hxB with h | h <;> exact absurd h (by decide)
    · ext x; simp only [R, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_compl_iff]; fin_cases x <;> decide
    · simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy; rw [hadj] at hxy_adj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact absurd hxy_adj (by decide)
      · exact absurd hxy_adj (by decide)
      · exact hxy rfl
    · have h01 : ((G.between R B).induce ({(4 : Fin 5)}ᶜ : Set (Fin 5))).Adj
          ⟨0, by decide⟩ ⟨1, by decide⟩ :=
        ⟨(hadj 0 1).mpr (by decide), Or.inr ⟨Or.inl rfl, Or.inl rfl⟩⟩
      have h12 : ((G.between R B).induce ({(4 : Fin 5)}ᶜ : Set (Fin 5))).Adj
          ⟨1, by decide⟩ ⟨2, by decide⟩ :=
        ⟨(hadj 1 2).mpr (by decide), Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩
      have h03 : ((G.between R B).induce ({(4 : Fin 5)}ᶜ : Set (Fin 5))).Adj
          ⟨0, by decide⟩ ⟨3, by decide⟩ :=
        ⟨(hadj 0 3).mpr (by decide), Or.inr ⟨Or.inl rfl, Or.inr rfl⟩⟩
      have hto0 : ∀ z : ({(4 : Fin 5)}ᶜ : Set (Fin 5)),
          ((G.between R B).induce ({(4 : Fin 5)}ᶜ : Set (Fin 5))).Reachable z ⟨0, by decide⟩ := by
        rintro ⟨z, hz⟩; fin_cases z
        · exact Reachable.refl _
        · exact h01.symm.reachable
        · exact h12.symm.reachable.trans h01.symm.reachable
        · exact h03.symm.reachable
        · exact False.elim (hz rfl)
      exact (hto0 x).trans (hto0 y).symm
    · rw [show B = {0, 2} from rfl, Set.ncard_pair (by decide : (0 : Fin 5) ≠ 2)]; exact ⟨1, rfl⟩
  have hu₀ : G.neighborSet 4 ∩ R = {1} := by
    ext x; simp only [Set.mem_inter_iff, mem_neighborSet, hadj, R, Set.mem_insert_iff,
      Set.mem_singleton_iff]; fin_cases x <;> decide
  have hv₁ : (0 : Fin 5) ∈ G.neighborSet 4 ∩ B := ⟨(hadj 4 0).mpr (by decide), Or.inl rfl⟩
  have hvₖ : (2 : Fin 5) ∈ G.neighborSet 4 ∩ B := ⟨(hadj 4 2).mpr (by decide), Or.inr rfl⟩
  have h03 : (G.between R B).Adj 0 3 :=
    ⟨(hadj 0 3).mpr (by decide), Or.inr ⟨Or.inl rfl, Or.inr rfl⟩⟩
  have h32 : (G.between R B).Adj 3 2 :=
    ⟨(hadj 3 2).mpr (by decide), Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩
  let p : (G.between R B).Walk 0 2 := Walk.cons h03 (Walk.cons h32 Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]; simp only [p, Walk.support_cons, Walk.support_nil]; decide
  exact exists_edgeWeighting_of_rearranging hRB_sub hRB hu₀ hv₁ hvₖ p hp (fun hn ↦ by cases hn)
    (by simp only [p, Walk.support_cons, Walk.support_nil]; decide)

end Witness

end Papers.arxiv_2303_02611
