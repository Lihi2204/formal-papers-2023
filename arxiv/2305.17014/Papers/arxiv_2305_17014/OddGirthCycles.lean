module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2305_17014.LowerBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $(g + 1)$-Cycle Upper Bound in Odd-Girth Edge-Girth-Regular Graphs and Petersen Sharpness

This module formalizes the $(g + 1)$-cycle upper bound through each vertex of an
edge-girth-regular graph $\mathrm{egr}(n, k, g, \lambda)$ of odd girth $g = 2h + 1$, together
with the $\mathrm{egr}(10, 3, 5, 4)$ structure and sharpness of the $(g + 1)$-cycle upper bound on
the Petersen graph (modeled on both the Kneser graph $K(5, 2)$ and the generalized Petersen graph
$GP(5, 2)$), under standard Lean axioms.

## Main declarations

- **Oriented cycle walk and vertex-cycle double-counting identities**:
  `Papers.arxiv_2305_17014.natCard_isCycle_walks_eq_two_mul_vertexCycleCount`,
  `Papers.arxiv_2305_17014.two_mul_vertexCycleCount_eq_sum_edgeCycleCount`,
  `Papers.arxiv_2305_17014.sum_vertexCycleCount_eq_mul_cycleCount`,
  `Papers.arxiv_2305_17014.edgeCycleCount_eq_card_filter_finsetWalkLength`.
- **Upper bound on $(g + 1)$-cycles in odd-girth $\mathrm{egr}$ graphs**:
  `Papers.arxiv_2305_17014.IsEGR.sum_sq_deg_distSphere_half_le`,
  `Papers.arxiv_2305_17014.IsEGR.sum_choose_two_deg_distSphere_half_le_real`,
  `Papers.arxiv_2305_17014.IsEGR.two_mul_vertexCycleCount_succ_le`,
  `Papers.arxiv_2305_17014.IsEGR.two_mul_vertexCycleCount_succ_le_of_odd`,
  `Papers.arxiv_2305_17014.IsEGR.two_mul_succ_mul_cycleCount_succ_le`,
  `Papers.arxiv_2305_17014.IsEGR.two_mul_succ_mul_cycleCount_succ_le_of_odd`,
  `Papers.arxiv_2305_17014.IsEGR.vertexCycleCount_succ_le_real`,
  `Papers.arxiv_2305_17014.IsEGR.vertexCycleCount_succ_le_of_odd`.
- **Petersen graph isomorphism, $\mathrm{egr}(10, 3, 5, 4)$ structure, and sharpness**:
  `Papers.arxiv_2305_17014.generalizedPetersenFiveTwoIsoKneser`,
  `Papers.arxiv_2305_17014.isEGR_generalizedPetersen_five_two`,
  `Papers.arxiv_2305_17014.isEGR_kneser_five_two`,
  `Papers.arxiv_2305_17014.vertexCycleCount_six_generalizedPetersen_five_two`,
  `Papers.arxiv_2305_17014.vertexCycleCount_six_kneser_five_two`,
  `Papers.arxiv_2305_17014.vertexCycleCount_six_kneser_five_two_eq_bound`.

## Source correspondence

Corresponds to `main.tex` (`\label{five}`, lines 302–328):
- Lemma 4.1 (`\label{cycles}`, lines 306–325):
  `IsEGR.two_mul_vertexCycleCount_succ_le`, `IsEGR.vertexCycleCount_succ_le_real`,
  `IsEGR.vertexCycleCount_succ_le_of_odd`, `IsEGR.two_mul_succ_mul_cycleCount_succ_le`.
- Remark 4.2 (lines 326–328, Petersen graph sharpness):
  `isEGR_kneser_five_two`, `isEGR_generalizedPetersen_five_two`,
  `vertexCycleCount_six_kneser_five_two`, `vertexCycleCount_six_kneser_five_two_eq_bound`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 1. Cycle Walk Fibers and Double-Counting Identities -/

section CycleDoubleCounting

private lemma rotate_self_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hu : u ∈ c.support) :
    c.rotate u hu = c := by
  have h_eq : hu = c.start_mem_support := Subsingleton.elim _ _
  subst h_eq
  simp [Walk.rotate]

private lemma isCycle_ne_reverse {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : c ≠ c.reverse := by
  intro heq
  have hsnd : c.snd = c.reverse.snd := congrArg Walk.snd heq
  rw [Walk.snd_reverse] at hsnd
  exact hc.snd_ne_penultimate hsnd

private lemma finite_isCycle_walks {V : Type*} [Finite V] (G : SimpleGraph V) (m : ℕ) (v : V) :
    Finite {c : G.Walk v v // c.IsCycle ∧ c.length = m} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  refine Finite.of_injective (fun x : {c : G.Walk v v // c.IsCycle ∧ c.length = m} ↦
    (⟨x.1, x.2.2⟩ : {w : G.Walk v v // w.length = m})) ?_
  intro x₁ x₂ heq
  exact Subtype.ext (congrArg (fun z : {w : G.Walk v v // w.length = m} ↦ z.1) heq)

/-- At any vertex $v$ of a finite simple graph $G$ and any length $m$, the number of closed simple
cycle walks of length $m$ rooted at $v$ equals twice the unoriented cycle count
`vertexCycleCount G m v`. -/
theorem natCard_isCycle_walks_eq_two_mul_vertexCycleCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (v : V) :
    Nat.card {c : G.Walk v v // c.IsCycle ∧ c.length = m} = 2 * vertexCycleCount G m v := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let Wv := {c : G.Walk v v // c.IsCycle ∧ c.length = m}
  let Cv : Finset (SimpleCycle G) := (G.cyclesOfLength m).filter fun γ ↦ ∃ e ∈ γ.edges, v ∈ e
  have hCv : Cv.card = vertexCycleCount G m v := (vertexCycleCount_eq_card_filter G m v).symm
  have _ : Finite Wv := finite_isCycle_walks G m v
  let f : Wv → Cv := fun x ↦
    ⟨SimpleCycle.ofWalk x.1 x.2.1, Finset.mem_filter.mpr
      ⟨(mem_cyclesOfLength G m _).mpr ((SimpleCycle.length_ofWalk _ _).trans x.2.2),
        s(v, x.1.snd),
        (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr (Walk.mk_start_snd_mem_edges x.2.1.not_nil),
        Sym2.mem_mk_left v x.1.snd⟩⟩
  have : ∀ γ : Cv, Finite {x : Wv // f x = γ} := fun _ ↦ Subtype.finite
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  have hfib : ∀ γ : Cv, Nat.card {x : Wv // f x = γ} = 2 := by
    rintro ⟨γ, hγ⟩
    rcases Finset.mem_filter.mp hγ with ⟨hγ_len, e₀, he₀, hve₀⟩
    obtain ⟨u₀, c₀, hc₀, hof₀⟩ := γ.exists_ofWalk_eq
    have hvc₀ : v ∈ c₀.support :=
      c₀.mem_support_of_mem_edges ((SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ e₀).mp (hof₀ ▸ he₀))
        hve₀
    let c₁ : G.Walk v v := c₀.rotate v hvc₀
    have hc₁ : c₁.IsCycle := hc₀.rotate hvc₀
    have hc₁_len : c₁.length = m := by
      rw [Walk.length_rotate, ← SimpleCycle.length_ofWalk c₀ hc₀, hof₀,
        (mem_cyclesOfLength G m γ).mp hγ_len]
    have hc₁_of : SimpleCycle.ofWalk c₁ hc₁ = γ :=
      (SimpleCycle.ofWalk_rotate c₀ hc₀ hvc₀).trans hof₀
    let ψ : Bool → {x : Wv // f x = ⟨γ, hγ⟩}
      | false => ⟨⟨c₁, hc₁, hc₁_len⟩, Subtype.ext hc₁_of⟩
      | true =>
        ⟨⟨c₁.reverse, hc₁.reverse, (Walk.length_reverse c₁).trans hc₁_len⟩,
          Subtype.ext ((SimpleCycle.ofWalk_reverse c₁ hc₁).trans hc₁_of)⟩
    have hbij : Function.Bijective ψ := by
      refine ⟨fun b₁ b₂ heq ↦ ?_, fun ⟨⟨c, hc, hcl⟩, hfc⟩ ↦ ?_⟩
      · have h1 := congrArg (fun z ↦ z.1.1) heq
        cases b₁ <;> cases b₂
        · rfl
        · exact (isCycle_ne_reverse hc₁ h1).elim
        · exact (isCycle_ne_reverse hc₁ h1.symm).elim
        · rfl
      · obtain ⟨hv₁, hrot | hrot⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₁ hc₁ c hc).mp
          (hc₁_of.trans (congrArg Subtype.val hfc).symm)
        · rw [rotate_self_eq c₁ hv₁] at hrot
          exact ⟨false, Subtype.ext (Subtype.ext hrot.symm)⟩
        · rw [rotate_self_eq c₁ hv₁] at hrot
          exact ⟨true, Subtype.ext (Subtype.ext hrot.symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_eq_fintype_card, Fintype.card_bool]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, hCv, mul_comm]

/-- Cardinality version of `natCard_isCycle_walks_eq_two_mul_vertexCycleCount` on the subtype of
closed walks of length $m$ rooted at $v$. -/
theorem card_isCycle_closedWalks_at_vertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) (v : V) :
    Nat.card {w : {w : G.Walk v v // w.length = m} // w.1.IsCycle} =
      2 * vertexCycleCount G m v := by
  rw [← natCard_isCycle_walks_eq_two_mul_vertexCycleCount G m v]
  exact Nat.card_congr
    { toFun := fun ⟨⟨w, hlen⟩, hc⟩ ↦ ⟨w, hc, hlen⟩, invFun := fun ⟨w, hc, hlen⟩ ↦ ⟨⟨w, hlen⟩, hc⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Vertex-edge cycle double counting at a single vertex: for any finite simple graph $G$, any
cycle length $m$, and any vertex $v$, twice `vertexCycleCount G m v` equals the sum of
`edgeCycleCount G m s(v, w)` over all neighbors $w$ of $v$. -/
theorem two_mul_vertexCycleCount_eq_sum_edgeCycleCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (v : V) :
    2 * vertexCycleCount G m v =
      ∑ w ∈ G.neighborFinset v, edgeCycleCount G m s(v, w) := by
  classical
  let Ev : Finset (Sym2 V) := (G.neighborFinset v).map
    ⟨fun w ↦ s(v, w), fun w₁ w₂ heq ↦
      (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ h.2.trans h.1)⟩
  have hEv_mem : ∀ e : Sym2 V, e ∈ Ev ↔ e ∈ G.edgeFinset ∧ v ∈ e := fun e ↦ by
    simp only [Ev, Finset.mem_map, mem_neighborFinset, mem_edgeFinset]
    exact ⟨fun ⟨w, hadj, heq⟩ ↦ heq ▸ ⟨G.mem_edgeSet.mpr hadj, Sym2.mem_mk_left v w⟩,
      fun ⟨hed, hve⟩ ↦
        let ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
        ⟨w, G.mem_edgeSet.mp (hw ▸ hed), hw.symm⟩⟩
  let Cv : Finset (SimpleCycle G) := (G.cyclesOfLength m).filter fun γ ↦ ∃ e ∈ γ.edges, v ∈ e
  have hleft : ∑ γ ∈ Cv, (Ev.filter fun e ↦ e ∈ γ.edges).card = 2 * vertexCycleCount G m v := by
    have hfib : ∀ γ ∈ Cv, (Ev.filter fun e ↦ e ∈ γ.edges).card = 2 := fun γ hγ ↦ by
      have heq_set : (Ev.filter fun e ↦ e ∈ γ.edges) = (γ.edges.filter fun e ↦ v ∈ e) := by
        ext e; simp only [Finset.mem_filter, hEv_mem, mem_edgeFinset]
        exact ⟨fun ⟨⟨_, hve⟩, heγ⟩ ↦ ⟨heγ, hve⟩,
          fun ⟨heγ, hve⟩ ↦ ⟨⟨γ.edges_subset_edgeSet heγ, hve⟩, heγ⟩⟩
      rw [heq_set]; exact γ.card_edges_incident_of_mem (Finset.mem_filter.mp hγ).2
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, ← vertexCycleCount_eq_card_filter,
      smul_eq_mul, mul_comm]
  have hright : ∑ e ∈ Ev, (Cv.filter fun γ ↦ e ∈ γ.edges).card =
      ∑ w ∈ G.neighborFinset v, edgeCycleCount G m s(v, w) := by
    have hfib : ∀ e ∈ Ev, (Cv.filter fun γ ↦ e ∈ γ.edges).card = edgeCycleCount G m e :=
      fun e he ↦ by
        obtain ⟨_, hve⟩ := (hEv_mem e).mp he
        rw [edgeCycleCount_eq_card_filter]; congr 1; ext γ
        simp only [Cv, Finset.mem_filter]
        exact ⟨fun ⟨⟨hm, _⟩, heγ⟩ ↦ ⟨hm, heγ⟩, fun ⟨hm, heγ⟩ ↦ ⟨⟨hm, e, heγ, hve⟩, heγ⟩⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_map]; rfl
  have hswap : ∑ γ ∈ Cv, (Ev.filter fun e ↦ e ∈ γ.edges).card =
      ∑ e ∈ Ev, (Cv.filter fun γ ↦ e ∈ γ.edges).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  exact hleft.symm.trans (hswap.trans hright)

/-- Summing `vertexCycleCount G m v` over all vertices $v$ of a finite simple graph $G$ yields
$m \cdot \mathrm{cycleCount}(G, m)$. -/
theorem sum_vertexCycleCount_eq_mul_cycleCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) :
    ∑ v : V, vertexCycleCount G m v = m * G.cycleCount m := by
  have _ : ∀ v : V, Finite {c : G.Walk v v // c.IsCycle ∧ c.length = m} :=
    finite_isCycle_walks G m
  have htwo : 2 * ∑ v : V, vertexCycleCount G m v = 2 * (m * G.cycleCount m) := by
    rw [Finset.mul_sum]
    simp_rw [← natCard_isCycle_walks_eq_two_mul_vertexCycleCount G m]
    have heqv : (Σ v : V, {c : G.Walk v v // c.IsCycle ∧ c.length = m}) ≃
        {x : Σ v : V, {w : G.Walk v v // w.length = m} // x.2.1.IsCycle} :=
      { toFun := fun ⟨v, ⟨c, hc, hlen⟩⟩ ↦ ⟨⟨v, ⟨c, hlen⟩⟩, hc⟩
        invFun := fun ⟨⟨v, ⟨c, hlen⟩⟩, hc⟩ ↦ ⟨v, ⟨c, hc, hlen⟩⟩
        left_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl }
    rw [← Nat.card_sigma, Nat.card_congr heqv, G.card_isCycle_closedWalks_eq_two_mul m, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two htwo

private lemma cons_isCycle_of_isPath_of_two_le_length {V : Type*} {G : SimpleGraph V}
    {u w : V} (hadj : G.Adj u w) {q : G.Walk w u} (hq : q.IsPath) (hlen : 2 ≤ q.length) :
    (Walk.cons hadj q).IsCycle := by
  refine (Walk.cons_isCycle_iff q hadj).mpr ⟨hq, fun he ↦ ?_⟩
  have hsnd : u = q.snd := hq.eq_snd_of_mem_edges (Sym2.eq_swap ▸ he)
  have h1 : q.support[1]'(by rw [Walk.length_support]; omega) =
      q.support[q.length]'(by rw [Walk.length_support]; omega) := by
    rw [← Walk.getVert_eq_support_getElem q (by omega),
      ← Walk.getVert_eq_support_getElem q le_rfl, Walk.getVert_length]
    exact hsnd.symm
  have := hq.support_nodup.getElem_inj_iff.mp h1
  omega

/-- Computable path-count formula for `edgeCycleCount`: for any adjacent vertices $u, w$ and any
cycle length $m \ge 3$, `edgeCycleCount G m s(u, w)` equals the number of simple paths of length
$m - 1$ from $w$ to $u$. -/
theorem edgeCycleCount_eq_card_filter_finsetWalkLength {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hadj : G.Adj u w) {m : ℕ} (hm : 3 ≤ m) :
    edgeCycleCount G m s(u, w) = ((G.finsetWalkLength (m - 1) w u).filter Walk.IsPath).card := by
  rw [edgeCycleCount_eq_card_filter]
  symm
  refine Finset.card_bij
    (fun q hq ↦ SimpleCycle.ofWalk (Walk.cons hadj q) (by
      rcases Finset.mem_filter.mp hq with ⟨hq_len, hq_path⟩
      have := mem_finsetWalkLength_iff.mp hq_len
      exact cons_isCycle_of_isPath_of_two_le_length hadj hq_path (by omega))) ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_len, _⟩
    rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff, Walk.length_cons, mem_finsetWalkLength_iff.mp hq_len]
    exact ⟨by omega, by simp⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have hc₁ := cons_isCycle_of_isPath_of_two_le_length hadj (Finset.mem_filter.mp hq₁).2
      (by have := mem_finsetWalkLength_iff.mp (Finset.mem_filter.mp hq₁).1; omega)
    have hc₂ := cons_isCycle_of_isPath_of_two_le_length hadj (Finset.mem_filter.mp hq₂).2
      (by have := mem_finsetWalkLength_iff.mp (Finset.mem_filter.mp hq₂).1; omega)
    obtain ⟨hu, hrot | hrot⟩ :=
      (SimpleCycle.ofWalk_eq_ofWalk_iff (Walk.cons hadj q₁) hc₁ (Walk.cons hadj q₂) hc₂).mp heq
    · rw [rotate_self_eq _ hu] at hrot
      exact eq_of_heq (Walk.cons.inj hrot.symm).2
    · rw [rotate_self_eq _ hu] at hrot
      have hsnd := congrArg Walk.snd hrot
      rw [Walk.snd_cons, Walk.snd_reverse] at hsnd
      exact (hc₁.snd_ne_penultimate ((Walk.snd_cons q₁ hadj).trans hsnd)).elim
  · intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγ_len, he_mem⟩
    obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
    rw [mem_cyclesOfLength, SimpleCycle.length_ofWalk] at hγ_len
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he_mem
    have hu : u ∈ c₀.support := c₀.fst_mem_support_of_mem_edges he_mem
    let c₁ := c₀.rotate u hu
    have hc₁ : c₁.IsCycle := hc₀.rotate hu
    have hc₁_len : c₁.length = m := (c₀.length_rotate u hu).trans hγ_len
    have hc₁_of : SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₀ hc₀ :=
      SimpleCycle.ofWalk_rotate c₀ hc₀ hu
    have he_c₁ : s(u, w) ∈ c₁.edges := (c₀.rotate_edges u hu).mem_iff.mpr he_mem
    have h_of_snd : ∀ (c : G.Walk u u) (hc : c.IsCycle), c.length = m →
        SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ → c.snd = w →
        ∃ a, ∃ (ha : a ∈ (G.finsetWalkLength (m - 1) w u).filter Walk.IsPath),
          SimpleCycle.ofWalk (Walk.cons hadj a)
            (cons_isCycle_of_isPath_of_two_le_length hadj (Finset.mem_filter.mp ha).2
              (by have h := mem_finsetWalkLength_iff.mp (Finset.mem_filter.mp ha).1; omega)) =
            SimpleCycle.ofWalk c₀ hc₀ := by
      intro c hc hcl hof hsnd
      cases hc_eq : c with
      | nil => exact (hc.ne_nil hc_eq).elim
      | @cons _ v₁ _ h₁ r₁ =>
        have hv₁ : v₁ = w := by simpa [hc_eq] using hsnd
        subst hv₁
        have hc' : (Walk.cons h₁ r₁).IsCycle := hc_eq ▸ hc
        have hr₁_path : r₁.IsPath := ((Walk.cons_isCycle_iff r₁ h₁).mp hc').1
        have hr₁_len : r₁.length = m - 1 := by
          have := hc_eq ▸ hcl; rw [Walk.length_cons] at this; omega
        refine ⟨r₁, Finset.mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr hr₁_len, hr₁_path⟩, ?_⟩
        exact (SimpleCycle.ofWalk_eq_ofWalk_iff _ _ _ _ |>.mpr
          ⟨(Walk.cons h₁ r₁).start_mem_support, Or.inl (by simp [Walk.rotate])⟩).symm.trans
            (by simpa [hc_eq] using hof)
    cases hc₁_eq : c₁ with
    | nil => exact (hc₁.ne_nil hc₁_eq).elim
    | @cons _ v₁ _ h₁ r₁ =>
      have hr₁_path : r₁.IsPath := ((Walk.cons_isCycle_iff r₁ h₁).mp (hc₁_eq ▸ hc₁)).1
      have hr₁_len : r₁.length = m - 1 := by
        have := hc₁_eq ▸ hc₁_len; rw [Walk.length_cons] at this; omega
      rw [hc₁_eq, Walk.edges_cons, List.mem_cons] at he_c₁
      rcases he_c₁ with heq_edge | hmem_r₁
      · have hw_eq : v₁ = w :=
          (Sym2.eq_iff.mp heq_edge).elim (fun h ↦ h.2.symm) (fun h ↦ (h₁.ne h.1).elim)
        exact h_of_snd c₁ hc₁ hc₁_len hc₁_of (by simp [hc₁_eq, hw_eq])
      · have hw_pen : w = r₁.penultimate := hr₁_path.eq_penultimate_of_mem_edges hmem_r₁
        refine h_of_snd c₁.reverse hc₁.reverse ((Walk.length_reverse c₁).trans hc₁_len)
          ((SimpleCycle.ofWalk_reverse c₁ hc₁).trans hc₁_of) ?_
        rw [Walk.snd_reverse, hc₁_eq, Walk.penultimate_cons_of_not_nil h₁ r₁
          (Walk.not_nil_iff_lt_length.mpr (by omega))]
        exact hw_pen.symm

end CycleDoubleCounting

/-! ### 2. $(g + 1)$-Cycle Upper Bound in Odd-Girth Edge-Girth-Regular Graphs -/

section OddGirthCycleBound

private lemma sum_card_neighborFinset_inter_eq_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ w ∈ S, (G.neighborFinset w ∩ T).card = (G.interedges S T).card := by
  change _ = (Rel.interedges G.Adj S T).card
  rw [Rel.interedges_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.card_map]
    congr 1; ext y; simp [mem_neighborFinset, and_comm]
  · intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

private lemma two_mul_choose_two_nat (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd]

private lemma card_neighbor_inter_distSphere_half_le_pred {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam h : ℕ}
    (hG : IsEGR G n k g lam) (hg : g = 2 * h + 1) (v w : V) (hw : w ∈ distSphere G v h) :
    (G.neighborFinset w ∩ distSphere G v h).card ≤ k - 1 := by
  have hg3 := hG.three_le_girth
  have hh1 : 1 ≤ h := by omega
  have hg_lt : (2 * h : ℕ∞) < G.egirth := by
    rw [hG.egirth_eq, hg]; exact_mod_cast (by omega : 2 * h < 2 * h + 1)
  obtain ⟨p, hp, hpl, _⟩ := exists_unique_path_of_edist_eq (mem_distSphere.mp hw) hg_lt
  have hp_not_nil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  let y₀ := p.penultimate
  have hy₀_adj : G.Adj w y₀ := (p.adj_penultimate hp_not_nil).symm
  have hy₀_ed : G.edist v y₀ = (h - 1 : ℕ) := by
    have hp'_len : p.dropLast.length = h - 1 := by
      change (p.take (p.length - 1)).length = h - 1; rw [Walk.take_length, hpl]; omega
    have hlt2 : (2 * p.dropLast.length : ℕ∞) < G.egirth := by
      rw [hp'_len, hG.egirth_eq, hg]; exact_mod_cast (by omega : 2 * (h - 1) < 2 * h + 1)
    exact_mod_cast (hp'_len ▸ edist_eq_length_of_isPath_of_two_mul_lt_egirth hp.dropLast hlt2)
  have hy₀_not_h : y₀ ∉ distSphere G v h := by
    rw [mem_distSphere, hy₀_ed]; intro heq; have := Nat.cast_injective heq; omega
  have hsub : G.neighborFinset w ∩ distSphere G v h ⊆ (G.neighborFinset w).erase y₀ :=
    fun z hz ↦ Finset.mem_erase.mpr
      ⟨fun hzy ↦ hy₀_not_h (hzy ▸ (Finset.mem_inter.mp hz).2), (Finset.mem_inter.mp hz).1⟩
  calc (G.neighborFinset w ∩ distSphere G v h).card
      ≤ ((G.neighborFinset w).erase y₀).card := Finset.card_le_card hsub
    _ = (G.neighborFinset w).card - 1 :=
        Finset.card_erase_of_mem ((mem_neighborFinset G w y₀).mpr hy₀_adj)
    _ = k - 1 := by rw [card_neighborFinset_eq_degree, hG.2.1 w]

/-- Sum-of-squares upper bound for the induced degrees inside the half-girth distance sphere
$D_h(v)$ in an $\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g = 2h + 1$:
$\sum_{w \in D_h(v)} d_w^2 \le \lambda k (k - 1)$. -/
theorem IsEGR.sum_sq_deg_distSphere_half_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam h : ℕ}
    (hG : IsEGR G n k g lam) (hg : g = 2 * h + 1) (v : V) :
    ∑ w ∈ distSphere G v h, (G.neighborFinset w ∩ distSphere G v h).card ^ 2 ≤
      lam * k * (k - 1) := by
  have hsum : ∑ w ∈ distSphere G v h, (G.neighborFinset w ∩ distSphere G v h).card = k * lam := by
    rw [sum_card_neighborFinset_inter_eq_interedges]
    simpa [show (g - 1) / 2 = h by omega] using hG.card_interedges_distSphere_half ⟨h, hg⟩ v
  calc ∑ w ∈ distSphere G v h, (G.neighborFinset w ∩ distSphere G v h).card ^ 2
      = ∑ w ∈ distSphere G v h,
          (G.neighborFinset w ∩ distSphere G v h).card *
            (G.neighborFinset w ∩ distSphere G v h).card :=
          Finset.sum_congr rfl fun _ _ ↦ sq _
    _ ≤ ∑ w ∈ distSphere G v h, (G.neighborFinset w ∩ distSphere G v h).card * (k - 1) :=
          Finset.sum_le_sum fun w hw ↦
            Nat.mul_le_mul_left _ (card_neighbor_inter_distSphere_half_le_pred hG hg v w hw)
    _ = lam * k * (k - 1) := by rw [← Finset.sum_mul, hsum, mul_comm k lam]

/-- Upper bound on the sum of binomial coefficients $\sum_{w \in D_h(v)} \binom{d_w}{2}$ of the
induced degrees in $D_h(v)$ in an $\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth
$g = 2h + 1$. -/
theorem IsEGR.sum_choose_two_deg_distSphere_half_le_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam h : ℕ}
    (hG : IsEGR G n k g lam) (hg : g = 2 * h + 1) (v : V) :
    ∑ w ∈ distSphere G v h,
        (((G.neighborFinset w ∩ distSphere G v h).card.choose 2 : ℕ) : ℝ) ≤
      (k.choose 2 : ℝ) * (lam : ℝ) * (1 - 1 / ((k - 1 : ℕ) : ℝ)) := by
  have hk2 := hG.two_le_degree
  have hsum : ∑ w ∈ distSphere G v h, (G.neighborFinset w ∩ distSphere G v h).card = k * lam := by
    rw [sum_card_neighborFinset_inter_eq_interedges]
    simpa [show (g - 1) / 2 = h by omega] using hG.card_interedges_distSphere_half ⟨h, hg⟩ v
  have hnat :
      2 * ∑ w ∈ distSphere G v h, (G.neighborFinset w ∩ distSphere G v h).card.choose 2 ≤
        k * lam * (k - 2) := by
    rw [Finset.mul_sum]
    calc ∑ w ∈ distSphere G v h, 2 * (G.neighborFinset w ∩ distSphere G v h).card.choose 2
        = ∑ w ∈ distSphere G v h,
            (G.neighborFinset w ∩ distSphere G v h).card *
              ((G.neighborFinset w ∩ distSphere G v h).card - 1) :=
            Finset.sum_congr rfl fun _ _ ↦ two_mul_choose_two_nat _
      _ ≤ ∑ w ∈ distSphere G v h, (G.neighborFinset w ∩ distSphere G v h).card * (k - 2) :=
            Finset.sum_le_sum fun w hw ↦ by
              have hle := card_neighbor_inter_distSphere_half_le_pred hG hg v w hw
              exact Nat.mul_le_mul_left _ (by omega)
      _ = k * lam * (k - 2) := by rw [← Finset.sum_mul, hsum]
  have hreal_le : (2 : ℝ) * ∑ w ∈ distSphere G v h,
      (((G.neighborFinset w ∩ distSphere G v h).card.choose 2 : ℕ) : ℝ) ≤
        ((k * lam * (k - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hk_choose : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two_nat k
  have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    exact this.ne'
  have hrhs : 2 * ((k.choose 2 : ℝ) * (lam : ℝ) * (1 - 1 / ((k - 1 : ℕ) : ℝ))) =
      ((k * lam * (k - 2) : ℕ) : ℝ) := by
    have hsub : ((k - 1 : ℕ) : ℝ) - 1 = ((k - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]; norm_num; ring
    calc 2 * ((k.choose 2 : ℝ) * (lam : ℝ) * (1 - 1 / ((k - 1 : ℕ) : ℝ)))
        = (2 * (k.choose 2 : ℝ)) * (lam : ℝ) *
            ((((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ)) := by rw [one_sub_div hk1_ne]; ring
      _ = (k : ℝ) * (lam : ℝ) * (((k - 1 : ℕ) : ℝ) - 1) := by rw [hk_choose]; field_simp [hk1_ne]
      _ = ((k * lam * (k - 2) : ℕ) : ℝ) := by rw [hsub, Nat.cast_mul, Nat.cast_mul]
  linarith

private lemma cycle_succ_wedge_props {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam h : ℕ} (hG : IsEGR G n k g lam) (hg : g = 2 * h + 1)
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) (hcl : c.length = 2 * h + 2) :
    c.getVert (h + 1) ∈ distSphere G v (h + 1) ∪ distSphere G v h ∧
      c.getVert h ∈ G.neighborFinset (c.getVert (h + 1)) ∩ distSphere G v h ∧
      c.getVert (h + 2) ∈ G.neighborFinset (c.getVert (h + 1)) ∩ distSphere G v h ∧
      c.getVert h ≠ c.getVert (h + 2) := by
  have hg3 := hG.three_le_girth
  have hh1 : 1 ≤ h := by omega
  have heg : G.egirth = (2 * h + 1 : ℕ) := by rw [hG.egirth_eq, hg]
  let t := c.take (2 * h + 1)
  have ht_path : t.IsPath := hc.isPath_take (by rw [hcl]; omega)
  have ht_len : t.length = 2 * h + 1 := by rw [Walk.take_length, hcl]; omega
  have h_ne_on_t : ∀ {i j : ℕ}, i < j → j ≤ 2 * h + 1 → c.getVert i ≠ c.getVert j := by
    intro i j hij hj heq
    have hi_t : t.getVert i = c.getVert i := by rw [Walk.take_getVert, min_eq_right (by omega)]
    have hj_t : t.getVert j = c.getVert j := by rw [Walk.take_getVert, min_eq_right hj]
    have hsup : t.support[i]'(by rw [Walk.length_support, ht_len]; omega) =
        t.support[j]'(by rw [Walk.length_support, ht_len]; omega) := by
      rw [← Walk.getVert_eq_support_getElem t (by omega),
        ← Walk.getVert_eq_support_getElem t (by omega), hi_t, hj_t, heq]
    have := ht_path.support_nodup.getElem_inj_iff.mp hsup
    omega
  let a := c.getVert h
  let w := c.getVert (h + 1)
  let b := c.getVert (h + 2)
  have hab_ne : a ≠ b := h_ne_on_t (by omega) (by omega)
  have hadj_aw : G.Adj a w := c.adj_getVert_succ (by rw [hcl]; omega)
  have hadj_wb : G.Adj w b := c.adj_getVert_succ (by rw [hcl]; omega)
  have ha_sphere : a ∈ distSphere G v h := by
    rw [mem_distSphere]
    have hp_path : (c.take h).IsPath := hc.isPath_take (by rw [hcl]; omega)
    have hp_len : (c.take h).length = h := by rw [Walk.take_length, hcl]; omega
    exact hp_len ▸ edist_eq_length_of_isPath_of_two_mul_lt_egirth hp_path (by
      rw [hp_len, heg]; exact_mod_cast (by omega : 2 * h < 2 * h + 1))
  have hb_sphere : b ∈ distSphere G v h := by
    rw [mem_distSphere]
    let q : G.Walk v b := (c.drop (h + 2)).reverse
    have hq_path : q.IsPath :=
      (Walk.isPath_reverse_iff _).mpr (hc.isPath_drop (by omega : 0 < h + 2))
    have hq_len : q.length = h := by rw [Walk.length_reverse, Walk.drop_length, hcl]; omega
    exact hq_len ▸ edist_eq_length_of_isPath_of_two_mul_lt_egirth hq_path (by
      rw [hq_len, heg]; exact_mod_cast (by omega : 2 * h < 2 * h + 1))
  have hnot_short : ∀ {z : V} (r : G.Walk v z), r.length = h - 1 → a ∉ r.support := by
    intro z r hrl hmem
    obtain ⟨r₁, _, hr₁_eq⟩ := r.mem_support_iff_exists_append.mp hmem
    have hr₁_le : r₁.length ≤ h - 1 := by
      have := congrArg Walk.length hr₁_eq; rw [Walk.length_append] at this; omega
    have hed_a : G.edist v a ≤ (h - 1 : ℕ) := r₁.edist_le.trans (by exact_mod_cast hr₁_le)
    rw [mem_distSphere.mp ha_sphere] at hed_a
    have := Nat.cast_le.mp hed_a; omega
  have hw_not_prev : w ∉ distSphere G v (h - 1) := by
    intro hw_prev
    let y₀ := c.getVert (h - 1)
    have hy₀_ne_w : y₀ ≠ w := h_ne_on_t (by omega) (by omega)
    let p₀ : G.Walk v y₀ := c.take (h - 1)
    have hp₀_path : p₀.IsPath := hc.isPath_take (by rw [hcl]; omega)
    have hp₀_len : p₀.length = h - 1 := by rw [Walk.take_length, hcl]; omega
    have hadj_y₀a : G.Adj y₀ a := by
      simpa [show h - 1 + 1 = h by omega] using c.adj_getVert_succ (i := h - 1) (by rw [hcl]; omega)
    obtain ⟨q₀, hq₀_path, hq₀_len, _⟩ := exists_unique_path_of_edist_eq (mem_distSphere.mp hw_prev)
      (by rw [heg]; exact_mod_cast (by omega : 2 * (h - 1) < 2 * h + 1))
    have hcat_eq : p₀.concat hadj_y₀a = q₀.concat hadj_aw.symm :=
      eq_of_isPath_of_length_add_lt_egirth
        (hp₀_path.concat (hnot_short p₀ hp₀_len) hadj_y₀a)
        (hq₀_path.concat (hnot_short q₀ hq₀_len) hadj_aw.symm)
        (by
          rw [Walk.length_concat, Walk.length_concat, hp₀_len, hq₀_len, heg]
          exact_mod_cast (by omega : (h - 1 + 1) + (h - 1 + 1) < 2 * h + 1))
    have hpen := congrArg Walk.penultimate hcat_eq
    rw [Walk.penultimate_concat, Walk.penultimate_concat] at hpen
    exact hy₀_ne_w hpen
  have hw_union : w ∈ distSphere G v (h + 1) ∪ distSphere G v h := by
    have ha_ed : G.edist v a = h := mem_distSphere.mp ha_sphere
    have hle : G.edist v w ≤ (h + 1 : ℕ) :=
      G.edist_triangle.trans_eq
        (by rw [ha_ed, edist_eq_one_iff_adj.mpr hadj_aw]; push_cast; rfl)
    have hge : (h - 1 : ℕ) ≤ G.edist v w := by
      have htri : G.edist v a ≤ G.edist v w + G.edist w a := G.edist_triangle
      rw [ha_ed, edist_eq_one_iff_adj.mpr hadj_aw.symm] at htri
      cases hw_ed : G.edist v w with
      | top => exact le_top
      | coe d => rw [hw_ed] at htri; norm_cast at htri ⊢; omega
    cases hw_ed : G.edist v w with
    | top => rw [hw_ed] at hle; exact absurd hle (by simp)
    | coe d =>
      rw [hw_ed] at hle hge
      have hd_le := Nat.cast_le.mp hle
      have hd_ge := Nat.cast_le.mp hge
      rcases (by omega : d = h - 1 ∨ d = h ∨ d = h + 1) with hd | hd | hd
      · exact absurd (mem_distSphere.mpr (by rw [hw_ed, hd])) hw_not_prev
      · exact Finset.mem_union.mpr (Or.inr (mem_distSphere.mpr (by rw [hw_ed, hd])))
      · exact Finset.mem_union.mpr (Or.inl (mem_distSphere.mpr (by rw [hw_ed, hd])))
  exact ⟨hw_union,
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G w a).mpr hadj_aw.symm, ha_sphere⟩,
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G w b).mpr hadj_wb, hb_sphere⟩,
    hab_ne⟩

private lemma cycle_succ_eq_of_wedge_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam h : ℕ} (hG : IsEGR G n k g lam) (hg : g = 2 * h + 1)
    {v : V} {c₁ c₂ : G.Walk v v} (hc₁ : c₁.IsCycle) (hcl₁ : c₁.length = 2 * h + 2)
    (hc₂ : c₂.IsCycle) (hcl₂ : c₂.length = 2 * h + 2)
    (hw : c₁.getVert (h + 1) = c₂.getVert (h + 1))
    (ha : c₁.getVert h = c₂.getVert h)
    (hb : c₁.getVert (h + 2) = c₂.getVert (h + 2)) :
    c₁ = c₂ := by
  have hg3 := hG.three_le_girth
  have heg : G.egirth = (2 * h + 1 : ℕ) := by rw [hG.egirth_eq, hg]
  have hp_eq : (c₁.take h).copy rfl ha = c₂.take h :=
    eq_of_isPath_of_length_add_lt_egirth
      ((Walk.isPath_copy _ _ _).mpr (hc₁.isPath_take (by rw [hcl₁]; omega)))
      (hc₂.isPath_take (by rw [hcl₂]; omega))
      (by
        rw [Walk.length_copy, Walk.take_length, Walk.take_length, hcl₁, hcl₂, heg]
        exact_mod_cast (by omega : h ⊓ (2 * h + 2) + h ⊓ (2 * h + 2) < 2 * h + 1))
  have hq_eq : ((c₁.drop (h + 2)).reverse).copy rfl hb = (c₂.drop (h + 2)).reverse :=
    eq_of_isPath_of_length_add_lt_egirth
      ((Walk.isPath_copy _ _ _).mpr
        ((Walk.isPath_reverse_iff _).mpr (hc₁.isPath_drop (by omega : 0 < h + 2))))
      ((Walk.isPath_reverse_iff _).mpr (hc₂.isPath_drop (by omega : 0 < h + 2)))
      (by
        rw [Walk.length_copy, Walk.length_reverse, Walk.length_reverse, Walk.drop_length,
          Walk.drop_length, hcl₁, hcl₂, heg]
        exact_mod_cast (by omega : 2 * h + 2 - (h + 2) + (2 * h + 2 - (h + 2)) < 2 * h + 1))
  apply Walk.ext_support
  refine List.ext_getElem (by simp [Walk.length_support, hcl₁, hcl₂]) fun j hj₁ _ ↦ ?_
  have hj_le : j ≤ 2 * h + 2 := by rw [Walk.length_support, hcl₁] at hj₁; omega
  rw [← Walk.getVert_eq_support_getElem c₁ (hcl₁ ▸ hj_le),
    ← Walk.getVert_eq_support_getElem c₂ (hcl₂ ▸ hj_le)]
  rcases (by omega : j ≤ h ∨ j = h + 1 ∨ h + 2 ≤ j) with hj_left | rfl | hj_right
  · simpa [Walk.getVert_copy, Walk.take_getVert, min_eq_right hj_left] using
      congrArg (fun p ↦ p.getVert j) hp_eq
  · exact hw
  · have hgv := congrArg (fun p ↦ p.getVert (2 * h + 2 - j)) hq_eq
    simp only [Walk.getVert_copy, Walk.getVert_reverse, Walk.drop_length, hcl₁, hcl₂,
      Walk.drop_getVert] at hgv
    rwa [show h + 2 + (2 * h + 2 - (h + 2) - (2 * h + 2 - j)) = j by omega] at hgv

/-- Multiplication-free natural upper bound on $(g + 1)$-cycles through a vertex $v$ in an
$\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g = 2h + 1$:
$2 \cdot \mathrm{vertexCycleCount}(G, 2h + 2, v) \le k (k - 1)^{h + 1} - k \lambda$. -/
theorem IsEGR.two_mul_vertexCycleCount_succ_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam h : ℕ} (hG : IsEGR G n k g lam) (hg : g = 2 * h + 1)
    (v : V) :
    2 * vertexCycleCount G (2 * h + 2) v ≤ k * (k - 1) ^ (h + 1) - k * lam := by
  classical
  have hg3 := hG.three_le_girth
  have hk2 := hG.two_le_degree
  have hh1 : 1 ≤ h := by omega
  have hodd : Odd g := ⟨h, hg⟩
  have hdiv : (g - 1) / 2 = h := by omega
  rw [← natCard_isCycle_walks_eq_two_mul_vertexCycleCount G (2 * h + 2) v]
  let Nh : V → Finset V := fun w ↦ G.neighborFinset w ∩ distSphere G v h
  let wedge : Finset V → Finset (V × (V × V)) := fun S ↦
    S.biUnion fun w ↦ ((Nh w).offDiag).map ⟨fun ab ↦ (w, ab), fun _ _ heq ↦ (Prod.mk.inj heq).2⟩
  let U : Finset V := distSphere G v (h + 1) ∪ distSphere G v h
  let Wv := {c : G.Walk v v // c.IsCycle ∧ c.length = 2 * h + 2}
  let φ : Wv → wedge U := fun c ↦
    ⟨(c.1.getVert (h + 1), (c.1.getVert h, c.1.getVert (h + 2))), by
      obtain ⟨hw_mem, ha_mem, hb_mem, hab_ne⟩ := cycle_succ_wedge_props hG hg c.2.1 c.2.2
      exact Finset.mem_biUnion.mpr ⟨c.1.getVert (h + 1), hw_mem,
        Finset.mem_map.mpr ⟨(c.1.getVert h, c.1.getVert (h + 2)),
          Finset.mem_offDiag.mpr ⟨ha_mem, hb_mem, hab_ne⟩, rfl⟩⟩⟩
  have hφ_inj : Function.Injective φ := fun c₁ c₂ heq ↦ by
    have hval := congrArg Subtype.val heq
    exact Subtype.ext (cycle_succ_eq_of_wedge_eq hG hg c₁.2.1 c₁.2.2 c₂.2.1 c₂.2.2
      (congrArg Prod.fst hval) (congrArg (fun z ↦ z.2.1) hval) (congrArg (fun z ↦ z.2.2) hval))
  have hcard_le_wedge : Nat.card Wv ≤ (wedge U).card := by
    have hle := Nat.card_le_card_of_injective φ hφ_inj
    rwa [Nat.card_eq_fintype_card (α := wedge U), Fintype.card_coe] at hle
  have hcard_wedge : ∀ S : Finset V,
      (wedge S).card = ∑ w ∈ S, (Nh w).card * ((Nh w).card - 1) := fun S ↦ by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.card_map, Finset.offDiag_card]
      cases (Nh w).card with
      | zero => simp
      | succ d =>
        have hmul : (d + 1) * (d + 1) = (d + 1) * d + (d + 1) := by ring
        rw [Nat.add_sub_cancel, hmul, Nat.add_sub_cancel]
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  have hU_split : (wedge U).card =
      (wedge (distSphere G v (h + 1))).card + (wedge (distSphere G v h)).card := by
    rw [hcard_wedge, hcard_wedge, hcard_wedge,
      Finset.sum_union (disjoint_distSphere G v (by omega))]
  obtain ⟨hlam_le, hinter_next⟩ := hG.card_interedges_distSphere_half_succ hodd v
  rw [hdiv] at hlam_le hinter_next
  have hsum_next : ∑ w ∈ distSphere G v (h + 1), (Nh w).card = k * ((k - 1) ^ h - lam) := by
    have _ := G.symm
    rw [sum_card_neighborFinset_inter_eq_interedges, SimpleGraph.interedges,
      Rel.card_interedges_comm, ← SimpleGraph.interedges, hinter_next]
  have hbound_next :
      (wedge (distSphere G v (h + 1))).card ≤ k * ((k - 1) ^ h - lam) * (k - 1) := by
    rw [hcard_wedge, ← hsum_next, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hle_k : (Nh w).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans
        (by rw [card_neighborFinset_eq_degree, hG.2.1 w])
    exact Nat.mul_le_mul_left _ (by omega)
  have hsum_half : ∑ w ∈ distSphere G v h, (Nh w).card = k * lam := by
    rw [sum_card_neighborFinset_inter_eq_interedges]
    simpa [hdiv] using hG.card_interedges_distSphere_half hodd v
  have hbound_half : (wedge (distSphere G v h)).card ≤ k * lam * (k - 2) := by
    rw [hcard_wedge, ← hsum_half, Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hle_pred : (Nh w).card ≤ k - 1 :=
      card_neighbor_inter_distSphere_half_le_pred hG hg v w hw
    exact Nat.mul_le_mul_left _ (by omega)
  have halg : k * ((k - 1) ^ h - lam) * (k - 1) + k * lam * (k - 2) =
      k * (k - 1) ^ (h + 1) - k * lam := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hlam_le ⊢
    obtain ⟨d, hd⟩ : ∃ d, (m + 1) ^ h = lam + d := ⟨(m + 1) ^ h - lam, by omega⟩
    rw [pow_succ, hd, show lam + d - lam = d by omega]
    have hring : (m + 2) * ((lam + d) * (m + 1)) =
        (m + 2) * d * (m + 1) + (m + 2) * lam * m + (m + 2) * lam := by ring
    rw [hring, Nat.add_sub_cancel]
  exact hcard_le_wedge.trans (hU_split ▸ (Nat.add_le_add hbound_next hbound_half).trans_eq halg)

/-- Odd-parity formulation of `IsEGR.two_mul_vertexCycleCount_succ_le`: for any
$\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g$,
$2 \cdot \mathrm{vertexCycleCount}(G, g + 1, v) \le k (k - 1)^{(g + 1) / 2} - k \lambda$. -/
theorem IsEGR.two_mul_vertexCycleCount_succ_le_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (hG : IsEGR G n k g lam) (hodd : Odd g) (v : V) :
    2 * vertexCycleCount G (g + 1) v ≤ k * (k - 1) ^ ((g + 1) / 2) - k * lam := by
  obtain ⟨h, rfl⟩ := hodd
  rw [show 2 * h + 1 + 1 = 2 * h + 2 by omega, show (2 * h + 1 + 1) / 2 = h + 1 by omega]
  exact hG.two_mul_vertexCycleCount_succ_le rfl v

/-- Global $(g + 1)$-cycle upper bound in an $\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth
$g = 2h + 1$:
$2 (2h + 2) \cdot \mathrm{cycleCount}(G, 2h + 2) \le n (k (k - 1)^{h + 1} - k \lambda)$. -/
theorem IsEGR.two_mul_succ_mul_cycleCount_succ_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam h : ℕ} (hG : IsEGR G n k g lam) (hg : g = 2 * h + 1) :
    2 * (2 * h + 2) * G.cycleCount (2 * h + 2) ≤ n * (k * (k - 1) ^ (h + 1) - k * lam) := by
  calc 2 * (2 * h + 2) * G.cycleCount (2 * h + 2)
      = 2 * ∑ v : V, vertexCycleCount G (2 * h + 2) v := by
        rw [mul_assoc, sum_vertexCycleCount_eq_mul_cycleCount]
    _ = ∑ v : V, 2 * vertexCycleCount G (2 * h + 2) v := Finset.mul_sum _ _ _
    _ ≤ ∑ _v : V, (k * (k - 1) ^ (h + 1) - k * lam) :=
        Finset.sum_le_sum fun v _ ↦ hG.two_mul_vertexCycleCount_succ_le hg v
    _ = n * (k * (k - 1) ^ (h + 1) - k * lam) := by
        rw [Finset.sum_const, Finset.card_univ, hG.1, smul_eq_mul]

/-- Odd-parity formulation of `IsEGR.two_mul_succ_mul_cycleCount_succ_le`. -/
theorem IsEGR.two_mul_succ_mul_cycleCount_succ_le_of_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k g lam : ℕ}
    (hG : IsEGR G n k g lam) (hodd : Odd g) :
    2 * (g + 1) * G.cycleCount (g + 1) ≤ n * (k * (k - 1) ^ ((g + 1) / 2) - k * lam) := by
  obtain ⟨h, rfl⟩ := hodd
  rw [show 2 * h + 1 + 1 = 2 * h + 2 by omega, show (2 * h + 1 + 1) / 2 = h + 1 by omega]
  exact hG.two_mul_succ_mul_cycleCount_succ_le rfl

/-- Real-valued upper bound on the number of distinct unoriented $(g + 1)$-cycles containing any
vertex $v$ of an $\mathrm{egr}(n, k, g, \lambda)$ graph of odd girth $g = 2h + 1$:
$\mathrm{vertexCycleCount}(G, g + 1, v) \le \binom{k}{2} ((k - 1)^h - \frac{\lambda}{k - 1})$. -/
theorem IsEGR.vertexCycleCount_succ_le_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam h : ℕ} (hG : IsEGR G n k g lam) (hg : g = 2 * h + 1)
    (v : V) :
    (vertexCycleCount G (g + 1) v : ℝ) ≤
      (k.choose 2 : ℝ) * (((k - 1 : ℕ) : ℝ) ^ h - (lam : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  have hk2 := hG.two_le_degree
  obtain ⟨hlam_le, _⟩ := hG.card_interedges_distSphere_half_succ ⟨h, hg⟩ v
  rw [show (g - 1) / 2 = h by omega] at hlam_le
  have hlam_le_succ : k * lam ≤ k * (k - 1) ^ (h + 1) :=
    Nat.mul_le_mul_left k (hlam_le.trans
      (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)))
  have hnat : 2 * vertexCycleCount G (g + 1) v ≤ k * (k - 1) ^ (h + 1) - k * lam := by
    simpa [show g + 1 = 2 * h + 2 by omega] using hG.two_mul_vertexCycleCount_succ_le hg v
  have hreal : (2 : ℝ) * (vertexCycleCount G (g + 1) v : ℝ) ≤
      ((k * (k - 1) ^ (h + 1) - k * lam : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub hlam_le_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul] at hreal
  have hk_choose : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two_nat k
  have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    exact this.ne'
  have hrhs : 2 * ((k.choose 2 : ℝ) * (((k - 1 : ℕ) : ℝ) ^ h - (lam : ℝ) / ((k - 1 : ℕ) : ℝ))) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (h + 1) - (k : ℝ) * (lam : ℝ) := by
    calc 2 * ((k.choose 2 : ℝ) * (((k - 1 : ℕ) : ℝ) ^ h - (lam : ℝ) / ((k - 1 : ℕ) : ℝ)))
        = (k : ℝ) * ((k - 1 : ℕ) : ℝ) *
            (((k - 1 : ℕ) : ℝ) ^ h - (lam : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
            rw [← hk_choose]; ring
      _ = (k : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (h + 1) - (k : ℝ) * (lam : ℝ) := by
            rw [pow_succ]; field_simp [hk1_ne]
  linarith

/-- Odd-parity formulation of `IsEGR.vertexCycleCount_succ_le_real` using $h = g / 2$. -/
theorem IsEGR.vertexCycleCount_succ_le_of_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k g lam : ℕ} (hG : IsEGR G n k g lam) (hodd : Odd g) (v : V) :
    (vertexCycleCount G (g + 1) v : ℝ) ≤
      (k.choose 2 : ℝ) * (((k - 1 : ℕ) : ℝ) ^ (g / 2) - (lam : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  obtain ⟨h, rfl⟩ := hodd
  have hdiv : (2 * h + 1) / 2 = h := by omega
  rw [hdiv]
  exact hG.vertexCycleCount_succ_le_real rfl v

end OddGirthCycleBound

/-! ### 3. Petersen Graph Isomorphism, $\mathrm{egr}(10, 3, 5, 4)$ Structure, and Sharpness -/

section PetersenSharpness

private def zmodFiveToFin (x : ZMod 5) : Fin 5 :=
  ⟨x.val, x.val_lt⟩

private lemma zmodFiveToFin_injective : Function.Injective zmodFiveToFin := by
  intro x y h
  exact ZMod.val_injective 5 (congrArg Fin.val h)

private def gpFiveTwoToKneserFun : ZMod 5 ⊕ ZMod 5 → {s : Finset (Fin 5) // s.card = 2}
  | .inl i =>
    ⟨{zmodFiveToFin (2 * i), zmodFiveToFin (2 * i + 1)},
      Finset.card_pair fun h ↦ by
        have := zmodFiveToFin_injective h
        revert i
        decide⟩
  | .inr i =>
    ⟨{zmodFiveToFin (2 * i + 2), zmodFiveToFin (2 * i + 4)},
      Finset.card_pair fun h ↦ by
        have := zmodFiveToFin_injective h
        revert i
        decide⟩

private lemma gpFiveTwoToKneserFun_bijective : Function.Bijective gpFiveTwoToKneserFun :=
  ⟨by decide, by decide⟩

/-- Explicit graph isomorphism between the generalized Petersen graph $GP(5, 2)$ and the Kneser
graph $K(\mathrm{Fin}\,5, 2)$ (both canonical realizations of the Petersen graph). -/
noncomputable def generalizedPetersenFiveTwoIsoKneser :
    SimpleGraph.generalizedPetersenGraph 5 2 ≃g SimpleGraph.kneserGraph (Fin 5) 2 where
  toEquiv := Equiv.ofBijective gpFiveTwoToKneserFun gpFiveTwoToKneserFun_bijective
  map_rel_iff' := by
    intro x y
    change (SimpleGraph.kneserGraph (Fin 5) 2).Adj (gpFiveTwoToKneserFun x)
      (gpFiveTwoToKneserFun y) ↔ (SimpleGraph.generalizedPetersenGraph 5 2).Adj x y
    revert x y; decide

/-- Action of `generalizedPetersenFiveTwoIsoKneser` on outer-cycle vertices `.inl i`. -/
@[simp]
theorem generalizedPetersenFiveTwoIsoKneser_apply_inl_val (i : ZMod 5) :
    (generalizedPetersenFiveTwoIsoKneser (.inl i)).1 =
      {⟨(2 * i).val, (2 * i).val_lt⟩, ⟨(2 * i + 1).val, (2 * i + 1).val_lt⟩} := by
  rfl

/-- Action of `generalizedPetersenFiveTwoIsoKneser` on inner-star vertices `.inr i`. -/
@[simp]
theorem generalizedPetersenFiveTwoIsoKneser_apply_inr_val (i : ZMod 5) :
    (generalizedPetersenFiveTwoIsoKneser (.inr i)).1 =
      {⟨(2 * i + 2).val, (2 * i + 2).val_lt⟩, ⟨(2 * i + 4).val, (2 * i + 4).val_lt⟩} := by
  rfl

private lemma exists_five_cycle_generalizedPetersen_five_two :
    ∃ c : (SimpleGraph.generalizedPetersenGraph 5 2).Walk (.inl 0) (.inl 0),
      c.IsCycle ∧ c.length = 5 := by
  refine ⟨Walk.cons (v := .inl 1) (by decide) (Walk.cons (v := .inl 2) (by decide)
    (Walk.cons (v := .inl 3) (by decide) (Walk.cons (v := .inl 4) (by decide)
      (Walk.cons (by decide) .nil)))), ?_, rfl⟩
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp only [Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil]; decide

private lemma not_isAcyclic_generalizedPetersen_five_two :
    ¬ (SimpleGraph.generalizedPetersenGraph 5 2).IsAcyclic := by
  obtain ⟨c, hc, _⟩ := exists_five_cycle_generalizedPetersen_five_two
  exact fun hacyc ↦ hacyc c hc

private def simplePathSupports {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → V → Finset (List V)
  | 0, w, u => if w = u then {[w]} else ∅
  | n + 1, w, u =>
    (Finset.univ.filter fun x ↦ G.Adj w x).biUnion fun x ↦
      ((simplePathSupports G n x u).filter fun l ↦ w ∉ l).map
        ⟨fun l ↦ w :: l, fun _ _ h ↦ (List.cons.inj h).2⟩

private lemma mem_simplePathSupports_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (w u : V) (l : List V) :
    l ∈ simplePathSupports G L w u ↔
      ∃ q : G.Walk w u, q.length = L ∧ q.IsPath ∧ q.support = l := by
  induction L generalizing w l with
  | zero =>
    simp only [simplePathSupports]
    by_cases hwu : w = u
    · subst hwu
      simp only [↓reduceIte, Finset.mem_singleton]
      refine ⟨fun hl ↦ ⟨.nil, rfl, Walk.IsPath.nil, hl.symm⟩, ?_⟩
      rintro ⟨q, hql, _, rfl⟩
      cases q with
      | nil => rfl
      | cons _ _ => simp at hql
    · simp only [hwu, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨q, hql, _, _⟩
      exact hwu (q.eq_of_length_eq_zero hql)
  | succ n ih =>
    simp only [simplePathSupports, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hadj, l', ⟨hl', hw_not⟩, rfl⟩
      obtain ⟨q', hq'_len, hq'_path, rfl⟩ := (ih x l').mp hl'
      refine ⟨Walk.cons hadj q', by simp [hq'_len], ?_, rfl⟩
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨hw_not, hq'_path.support_nodup⟩
    · rintro ⟨q, hql, hqp, rfl⟩
      cases q with
      | nil => simp at hql
      | @cons _ x _ hadj q' =>
        rw [Walk.length_cons, Nat.add_right_cancel_iff] at hql
        have hnd := hqp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact ⟨x, hadj, q'.support, ⟨(ih x q'.support).mpr ⟨q', hql, hqp.of_cons, rfl⟩, hnd.1⟩,
          rfl⟩

private lemma card_filter_isPath_finsetWalkLength_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (w u : V) :
    ((G.finsetWalkLength L w u).filter Walk.IsPath).card = (simplePathSupports G L w u).card := by
  refine Finset.card_bij (fun q _ ↦ q.support) ?_ (fun _ _ _ _ h ↦ Walk.ext_support h) ?_
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_len, hq_path⟩
    exact (mem_simplePathSupports_iff G L w u q.support).mpr
      ⟨q, mem_finsetWalkLength_iff.mp hq_len, hq_path, rfl⟩
  · intro l hl
    obtain ⟨q, hql, hqp, rfl⟩ := (mem_simplePathSupports_iff G L w u l).mp hl
    exact ⟨q, Finset.mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr hql, hqp⟩, rfl⟩

private lemma no_short_paths_gp_five_two :
    ∀ u w : ZMod 5 ⊕ ZMod 5, (SimpleGraph.generalizedPetersenGraph 5 2).Adj u w →
      simplePathSupports (SimpleGraph.generalizedPetersenGraph 5 2) 2 w u = ∅ ∧
        simplePathSupports (SimpleGraph.generalizedPetersenGraph 5 2) 3 w u = ∅ := by
  decide

private lemma girth_generalizedPetersen_five_two :
    (SimpleGraph.generalizedPetersenGraph 5 2).girth = 5 := by
  let G := SimpleGraph.generalizedPetersenGraph 5 2
  have heg_le : G.egirth ≤ 5 := by
    obtain ⟨c, hc, hcl⟩ := exists_five_cycle_generalizedPetersen_five_two
    exact hc.egirth_le_length.trans (by simp [hcl])
  have heg_ge : (5 : ℕ∞) ≤ G.egirth := by
    refine le_egirth.mpr fun u c hc ↦ ?_
    have h3 := hc.three_le_length
    by_contra! hlt
    have hlt5 : c.length < 5 := Nat.cast_lt.mp hlt
    cases c with
    | nil => simp at h3
    | @cons _ w _ hadj r =>
      have hr_path : r.IsPath := ((Walk.cons_isCycle_iff r hadj).mp hc).1
      have hmem := (mem_simplePathSupports_iff G r.length w u r.support).mpr ⟨r, rfl, hr_path, rfl⟩
      rw [Walk.length_cons] at h3 hlt5
      rcases (by omega : r.length = 2 ∨ r.length = 3) with hr2 | hr3
      · rw [hr2, (no_short_paths_gp_five_two u w hadj).1] at hmem; exact Finset.notMem_empty _ hmem
      · rw [hr3, (no_short_paths_gp_five_two u w hadj).2] at hmem; exact Finset.notMem_empty _ hmem
  rw [girth, le_antisymm heg_le heg_ge]; rfl

private lemma edgeCycleCount_five_gp_adj :
    ∀ u w : ZMod 5 ⊕ ZMod 5, (SimpleGraph.generalizedPetersenGraph 5 2).Adj u w →
      (simplePathSupports (SimpleGraph.generalizedPetersenGraph 5 2) 4 w u).card = 4 := by
  decide

/-- The generalized Petersen graph $GP(5, 2)$ is an $\mathrm{egr}(10, 3, 5, 4)$ graph. -/
theorem isEGR_generalizedPetersen_five_two :
    IsEGR (SimpleGraph.generalizedPetersenGraph 5 2) 10 3 5 4 := by
  refine ⟨by decide, ?_, not_isAcyclic_generalizedPetersen_five_two,
    girth_generalizedPetersen_five_two, ?_⟩
  · exact SimpleGraph.isRegularOfDegree_generalizedPetersenGraph (by decide) (by decide) (by decide)
  · intro e he
    induction e using Sym2.ind with | _ u w =>
    rw [mem_edgeSet] at he
    rw [edgeCycleCount_eq_card_filter_finsetWalkLength he (by omega : 3 ≤ 5),
      card_filter_isPath_finsetWalkLength_eq]
    exact edgeCycleCount_five_gp_adj u w he

/-- The Kneser graph $K(\mathrm{Fin}\,5, 2)$ (Petersen graph) is an $\mathrm{egr}(10, 3, 5, 4)$
graph. -/
theorem isEGR_kneser_five_two :
    IsEGR (SimpleGraph.kneserGraph (Fin 5) 2) 10 3 5 4 :=
  isEGR_generalizedPetersen_five_two.iso generalizedPetersenFiveTwoIsoKneser

private lemma two_mul_vertexCycleCount_six_gp_aux :
    ∀ v : ZMod 5 ⊕ ZMod 5,
      ∑ w ∈ Finset.univ.filter (fun w ↦ (SimpleGraph.generalizedPetersenGraph 5 2).Adj v w),
        (simplePathSupports (SimpleGraph.generalizedPetersenGraph 5 2) 5 w v).card = 12 := by
  decide

/-- Every vertex of the generalized Petersen graph $GP(5, 2)$ lies on exactly $6$ distinct
unoriented $6$-cycles, attaining the $(g + 1)$-cycle upper bound with equality. -/
theorem vertexCycleCount_six_generalizedPetersen_five_two (v : ZMod 5 ⊕ ZMod 5) :
    vertexCycleCount (SimpleGraph.generalizedPetersenGraph 5 2) 6 v = 6 := by
  have htwo : 2 * vertexCycleCount (SimpleGraph.generalizedPetersenGraph 5 2) 6 v = 12 := by
    rw [two_mul_vertexCycleCount_eq_sum_edgeCycleCount]
    have hnbhd : (SimpleGraph.generalizedPetersenGraph 5 2).neighborFinset v =
        Finset.univ.filter (fun w ↦ (SimpleGraph.generalizedPetersenGraph 5 2).Adj v w) := by
      ext w; simp [mem_neighborFinset]
    have hsum :
        ∑ w ∈ (SimpleGraph.generalizedPetersenGraph 5 2).neighborFinset v,
          edgeCycleCount (SimpleGraph.generalizedPetersenGraph 5 2) 6 s(v, w) =
        ∑ w ∈ Finset.univ.filter (fun w ↦ (SimpleGraph.generalizedPetersenGraph 5 2).Adj v w),
          (simplePathSupports (SimpleGraph.generalizedPetersenGraph 5 2) 5 w v).card := by
      rw [hnbhd]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hadj : (SimpleGraph.generalizedPetersenGraph 5 2).Adj v w := (Finset.mem_filter.mp hw).2
      rw [edgeCycleCount_eq_card_filter_finsetWalkLength hadj (by omega : 3 ≤ 6),
        card_filter_isPath_finsetWalkLength_eq]
    rw [hsum, two_mul_vertexCycleCount_six_gp_aux v]
  omega

/-- Every vertex of the Kneser graph $K(\mathrm{Fin}\,5, 2)$ (Petersen graph) lies on exactly $6$
distinct unoriented $6$-cycles, attaining the $(g + 1)$-cycle upper bound with equality. -/
theorem vertexCycleCount_six_kneser_five_two (v : {s : Finset (Fin 5) // s.card = 2}) :
    vertexCycleCount (SimpleGraph.kneserGraph (Fin 5) 2) 6 v = 6 := by
  have hmap := Iso.vertexCycleCount_apply generalizedPetersenFiveTwoIsoKneser 6
    (generalizedPetersenFiveTwoIsoKneser.symm v)
  rw [generalizedPetersenFiveTwoIsoKneser.apply_symm_apply] at hmap
  rw [hmap, vertexCycleCount_six_generalizedPetersen_five_two]

/-- Sharpness of the $(g + 1)$-cycle upper bound on the Petersen graph $K(\mathrm{Fin}\,5, 2)$
($n = 10$, $k = 3$, $g = 5$, $h = 2$, $\lambda = 4$): every vertex $v$ satisfies
$\mathrm{vertexCycleCount}(K(5, 2), 6, v) = \binom{3}{2} ((3 - 1)^2 - \frac{4}{3 - 1}) = 6$. -/
theorem vertexCycleCount_six_kneser_five_two_eq_bound
    (v : {s : Finset (Fin 5) // s.card = 2}) :
    (vertexCycleCount (SimpleGraph.kneserGraph (Fin 5) 2) 6 v : ℝ) =
      (Nat.choose 3 2 : ℝ) * (((3 - 1 : ℕ) : ℝ) ^ 2 - (4 : ℝ) / ((3 - 1 : ℕ) : ℝ)) := by
  rw [vertexCycleCount_six_kneser_five_two v]; norm_num

/-- Sharpness of the $(g + 1)$-cycle upper bound on the generalized Petersen graph $GP(5, 2)$
($n = 10$, $k = 3$, $g = 5$, $h = 2$, $\lambda = 4$). -/
theorem vertexCycleCount_six_generalizedPetersen_five_two_eq_bound (v : ZMod 5 ⊕ ZMod 5) :
    (vertexCycleCount (SimpleGraph.generalizedPetersenGraph 5 2) 6 v : ℝ) =
      (Nat.choose 3 2 : ℝ) * (((3 - 1 : ℕ) : ℝ) ^ 2 - (4 : ℝ) / ((3 - 1 : ℕ) : ℝ)) := by
  rw [vertexCycleCount_six_generalizedPetersen_five_two v]; norm_num

/-- Total number of unoriented $6$-cycles in the Petersen graph $K(\mathrm{Fin}\,5, 2)$ is $10$. -/
theorem cycleCount_six_kneser_five_two :
    (SimpleGraph.kneserGraph (Fin 5) 2).cycleCount 6 = 10 := by
  have hsum := sum_vertexCycleCount_eq_mul_cycleCount (SimpleGraph.kneserGraph (Fin 5) 2) 6
  simp_rw [vertexCycleCount_six_kneser_five_two] at hsum
  rw [Finset.sum_const, Finset.card_univ, SimpleGraph.card_finset_card_eq, Fintype.card_fin,
    smul_eq_mul] at hsum
  have hcard : Nat.choose 5 2 = 10 := by decide
  rw [hcard] at hsum
  omega

end PetersenSharpness

end Papers.arxiv_2305_17014
