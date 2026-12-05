module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
public import Papers.arxiv_2312_16651.KernelSubdivisionCost

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Cycle Bounds, Terminal Component Superadditivity, and Extremal Families for $\kappa(D)$

Cycle-based bounds and extremal constructions for $\kappa(D)$ from the Introduction and Section 1
of `arXiv:2312.16651v1`, proved under standard Lean axioms.

## Source correspondence
- Intro, Prop. 0.1 (`\label{ciclo}`, lines 169–174): `hasKernel_directedCycle_iff`,
  `kernelSubdivisionNumber_directedCycle`.
- Sec. 1, Lemma 1.1 (lines 232–242): `subdivideSimpleGraphEdges`,
  `exists_subdivideSimpleGraphEdges_noOddCycle_of_isPlanarDrawing`.
- Sec. 1, Lemma 1.2 (`\label{ciclos}`, lines 246–265), Ex. 1.1 (lines 266–324), & Thm. 1.1
  (lines 326–334): `IsChordlessDirectedCycle`, `chordlessDirectedCycleCount`,
  `kernelSubdivisionNumber_le_chordlessDirectedCycleCount`,
  `kernelSubdivisionNumber_le_directedCycleCount`, `kernelSubdivisionNumber_example1_1Digraph_le`.
- Sec. 1, Prop. 1.1 (`\label{1}`, lines 340–386) & Prop. 1.2 (`\label{s}`, lines 388–433):
  `digraphR`, `kernelSubdivisionNumber_digraphR`, `digraphS`,
  `kernelSubdivisionNumber_digraphS_eq_cycleCount`.
- Sec. 1, Thm. 1.2 (lines 436–441), Ex. 1.2 (lines 442–484), & Thm. 1.3 (lines 486–489):
  `starOfR`, `exists_digraph_cycleCount_and_kernelSubdivisionNumber`,
  `example1_2Digraph_properties`, `sum_kernelSubdivisionNumber_le_of_isSink`.
-/
public section
namespace Papers.arxiv_2312_16651
open Finset Function Relation

/-! ### Section 1: Kernel-Subdivision Number of Directed Cycles $C_n$ -/
section DirectedCycles

/-- The directed cycle `Digraph.directedCycle n` admits a kernel if and only if `n` is even. -/
theorem hasKernel_directedCycle_iff (n : ℕ) : HasKernel (Digraph.directedCycle n) ↔ Even n := by
  rw [hasKernel_iff]; constructor
  · rintro ⟨K, hK⟩; rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact Even.zero
    · obtain ⟨hind, habs⟩ := (Digraph.directedCycle n).isKernelSet_iff_sdiff.mp hK
      let nxt (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩
      let prv (i : Fin n) : Fin n := ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn0⟩
      have hpn : ∀ i, prv (nxt i) = i := fun i ↦ Fin.ext (by
        dsimp [prv, nxt]; rw [Nat.mod_add_mod, show i.val + 1 + (n - 1) = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      have hnp : ∀ i, nxt (prv i) = i := fun i ↦ Fin.ext (by
        dsimp [prv, nxt]; rw [Nat.mod_add_mod, show i.val + (n - 1) + 1 = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      have himg : nxt '' Kᶜ = K := Set.ext fun x ↦ ⟨fun ⟨i, hi, hix⟩ ↦ by
          obtain ⟨j, hjK, hadj⟩ := habs i hi
          exact hix ▸ (Fin.ext (Digraph.directedCycle_adj _ _ |>.mp hadj) : nxt i = j) ▸ hjK,
        fun hx ↦ ⟨prv x, fun hp ↦ (Digraph.directedCycle n).isIndepSet_iff.mp hind hp hx
          (Digraph.directedCycle_adj _ _ |>.mpr (congrArg Fin.val (hnp x))), hnp x⟩⟩
      have hcard := Set.ncard_image_of_injective Kᶜ (LeftInverse.injective hpn)
      rw [himg] at hcard; have hsum := Set.ncard_add_ncard_compl K
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← hcard] at hsum; exact ⟨K.ncard, by omega⟩
  · rintro ⟨c, rfl⟩
    refine ⟨{i : Fin (c + c) | Even i.val},
      (Digraph.directedCycle (c + c)).isKernelSet_iff_sdiff.mpr
        ⟨isIndepSet_of_forall fun i j ⟨a, ha⟩ ⟨b, hb⟩ hadj ↦ by
          rw [Digraph.directedCycle_adj, Nat.mod_eq_of_lt (by omega)] at hadj; omega,
         fun i hi ↦ ?_⟩⟩
    rcases Nat.not_even_iff_odd.mp hi with ⟨a, ha⟩
    refine ⟨⟨(i.val + 1) % (c + c), Nat.mod_lt _ (by omega)⟩, ?_,
      Digraph.directedCycle_adj _ _ |>.mpr rfl⟩
    change Even ((i.val + 1) % (c + c)); by_cases hlast : i.val + 1 = c + c
    · rw [hlast, Nat.mod_self]; exact Even.zero
    · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨a + 1, by omega⟩

private lemma odd_directedCycle_cost_eq_one {n : ℕ} (hodd : Odd n) :
    {v | (Digraph.directedCycle n).IsSink v} ⊆ {i : Fin n | Even i.val} ∧
      kernelSubdivisionCost (Digraph.directedCycle n) {i : Fin n | Even i.val} = 1 := by
  let S : Set (Fin n) := {i | Even i.val}; rcases hodd with ⟨c, hc⟩; have hn0 : 0 < n := by omega
  have hsink : {v | (Digraph.directedCycle n).IsSink v} ⊆ S := fun i hi ↦
    (((Digraph.directedCycle n).isSink_iff.mp hi) ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩
      (Digraph.directedCycle_adj _ _ |>.mpr rfl)).elim
  have hcompl : ((Digraph.directedCycle n).closedInNeighborSet S)ᶜ = ∅ := by
    ext i; simp only [Set.mem_compl_iff, (Digraph.directedCycle n).mem_closedInNeighborSet_iff,
      Set.mem_empty_iff_false, iff_false, not_not]; by_cases hi : Even i.val
    · exact Or.inl hi
    · rcases Nat.not_even_iff_odd.mp hi with ⟨a, ha⟩
      exact Or.inr ⟨⟨i.val + 1, by omega⟩, ⟨a + 1, by dsimp; omega⟩,
        by rw [Digraph.directedCycle_adj, Nat.mod_eq_of_lt (by omega)]⟩
  have harcs : {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∈ S ∧ (Digraph.directedCycle n).Adj e.1 e.2} =
      {(⟨n - 1, by omega⟩, ⟨0, hn0⟩)} := by
    ext ⟨i, j⟩; simp only [Set.mem_ofPred, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩, hadj⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
    · rw [Digraph.directedCycle_adj] at hadj
      have hilast : i.val + 1 = n := by
        by_contra hne; rw [Nat.mod_eq_of_lt (by omega)] at hadj; omega
      rw [hilast, Nat.mod_self] at hadj; exact ⟨Fin.ext (by dsimp; omega), Fin.ext hadj.symm⟩
    · subst hi hj; refine ⟨⟨c, by dsimp; omega⟩, Even.zero, ?_⟩
      rw [Digraph.directedCycle_adj]; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  exact ⟨hsink, by
    rw [kernelSubdivisionCost_def, harcs, hcompl, Set.ncard_singleton, Set.ncard_empty]⟩

/-- For every `n : ℕ`, $\kappa(C_n) = 0$ if `n` is even and $1$ if `n` is odd. -/
theorem kernelSubdivisionNumber_directedCycle (n : ℕ) :
    kernelSubdivisionNumber (Digraph.directedCycle n) = if Even n then 0 else 1 := by
  split_ifs with hn
  · exact kernelSubdivisionNumber_eq_zero_iff.mpr ((hasKernel_directedCycle_iff n).mpr hn)
  · have hne0 : kernelSubdivisionNumber (Digraph.directedCycle n) ≠ 0 := by
      rw [ne_eq, kernelSubdivisionNumber_eq_zero_iff, hasKernel_directedCycle_iff]; exact hn
    obtain ⟨hsink, hcost⟩ := odd_directedCycle_cost_eq_one (Nat.not_even_iff_odd.mp hn)
    have hle1 := (kernelSubdivisionNumber_le_cost hsink).trans_eq hcost; omega
end DirectedCycles

/-! ### Section 2: Planar Graph Edge Subdivisions Without Odd Cycles -/
section PlanarSubdivision
variable {V : Type*}

/-- Undirected simple graph obtained from `G` by subdividing each edge in `Λ ∩ G.edgeSet`. -/
def subdivideSimpleGraphEdges (G : SimpleGraph V) (Λ : Set (Sym2 V)) :
    SimpleGraph (V ⊕ ↥(Λ ∩ G.edgeSet)) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v ∧ s(u, v) ∉ Λ
    | .inl u, .inr e => u ∈ e.1 | .inr e, .inl v => v ∈ e.1 | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ match x, y, h with
    | .inl _, .inl _, ⟨h1, h2⟩ => ⟨h1.symm, by rw [Sym2.eq_swap]; exact h2⟩
    | .inl _, .inr _, h | .inr _, .inl _, h | .inr _, .inr _, h => h⟩
  loopless := ⟨fun x h ↦ match x, h with | .inl u, h => G.loopless.irrefl u h.1 | .inr _, h => h⟩
theorem subdivideSimpleGraphEdges_def (G : SimpleGraph V) (Λ : Set (Sym2 V)) :
    (subdivideSimpleGraphEdges G Λ).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v ∧ s(u, v) ∉ Λ
      | .inl u, .inr e => u ∈ e.1 | .inr e, .inl v => v ∈ e.1 | .inr _, .inr _ => False := by rfl
@[simp, grind =] theorem subdivideSimpleGraphEdges_adj_inl_inl (G : SimpleGraph V)
    (Λ : Set (Sym2 V)) (u v : V) :
    (subdivideSimpleGraphEdges G Λ).Adj (.inl u) (.inl v) ↔ G.Adj u v ∧ s(u, v) ∉ Λ := by rfl
@[simp, grind =] theorem subdivideSimpleGraphEdges_adj_inl_inr (G : SimpleGraph V)
    (Λ : Set (Sym2 V)) (u : V) (e : ↥(Λ ∩ G.edgeSet)) :
    (subdivideSimpleGraphEdges G Λ).Adj (.inl u) (.inr e) ↔ u ∈ e.1 := by rfl
@[simp, grind =] theorem subdivideSimpleGraphEdges_adj_inr_inl (G : SimpleGraph V)
    (Λ : Set (Sym2 V)) (e : ↥(Λ ∩ G.edgeSet)) (v : V) :
    (subdivideSimpleGraphEdges G Λ).Adj (.inr e) (.inl v) ↔ v ∈ e.1 := by rfl
@[simp] theorem subdivideSimpleGraphEdges_adj_inr_inr (G : SimpleGraph V) (Λ : Set (Sym2 V))
    (e₁ e₂ : ↥(Λ ∩ G.edgeSet)) : ¬ (subdivideSimpleGraphEdges G Λ).Adj (.inr e₁) (.inr e₂) := id

/-- Every connected finite simple graph `G` with a planar drawing `(ν, γ)` of `C` faces admits a
finite edge subset `Λ` of size `≤ C` whose subdivision is bipartite (hence odd-cycle-free). -/
theorem exists_subdivideSimpleGraphEdges_noOddCycle_of_isPlanarDrawing [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hconn : G.Connected) (hD : G.IsPlanarDrawing ν γ) :
    ∃ Λ : Finset (Sym2 V), (∀ e ∈ Λ, e ∈ G.edgeSet) ∧
      Λ.card ≤ Nat.card (ConnectedComponents ↥(SimpleGraph.planarDrawingSet G ν γ)ᶜ) ∧
      (subdivideSimpleGraphEdges G (Λ : Set (Sym2 V))).IsBipartite ∧
      ¬ ∃ (x : V ⊕ ↥((Λ : Set (Sym2 V)) ∩ G.edgeSet))
          (c : (subdivideSimpleGraphEdges G (Λ : Set (Sym2 V))).Walk x x),
          c.IsCycle ∧ Odd c.length := by
  let _ : Fintype V := Fintype.ofFinite V; classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le; let col : V → Fin 2 := hT.coloringTwo
  let Λ : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ u v : V, e = s(u, v) → col u = col v
  have hΛ_sdiff : Λ ⊆ G.edgeFinset \ T.edgeFinset := fun e he ↦ by
    obtain ⟨heG, hsame⟩ := Finset.mem_filter.mp he; refine Finset.mem_sdiff.mpr ⟨heG, fun heT ↦ ?_⟩
    induction e using Sym2.ind with | _ u v =>
      exact hT.coloringTwo.valid (SimpleGraph.mem_edgeFinset.mp heT) (hsame u v rfl)
  have hcc1 : Nat.card G.ConnectedComponent = 1 := by
    obtain ⟨v₀⟩ := hconn.nonempty; have : Unique G.ConnectedComponent :=
      ⟨⟨G.connectedComponentMk v₀⟩, SimpleGraph.ConnectedComponent.ind fun u ↦
        SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected u v₀)⟩
    exact Nat.card_unique
  have hcard : Λ.card ≤ Nat.card (ConnectedComponents ↥(SimpleGraph.planarDrawingSet G ν γ)ᶜ) := by
    have : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have := hD.euler_formula; have := hT.card_edgeFinset; have := Finset.card_le_card hΛ_sdiff
    have : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    have := Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono hTG); omega
  let col' : V ⊕ ↥((Λ : Set (Sym2 V)) ∩ G.edgeSet) → Fin 2
    | .inl u => col u | .inr e => if ∃ w ∈ e.1, col w = 0 then 1 else 0
  have hinl_inr : ∀ (u : V) (e : ↥((Λ : Set (Sym2 V)) ∩ G.edgeSet)),
      u ∈ e.1 → col' (.inl u) ≠ col' (.inr e) := fun u ⟨e, heΛ, _⟩ hu ↦ by
    have hsame := (Finset.mem_filter.mp heΛ).2
    have hall : ∀ w ∈ e, col w = col u := by
      induction e using Sym2.ind with | _ a b =>
        have hab := hsame a b rfl; intro w hw; rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> first | rfl | exact hab | exact hab.symm
    change col u ≠ (if ∃ w ∈ e, col w = 0 then (1 : Fin 2) else 0); by_cases hu0 : col u = 0
    · simp [show ∃ w ∈ e, col w = 0 from ⟨u, hu, hu0⟩, hu0]
    · simp [show ¬ ∃ w ∈ e, col w = 0 from fun ⟨w, hw, hw0⟩ ↦ hu0 ((hall w hw).symm.trans hw0),
        show col u = 1 by omega]
  have hbip : (subdivideSimpleGraphEdges G (Λ : Set (Sym2 V))).IsBipartite :=
    SimpleGraph.IsBipartiteWith.isBipartite (s := {x | col' x = 0}) (t := {x | col' x = 1})
      ⟨Set.disjoint_left.mpr fun x (h0 : col' x = 0) (h1 : col' x = 1) ↦ by omega, fun x y hadj ↦ by
        have hne : col' x ≠ col' y := by
          rcases x with u | e₁ <;> rcases y with v | e₂
          · obtain ⟨hadjG, hnotΛ⟩ := subdivideSimpleGraphEdges_adj_inl_inl G _ u v |>.mp hadj
            refine fun heq ↦ hnotΛ (Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨SimpleGraph.mem_edgeFinset.mpr hadjG, fun a b hab ↦ ?_⟩))
            change col u = col v at heq; rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first | exact heq | exact heq.symm
          · exact hinl_inr u e₂ (subdivideSimpleGraphEdges_adj_inl_inr G _ u e₂ |>.mp hadj)
          · exact (hinl_inr v e₁ (subdivideSimpleGraphEdges_adj_inr_inl G _ e₁ v |>.mp hadj)).symm
          · exact (subdivideSimpleGraphEdges_adj_inr_inr G _ e₁ e₂ hadj).elim
        change (col' x = 0 ∧ col' y = 1) ∨ (col' x = 1 ∧ col' y = 0); omega⟩
  exact ⟨Λ, fun _ he ↦ SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1, hcard, hbip,
    SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mp hbip⟩
end PlanarSubdivision

/-! ### Section 3: Chordless Directed Cycles and Cycle Upper Bounds -/
section CycleUpperBounds
variable {V : Type*}

/-- The set of directed arcs `(u, v)` traversed by a cyclic vertex list `C : List V`. -/
def cycleArcSet (C : List V) : Set (V × V) := {e : V × V | e ∈ C.zip (C.rotate 1)}
theorem cycleArcSet_def (C : List V) : cycleArcSet C = {e | e ∈ C.zip (C.rotate 1)} := by rfl
@[simp, grind =] theorem mem_cycleArcSet_iff {C : List V} {u v : V} :
    (u, v) ∈ cycleArcSet C ↔ (u, v) ∈ C.zip (C.rotate 1) := by rfl

theorem mem_cycleArcSet_iff_getElem {C : List V} {u v : V} :
    (u, v) ∈ cycleArcSet C ↔ ∃ (i : ℕ) (hi : i < C.length),
      C[i] = u ∧ C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = v := by
  rw [mem_cycleArcSet_iff, List.mem_iff_getElem]; refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, ?_⟩
  · simp only [List.length_zip, List.length_rotate, min_self] at hi; rw [List.getElem_zip] at heq
    obtain ⟨hu, hv⟩ := Prod.mk.injEq _ _ _ _ |>.mp heq; rw [List.getElem_rotate] at hv
    exact ⟨i, hi, hu, hv⟩
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨i, by simp [hi], by rw [List.getElem_zip, List.getElem_rotate]⟩

private lemma cycleArcSet_rotate_one (C : List V) : cycleArcSet (C.rotate 1) = cycleArcSet C := by
  have hzip : (C.rotate 1).zip ((C.rotate 1).rotate 1) = (C.zip (C.rotate 1)).rotate 1 :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp [List.getElem_zip, List.getElem_rotate]
  ext ⟨u, v⟩; change (u, v) ∈ (C.rotate 1).zip ((C.rotate 1).rotate 1) ↔ (u, v) ∈ C.zip (C.rotate 1)
  rw [hzip, List.mem_rotate]

/-- Rotating a vertex list preserves its cyclic arc set. -/
theorem cycleArcSet_rotate (C : List V) (r : ℕ) : cycleArcSet (C.rotate r) = cycleArcSet C := by
  induction r with
  | zero => simp | succ r ih => rw [← List.rotate_rotate, cycleArcSet_rotate_one, ih]

/-- Two cyclically rotated lists determine the same cyclic arc set. -/
theorem cycleArcSet_of_isRotated {C₁ C₂ : List V} (h : C₁ ~r C₂) :
    cycleArcSet C₁ = cycleArcSet C₂ := by obtain ⟨r, rfl⟩ := h; exact (cycleArcSet_rotate C₁ r).symm

/-- Equality of cyclic arc sets coincides with cyclic rotation on nonempty `Nodup` lists. -/
theorem cycleArcSet_eq_iff_isRotated {C₁ C₂ : List V}
    (hne₁ : C₁ ≠ []) (hnd₁ : C₁.Nodup) (hnd₂ : C₂.Nodup) :
    cycleArcSet C₁ = cycleArcSet C₂ ↔ C₁ ~r C₂ := by
  refine ⟨fun heq ↦ ?_, cycleArcSet_of_isRotated⟩; classical
  have hncard : ∀ (L : List V), L.Nodup → (cycleArcSet L).ncard = L.length := fun L hnd ↦ by
    have hmap : (L.zip (L.rotate 1)).map Prod.fst = L := List.ext_getElem (by simp) (by simp)
    have hnd_zip := List.Nodup.of_map Prod.fst (hmap.symm ▸ hnd)
    have hset : cycleArcSet L = ((L.zip (L.rotate 1)).toFinset : Set (V × V)) := by
      ext e; simp [cycleArcSet]
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd_zip]; simp
  have hlen : C₁.length = C₂.length := by rw [← hncard C₁ hnd₁, heq, hncard C₂ hnd₂]
  have hk1 : 0 < C₁.length := List.length_pos_of_ne_nil hne₁
  obtain ⟨r, hr, hr0, -⟩ := mem_cycleArcSet_iff_getElem.mp (heq ▸ mem_cycleArcSet_iff_getElem.mpr
    ⟨0, hk1, rfl, (rfl : _ = C₁[1 % C₁.length]'(Nat.mod_lt _ hk1))⟩)
  let C₂' := C₂.rotate r; have hlen' : C₁.length = C₂'.length := by simp [C₂', hlen]
  have hnd' : C₂'.Nodup := List.nodup_rotate.mpr hnd₂
  have heq' : cycleArcSet C₁ = cycleArcSet C₂' := heq.trans (cycleArcSet_rotate C₂ r).symm
  have hall : ∀ (i : ℕ) (hi : i < C₁.length), C₁[i]'hi = C₂'[i]'(hlen' ▸ hi) := by
    intro i; induction i with
    | zero => intro _; simp [C₂', Nat.mod_eq_of_lt hr, hr0]
    | succ i ih =>
      intro hi1; have hi : i < C₁.length := by omega
      obtain ⟨j, hj, hju, hjv⟩ := mem_cycleArcSet_iff_getElem.mp (heq' ▸
        mem_cycleArcSet_iff_getElem.mpr
          ⟨i, hi, rfl, (rfl : _ = C₁[(i + 1) % C₁.length]'(Nat.mod_lt _ hk1))⟩)
      cases (List.Nodup.getElem_inj_iff hnd').mp (hju.trans (ih hi))
      simpa [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt (hlen' ▸ hi1)] using hjv.symm
  exact List.ext_getElem hlen' (fun i hi _ ↦ hall i hi) ▸ List.IsRotated.forall C₂ r

private lemma isClosedWalk_iff_forall_cycleArcSet {D : Digraph V} {L : List V} :
    (∃ hne : L ≠ [], L.IsChain D.Adj ∧ D.Adj (L.getLast hne) (L.head hne)) ↔
      L ≠ [] ∧ ∀ ⦃u v : V⦄, (u, v) ∈ cycleArcSet L → D.Adj u v := by
  refine ⟨fun ⟨hne, hch, hlast⟩ ↦ ⟨hne, fun u v hmem ↦ ?_⟩, fun ⟨hne, hall⟩ ↦ ?_⟩
  · obtain ⟨i, hi, rfl, rfl⟩ := mem_cycleArcSet_iff_getElem.mp hmem; by_cases hi1 : i + 1 < L.length
    · simpa [Nat.mod_eq_of_lt hi1] using List.isChain_iff_getElem.mp hch i hi1
    · have hgl : L.getLast hne = L[i] := by rw [List.getLast_eq_getElem]; congr 1; omega
      simpa [show (i + 1) % L.length = 0 by rw [show i + 1 = L.length by omega, Nat.mod_self],
        hgl, List.head_eq_getElem hne] using hlast
  · have hk : 0 < L.length := List.length_pos_of_ne_nil hne
    refine ⟨hne, List.isChain_iff_getElem.mpr fun i hi1 ↦
      hall (mem_cycleArcSet_iff_getElem.mpr ⟨i, by omega, rfl, by simp [Nat.mod_eq_of_lt hi1]⟩),
      hall (mem_cycleArcSet_iff_getElem.mpr
        ⟨L.length - 1, by omega, (List.getLast_eq_getElem hne).symm, ?_⟩)⟩
    simpa [Nat.sub_add_cancel hk, Nat.mod_self] using (List.head_eq_getElem hne).symm
private lemma isDirectedCycle_iff_forall_cycleArcSet {D : Digraph V} {C : List V} :
    D.IsDirectedCycle C ↔ C ≠ [] ∧ C.Nodup ∧ ∀ ⦃u v : V⦄, (u, v) ∈ cycleArcSet C → D.Adj u v := by
  rw [Digraph.isDirectedCycle_iff]; exact ⟨fun ⟨hne, hnd, hch, hl⟩ ↦
      ⟨hne, hnd, (isClosedWalk_iff_forall_cycleArcSet.mp ⟨hne, hch, hl⟩).2⟩, fun ⟨hne, hnd, hall⟩ ↦
    let ⟨hne', hch, hl⟩ := isClosedWalk_iff_forall_cycleArcSet.mpr ⟨hne, hall⟩
    ⟨hne', hnd, hch, hl⟩⟩

/-- A directed cycle `C` in `D : Digraph V` is **chordless** (without chords) if every arc of `D`
between two vertices of `C` belongs to `cycleArcSet C`. -/
def IsChordlessDirectedCycle (D : Digraph V) (C : List V) : Prop :=
  D.IsDirectedCycle C ∧ ∀ ⦃u v : V⦄, u ∈ C → v ∈ C → D.Adj u v → (u, v) ∈ cycleArcSet C
theorem isChordlessDirectedCycle_def (D : Digraph V) (C : List V) : IsChordlessDirectedCycle D C =
    (D.IsDirectedCycle C ∧ ∀ ⦃u v : V⦄, u ∈ C → v ∈ C → D.Adj u v → (u, v) ∈ cycleArcSet C) := by
  rfl
@[simp, grind =] theorem isChordlessDirectedCycle_iff {D : Digraph V} {C : List V} :
    IsChordlessDirectedCycle D C ↔
      D.IsDirectedCycle C ∧ ∀ ⦃u v : V⦄, u ∈ C → v ∈ C → D.Adj u v → (u, v) ∈ cycleArcSet C := by
  rfl
theorem IsChordlessDirectedCycle.of_isRotated {D : Digraph V} {C₁ C₂ : List V}
    (hC : IsChordlessDirectedCycle D C₁) (hrot : C₁ ~r C₂) : IsChordlessDirectedCycle D C₂ := by
  obtain ⟨hdc, hch⟩ := isChordlessDirectedCycle_iff.mp hC
  refine isChordlessDirectedCycle_iff.mpr ⟨hdc.of_isRotated hrot, fun u v hu hv hadj ↦ ?_⟩
  rw [← cycleArcSet_of_isRotated hrot]; exact hch (hrot.mem_iff.mpr hu) (hrot.mem_iff.mpr hv) hadj
/-- The total number of directed cycles in `D` (counted up to cyclic rotation). -/
noncomputable def directedCycleCount (D : Digraph V) : ℕ :=
  {A : Set (V × V) | ∃ C : List V, D.IsDirectedCycle C ∧ cycleArcSet C = A}.ncard
theorem directedCycleCount_def (D : Digraph V) : directedCycleCount D =
    {A : Set (V × V) | ∃ C : List V, D.IsDirectedCycle C ∧ cycleArcSet C = A}.ncard := by rfl
/-- The number $\mathrm{cic}(D)$ of chordless directed cycles in `D` (up to cyclic rotation). -/
noncomputable def chordlessDirectedCycleCount (D : Digraph V) : ℕ :=
  {A : Set (V × V) | ∃ C : List V, IsChordlessDirectedCycle D C ∧ cycleArcSet C = A}.ncard
theorem chordlessDirectedCycleCount_def (D : Digraph V) : chordlessDirectedCycleCount D =
    {A | ∃ C : List V, IsChordlessDirectedCycle D C ∧ cycleArcSet C = A}.ncard := by rfl
/-- Every chordless directed cycle is a directed cycle, so $\mathrm{cic}(D) \le \mathfrak{c}(D)$. -/
theorem chordlessDirectedCycleCount_le_directedCycleCount [Finite V] (D : Digraph V) :
    chordlessDirectedCycleCount D ≤ directedCycleCount D :=
  Set.ncard_le_ncard (fun _ ⟨C, hC, hA⟩ ↦ ⟨C, hC.1, hA⟩) (Set.toFinite _)
/-- Whenever every directed cycle of `D` is chordless, $\mathrm{cic}(D) = \mathfrak{c}(D)$. -/
theorem chordlessDirectedCycleCount_eq_of_forall {D : Digraph V}
    (h : ∀ C : List V, D.IsDirectedCycle C → IsChordlessDirectedCycle D C) :
    chordlessDirectedCycleCount D = directedCycleCount D := by
  rw [chordlessDirectedCycleCount_def, directedCycleCount_def]; congr 1; ext A
  exact ⟨fun ⟨C, hC, hA⟩ ↦ ⟨C, hC.1, hA⟩, fun ⟨C, hC, hA⟩ ↦ ⟨C, h C hC, hA⟩⟩
private lemma cycleArcSet_map {W : Type*} (f : V → W) (C : List V) :
    cycleArcSet (C.map f) = Prod.map f f '' cycleArcSet C := by
  ext ⟨x, y⟩; simp only [mem_cycleArcSet_iff_getElem, List.length_map, List.getElem_map,
    Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  exact ⟨fun ⟨i, hi, hx, hy⟩ ↦ ⟨_, _, ⟨i, hi, rfl, rfl⟩, hx, hy⟩,
    fun ⟨_, _, ⟨i, hi, rfl, rfl⟩, hx, hy⟩ ↦ ⟨i, hi, hx, hy⟩⟩
private lemma prodMap_image_injective {A B : Type*} {f : A → B} (hf : Function.Injective f) :
    Function.Injective (Set.image (Prod.map f f)) :=
  Set.image_injective.mpr fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
private lemma isDirectedCycle_map_iso {W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) {C : List V} (hC : D₁.IsDirectedCycle C) : D₂.IsDirectedCycle (C.map φ) := by
  obtain ⟨hne, hnd, hall⟩ := isDirectedCycle_iff_forall_cycleArcSet.mp hC
  refine isDirectedCycle_iff_forall_cycleArcSet.mpr ⟨by simp [hne], hnd.map φ.injective,
    fun _ _ hmem ↦ ?_⟩
  rw [cycleArcSet_map] at hmem; obtain ⟨⟨u, v⟩, huv, heq⟩ := hmem
  rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩; exact φ.map_rel_iff.mpr (hall huv)
private lemma ncard_cycleArcSet_le_of_map {W : Type*} [Finite W] {f : V → W}
    (hf : Injective f) {P₁ : List V → Prop} {P₂ : List W → Prop} (hP : ∀ C, P₁ C → P₂ (C.map f)) :
    {A | ∃ C, P₁ C ∧ cycleArcSet C = A}.ncard ≤ {A | ∃ C, P₂ C ∧ cycleArcSet C = A}.ncard := by
  rw [← Set.ncard_image_of_injective _ (prodMap_image_injective hf)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _); rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
  exact ⟨C.map f, hP C hC, cycleArcSet_map f C⟩
private lemma cycleCount_le_of_iso {W : Type*} [Finite W]
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    directedCycleCount D₁ ≤ directedCycleCount D₂ ∧
      chordlessDirectedCycleCount D₁ ≤ chordlessDirectedCycleCount D₂ :=
  ⟨ncard_cycleArcSet_le_of_map φ.injective fun _ ↦ isDirectedCycle_map_iso φ,
   ncard_cycleArcSet_le_of_map φ.injective fun _ hC ↦
     let ⟨hdc, hch⟩ := isChordlessDirectedCycle_iff.mp hC
     isChordlessDirectedCycle_iff.mpr ⟨isDirectedCycle_map_iso φ hdc, fun _ _ hu hv hadj ↦ by
       obtain ⟨u, huC, rfl⟩ := List.mem_map.mp hu; obtain ⟨v, hvC, rfl⟩ := List.mem_map.mp hv
       rw [cycleArcSet_map]; exact ⟨(u, v), hch huC hvC (φ.map_rel_iff.mp hadj), rfl⟩⟩⟩

/-- Digraph isomorphisms preserve `directedCycleCount` and `chordlessDirectedCycleCount`. -/
theorem cycleCount_congr {W : Type*} [Finite V] [Finite W]
    {D₁ : Digraph V} {D₂ : Digraph W} (e : D₁.Iso D₂) :
    directedCycleCount D₁ = directedCycleCount D₂ ∧
      chordlessDirectedCycleCount D₁ = chordlessDirectedCycleCount D₂ :=
  ⟨le_antisymm (cycleCount_le_of_iso e).1 (cycleCount_le_of_iso e.symm).1,
   le_antisymm (cycleCount_le_of_iso e).2 (cycleCount_le_of_iso e.symm).2⟩

/-- Every non-acyclic digraph contains a chordless directed cycle (minimum-length closed walk). -/
theorem exists_isChordlessDirectedCycle_of_not_isAcyclic {D : Digraph V} (h : ¬ D.IsAcyclic) :
    ∃ C : List V, IsChordlessDirectedCycle D C := by
  let IsCW : List V → Prop := fun L ↦
    ∃ hne : L ≠ [], L.IsChain D.Adj ∧ D.Adj (L.getLast hne) (L.head hne)
  have hne_set : {k : ℕ | ∃ L : List V, IsCW L ∧ L.length = k}.Nonempty := by
    rw [Digraph.isAcyclic_iff, not_forall] at h; obtain ⟨v, hvv⟩ := h
    have hchain : ∀ {a b : V}, ReflTransGen D.Adj a b →
        ∃ P : List V, ∃ hP : P ≠ [], P.head hP = a ∧ P.getLast hP = b ∧ P.IsChain D.Adj := by
      intro a b hrt; induction hrt using ReflTransGen.head_induction_on with
      | refl => exact ⟨[b], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton b⟩
      | @head x y hxy _ ih =>
        obtain ⟨P, hP, hhd, hgl, hch⟩ := ih
        exact ⟨x :: P, List.cons_ne_nil _ _, rfl, by rw [List.getLast_cons hP, hgl],
          List.isChain_cons.mpr ⟨fun z hz ↦ by
            rw [List.head?_eq_some_head hP] at hz; exact (Option.some.inj hz ▸ hhd) ▸ hxy, hch⟩⟩
    rcases TransGen.head'_iff.mp (of_not_not hvv) with ⟨w, hvw, hwv⟩
    obtain ⟨P, hP, hhead, hlast, hch⟩ := hchain hwv
    exact ⟨P.length, P, ⟨hP, hch, by simpa [hhead, hlast] using hvw⟩, rfl⟩
  obtain ⟨C, hCW, hmin_eq⟩ := Nat.sInf_mem hne_set
  have hmin : ∀ L : List V, IsCW L → C.length ≤ L.length :=
    fun L hL ↦ hmin_eq ▸ Nat.sInf_le ⟨L, hL, rfl⟩
  have hCW_rot : ∀ {L : List V}, IsCW L → ∀ r : ℕ, IsCW (L.rotate r) := fun hL r ↦
    let ⟨hne, hall⟩ := isClosedWalk_iff_forall_cycleArcSet.mp hL
    isClosedWalk_iff_forall_cycleArcSet.mpr ⟨by simp [hne], by rw [cycleArcSet_rotate]; exact hall⟩
  obtain ⟨hne, hch, hlast⟩ := hCW
  have hshort : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      i < j → C[i] = C[j] → False := fun {i j} hi hj hlt hij ↦ by
    obtain ⟨_, hch', -⟩ := hCW_rot ⟨hne, hch, hlast⟩ i
    let d := j - i; have hd_lt : d < (C.rotate i).length := by simp [d]; omega
    have h0d : (C.rotate i)[0]'(by omega) = (C.rotate i)[d]'hd_lt := by
      simp only [List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hi]
      have hid : (d + i) % C.length = j := by rw [show d + i = j by omega, Nat.mod_eq_of_lt hj]
      simp [hid, hij]
    let T := (C.rotate i).take d; have hT_len : T.length = d := List.length_take_of_le (by omega)
    have hT_ne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hT_last : D.Adj (T.getLast hT_ne) (T.head hT_ne) := by
      rw [show T.getLast hT_ne = (C.rotate i)[d - 1]'(by omega) by
          rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; omega,
        show T.head hT_ne = (C.rotate i)[0]'(by omega) by
          rw [List.head_eq_getElem, List.getElem_take], h0d]
      simpa [show d - 1 + 1 = d by omega] using List.isChain_iff_getElem.mp hch' (d - 1) (by omega)
    have := hmin T ⟨hT_ne, hch'.take d, hT_last⟩; omega
  have hnd : C.Nodup := List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦
    Fin.ext (le_antisymm (not_lt.mp fun h ↦ hshort hj hi h hij.symm)
      (not_lt.mp fun h ↦ hshort hi hj h hij))
  refine ⟨C, isChordlessDirectedCycle_iff.mpr
    ⟨Digraph.isDirectedCycle_iff.mpr ⟨hne, hnd, hch, hlast⟩, fun u v hu hv hadj ↦ ?_⟩⟩
  by_cases huv_eq : u = v
  · subst huv_eq; have hk : C.length = 1 := by
      have := hmin [u] ⟨List.cons_ne_nil _ _, List.isChain_singleton u, hadj⟩
      have := List.length_pos_of_ne_nil hne; simp at *; omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hk; subst ha
    cases (by simpa using hu : u = a); simp [cycleArcSet]
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨hne', hch', hlast'⟩ := hCW_rot ⟨hne, hch, hlast⟩ i
    have hlen_rot : (C.rotate i).length = C.length := List.length_rotate C i
    have hu0 : (C.rotate i)[0]'(by omega) = C[i] := by simp [Nat.mod_eq_of_lt hi]
    obtain ⟨idx, hidx, hv_eq⟩ := List.mem_iff_getElem.mp (List.mem_rotate.mpr hv : v ∈ C.rotate i)
    rw [← hv_eq] at huv_eq hadj ⊢
    have hidx_ne0 : idx ≠ 0 := fun h0 ↦ by subst h0; exact huv_eq hu0.symm
    by_cases hidx1 : idx = 1
    · subst hidx1; rw [← cycleArcSet_rotate C i, mem_cycleArcSet_iff_getElem]
      exact ⟨0, by omega, hu0, by congr 1; exact Nat.mod_eq_of_lt hidx⟩
    · exfalso; let Sfx := (C.rotate i).drop idx
      have hSfx_len : Sfx.length = C.length - idx := by rw [List.length_drop, hlen_rot]
      have hSfx_ne : Sfx ≠ [] := List.ne_nil_of_length_pos (by omega)
      let C'' := C[i] :: Sfx; have hC''_ne : C'' ≠ [] := List.cons_ne_nil _ _
      have hC''_ch : C''.IsChain D.Adj := List.isChain_cons.mpr ⟨fun y hy ↦ by
        rw [List.head?_eq_some_head hSfx_ne, Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ (show Sfx.head hSfx_ne = (C.rotate i)[idx] by
          rw [List.head_eq_getElem, List.getElem_drop]; simp) ▸ hadj, hch'.drop idx⟩
      have hC''_last : D.Adj (C''.getLast hC''_ne) (C''.head hC''_ne) := by
        rw [show C''.getLast hC''_ne = (C.rotate i).getLast hne' by
            rw [List.getLast_cons hSfx_ne, List.getLast_drop hSfx_ne],
          show C''.head hC''_ne = (C.rotate i).head hne' by
            rw [List.head_eq_getElem hne', hu0]; rfl]; exact hlast'
      have : C''.length = C.length - idx + 1 := by simp [C'', hSfx_len]
      have := hmin C'' ⟨hC''_ne, hC''_ch, hC''_last⟩; omega

/-- For every finite digraph `D`, $0 \le \kappa(D) \le \mathrm{cic}(D)$. -/
theorem kernelSubdivisionNumber_le_chordlessDirectedCycleCount [Finite V] (D : Digraph V) :
    0 ≤ kernelSubdivisionNumber D ∧ kernelSubdivisionNumber D ≤ chordlessDirectedCycleCount D := by
  refine ⟨Nat.zero_le _, ?_⟩
  suffices ∀ (n : ℕ) (W : Type _) [Fintype W], Fintype.card W ≤ n → ∀ G : Digraph W,
      ∃ U : Finset W, (G.induce (U : Set W)ᶜ).IsAcyclic ∧ U.card ≤ chordlessDirectedCycleCount G by
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨U, hacyc, hcard⟩ := this (Fintype.card V) V le_rfl D
    exact (kernelSubdivisionNumber_le_card_of_isAcyclic_compl hacyc).trans hcard
  intro n; induction n with
  | zero =>
    intro W _ hcard _; have : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard)
    exact ⟨∅, Digraph.isAcyclic_of_isEmpty _, by simp⟩
  | succ n ih =>
    intro W _ hcard G; classical
    by_cases hacyc : G.IsAcyclic
    · exact ⟨∅, hacyc.induce _, by simp⟩
    · obtain ⟨C, hC⟩ := exists_isChordlessDirectedCycle_of_not_isAcyclic hacyc
      obtain ⟨hdc, _⟩ := isChordlessDirectedCycle_iff.mp hC
      let v : W := C.head hdc.ne_nil; let S : Set W := {v}ᶜ
      have hcardS : Fintype.card ↥S ≤ n := by
        have : Fintype.card ↥S < Fintype.card W := by
          rw [Fintype.card_subtype]; exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
            (Finset.filter_subset _ _)).mpr ⟨v, Finset.mem_univ v, by simp [S]⟩)
        omega
      obtain ⟨U', hacyc', hcard'⟩ := ih ↥S hcardS (G.induce S)
      let U : Finset W := insert v (U'.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hacycU : (G.induce (U : Set W)ᶜ).IsAcyclic :=
        Digraph.Hom.isAcyclic_of_codomain
          { toFun := fun x ↦
              ⟨⟨x.1, fun hxv ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl hxv)))⟩,
               fun hxU' ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_insert.mpr
                 (Or.inr (Finset.mem_map.mpr ⟨_, hxU', rfl⟩))))⟩
            map_rel' := fun {x y} hadj ↦ by
              have hxy : G.Adj x.1 y.1 := Digraph.induce_adj.mp hadj
              exact Digraph.induce_adj.mpr (Digraph.induce_adj.mpr hxy) } hacyc'
      have hcount : chordlessDirectedCycleCount (G.induce S) + 1 ≤
          chordlessDirectedCycleCount G := by
        let f : Set (↥S × ↥S) → Set (W × W) := Set.image (Prod.map Subtype.val Subtype.val)
        let cycS :=
          {A | ∃ C' : List ↥S, IsChordlessDirectedCycle (G.induce S) C' ∧ cycleArcSet C' = A}
        have hsub : insert (cycleArcSet C) (f '' cycS) ⊆
            {B | ∃ C'' : List W, IsChordlessDirectedCycle G C'' ∧ cycleArcSet C'' = B} := by
          rintro B (rfl | ⟨A, ⟨C', hC', rfl⟩, rfl⟩)
          · exact ⟨C, hC, rfl⟩
          · obtain ⟨hdc', hch'⟩ := isChordlessDirectedCycle_iff.mp hC'
            refine ⟨C'.map Subtype.val, isChordlessDirectedCycle_iff.mpr
              ⟨hdc'.map_subtypeVal, fun a b ha hb hadj ↦ ?_⟩, cycleArcSet_map Subtype.val C'⟩
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha; obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
            rw [cycleArcSet_map]; exact ⟨(a', b'), hch' ha' hb' (Digraph.induce_adj.mpr hadj), rfl⟩
        have hnotMem : cycleArcSet C ∉ f '' cycS := by
          rintro ⟨A, ⟨C', _, rfl⟩, heq⟩
          obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp (List.head_mem hdc.ne_nil : v ∈ C)
          have hmemC : (v, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∈ cycleArcSet C :=
            mem_cycleArcSet_iff_getElem.mpr ⟨i, hi, hvi, rfl⟩
          rw [← heq] at hmemC; obtain ⟨⟨a', _⟩, _, huv⟩ := hmemC; exact a'.2 (congrArg Prod.fst huv)
        rw [chordlessDirectedCycleCount_def, chordlessDirectedCycleCount_def,
          ← Set.ncard_image_of_injective cycS (prodMap_image_injective Subtype.val_injective),
          ← Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      have hU_le : U.card ≤ U'.card + 1 := by
        simpa using Finset.card_insert_le v (U'.map ⟨Subtype.val, Subtype.val_injective⟩)
      exact ⟨U, hacycU, by omega⟩

/-- For every finite digraph `D`, $\kappa(D)$ is at most the total number of directed cycles. -/
theorem kernelSubdivisionNumber_le_directedCycleCount [Finite V] (D : Digraph V) :
    kernelSubdivisionNumber D ≤ directedCycleCount D :=
  (kernelSubdivisionNumber_le_chordlessDirectedCycleCount D).2.trans
    (chordlessDirectedCycleCount_le_directedCycleCount D)

/-- The 8-vertex oriented digraph illustrating the cycle-graph construction in Section 1. -/
def example1_1Digraph : Digraph (Fin 8) :=
  Digraph.ofArcSet (({(0, 1), (3, 0), (5, 3), (2, 3), (7, 2), (3, 7), (1, 2), (2, 6),
    (7, 6), (5, 0), (0, 4), (4, 1), (1, 6), (6, 4), (5, 4), (7, 5)} :
      Finset (Fin 8 × Fin 8)) : Set (Fin 8 × Fin 8))

/-- Sanity check on `example1_1Digraph`: it is loopless and satisfies the chordless-cycle bound. -/
theorem kernelSubdivisionNumber_example1_1Digraph_le : example1_1Digraph.IsLoopless ∧
    kernelSubdivisionNumber example1_1Digraph ≤ chordlessDirectedCycleCount example1_1Digraph := by
  refine ⟨fun v hv ↦ ?_, (kernelSubdivisionNumber_le_chordlessDirectedCycleCount _).2⟩
  rw [example1_1Digraph, Digraph.ofArcSet_adj, Finset.mem_coe] at hv; revert v hv; decide
end CycleUpperBounds

/-! ### Section 4: Terminal Strongly Connected Component Lower Bound -/
section TerminalSCCLowerBound

/-- **Superadditivity of $\kappa(G)$ over terminal strongly connected components**: for `𝒯` a
finite set of sink SCCs of `G`, $\sum_{C \in \mathcal{T}} \kappa(G[C]) \le \kappa(G)$. -/
theorem sum_kernelSubdivisionNumber_le_of_isSink {V : Type*} [Finite V] (G : Digraph V)
    (𝒯 : Finset G.SCC) (h𝒯 : ∀ C ∈ 𝒯, C.IsSink) :
    ∑ C ∈ 𝒯, kernelSubdivisionNumber (G.induce C.carrier) ≤ kernelSubdivisionNumber G := by
  let _ : Fintype V := Fintype.ofFinite V; classical
  obtain ⟨S, hsink, hcost⟩ := exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber G
  let AG : Finset (V × V) := Finset.univ.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2
  let UG : Finset V := Finset.univ.filter fun u ↦ u ∉ G.closedInNeighborSet S
  let Asub (C : G.SCC) := Finset.univ.filter fun e : V × V ↦
    e.1 ∈ C.carrier ∧ e.2 ∈ C.carrier ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2
  let Usub (C : G.SCC) := Finset.univ.filter fun u : V ↦ u ∈ C.carrier ∧ u ∉ G.closedInNeighborSet S
  have hle_each : ∀ C ∈ 𝒯,
      kernelSubdivisionNumber (G.induce C.carrier) ≤ (Asub C).card + (Usub C).card := fun C hCm ↦ by
    have hCsink := h𝒯 C hCm; let SC : Set ↥C.carrier := Subtype.val ⁻¹' S
    have hsinkC : {v | (G.induce C.carrier).IsSink v} ⊆ SC := fun x hx ↦
      hsink (G.isSink_iff.mpr fun w hxw ↦
        ((G.induce C.carrier).isSink_iff.mp hx) ⟨w, hCsink.mem_carrier_of_adj x.2 hxw⟩
          (Digraph.induce_adj.mpr hxw))
    have hA_le : {e : ↥C.carrier × ↥C.carrier |
        e.1 ∈ SC ∧ e.2 ∈ SC ∧ (G.induce C.carrier).Adj e.1 e.2}.ncard ≤ (Asub C).card := by
      rw [← Set.ncard_coe_finset (Asub C), ← Set.ncard_image_of_injective _
        (fun ⟨_, _⟩ ⟨_, _⟩ h ↦
          Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)) :
            Injective (Prod.map (Subtype.val : ↥C.carrier → V) Subtype.val))]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _); rintro _ ⟨⟨x, y⟩, ⟨hxS, hyS, hxy⟩, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x.2, y.2, hxS, hyS, Digraph.induce_adj.mp hxy⟩)
    have hU_le : ((G.induce C.carrier).closedInNeighborSet SC)ᶜ.ncard ≤ (Usub C).card := by
      rw [← Set.ncard_coe_finset (Usub C), ← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _); rintro _ ⟨x, hx, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, fun hm ↦ hx ?_⟩)
      rcases G.mem_closedInNeighborSet_iff.mp hm with hxS | ⟨s, hsS, hxs⟩
      · exact (G.induce C.carrier).mem_closedInNeighborSet_iff.mpr (Or.inl hxS)
      · exact (G.induce C.carrier).mem_closedInNeighborSet_iff.mpr (Or.inr
          ⟨⟨s, hCsink.mem_carrier_of_adj x.2 hxs⟩, hsS, Digraph.induce_adj.mpr hxs⟩)
    exact (kernelSubdivisionNumber_le_cost hsinkC).trans
      (by rw [kernelSubdivisionCost_def]; exact Nat.add_le_add hA_le hU_le)
  have hdisj : ∀ ⦃C₁ C₂ : G.SCC⦄, C₁ ≠ C₂ → ∀ ⦃v : V⦄, v ∈ C₁.carrier → v ∉ C₂.carrier :=
    fun _ _ hne _ h1 h2 ↦ Set.disjoint_left.mp (Digraph.SCC.disjoint_carrier_of_ne hne) h1 h2
  have hA_sum : ∑ C ∈ 𝒯, (Asub C).card ≤ AG.card := by
    rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hdisj hne (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
    refine Finset.card_le_card fun e he ↦ ?_; obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
    obtain ⟨_, _, _, he1, he2, hadj⟩ := Finset.mem_filter.mp heC
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, he1, he2, hadj⟩
  have hU_sum : ∑ C ∈ 𝒯, (Usub C).card ≤ UG.card := by
    rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hdisj hne (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
    refine Finset.card_le_card fun u hu ↦ ?_; obtain ⟨C, _, huC⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp huC).2.2⟩
  have hAG : AG.card = {e : V × V | e.1 ∈ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2}.ncard := by
    rw [← Set.ncard_coe_finset AG]; congr 1; ext ⟨u, v⟩; simp [AG]
  have hUG : UG.card = (G.closedInNeighborSet S)ᶜ.ncard := by
    rw [← Set.ncard_coe_finset UG]; congr 1; ext u; simp [UG]
  have hsum := Finset.sum_le_sum hle_each; rw [Finset.sum_add_distrib] at hsum
  exact (hsum.trans (Nat.add_le_add hA_sum hU_sum)).trans_eq
    (by rw [← hcost, kernelSubdivisionCost_def, hAG, hUG])
end TerminalSCCLowerBound

/-! ### Section 5: Directed Cycle Counts and the Digraph Family $R_n$ -/
section DigraphR

/-- Strong connectivity and cycle counts of `Digraph.directedCycle m`. -/
theorem cycleCount_and_strong_directedCycle (m : ℕ) :
    (Digraph.directedCycle m).IsStronglyConnected ∧
      directedCycleCount (Digraph.directedCycle m) = (if m = 0 then 0 else 1) ∧
      chordlessDirectedCycleCount (Digraph.directedCycle m) = (if m = 0 then 0 else 1) := by
  split_ifs with hm0
  · subst hm0
    have h1 : {A | ∃ C, (Digraph.directedCycle 0).IsDirectedCycle C ∧ cycleArcSet C = A} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨C, hC, _⟩ ↦ Fin.elim0 (C.head hC.ne_nil)
    have h2 : {A | ∃ C, IsChordlessDirectedCycle (Digraph.directedCycle 0) C ∧ cycleArcSet C = A} =
        ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨C, hC, _⟩ ↦ Fin.elim0 (C.head hC.1.ne_nil)
    exact ⟨fun u _ ↦ Fin.elim0 u, by rw [directedCycleCount_def, h1, Set.ncard_empty],
      by rw [chordlessDirectedCycleCount_def, h2, Set.ncard_empty]⟩
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hshift : ∀ (u v : Fin m),
        (⟨(u.val + (v.val + m - u.val)) % m, Nat.mod_lt _ hm⟩ : Fin m) = v := fun u v ↦
      Fin.ext (by dsimp; rw [show u.val + (v.val + m - u.val) = v.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt])
    have hreach : ∀ (u : Fin m) (d : ℕ),
        ReflTransGen (Digraph.directedCycle m).Adj u ⟨(u.val + d) % m, Nat.mod_lt _ hm⟩ := by
      intro u d; induction d with
      | zero => rw [show (⟨(u.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = u from
          Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])]
      | succ d ih => exact ih.tail (by
          rw [Digraph.directedCycle_adj]; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc])
    let L := List.finRange m
    have hL_arc : cycleArcSet L = (Digraph.directedCycle m).arcSet := by
      ext ⟨u, v⟩
      rw [mem_cycleArcSet_iff_getElem, Digraph.mem_arcSet_iff, Digraph.directedCycle_adj]
      exact ⟨fun ⟨i, _, hi, hv⟩ ↦ by subst hi hv; simp [L],
        fun hadj ↦ ⟨u.val, by simp [L, u.isLt], Fin.ext (by simp [L]), Fin.ext (by simp [L, hadj])⟩⟩
    have hL_dc : (Digraph.directedCycle m).IsDirectedCycle L :=
      isDirectedCycle_iff_forall_cycleArcSet.mpr ⟨List.ne_nil_of_length_pos (by simp [L]; omega),
        List.nodup_finRange m, fun _ _ huv ↦ by rw [hL_arc] at huv; exact huv⟩
    have huniq : ∀ C : List (Fin m), (Digraph.directedCycle m).IsDirectedCycle C →
        cycleArcSet C = (Digraph.directedCycle m).arcSet := fun C hC ↦ by
      obtain ⟨hne, _, hall⟩ := isDirectedCycle_iff_forall_cycleArcSet.mp hC
      refine Set.Subset.antisymm (fun ⟨_, _⟩ h ↦ hall h) ?_
      have hstep : ∀ u ∈ C, (⟨(u.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ C ∧
          (u, ⟨(u.val + 1) % m, Nat.mod_lt _ hm⟩) ∈ cycleArcSet C := fun u hu ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        let nxt := C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))
        have hmem := mem_cycleArcSet_iff_getElem.mpr ⟨i, hi, rfl, (rfl : _ = nxt)⟩
        have hnxt : nxt = ⟨(C[i].val + 1) % m, Nat.mod_lt _ hm⟩ :=
          Fin.ext (Digraph.directedCycle_adj _ _ |>.mp (hall hmem)).symm
        exact ⟨hnxt ▸ List.getElem_mem _, hnxt ▸ hmem⟩
      let u₀ := C[0]'(List.length_pos_of_ne_nil hne)
      have hallC : ∀ d : ℕ, (⟨(u₀.val + d) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ C := fun d ↦ by
        induction d with
        | zero => rw [show (⟨(u₀.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = u₀ from
            Fin.ext (by simp [Nat.mod_eq_of_lt u₀.isLt])]; exact List.getElem_mem _
        | succ d ih => exact (Fin.ext (by dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]) :
            (⟨((u₀.val + d) % m + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
              ⟨(u₀.val + (d + 1)) % m, Nat.mod_lt _ hm⟩) ▸ (hstep _ ih).1
      rintro ⟨u, v⟩ hadj; rw [Digraph.mem_arcSet_iff, Digraph.directedCycle_adj] at hadj
      exact (Fin.ext hadj.symm : v = ⟨(u.val + 1) % m, Nat.mod_lt _ hm⟩) ▸
        (hstep u (hshift u₀ u ▸ hallC (u.val + m - u₀.val))).2
    have hset1 : {A | ∃ C, (Digraph.directedCycle m).IsDirectedCycle C ∧ cycleArcSet C = A} =
        {(Digraph.directedCycle m).arcSet} := Set.ext fun A ↦
      ⟨fun ⟨C, hC, hA⟩ ↦ hA.symm.trans (huniq C hC), fun hA ↦ ⟨L, hL_dc, hL_arc.trans hA.symm⟩⟩
    have hd1 : directedCycleCount (Digraph.directedCycle m) = 1 := by
      rw [directedCycleCount_def, hset1, Set.ncard_singleton]
    have hall_ch : ∀ C, (Digraph.directedCycle m).IsDirectedCycle C →
        IsChordlessDirectedCycle (Digraph.directedCycle m) C := fun C hC ↦
      isChordlessDirectedCycle_iff.mpr ⟨hC, fun _ _ _ _ hadj ↦ by rw [huniq C hC]; exact hadj⟩
    exact ⟨fun u v ↦ hshift u v ▸ hreach u (v.val + m - u.val), hd1,
      (chordlessDirectedCycleCount_eq_of_forall hall_ch).trans hd1⟩
/-- The digraph $R_n$ on `Bool ⊕ Fin n` (`.inl false = x`, `.inl true = y`, `.inr i = z_i`) with
arcs $(y, x)$, $(x, z_i)$, and $(z_i, y)$. -/
def digraphR (n : ℕ) : Digraph (Bool ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl true, .inl false | .inl false, .inr _ | .inr _, .inl true => True | _, _ => False
theorem digraphR_def (n : ℕ) : (digraphR n).Adj = fun u v ↦ match u, v with
    | .inl true, .inl false | .inl false, .inr _ | .inr _, .inl true => True
    | _, _ => False := by rfl
/-- `digraphR n` is loopless for every `n`, and strongly connected for `1 ≤ n`. -/
theorem isLoopless_and_strong_digraphR (n : ℕ) :
    (digraphR n).IsLoopless ∧ (1 ≤ n → (digraphR n).IsStronglyConnected) := by
  refine ⟨by rintro (⟨_ | _⟩ | _) h <;> exact h, fun hn u v ↦ ?_⟩
  have h_to_y : ∀ w : Bool ⊕ Fin n, ReflTransGen (digraphR n).Adj w (.inl true) := by
    rintro (⟨_ | _⟩ | i)
    · exact (ReflTransGen.single
        (show (digraphR n).Adj (.inl false) (.inr ⟨0, hn⟩) from trivial)).tail trivial
    · exact .refl
    · exact .single (show (digraphR n).Adj (.inr i) (.inl true) from trivial)
  have h_from_y : ∀ w : Bool ⊕ Fin n, ReflTransGen (digraphR n).Adj (.inl true) w := by
    rintro (⟨_ | _⟩ | i)
    · exact .single (show (digraphR n).Adj (.inl true) (.inl false) from trivial)
    · exact .refl
    · exact (ReflTransGen.single
        (show (digraphR n).Adj (.inl true) (.inl false) from trivial)).tail trivial
  exact (h_to_y u).trans (h_from_y v)
/-- Every directed cycle of `digraphR n` has length `3` and is chordless, and both
`directedCycleCount (digraphR n)` and `chordlessDirectedCycleCount (digraphR n)` equal `n`. -/
theorem cycleCount_digraphR (n : ℕ) :
    (∀ C : List (Bool ⊕ Fin n), (digraphR n).IsDirectedCycle C →
      C.length = 3 ∧ IsChordlessDirectedCycle (digraphR n) C) ∧
      directedCycleCount (digraphR n) = n ∧ chordlessDirectedCycleCount (digraphR n) = n := by
  let rCyc : Fin n → List (Bool ⊕ Fin n) := fun i ↦ [.inl false, .inr i, .inl true]
  have hrCyc_ch : ∀ i : Fin n, IsChordlessDirectedCycle (digraphR n) (rCyc i) := fun i ↦ by
    refine isChordlessDirectedCycle_iff.mpr ⟨Digraph.isDirectedCycle_iff.mpr
      ⟨List.cons_ne_nil _ _, by simp [rCyc], by simp [rCyc, digraphR], trivial⟩,
      fun u v hu hv h ↦ ?_⟩
    simp only [rCyc, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp [digraphR, rCyc, cycleArcSet] at h ⊢
  have hout_true : ∀ w, (digraphR n).Adj (.inl true) w → w = .inl false := by
    rintro (⟨_ | _⟩ | _) h <;> first | rfl | exact h.elim
  have hout_inr : ∀ (i : Fin n) w, (digraphR n).Adj (.inr i) w → w = .inl true := by
    rintro _ (⟨_ | _⟩ | _) h <;> first | rfl | exact h.elim
  have hstep_of : ∀ {L : List (Bool ⊕ Fin n)} (hL : (digraphR n).IsDirectedCycle L) (t : ℕ),
      (digraphR n).Adj (L[t % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL.ne_nil)))
        (L[(t + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hL.ne_nil))) :=
    fun {L} hL t ↦ (isDirectedCycle_iff_forall_cycleArcSet.mp hL).2.2
      (mem_cycleArcSet_iff_getElem.mpr ⟨t % L.length,
        Nat.mod_lt _ (List.length_pos_of_ne_nil hL.ne_nil), rfl, by congr 1; rw [Nat.mod_add_mod]⟩)
  have hchar : ∀ C : List (Bool ⊕ Fin n), (digraphR n).IsDirectedCycle C →
      C.length = 3 ∧ ∃ i : Fin n, rCyc i ~r C := fun C hC ↦ by
    have hk : 0 < C.length := List.length_pos_of_ne_nil hC.ne_nil
    have hx_mem : Sum.inl false ∈ C := by
      have h01 := hstep_of hC 0; have h12 := hstep_of hC 1
      rcases h0 : C[0 % C.length]'(Nat.mod_lt _ hk) with (⟨_ | _⟩ | j)
      · exact h0 ▸ List.getElem_mem _
      · rw [h0] at h01; exact hout_true _ h01 ▸ List.getElem_mem _
      · rw [h0] at h01; rw [hout_inr j _ h01] at h12; exact hout_true _ h12 ▸ List.getElem_mem _
    obtain ⟨r, hr, hrx⟩ := List.mem_iff_getElem.mp hx_mem
    let C' := C.rotate r; have hC' : (digraphR n).IsDirectedCycle C' := hC.rotate r
    have hnd' := (isDirectedCycle_iff_forall_cycleArcSet.mp hC').2.1
    have hlen' : C'.length = C.length := List.length_rotate C r
    have hk' : 0 < C'.length := hlen' ▸ hk
    have hc0 : C'[0]'hk' = .inl false := by simp [C', Nat.mod_eq_of_lt hr, hrx]
    have hk2 := hC'.two_le_length_of_isLoopless (isLoopless_and_strong_digraphR n).1
    have hadj01 : (digraphR n).Adj (.inl false) (C'[1]'(by omega)) := by
      simpa [hc0, Nat.mod_eq_of_lt hk2] using hstep_of hC' 0
    rcases hc1 : C'[1]'(by omega) with (b | i)
    · rcases b with _ | _ <;> (rw [hc1] at hadj01; exact hadj01.elim)
    · have hc2_mod : C'[2 % C'.length]'(Nat.mod_lt _ hk') = .inl true :=
        hout_inr i _ (by simpa [Nat.mod_eq_of_lt hk2, hc1] using hstep_of hC' 1)
      have hk3 : 3 ≤ C'.length := by
        by_contra hlt3; nomatch hc0.symm.trans
          (by simpa [show C'.length = 2 by omega] using hc2_mod : C'[0]'hk' = .inl true)
      have hc2 : C'[2]'(by omega) = .inl true := by simpa [Nat.mod_eq_of_lt hk3] using hc2_mod
      have hmod0 : 3 % C'.length = 0 := (List.Nodup.getElem_inj_iff hnd').mp
        ((hout_true _ (by simpa [Nat.mod_eq_of_lt hk3, hc2] using hstep_of hC' 2)).trans hc0.symm)
      have hlen3 : C'.length = 3 := by
        by_contra hne3; rw [Nat.mod_eq_of_lt (by omega)] at hmod0; omega
      have hC'_eq : C' = rCyc i := List.ext_getElem (by simp [rCyc, hlen3]) fun idx _ _ ↦
        match idx with | 0 => hc0 | 1 => hc1 | 2 => hc2 | _ + 3 => by omega
      exact ⟨hlen' ▸ hlen3, i, hC'_eq ▸ List.IsRotated.forall C r⟩
  have hinj : Injective (fun i : Fin n ↦ cycleArcSet (rCyc i)) := fun i j hij ↦ by
    dsimp only at hij; have hm : (Sum.inl false, Sum.inr i) ∈ cycleArcSet (rCyc j) := by
      rw [← hij]; simp [rCyc, cycleArcSet]
    simpa [rCyc, cycleArcSet] using hm
  have hset1 : {A | ∃ C, (digraphR n).IsDirectedCycle C ∧ cycleArcSet C = A} =
      Set.range (fun i : Fin n ↦ cycleArcSet (rCyc i)) := Set.ext fun A ↦
    ⟨fun ⟨C, hC, hA⟩ ↦ let ⟨_, i, hi⟩ := hchar C hC; ⟨i, (cycleArcSet_of_isRotated hi).trans hA⟩,
     fun ⟨i, hi⟩ ↦ ⟨rCyc i, (hrCyc_ch i).1, hi⟩⟩
  have hd_eq : directedCycleCount (digraphR n) = n := by
    rw [directedCycleCount_def, hset1, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hall_ch : ∀ C, (digraphR n).IsDirectedCycle C → IsChordlessDirectedCycle (digraphR n) C :=
    fun C hC ↦ let ⟨_, i, hi⟩ := hchar C hC; (hrCyc_ch i).of_isRotated hi
  exact ⟨fun C hC ↦ ⟨(hchar C hC).1, hall_ch C hC⟩, hd_eq,
    (chordlessDirectedCycleCount_eq_of_forall hall_ch).trans hd_eq⟩
/-- Total directed cycle count of $R_n$. -/
theorem directedCycleCount_digraphR (n : ℕ) : directedCycleCount (digraphR n) = n :=
  (cycleCount_digraphR n).2.1
/-- Chordless directed cycle count $\mathrm{cic}(R_n)$ of $R_n$. -/
theorem chordlessDirectedCycleCount_digraphR (n : ℕ) :
    chordlessDirectedCycleCount (digraphR n) = n := (cycleCount_digraphR n).2.2
private lemma digraphR_cost_eq_one {n : ℕ} (hn : 1 ≤ n) :
    {v | (digraphR n).IsSink v} ⊆ ({.inl false, .inl true} : Set (Bool ⊕ Fin n)) ∧
      kernelSubdivisionCost (digraphR n) {.inl false, .inl true} = 1 := by
  let S : Set (Bool ⊕ Fin n) := {.inl false, .inl true}
  have hsink : {v | (digraphR n).IsSink v} ⊆ S := by
    rintro (⟨_ | _⟩ | _) hi
    · exact (((digraphR n).isSink_iff.mp hi) (.inr ⟨0, hn⟩) trivial).elim
    · exact (((digraphR n).isSink_iff.mp hi) (.inl false) trivial).elim
    · exact (((digraphR n).isSink_iff.mp hi) (.inl true) trivial).elim
  have hcompl : ((digraphR n).closedInNeighborSet S)ᶜ = ∅ := by
    ext w; simp only [Set.mem_compl_iff, (digraphR n).mem_closedInNeighborSet_iff,
      Set.mem_empty_iff_false, iff_false, not_not]; rcases w with (b | _)
    · rcases b <;> exact Or.inl (by simp [S])
    · exact Or.inr ⟨.inl true, by simp [S], trivial⟩
  have harcs : {e : (Bool ⊕ Fin n) × (Bool ⊕ Fin n) |
      e.1 ∈ S ∧ e.2 ∈ S ∧ (digraphR n).Adj e.1 e.2} = {(.inl true, .inl false)} := by
    ext ⟨u, v⟩; simp only [Set.mem_ofPred, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨hu, hv, hadj⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ by subst hu hv; simp [S, digraphR]⟩
    rcases u with (⟨_ | _⟩ | _) <;> rcases v with (⟨_ | _⟩ | _) <;>
      simp [S, digraphR] at hu hv hadj ⊢
  exact ⟨hsink, by
    rw [kernelSubdivisionCost_def, harcs, hcompl, Set.ncard_singleton, Set.ncard_empty]⟩

/-- For every `n ≥ 1`, $R_n$ has no kernel and satisfies $\kappa(R_n) = 1$. -/
theorem kernelSubdivisionNumber_digraphR {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasKernel (digraphR n) ∧ kernelSubdivisionNumber (digraphR n) = 1 := by
  have hnoK : ¬ HasKernel (digraphR n) := by
    rw [hasKernel_iff]; rintro ⟨K, hK⟩; obtain ⟨hind, habs⟩ :=
      (digraphR n).isKernelSet_iff_sdiff.mp hK
    by_cases hy : Sum.inl true ∈ K
    · obtain ⟨(⟨_ | _⟩ | _), hwK, hadj⟩ := habs _
        (fun hx : Sum.inl false ∈ K ↦ (digraphR n).isIndepSet_iff.mp hind hy hx trivial) <;>
        first | exact hadj | exact (digraphR n).isIndepSet_iff.mp hind hwK hy trivial
    · obtain ⟨(⟨_ | _⟩ | _), hwK, hadj⟩ := habs _ hy <;> try exact hadj
      obtain ⟨(⟨_ | _⟩ | _), huK, hadj'⟩ := habs _
        (fun hz : Sum.inr ⟨0, hn⟩ ∈ K ↦ (digraphR n).isIndepSet_iff.mp hind hwK hz trivial) <;>
        first | exact hadj' | exact hy huK
  have hne0 := mt kernelSubdivisionNumber_eq_zero_iff.mp hnoK
  obtain ⟨hsink, hcost⟩ := digraphR_cost_eq_one hn
  have hle1 := (kernelSubdivisionNumber_le_cost hsink).trans_eq hcost; exact ⟨hnoK, by omega⟩

/-- At the boundary `n = 0`, `digraphR 0` has kernel `{x}`, so $\kappa(R_0) = 0$. -/
theorem kernelSubdivisionNumber_digraphR_zero : kernelSubdivisionNumber (digraphR 0) = 0 := by
  rw [kernelSubdivisionNumber_eq_zero_iff, hasKernel_iff]
  exact ⟨{.inl false}, (digraphR 0).isKernelSet_iff_sdiff.mpr
    ⟨isIndepSet_of_forall fun _ _ hu hv h ↦ by subst hu hv; exact h,
     fun u hu ↦ match u, hu with
       | .inl false, hu => (hu rfl).elim | .inl true, _ => ⟨.inl false, rfl, trivial⟩
       | .inr i, _ => Fin.elim0 i⟩⟩
end DigraphR

/-! ### Section 6: Star Substitutions, $S_n$, Realization, and Example 1.2 -/
section StarConstructions

private lemma ncard_iUnion_image_eq_sum {n : ℕ} {α : Fin n → Type*} {β : Type*} [Finite β]
    (g : ∀ i, α i → β) (hg : ∀ i, Injective (g i)) (T : ∀ i, Set (α i))
    (hdisj : ∀ ⦃i₁ i₂⦄, i₁ ≠ i₂ → ∀ a ∈ T i₁, ∀ b ∈ T i₂, g i₁ a ≠ g i₂ b) :
    (⋃ i, g i '' T i).ncard = ∑ i, (T i).ncard := by
  classical
  let F (i : Fin n) : Finset β := (Set.toFinite (g i '' T i)).toFinset
  have heq : (⋃ i, g i '' T i) = ((Finset.univ.biUnion F : Finset β) : Set β) := by ext x; simp [F]
  rw [heq, Set.ncard_coe_finset, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Set.ncard_coe_finset (F i), Set.Finite.coe_toFinset,
        Set.ncard_image_of_injective (T i) (hg i)]
  · intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    obtain ⟨a, ha, rfl⟩ := (Set.toFinite _).mem_toFinset.mp h1
    obtain ⟨b, hb, heq⟩ := (Set.toFinite _).mem_toFinset.mp h2; exact hdisj hne a ha b hb heq.symm

/-- Digraph obtained from outward star $K_{1,n}$ by substituting leaf `i` with `G i` at `root i`. -/
def starSubstitution {n : ℕ} {W : Fin n → Type*}
    (G : ∀ i : Fin n, Digraph (W i)) (root : ∀ i : Fin n, W i) :
    Digraph (Unit ⊕ Σ i : Fin n, W i) where
  Adj x y := match x, y with
    | .inl (), .inr ⟨i, w⟩ => w = root i
    | .inr u, .inr v => ∃ h : u.1 = v.1, (G v.1).Adj (h ▸ u.2) v.2 | _, .inl () => False
theorem starSubstitution_def {n : ℕ} {W : Fin n → Type*}
    (G : ∀ i, Digraph (W i)) (root : ∀ i, W i) : (starSubstitution G root).Adj = fun x y ↦
    match x, y with
    | .inl (), .inr ⟨i, w⟩ => w = root i
    | .inr u, .inr v => ∃ h : u.1 = v.1, (G v.1).Adj (h ▸ u.2) v.2 | _, .inl () => False := by rfl

/-- `starSubstitution G root` is loopless whenever every leaf digraph `G i` is loopless. -/
theorem isLoopless_starSubstitution {n : ℕ} {W : Fin n → Type*}
    {G : ∀ i : Fin n, Digraph (W i)} (hG : ∀ i, (G i).IsLoopless) (root : ∀ i : Fin n, W i) :
    (starSubstitution G root).IsLoopless :=
  fun x h ↦ match x, h with | .inl (), h => h | .inr ⟨i, w⟩, h => hG i w h.2
private lemma isDirectedCycle_starSubstitution_decompose {n : ℕ} {W : Fin n → Type*}
    {G : ∀ i : Fin n, Digraph (W i)} {root : ∀ i : Fin n, W i}
    {C : List (Unit ⊕ Σ i : Fin n, W i)} (hC : (starSubstitution G root).IsDirectedCycle C) :
    ∃ (i : Fin n) (Ci : List (W i)), (G i).IsDirectedCycle Ci ∧ C = Ci.map (fun w ↦ .inr ⟨i, w⟩) ∧
      (IsChordlessDirectedCycle (starSubstitution G root) C →
        IsChordlessDirectedCycle (G i) Ci) := by
  obtain ⟨hne, hnd, hall⟩ := isDirectedCycle_iff_forall_cycleArcSet.mp hC
  have hk : 0 < C.length := List.length_pos_of_ne_nil hne
  have hno_inl : ∀ (t : ℕ) (ht : t < C.length), C[t] ≠ .inl () := fun t ht heq ↦ by
    let prev := (t + C.length - 1) % C.length
    have hadj := hall (show (C[prev]'(Nat.mod_lt _ hk), .inl ()) ∈ cycleArcSet C by
      rw [← heq, mem_cycleArcSet_iff_getElem]; refine ⟨prev, Nat.mod_lt _ hk, rfl, ?_⟩; congr 1
      rw [Nat.mod_add_mod, show t + C.length - 1 + 1 = t + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht])
    rcases hp : C[prev]'(Nat.mod_lt _ hk) with ⟨⟩ | _ <;> (rw [hp] at hadj; exact hadj)
  rcases h0 : C[0]'hk with ⟨⟩ | ⟨i, w₀⟩
  · exact (hno_inl 0 hk h0).elim
  · have hfiber : ∀ (t : ℕ) (ht : t < C.length), ∃ w : W i, C[t] = .inr ⟨i, w⟩ := fun t ↦ by
      induction t with
      | zero => exact fun _ ↦ ⟨w₀, h0⟩
      | succ t ih =>
        intro ht1; obtain ⟨wt, hwt⟩ := ih (by omega)
        have hm : (C[t]'(by omega), C[t + 1]'ht1) ∈ cycleArcSet C :=
          mem_cycleArcSet_iff_getElem.mpr ⟨t, by omega, rfl, by simp [Nat.mod_eq_of_lt ht1]⟩
        have hadj := hall hm; rw [hwt] at hadj; rcases hc1 : C[t + 1]'ht1 with ⟨⟩ | ⟨j, w₁⟩
        · rw [hc1] at hadj; exact hadj.elim
        · rw [hc1] at hadj; obtain ⟨hij, _⟩ := hadj; dsimp only at hij; subst hij; exact ⟨w₁, rfl⟩
    let Ci : List (W i) := (List.finRange C.length).map fun t ↦ (hfiber t.1 t.2).choose
    have hmap : Ci.map (fun w ↦ (Sum.inr ⟨i, w⟩ : Unit ⊕ Σ j, W j)) = C :=
      List.ext_getElem (by simp [Ci]) fun t _ ht2 ↦ by simp [Ci, (hfiber t ht2).choose_spec.symm]
    have finj : Injective (fun w : W i ↦ (Sum.inr ⟨i, w⟩ : Unit ⊕ Σ j, W j)) :=
      fun _ _ h ↦ sigma_mk_injective (Sum.inr.inj h)
    have hCi : (G i).IsDirectedCycle Ci := isDirectedCycle_iff_forall_cycleArcSet.mpr
      ⟨fun hnil ↦ hne (by simpa [hnil] using hmap.symm), List.Nodup.of_map _ (hmap ▸ hnd),
       fun u v huv ↦ by
         have hm : (Sum.inr ⟨i, u⟩, Sum.inr ⟨i, v⟩) ∈ cycleArcSet C := by
           rw [← hmap, cycleArcSet_map]; exact ⟨(u, v), huv, rfl⟩
         obtain ⟨_, hadj⟩ := hall hm; simpa using hadj⟩
    refine ⟨i, Ci, hCi, hmap.symm, fun hch ↦ isChordlessDirectedCycle_iff.mpr
      ⟨hCi, fun u v hu hv hadj ↦ ?_⟩⟩
    have hm := (isChordlessDirectedCycle_iff.mp hch).2 (hmap ▸ List.mem_map_of_mem hu)
      (hmap ▸ List.mem_map_of_mem hv)
      (show (starSubstitution G root).Adj (.inr ⟨i, u⟩) (.inr ⟨i, v⟩) from ⟨rfl, hadj⟩)
    rw [← hmap, cycleArcSet_map] at hm; obtain ⟨⟨_, _⟩, huv', heq⟩ := hm
    exact (finj (congrArg Prod.fst heq)) ▸ (finj (congrArg Prod.snd heq)) ▸ huv'
/-- Cycle counts of `starSubstitution G root` equal the sums of the cycle counts of `G i`. -/
theorem cycleCount_starSubstitution {n : ℕ} {W : Fin n → Type*} [∀ i, Finite (W i)]
    (G : ∀ i : Fin n, Digraph (W i)) (root : ∀ i : Fin n, W i) :
    directedCycleCount (starSubstitution G root) = ∑ i : Fin n, directedCycleCount (G i) ∧
      chordlessDirectedCycleCount (starSubstitution G root) =
        ∑ i : Fin n, chordlessDirectedCycleCount (G i) := by
  let D := starSubstitution G root
  let emb (i : Fin n) : W i → Unit ⊕ Σ j, W j := fun w ↦ .inr ⟨i, w⟩
  have hemb_inj : ∀ i, Injective (emb i) := fun _ _ _ h ↦ sigma_mk_injective (Sum.inr.inj h)
  let liftSet (i : Fin n) := Set.image (Prod.map (emb i) (emb i))
  have hlift_inj : ∀ i, Injective (liftSet i) := fun i ↦ prodMap_image_injective (hemb_inj i)
  have hlift_dc : ∀ i {Ci : List (W i)}, (G i).IsDirectedCycle Ci →
      D.IsDirectedCycle (Ci.map (emb i)) := fun i {Ci} hCi ↦ by
    obtain ⟨hne, hnd, hall⟩ := isDirectedCycle_iff_forall_cycleArcSet.mp hCi
    refine isDirectedCycle_iff_forall_cycleArcSet.mpr ⟨by simp [hne], hnd.map (hemb_inj i),
      fun _ _ hxy ↦ ?_⟩
    rw [cycleArcSet_map] at hxy; obtain ⟨⟨u, v⟩, huv, heq⟩ := hxy
    rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩; exact ⟨rfl, hall huv⟩
  have hgen : ∀ (P : ∀ i, List (W i) → Prop) (Q : List (Unit ⊕ Σ j, W j) → Prop),
      (∀ i Ci, P i Ci → Ci ≠ [] ∧ Q (Ci.map (emb i))) →
      (∀ C, Q C → ∃ i Ci, P i Ci ∧ C = Ci.map (emb i)) →
      {A | ∃ C, Q C ∧ cycleArcSet C = A}.ncard =
        ∑ i, {B | ∃ Ci, P i Ci ∧ cycleArcSet Ci = B}.ncard := fun P Q hup hdn ↦ by
    let T (i : Fin n) := {B | ∃ Ci : List (W i), P i Ci ∧ cycleArcSet Ci = B}
    have hdisj : ∀ ⦃i₁ i₂⦄, i₁ ≠ i₂ → ∀ a ∈ T i₁, ∀ b ∈ T i₂, liftSet i₁ a ≠ liftSet i₂ b :=
      fun i₁ i₂ hne _ ⟨C₁, hC₁, ha⟩ _ ⟨C₂, _, hb⟩ heq ↦ by
        subst ha hb; have hk : 0 < C₁.length := List.length_pos_of_ne_nil (hup i₁ C₁ hC₁).1
        have hm : (emb i₁ (C₁[0]'hk), emb i₁ (C₁[1 % C₁.length]'(Nat.mod_lt _ hk))) ∈
            liftSet i₂ (cycleArcSet C₂) := by
          rw [← heq]; exact ⟨(_, _), mem_cycleArcSet_iff_getElem.mpr ⟨0, hk, rfl, rfl⟩, rfl⟩
        obtain ⟨⟨_, _⟩, _, hpair⟩ := hm
        exact hne (congrArg Sigma.fst (Sum.inr.inj (congrArg Prod.fst hpair))).symm
    have hset : {A | ∃ C, Q C ∧ cycleArcSet C = A} = ⋃ i, liftSet i '' T i := Set.ext fun A ↦
      ⟨fun ⟨C, hC, hA⟩ ↦ by
          subst hA; obtain ⟨i, Ci, hCi, rfl⟩ := hdn C hC
          exact Set.mem_iUnion.mpr ⟨i, cycleArcSet Ci, ⟨Ci, hCi, rfl⟩, (cycleArcSet_map _ _).symm⟩,
       fun h ↦ by
          obtain ⟨i, _, ⟨Ci, hCi, rfl⟩, rfl⟩ := Set.mem_iUnion.mp h
          exact ⟨Ci.map (emb i), (hup i Ci hCi).2, cycleArcSet_map (emb i) Ci⟩⟩
    rw [hset, ncard_iUnion_image_eq_sum liftSet hlift_inj T hdisj]
  refine ⟨hgen (fun i ↦ (G i).IsDirectedCycle) D.IsDirectedCycle
      (fun i _ h ↦ ⟨h.ne_nil, hlift_dc i h⟩)
      (fun _ h ↦ let ⟨i, Ci, h1, h2, _⟩ := isDirectedCycle_starSubstitution_decompose h
        ⟨i, Ci, h1, h2⟩),
    hgen (fun i ↦ IsChordlessDirectedCycle (G i)) (IsChordlessDirectedCycle D)
      (fun i _ h ↦ ⟨h.1.ne_nil, isChordlessDirectedCycle_iff.mpr ⟨hlift_dc i h.1,
        fun _ _ hx hy hadj ↦ by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
          rw [cycleArcSet_map]
          exact ⟨(u, v), (isChordlessDirectedCycle_iff.mp h).2 hu hv hadj.2, rfl⟩⟩⟩)
      (fun _ h ↦ let ⟨i, Ci, _, h2, h3⟩ := isDirectedCycle_starSubstitution_decompose h.1
        ⟨i, Ci, h3 h, h2⟩)⟩
/-- Exact formula $\kappa(\mathrm{starSubstitution}\ G\ \mathrm{root}) = \sum_i \kappa(G_i)$ when
`1 ≤ n`, each `G i` is strongly connected, and `root ⟨0, hn⟩` lies in `S_fam ⟨0, hn⟩`. -/
theorem kernelSubdivisionNumber_starSubstitution {n : ℕ} {W : Fin n → Type*} [∀ i, Finite (W i)]
    {G : ∀ i : Fin n, Digraph (W i)} {root : ∀ i : Fin n, W i}
    (hn : 1 ≤ n) (hstrong : ∀ i, (G i).IsStronglyConnected) (S_fam : ∀ i : Fin n, Set (W i))
    (hsink_fam : ∀ i, {v | (G i).IsSink v} ⊆ S_fam i)
    (hcost_fam : ∀ i, kernelSubdivisionCost (G i) (S_fam i) = kernelSubdivisionNumber (G i))
    (hroot0 : root ⟨0, hn⟩ ∈ S_fam ⟨0, hn⟩) :
    kernelSubdivisionNumber (starSubstitution G root) =
      ∑ i : Fin n, kernelSubdivisionNumber (G i) := by
  let D := starSubstitution G root; classical
  let compSet (i : Fin n) : Set (Unit ⊕ Σ j, W j) := {x | ∃ w : W i, x = .inr ⟨i, w⟩}
  have hcomp_scc : ∀ i : Fin n, (D.toSCC (.inr ⟨i, root i⟩)).carrier = compSet i ∧
      (D.toSCC (.inr ⟨i, root i⟩)).IsSink := fun i ↦
    Digraph.isSink_of_closed_adj (by
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; induction (hstrong i u v) with
      | refl => exact .refl | tail _ hab ih => exact ih.tail ⟨rfl, hab⟩) (by
      rintro _ ⟨_, rfl⟩ (⟨⟩ | ⟨j, v⟩) hadj
      · exact hadj.elim
      · rcases hadj with ⟨hij, _⟩; dsimp only at hij; subst hij; exact ⟨v, rfl⟩) ⟨root i, rfl⟩
  let fSCC : Fin n → D.SCC := fun i ↦ D.toSCC (.inr ⟨i, root i⟩)
  have hfSCC_inj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ Finset.univ,
      fSCC i = fSCC j → i = j := fun i _ j _ hij ↦ by
    dsimp only [fSCC] at hij; have hcar : compSet i = compSet j := by
      rw [← (hcomp_scc i).1, hij, (hcomp_scc j).1]
    obtain ⟨_, heq⟩ : (Sum.inr ⟨i, root i⟩ : Unit ⊕ Σ k, W k) ∈ compSet j := hcar ▸ ⟨root i, rfl⟩
    exact congrArg Sigma.fst (Sum.inr.inj heq)
  have hlow : ∑ i : Fin n, kernelSubdivisionNumber (G i) ≤ kernelSubdivisionNumber D := by
    have hsum := sum_kernelSubdivisionNumber_le_of_isSink D (Finset.univ.image fSCC) (by
      intro C hC; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; exact (hcomp_scc i).2)
    rw [Finset.sum_image hfSCC_inj] at hsum; refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hsum
    let fi : W i → ↥(fSCC i).carrier := fun w ↦
      ⟨.inr ⟨i, w⟩, by change _ ∈ (D.toSCC _).carrier; rw [(hcomp_scc i).1]; exact ⟨w, rfl⟩⟩
    have hfi : Bijective fi :=
      ⟨fun _ _ h ↦ sigma_mk_injective (Sum.inr.inj (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ ↦ let ⟨w, hw⟩ := (hcomp_scc i).1 ▸ hx; ⟨w, Subtype.ext hw.symm⟩⟩
    refine (kernelSubdivisionNumber_congr
      { toEquiv := Equiv.ofBijective fi hfi
        map_rel_iff' := fun {u v} ↦ by
          rw [Digraph.induce_adj]; change (∃ h : i = i, (G i).Adj (h ▸ u) v) ↔ _; simp }).le
  let S : Set (Unit ⊕ Σ j, W j) := {x | ∃ i w, x = .inr ⟨i, w⟩ ∧ w ∈ S_fam i}
  have hsinkS : {v | D.IsSink v} ⊆ S := by
    rintro (⟨⟩ | ⟨i, w⟩) hw
    · exact ((D.isSink_iff.mp hw) (.inr ⟨⟨0, hn⟩, root ⟨0, hn⟩⟩) rfl).elim
    · exact ⟨i, w, rfl, hsink_fam i ((G i).isSink_iff.mpr fun u hu ↦
        (D.isSink_iff.mp hw) (.inr ⟨i, u⟩) ⟨rfl, hu⟩)⟩
  let emb (i : Fin n) : W i → Unit ⊕ Σ j, W j := fun w ↦ .inr ⟨i, w⟩
  have hemb_inj : ∀ i, Injective (emb i) := fun _ _ _ h ↦ sigma_mk_injective (Sum.inr.inj h)
  have hA_le : {e : (Unit ⊕ Σ j, W j) × _ | e.1 ∈ S ∧ e.2 ∈ S ∧ D.Adj e.1 e.2}.ncard ≤
      ∑ i : Fin n, {e : W i × W i | e.1 ∈ S_fam i ∧ e.2 ∈ S_fam i ∧ (G i).Adj e.1 e.2}.ncard := by
    rw [← ncard_iUnion_image_eq_sum (fun i ↦ Prod.map (emb i) (emb i))
      (fun i ⟨_, _⟩ ⟨_, _⟩ h ↦
        Prod.ext (hemb_inj i (congrArg Prod.fst h)) (hemb_inj i (congrArg Prod.snd h))) _
      (fun _ _ hne _ _ _ _ h ↦ hne (congrArg Sigma.fst (Sum.inr.inj (congrArg Prod.fst h))))]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro ⟨_, _⟩ ⟨⟨i, u, rfl, hu⟩, ⟨j, v, rfl, hv⟩, ⟨hij, hadj⟩⟩
    dsimp only at hij hadj; subst hij; exact Set.mem_iUnion.mpr ⟨i, (u, v), ⟨hu, hv, hadj⟩, rfl⟩
  have hU_le : (D.closedInNeighborSet S)ᶜ.ncard ≤
      ∑ i : Fin n, ((G i).closedInNeighborSet (S_fam i))ᶜ.ncard := by
    rw [← ncard_iUnion_image_eq_sum emb hemb_inj _
      (fun _ _ hne _ _ _ _ h ↦ hne (congrArg Sigma.fst (Sum.inr.inj h)))]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _); rintro (⟨⟩ | ⟨i, u⟩) hx
    · exact (hx (D.mem_closedInNeighborSet_iff.mpr
        (Or.inr ⟨.inr ⟨⟨0, hn⟩, root ⟨0, hn⟩⟩, ⟨⟨0, hn⟩, root ⟨0, hn⟩, rfl, hroot0⟩, rfl⟩))).elim
    · refine Set.mem_iUnion.mpr ⟨i, u, fun hu ↦ hx ?_, rfl⟩
      rcases (G i).mem_closedInNeighborSet_iff.mp hu with huS | ⟨s, hs, hadj⟩
      · exact D.mem_closedInNeighborSet_iff.mpr (Or.inl ⟨i, u, rfl, huS⟩)
      · exact D.mem_closedInNeighborSet_iff.mpr (Or.inr ⟨.inr ⟨i, s⟩, ⟨i, s, rfl, hs⟩, ⟨rfl, hadj⟩⟩)
  refine le_antisymm ((kernelSubdivisionNumber_le_cost hsinkS).trans ?_) hlow
  rw [kernelSubdivisionCost_def]
  exact (Nat.add_le_add hA_le hU_le).trans_eq (Finset.sum_add_distrib.symm.trans
    (Finset.sum_congr rfl fun i _ ↦ (kernelSubdivisionCost_def _ _).symm.trans (hcost_fam i)))
/-- Digraph $S_n$ from outward star $K_{1,n}$ by substituting leaf `i` with `C_{len i}`. -/
def digraphS (n : ℕ) (len : Fin n → ℕ) : Digraph (Unit ⊕ Σ i : Fin n, Fin (len i)) where
  Adj x y := match x, y with
    | .inl (), .inr ⟨_, j⟩ => j.val = 0
    | .inr u, .inr v => ∃ h : u.1 = v.1, (Digraph.directedCycle (len v.1)).Adj (h ▸ u.2) v.2
    | _, .inl () => False
theorem digraphS_def (n : ℕ) (len : Fin n → ℕ) : (digraphS n len).Adj = fun x y ↦ match x, y with
    | .inl (), .inr ⟨_, j⟩ => j.val = 0
    | .inr u, .inr v => ∃ h : u.1 = v.1, (Digraph.directedCycle (len v.1)).Adj (h ▸ u.2) v.2
    | _, .inl () => False := by rfl
/-- When `1 ≤ n` and every `len i` is odd, `digraphS n len` has `n` cycles and $\kappa(S_n) = n$. -/
theorem kernelSubdivisionNumber_digraphS {n : ℕ} {len : Fin n → ℕ}
    (hn : 1 ≤ n) (hodd : ∀ i : Fin n, Odd (len i)) :
    directedCycleCount (digraphS n len) = n ∧ chordlessDirectedCycleCount (digraphS n len) = n ∧
      kernelSubdivisionNumber (digraphS n len) = n := by
  have hpos : ∀ i : Fin n, 0 < len i := fun i ↦ by rcases hodd i with ⟨c, hc⟩; omega
  have heq : digraphS n len =
      starSubstitution (fun i ↦ Digraph.directedCycle (len i)) (fun i ↦ ⟨0, hpos i⟩) := by
    ext x y; rcases x with ⟨⟩ | _ <;> rcases y with ⟨⟩ | ⟨i, j⟩ <;>
      simp [digraphS, starSubstitution, Fin.ext_iff]
  rw [heq]; obtain ⟨hd, hc⟩ :=
    cycleCount_starSubstitution (fun i ↦ Digraph.directedCycle (len i)) (fun i ↦ ⟨0, hpos i⟩)
  have hne0 : ∀ i, len i ≠ 0 := fun i ↦ Nat.ne_of_gt (hpos i)
  have hk1 : ∀ i, kernelSubdivisionNumber (Digraph.directedCycle (len i)) = 1 := fun i ↦ by
    rw [kernelSubdivisionNumber_directedCycle]; simp [Nat.not_even_iff_odd.mpr (hodd i)]
  refine ⟨by simp [hd, (cycleCount_and_strong_directedCycle _).2.1, hne0],
    by simp [hc, (cycleCount_and_strong_directedCycle _).2.2, hne0], ?_⟩
  rw [kernelSubdivisionNumber_starSubstitution hn
    (fun i ↦ (cycleCount_and_strong_directedCycle (len i)).1)
    (fun i ↦ {j : Fin (len i) | Even j.val}) (fun i ↦ (odd_directedCycle_cost_eq_one (hodd i)).1)
    (fun i ↦ by rw [(odd_directedCycle_cost_eq_one (hodd i)).2, hk1 i]) Even.zero]; simp [hk1]
/-- For every `n ≥ 2` and odd cycle lengths `len i`, $\kappa(S_n) = \mathrm{cic}(S_n) = n$. -/
theorem kernelSubdivisionNumber_digraphS_eq_cycleCount {n : ℕ} {len : Fin n → ℕ}
    (hn : 2 ≤ n) (hodd : ∀ i : Fin n, Odd (len i)) :
    kernelSubdivisionNumber (digraphS n len) = chordlessDirectedCycleCount (digraphS n len) ∧
      kernelSubdivisionNumber (digraphS n len) = directedCycleCount (digraphS n len) := by
  obtain ⟨hd, hc, hk⟩ := kernelSubdivisionNumber_digraphS (by omega) hodd
  exact ⟨hk.trans hc.symm, hk.trans hd.symm⟩
/-- Outward star $K_{1,n}$ with each leaf `i` substituted by $R_{m_i}$ at $x_i$. -/
def starOfR (n : ℕ) (m : Fin n → ℕ) : Digraph (Unit ⊕ Σ i : Fin n, Bool ⊕ Fin (m i)) :=
  starSubstitution (fun i ↦ digraphR (m i)) (fun _ ↦ .inl false)
theorem starOfR_def (n : ℕ) (m : Fin n → ℕ) :
    starOfR n m = starSubstitution (fun i ↦ digraphR (m i)) (fun _ ↦ .inl false) := by rfl
/-- For `1 ≤ n` and `∀ i, 1 ≤ m i`, `starOfR n m` has $\sum_i m_i$ cycles and $\kappa = n$. -/
theorem kernelSubdivisionNumber_starOfR {n : ℕ} {m : Fin n → ℕ}
    (hn : 1 ≤ n) (hm : ∀ i : Fin n, 1 ≤ m i) :
    (starOfR n m).IsLoopless ∧ directedCycleCount (starOfR n m) = ∑ i : Fin n, m i ∧
      chordlessDirectedCycleCount (starOfR n m) = ∑ i : Fin n, m i ∧
      kernelSubdivisionNumber (starOfR n m) = n := by
  rw [starOfR_def]
  obtain ⟨hd, hc⟩ := cycleCount_starSubstitution (fun i ↦ digraphR (m i)) (fun _ ↦ .inl false)
  have hk1 : ∀ i, kernelSubdivisionNumber (digraphR (m i)) = 1 :=
    fun i ↦ (kernelSubdivisionNumber_digraphR (hm i)).2
  refine ⟨isLoopless_starSubstitution (fun i ↦ (isLoopless_and_strong_digraphR (m i)).1) _,
    by simp [hd, directedCycleCount_digraphR],
    by simp [hc, chordlessDirectedCycleCount_digraphR], ?_⟩
  rw [kernelSubdivisionNumber_starSubstitution hn
    (fun i ↦ (isLoopless_and_strong_digraphR (m i)).2 (hm i)) (fun _ ↦ {.inl false, .inl true})
    (fun i ↦ (digraphR_cost_eq_one (hm i)).1)
    (fun i ↦ by rw [(digraphR_cost_eq_one (hm i)).2, hk1 i]) (by simp)]; simp [hk1]
/-- **Realization of prescribed $(\mathrm{cic}(G), \kappa(G))$ pairs**: for all `n ≤ m`, there is a
finite loopless digraph `G` with `m` chordless (and total) directed cycles and $\kappa(G) = n$. -/
theorem exists_digraph_cycleCount_and_kernelSubdivisionNumber {n m : ℕ} (hnm : n ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V), G.IsLoopless ∧
      chordlessDirectedCycleCount G = m ∧ directedCycleCount G = m ∧
      kernelSubdivisionNumber G = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let G := starSubstitution (fun _ : Fin m ↦ Digraph.directedCycle 2) (fun _ ↦ (0 : Fin 2))
    obtain ⟨hd, hc⟩ :=
      cycleCount_starSubstitution (fun _ : Fin m ↦ Digraph.directedCycle 2) (fun _ ↦ (0 : Fin 2))
    have h2 := (cycleCount_and_strong_directedCycle 2).2
    refine ⟨Unit ⊕ Σ _ : Fin m, Fin 2, inferInstance, G,
      isLoopless_starSubstitution (fun _ ↦ Digraph.isLoopless_directedCycle (by omega)) _,
      by rw [hc]; simp [h2.2], by rw [hd]; simp [h2.1], ?_⟩
    rw [kernelSubdivisionNumber_eq_zero_iff, hasKernel_iff]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · exact ⟨{.inl ()}, G.isKernelSet_iff_sdiff.mpr ⟨isIndepSet_of_forall
        fun _ _ hu hv h ↦ by subst hu hv; exact h, fun u hu ↦
          match u, hu with | .inl (), hu => (hu rfl).elim | .inr ⟨i, _⟩, _ => Fin.elim0 i⟩⟩
    · refine ⟨{x | ∃ i : Fin m, x = .inr ⟨i, 0⟩}, G.isKernelSet_iff_sdiff.mpr
        ⟨isIndepSet_of_forall fun _ _ ⟨i, hu⟩ ⟨j, hv⟩ h ↦ by
          subst hu hv; rcases h with ⟨hij, hadj⟩; dsimp only at hij hadj; subst hij
          simp [Digraph.directedCycle_adj] at hadj, ?_⟩⟩
      rintro (⟨⟩ | ⟨i, u⟩) hu
      · exact ⟨.inr ⟨⟨0, hm1⟩, 0⟩, ⟨⟨0, hm1⟩, rfl⟩, rfl⟩
      · fin_cases u
        · exact (hu ⟨i, rfl⟩).elim
        · exact ⟨.inr ⟨i, 0⟩, ⟨i, rfl⟩, ⟨rfl, by simp [Digraph.directedCycle_adj]⟩⟩
  · let mVec : Fin n → ℕ := fun i ↦ if i.val = 0 then m - n + 1 else 1
    have hm1 : ∀ i : Fin n, 1 ≤ mVec i := fun i ↦ by dsimp [mVec]; split_ifs <;> omega
    have hsum : ∑ i : Fin n, mVec i = m := by
      have hsplit : ∑ i : Fin n, mVec i = ∑ i : Fin n, ((if i = ⟨0, hn⟩ then m - n else 0) + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp [mVec]; by_cases hi : i.val = 0
          · have hieq : i = ⟨0, hn⟩ := Fin.ext hi; simp [hieq]
          · have hine : i ≠ ⟨0, hn⟩ := fun h ↦ hi (congrArg Fin.val h); simp [hi, hine]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp; omega
    obtain ⟨hloop, hd, hc, hk⟩ := kernelSubdivisionNumber_starOfR hn hm1
    exact ⟨_, inferInstance, starOfR n mVec, hloop, hc.trans hsum, hd.trans hsum, hk⟩
/-- The 12-vertex digraph of Figure 4 in Section 1, attaching $R_3$ and $R_4$ to center `3`. -/
def example1_2Digraph : Digraph (Fin 12) :=
  Digraph.ofArcSet (({(3, 4), (3, 0), (5, 4), (6, 5), (4, 6), (2, 1), (0, 2), (7, 5),
    (1, 0), (8, 0), (2, 8), (2, 9), (9, 0), (10, 5), (4, 7), (4, 10), (11, 5),
    (4, 11)} : Finset (Fin 12 × Fin 12)) : Set (Fin 12 × Fin 12))
/-- The 12-vertex digraph `example1_2Digraph` is loopless with `7` odd 3-cycles and $\kappa = 2$. -/
theorem example1_2Digraph_properties :
    example1_2Digraph.IsLoopless ∧ directedCycleCount example1_2Digraph = 7 ∧
      chordlessDirectedCycleCount example1_2Digraph = 7 ∧
      (∀ C : List (Fin 12), example1_2Digraph.IsDirectedCycle C → Odd C.length) ∧
      kernelSubdivisionNumber example1_2Digraph = 2 := by
  let mEx : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 3 else 4
  let rootEx : ∀ i : Fin 2, Bool ⊕ Fin (mEx i) :=
    fun i ↦ if i.val = 0 then .inl true else .inl false
  let M := starSubstitution (fun i : Fin 2 ↦ digraphR (mEx i)) rootEx
  let toM : Fin 12 → Unit ⊕ Σ i : Fin 2, Bool ⊕ Fin (mEx i)
    | 0 => .inr ⟨0, .inl true⟩ | 1 => .inr ⟨0, .inr ⟨0, by decide⟩⟩ | 2 => .inr ⟨0, .inl false⟩
    | 3 => .inl () | 4 => .inr ⟨1, .inl false⟩ | 5 => .inr ⟨1, .inl true⟩
    | 6 => .inr ⟨1, .inr ⟨0, by decide⟩⟩ | 7 => .inr ⟨1, .inr ⟨1, by decide⟩⟩
    | 8 => .inr ⟨0, .inr ⟨1, by decide⟩⟩ | 9 => .inr ⟨0, .inr ⟨2, by decide⟩⟩
    | 10 => .inr ⟨1, .inr ⟨2, by decide⟩⟩ | 11 => .inr ⟨1, .inr ⟨3, by decide⟩⟩
  let adjBool : (Unit ⊕ Σ i : Fin 2, Bool ⊕ Fin (mEx i)) →
      (Unit ⊕ Σ i : Fin 2, Bool ⊕ Fin (mEx i)) → Bool
    | .inl (), .inr ⟨i, w⟩ => decide (w = rootEx i)
    | .inr ⟨i, u⟩, .inr ⟨j, v⟩ => if h : i = j then match h ▸ u, v with
        | .inl true, .inl false | .inl false, .inr _ | .inr _, .inl true => true | _, _ => false
      else false
    | _, _ => false
  have hadjM : ∀ a b, M.Adj a b ↔ adjBool a b = true := by
    rintro (⟨⟩ | ⟨i, u⟩) (⟨⟩ | ⟨j, v⟩); pick_goal 4
    · by_cases h : i = j
      · subst h; rcases u with (⟨_ | _⟩ | _) <;> rcases v with (⟨_ | _⟩ | _) <;>
          simp [M, starSubstitution, adjBool, digraphR]
      · simp [M, starSubstitution, adjBool, h]
    all_goals simp [M, starSubstitution, adjBool]
  let iso : example1_2Digraph.Iso M :=
    { toEquiv := Equiv.ofBijective toM
        ((Fintype.bijective_iff_injective_and_card toM).mpr ⟨by decide, by decide⟩)
      map_rel_iff' := fun {x y} ↦ by
        suffices ∀ a b : Fin 12, (adjBool (toM a) (toM b) = true ↔ (a, b) ∈
            ({(3, 4), (3, 0), (5, 4), (6, 5), (4, 6), (2, 1), (0, 2), (7, 5),
              (1, 0), (8, 0), (2, 8), (2, 9), (9, 0), (10, 5), (4, 7), (4, 10), (11, 5),
              (4, 11)} : Finset (Fin 12 × Fin 12))) by
          change M.Adj (toM x) (toM y) ↔ _
          rw [hadjM, example1_2Digraph, Digraph.ofArcSet_adj, Finset.mem_coe]; exact this x y
        decide }
  have hmEx : ∀ i : Fin 2, 1 ≤ mEx i := fun i ↦ by fin_cases i <;> simp [mEx]
  obtain ⟨hd, hc⟩ := cycleCount_congr iso
  obtain ⟨hdM, hcM⟩ := cycleCount_starSubstitution (fun i : Fin 2 ↦ digraphR (mEx i)) rootEx
  refine ⟨fun x hx ↦ isLoopless_starSubstitution
    (fun i ↦ (isLoopless_and_strong_digraphR (mEx i)).1) rootEx (iso x) (iso.map_rel_iff.mpr hx),
    by rw [hd, hdM]; simp [Fin.sum_univ_two, directedCycleCount_digraphR, mEx],
    by rw [hc, hcM]; simp [Fin.sum_univ_two, chordlessDirectedCycleCount_digraphR, mEx],
    fun C hC ↦ ?_, ?_⟩
  · obtain ⟨i, Ci, hCi, hmap, _⟩ :=
      isDirectedCycle_starSubstitution_decompose (isDirectedCycle_map_iso iso hC)
    have hlen : C.length = Ci.length := by have := congrArg List.length hmap; simpa using this
    rw [hlen, (cycleCount_digraphR (mEx i)).1 Ci hCi |>.1]; exact ⟨1, rfl⟩
  · rw [kernelSubdivisionNumber_congr iso,
      kernelSubdivisionNumber_starSubstitution (by omega)
        (fun i ↦ (isLoopless_and_strong_digraphR (mEx i)).2 (hmEx i))
        (fun _ ↦ {.inl false, .inl true}) (fun i ↦ (digraphR_cost_eq_one (hmEx i)).1)
        (fun i ↦ by
          rw [(digraphR_cost_eq_one (hmEx i)).2, (kernelSubdivisionNumber_digraphR (hmEx i)).2])
        (by simp [rootEx]),
      Fin.sum_univ_two, (kernelSubdivisionNumber_digraphR (hmEx 0)).2,
      (kernelSubdivisionNumber_digraphR (hmEx 1)).2]
end StarConstructions
end Papers.arxiv_2312_16651
