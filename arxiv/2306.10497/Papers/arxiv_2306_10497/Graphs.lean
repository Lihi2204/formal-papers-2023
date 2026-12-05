module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, Mohammad Farrokhi Derakhshandeh
   Ghouchan, "Explicit formulas for matrices associated to ladder, circular ladder, and Mobius
   ladder graphs", arXiv:2306.10497, https://arxiv.org/abs/2306.10497v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.KirchhoffIndex
public import PaperLib.Combinatorics.ElectricalNetwork.IncidencePseudoInverse
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic

/-!
# Oriented Graphs, Incidence Bridges, and Ladder / Circular Ladder / Mobius Ladder Realizations

This module builds the oriented-incidence electrical-network convention used throughout Azimi and
Farrokhi Derakhshandeh Ghouchan, *Explicit formulas for matrices associated to ladder, circular
ladder, and Mobius ladder graphs* (`arXiv:2306.10497`), and formalizes `L_n`, `CL_n`, and `M_n`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `PaperLib`, `ElectricalNetwork.directedIncidenceMatrix fromNode toNode` assigns `-1` at
`fromNode` and `+1` at `toNode`. Setting `fromNode := tgt` and `toNode := src` produces the
paper's incidence matrix `Q` (`+1` at `src`, `-1` at `tgt`).

## Main declarations

* **Oriented bridges**: `orientedWalkResistance_forward`, `orientedWalkResistance_backward`,
  `orientedResistance_eq_pinv_laplacian`, `orientedResistance_eq_hermitianPseudoInverse_laplacian`,
  `orientedKirchhoffIndex_eq_card_mul_trace_pinv`, `orientedCut_mul_pinv_apply`,
  `orientedCut_sum_mul_pinv_apply`, `orientedPinv_col_sum_eq_zero`,
  `orientedPinv_sum_eq_zero_of_mulVec_eq_zero`.
* **Ladder (`L_n`), Circular ladder (`CL_n`), and Mobius ladder (`M_n`)**: vertices, edges,
  oriented `src`/`tgt`, `toMultigraph`, `directedIncidenceMatrix`, `toResistorNetwork`,
  `SimpleGraph` realizations (`boxProd` isomorphisms for `L_n`, `CL_n`), connectivity, `Graph.Iso`
  to `Graph.ofSimpleGraph`, spanning-tree count, effective-resistance, Kirchhoff-index, and
  `Q * Qᵀ = lapMatrix ℝ` bridges.

## Source correspondence

* `main.tex`: Sections 1, 3, 4, 5 (`main.tex:58-68`,
  `main.tex:157-203`, `main.tex:310-314`, `main.tex:395-496`, `main.tex:510`, `main.tex:609`,
  `main.tex:620-693`).

## Formalization Notes

None in the definitions and bridges formalized in this module.
-/

public section

namespace Papers.arxiv_2306_10497

open ElectricalNetwork Matrix SimpleGraph
open scoped BigOperators Graph

/-! ### 1. General Oriented Incidence, Walk Resistance, and Kirchhoff Bridges -/

section OrientedBridges

variable {V E : Type*}

/-- **Lemma `resistance` (forward orientation)**: along a forward-oriented walk
`vs 0 → vs 1 → ⋯ → vs d` from `u` to `v` (`src (es k) = vs k`, `tgt (es k) = vs (k + 1)`)
in a connected oriented multigraph with `Q = directedIncidenceMatrix tgt src`,
`R_eff(u, v) = ∑ k < d, (Q⁺_{e_k, u} - Q⁺_{e_k, v})`. -/
theorem orientedWalkResistance_forward [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} (hconn : (toMultigraph tgt src).Connected)
    {u v : V} (d : ℕ) (vs : ℕ → V) (es : ℕ → E) (hu : vs 0 = u) (hv : vs d = v)
    (hstep : ∀ k < d, src (es k) = vs k ∧ tgt (es k) = vs (k + 1)) :
    (toResistorNetwork tgt src).effectiveResistance u v = ∑ k ∈ Finset.range d,
      ((directedIncidenceMatrix tgt src).pinv (es k) u -
        (directedIncidenceMatrix tgt src).pinv (es k) v) :=
  effectiveResistance_eq_sum_pinv_reversedWalk hconn d vs es hu hv hstep

/-- **Lemma `resistance` (backward orientation)**: along a backward-oriented walk
`vs 0 ← vs 1 ← ⋯ ← vs d` from `u` to `v` (`tgt (es k) = vs k`, `src (es k) = vs (k + 1)`),
`R_eff(u, v) = ∑ k < d, (Q⁺_{e_k, v} - Q⁺_{e_k, u})`. -/
theorem orientedWalkResistance_backward [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} (hconn : (toMultigraph tgt src).Connected)
    {u v : V} (d : ℕ) (vs : ℕ → V) (es : ℕ → E) (hu : vs 0 = u) (hv : vs d = v)
    (hstep : ∀ k < d, tgt (es k) = vs k ∧ src (es k) = vs (k + 1)) :
    (toResistorNetwork tgt src).effectiveResistance u v = ∑ k ∈ Finset.range d,
      ((directedIncidenceMatrix tgt src).pinv (es k) v -
        (directedIncidenceMatrix tgt src).pinv (es k) u) :=
  effectiveResistance_eq_sum_pinv_directedWalk hconn d vs es hu hv hstep

/-- Effective resistance via `(Q * Qᵀ).hermitianPseudoInverse` on connected oriented graphs. -/
theorem orientedResistance_eq_hermitianPseudoInverse_laplacian
    [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} (hconn : (toMultigraph tgt src).Connected) (u v : V) :
    (toResistorNetwork tgt src).effectiveResistance u v =
      (directedIncidenceMatrix tgt src * (directedIncidenceMatrix tgt src)ᵀ).hermitianPseudoInverse
        u u + (directedIncidenceMatrix tgt src *
          (directedIncidenceMatrix tgt src)ᵀ).hermitianPseudoInverse v v - 2 *
        (directedIncidenceMatrix tgt src *
          (directedIncidenceMatrix tgt src)ᵀ).hermitianPseudoInverse u v := by
  have hNconn := (toResistorNetwork_connected_iff tgt src).mpr hconn
  rw [← (toResistorNetwork tgt src).mpEffectiveResistance_eq_effectiveResistance_of_connected
    hNconn u v, ResistorNetwork.mpEffectiveResistance_eq_entry, toResistorNetwork_laplacianMatrix]

/-- Effective resistance in terms of `(Q * Qᵀ).pinv` on connected oriented multigraphs. -/
theorem orientedResistance_eq_pinv_laplacian [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} (hconn : (toMultigraph tgt src).Connected) (u v : V) :
    (toResistorNetwork tgt src).effectiveResistance u v =
      (directedIncidenceMatrix tgt src * (directedIncidenceMatrix tgt src)ᵀ).pinv u u +
        (directedIncidenceMatrix tgt src * (directedIncidenceMatrix tgt src)ᵀ).pinv v v -
        2 * (directedIncidenceMatrix tgt src * (directedIncidenceMatrix tgt src)ᵀ).pinv u v := by
  rw [orientedResistance_eq_hermitianPseudoInverse_laplacian hconn,
    ← (isHermitian_directedIncidenceMatrix_mul_transpose tgt src).pinv_eq_hermitianPseudoInverse]

/-- **Klein–Randić trace identity** for connected oriented multigraphs:
`Kf(N) = |V| * tr((Q * Qᵀ)⁺)`. -/
theorem orientedKirchhoffIndex_eq_card_mul_trace_pinv [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} (hconn : (toMultigraph tgt src).Connected) :
    (toResistorNetwork tgt src).kirchhoffIndex = (Fintype.card V : ℝ) *
      (directedIncidenceMatrix tgt src * (directedIncidenceMatrix tgt src)ᵀ).pinv.trace := by
  rw [ResistorNetwork.kirchhoffIndex_eq_card_mul_trace_pinv
    ((toResistorNetwork_connected_iff tgt src).mpr hconn), toResistorNetwork_laplacianMatrix]

/-- **Azimi–Bapat–Estaji cut identity**: `(Q * Q⁺)_{u, v} = 1_{u = v} - |V|⁻¹`. -/
theorem orientedCut_mul_pinv_apply [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} (hconn : (toMultigraph tgt src).Connected) (u v : V) :
    (directedIncidenceMatrix tgt src * (directedIncidenceMatrix tgt src).pinv) u v =
      (if u = v then 1 else 0) - (Fintype.card V : ℝ)⁻¹ :=
  directedIncidenceMatrix_mul_pinv_apply hconn u v

/-- Expanded inner-product cut identity `∑ e, Q_{u, e} * Q⁺_{e, v} = 1_{u = v} - |V|⁻¹`. -/
theorem orientedCut_sum_mul_pinv_apply [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} (hconn : (toMultigraph tgt src).Connected) (u v : V) :
    ∑ e : E, directedIncidenceMatrix tgt src u e * (directedIncidenceMatrix tgt src).pinv e v =
      (if u = v then 1 else 0) - (Fintype.card V : ℝ)⁻¹ :=
  sum_directedIncidenceMatrix_mul_pinv_apply hconn u v

/-- On a connected oriented multigraph, every row of `Q⁺` sums to zero. -/
theorem orientedPinv_col_sum_eq_zero [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} (hconn : (toMultigraph tgt src).Connected) (e : E) :
    ∑ v : V, (directedIncidenceMatrix tgt src).pinv e v = 0 :=
  sum_directedIncidenceMatrix_pinv_col_of_connected hconn e

/-- Any vector `c : E → ℝ` in the cycle space `Q *ᵥ c = 0` lies in the left nullspace of `Q⁺`. -/
theorem orientedPinv_sum_eq_zero_of_mulVec_eq_zero [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} {c : E → ℝ} (hc : directedIncidenceMatrix tgt src *ᵥ c = 0) (v : V) :
    ∑ e : E, c e * (directedIncidenceMatrix tgt src).pinv e v = 0 := by
  have hvec : c ᵥ* (directedIncidenceMatrix tgt src).pinv = 0 := by
    rw [directedIncidenceMatrix_pinv_eq tgt src, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_transpose, hc, Matrix.zero_vecMul]
  simpa [Matrix.vecMul, dotProduct] using congrFun hvec v

end OrientedBridges

/-! ### 2. Shared Simple-Multigraph and Product-Graph Helpers -/

section PrivateHelpers

private structure SimpleBridge {V E : Type*} (tgt src : E → V) (G : SimpleGraph V) : Prop where
  hadj : ∀ e : E, G.Adj (src e) (tgt e)
  hinj : Function.Injective fun e : E ↦ s(src e, tgt e)
  hsurj : ∀ {u v : V}, G.Adj u v →
    ∃ e : E, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)

private lemma toMultigraph_connected_of_base {V E : Type*} (tgt src : E → V) (v₀ : V)
    (hreach : ∀ v : V, (toMultigraph tgt src).Reachable v₀ v) : (toMultigraph tgt src).Connected :=
  Graph.connected_iff_forall_reachable.mpr
    ⟨⟨v₀, Set.mem_univ v₀⟩, fun x y _ _ ↦ (hreach x).symm.trans (hreach y)⟩

private lemma toMultigraph_reachable_of_edge {V E : Type*} {tgt src : E → V} (e : E)
    {u v : V} (h : (src e = u ∧ tgt e = v) ∨ (tgt e = u ∧ src e = v)) :
    (toMultigraph tgt src).Reachable u v :=
  Graph.IsLink.reachable (e := e) (h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨a, b⟩))

private noncomputable def mkSimpleMultigraphIso {V E : Type*} {tgt src : E → V}
    {G : SimpleGraph V} (hb : SimpleBridge tgt src G) :
    (toMultigraph tgt src).Iso (Graph.ofSimpleGraph G) where
  vertexEquiv :=
    ⟨fun x ↦ ⟨x.1, Set.mem_univ x.1⟩, fun y ↦ ⟨y.1, Set.mem_univ y.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  edgeEquiv := Equiv.ofBijective
    (fun e ↦ ⟨s(src e.1, tgt e.1), by
      simpa [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] using hb.hadj e.1⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hb.hinj (congrArg Subtype.val h)), fun ⟨x, hx⟩ ↦ by
      induction x using Sym2.ind with
      | _ u v =>
        obtain ⟨e, he⟩ := hb.hsurj (by
          simpa [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] using hx)
        refine ⟨⟨e, Set.mem_univ e⟩, Subtype.ext ?_⟩
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]⟩
  map_isLink_iff e x y := by
    change (Graph.ofSimpleGraph G).IsLink s(src e.1, tgt e.1) x.1 y.1 ↔
      (toMultigraph tgt src).IsLink e.1 x.1 y.1
    have hmem : s(src e.1, tgt e.1) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr (hb.hadj e.1)
    rw [Graph.ofSimpleGraph_isLink, toMultigraph_isLink]; simp only [hmem, and_true, Sym2.eq_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩),
      fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩)⟩

private lemma simple_resistorNetwork_eq {V E : Type*} [Fintype E] [DecidableEq V]
    {tgt src : E → V} {G : SimpleGraph V} (hb : SimpleBridge tgt src G) :
    toResistorNetwork tgt src = G.resistorNetwork 1 := by
  ext u v; rw [toResistorNetwork_conductance, SimpleGraph.resistorNetwork_conductance]
  by_cases huv : u = v; · subst huv; simp
  simp only [huv, ↓reduceIte]
  by_cases hadj_uv : G.Adj u v
  · obtain ⟨e₀, he₀⟩ := hb.hsurj hadj_uv
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by
      rw [ite_eq_right_iff]; intro h; apply absurd _ hne; apply hb.hinj
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, Sym2.eq_swap]) (fun h ↦ absurd (Finset.mem_univ e₀) h)]
    rcases he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hadj_uv]
  · rw [Finset.sum_eq_zero fun e _ ↦ by
      rw [ite_eq_right_iff]; intro h; exfalso
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_uv (hb.hadj e).symm
      · exact hadj_uv (hb.hadj e)]
    simp [hadj_uv]

private lemma simple_spanningTreeCount_eq {V E : Type*} [Finite V] {tgt src : E → V}
    {G : SimpleGraph V} (hb : SimpleBridge tgt src G) :
    (toMultigraph tgt src).spanningTreeCount = G.spanningTreeCount := by
  rw [(mkSimpleMultigraphIso hb).spanningTreeCount_eq, Graph.spanningTreeCount_ofSimpleGraph]

private lemma simple_lapMatrix_eq {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {tgt src : E → V} {G : SimpleGraph V} [DecidableRel G.Adj] (hb : SimpleBridge tgt src G) :
    directedIncidenceMatrix tgt src * (directedIncidenceMatrix tgt src)ᵀ = G.lapMatrix ℝ := by
  rw [← toResistorNetwork_laplacianMatrix, simple_resistorNetwork_eq hb,
    resistorNetwork_one_laplacianMatrix]

private def boolToFin2 : Bool ≃ Fin 2 :=
  ⟨fun b ↦ if b then 0 else 1, fun x ↦ decide (x = 0),
   fun b ↦ by cases b <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

private def prodBoolGraph {α : Type*} (G : SimpleGraph α) : SimpleGraph (α × Bool) where
  Adj u v := (G.Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩) (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, _⟩ ↦ h1.ne rfl) (fun ⟨_, h2⟩ ↦ h2 rfl)⟩

private def prodBoolIsoBoxProd {α : Type*} (G : SimpleGraph α) :
    prodBoolGraph G ≃g G.boxProd (pathGraph 2) where
  toEquiv := Equiv.prodCongr (Equiv.refl α) boolToFin2
  map_rel_iff' {u v} := by
    change (G.boxProd (pathGraph 2)).Adj (u.1, boolToFin2 u.2) (v.1, boolToFin2 v.2) ↔
      (prodBoolGraph G).Adj u v
    have hadj : (pathGraph 2).Adj (boolToFin2 u.2) (boolToFin2 v.2) ↔ u.2 ≠ v.2 := by
      cases u.2 <;> cases v.2 <;> simp [boolToFin2, pathGraph_adj]
    rw [boxProd_adj]; change _ ↔ (G.Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
    rw [hadj, boolToFin2.apply_eq_iff_eq]; dsimp only; tauto

private lemma fin_add_one_eq_add_one_ne {m : ℕ} (hm : 3 ≤ m) {a b : Fin m}
    (h1 : a.1 = (b.1 + 1) % m) (h2 : (a.1 + 1) % m = b.1) : False := by
  have hb := b.isLt; have h : (b.1 + 2) % m = b.1 := by
    rw [show b.1 + 2 = (b.1 + 1) + 1 by omega, Nat.add_mod (b.1 + 1) 1 m, ← h1,
      Nat.mod_eq_of_lt (show 1 < m by omega)]; exact Nat.mod_mod (a.1 + 1) m ▸ h2
  rcases Nat.lt_or_ge (b.1 + 2) m with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · rw [show b.1 + 2 = (b.1 + 2 - m) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma fin_eq_add_one_of_sub_val {m : ℕ} (hm : 2 ≤ m) {a b : Fin m}
    (hab : (a - b).val = 1) : a = ⟨(b.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  have : NeZero m := ⟨by omega⟩
  have hone : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt hm
  refine Fin.ext ?_; dsimp only
  rw [eq_add_of_sub_eq (Fin.ext (hab.trans hone.symm)), add_comm, Fin.val_add, hone]

private lemma prodBool_connected {n m : ℕ} (hn : 1 ≤ n)
    {tgt src : (Fin n ⊕ (Fin m ⊕ Fin m)) → Fin n × Bool}
    (hs1 : ∀ i, src (.inl i) = (i, true)) (ht1 : ∀ i, tgt (.inl i) = (i, false))
    (hstep : ∀ k (hk : k + 1 < n), ∃ j : Fin m,
      src (.inr (.inl j)) = (⟨k, by omega⟩, true) ∧ tgt (.inr (.inl j)) = (⟨k + 1, hk⟩, true)) :
    (toMultigraph tgt src).Connected := by
  let v₀ : Fin n × Bool := (⟨0, hn⟩, true)
  refine toMultigraph_connected_of_base tgt src v₀ fun ⟨i, b⟩ ↦ ?_
  have htop : ∀ k (hk : k < n), (toMultigraph tgt src).Reachable v₀ (⟨k, hk⟩, true) := by
    intro k; induction k with
    | zero => intro _; exact Graph.Reachable.refl (Set.mem_univ _)
    | succ k ih =>
      intro hk; obtain ⟨j, hj1, hj2⟩ := hstep k hk
      exact (ih (by omega)).trans (toMultigraph_reachable_of_edge (.inr (.inl j)) (.inl ⟨hj1, hj2⟩))
  cases b <;> [exact (htop i.1 i.2).trans (toMultigraph_reachable_of_edge (.inl i)
    (.inl ⟨hs1 i, ht1 i⟩)); exact htop i.1 i.2]

private lemma prodBoolBridge {n m : ℕ} {G : SimpleGraph (Fin n)} {f g : Fin m → Fin n}
    (hadj_fg : ∀ j, G.Adj (f j) (g j)) (hf : Function.Injective f)
    (hno : ∀ j₁ j₂, ¬ (f j₁ = g j₂ ∧ g j₁ = f j₂))
    (hstep : ∀ {a b : Fin n}, G.Adj a b → (∃ j, f j = a ∧ g j = b) ∨ (∃ j, f j = b ∧ g j = a))
    {tgt src : (Fin n ⊕ (Fin m ⊕ Fin m)) → Fin n × Bool}
    (hs1 : ∀ i, src (.inl i) = (i, true)) (ht1 : ∀ i, tgt (.inl i) = (i, false))
    (hs2 : ∀ j, src (.inr (.inl j)) = (f j, true))
    (ht2 : ∀ j, tgt (.inr (.inl j)) = (g j, true))
    (hs3 : ∀ j, src (.inr (.inr j)) = (f j, false))
    (ht3 : ∀ j, tgt (.inr (.inr j)) = (g j, false)) :
    SimpleBridge tgt src (prodBoolGraph G) where
  hadj e := by
    rcases e with i | j | j
    · rw [hs1, ht1]; exact .inr ⟨rfl, by simp⟩
    · rw [hs2, ht2]; exact .inl ⟨hadj_fg j, rfl⟩
    · rw [hs3, ht3]; exact .inl ⟨hadj_fg j, rfl⟩
  hinj e₁ e₂ h := by
    rw [Sym2.eq_iff] at h
    rcases e₁ with i₁ | j₁ | j₁ <;> rcases e₂ with i₂ | j₂ | j₂ <;>
      simp only [hs1, ht1, hs2, ht2, hs3, ht3, Prod.mk.injEq,
        Bool.true_eq_false, Bool.false_eq_true, and_false, false_and, or_self] at h
    · rcases h with ⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩; exact congrArg Sum.inl h1
    · rcases h with ⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
      · exact congrArg (Sum.inr ∘ Sum.inl) (hf h1)
      · exact absurd ⟨h1, h3⟩ (hno j₁ j₂)
    · rcases h with ⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
      · exact congrArg (Sum.inr ∘ Sum.inr) (hf h1)
      · exact absurd ⟨h1, h3⟩ (hno j₁ j₂)
  hsurj {u v} huv := by
    rcases huv with ⟨hadj, hb⟩ | ⟨hfst, hb⟩
    · rcases hstep hadj with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
      · cases hb' : u.2 <;> [exact ⟨.inr (.inr j), .inl ⟨hs3 j ▸ Prod.ext hj1 hb'.symm,
            ht3 j ▸ Prod.ext hj2 (hb.symm.trans hb').symm⟩⟩;
          exact ⟨.inr (.inl j), .inl ⟨hs2 j ▸ Prod.ext hj1 hb'.symm,
            ht2 j ▸ Prod.ext hj2 (hb.symm.trans hb').symm⟩⟩]
      · cases hb' : v.2 <;> [exact ⟨.inr (.inr j), .inr ⟨hs3 j ▸ Prod.ext hj1 hb'.symm,
            ht3 j ▸ Prod.ext hj2 (hb.trans hb').symm⟩⟩;
          exact ⟨.inr (.inl j), .inr ⟨hs2 j ▸ Prod.ext hj1 hb'.symm,
            ht2 j ▸ Prod.ext hj2 (hb.trans hb').symm⟩⟩]
    · cases hu2 : u.2 <;> cases hv2 : v.2 <;>
        [exact absurd (hu2.trans hv2.symm) hb;
         exact ⟨.inl u.1, .inr ⟨hs1 u.1 ▸ Prod.ext hfst hv2.symm, ht1 u.1 ▸ Prod.ext rfl hu2.symm⟩⟩;
         exact ⟨.inl u.1, .inl ⟨hs1 u.1 ▸ Prod.ext rfl hu2.symm, ht1 u.1 ▸ Prod.ext hfst hv2.symm⟩⟩;
         exact absurd (hu2.trans hv2.symm) hb]

end PrivateHelpers

/-! ### 3. Ladder Graph `L_n` -/

section LadderGraph

/-- Vertices of `L_n`: `(i, true)` = `u_{i+1}^+`, `(i, false)` = `u_{i+1}^-`. -/
abbrev LadderVertex (n : ℕ) := Fin n × Bool
/-- Edges of `L_n`: `inl i = f_i`, `inr (inl i) = e_i^+`, `inr (inr i) = e_i^-`. -/
abbrev LadderEdge (n : ℕ) := Fin n ⊕ (Fin (n - 1) ⊕ Fin (n - 1))

/-- Start vertex (`+1` entry in `Q`) of each edge of `L_n`. -/
def ladderSrc {n : ℕ} : LadderEdge n → LadderVertex n
  | .inl i => (i, true)
  | .inr (.inl i) => (⟨i.1, by omega⟩, true)
  | .inr (.inr i) => (⟨i.1, by omega⟩, false)

/-- End vertex (`-1` entry in `Q`) of each edge of `L_n`. -/
def ladderTgt {n : ℕ} : LadderEdge n → LadderVertex n
  | .inl i => (i, false)
  | .inr (.inl i) => (⟨i.1 + 1, by omega⟩, true)
  | .inr (.inr i) => (⟨i.1 + 1, by omega⟩, false)

@[simp] theorem ladderSrc_inl {n : ℕ} (i : Fin n) : ladderSrc (.inl i) = (i, true) := by rfl
@[simp] theorem ladderSrc_inr_inl {n : ℕ} (i : Fin (n - 1)) :
    ladderSrc (.inr (.inl i)) = (⟨i.1, by omega⟩, true) := by simp [ladderSrc]
@[simp] theorem ladderSrc_inr_inr {n : ℕ} (i : Fin (n - 1)) :
    ladderSrc (.inr (.inr i)) = (⟨i.1, by omega⟩, false) := by simp [ladderSrc]
@[simp] theorem ladderTgt_inl {n : ℕ} (i : Fin n) : ladderTgt (.inl i) = (i, false) := by rfl
@[simp] theorem ladderTgt_inr_inl {n : ℕ} (i : Fin (n - 1)) :
    ladderTgt (.inr (.inl i)) = (⟨i.1 + 1, by omega⟩, true) := by simp [ladderTgt]
@[simp] theorem ladderTgt_inr_inr {n : ℕ} (i : Fin (n - 1)) :
    ladderTgt (.inr (.inr i)) = (⟨i.1 + 1, by omega⟩, false) := by simp [ladderTgt]

/-- Underlying undirected multigraph of `L_n`. -/
def ladderMultigraph (n : ℕ) : Graph (LadderVertex n) (LadderEdge n) :=
  toMultigraph ladderTgt ladderSrc
theorem ladderMultigraph_def (n : ℕ) :
    ladderMultigraph n = toMultigraph ladderTgt ladderSrc := by simp [ladderMultigraph]
/-- Oriented incidence matrix `Q(L_n)` (`+1` at `ladderSrc`, `-1` at `ladderTgt`). -/
def ladderQ (n : ℕ) : Matrix (LadderVertex n) (LadderEdge n) ℝ :=
  directedIncidenceMatrix ladderTgt ladderSrc
theorem ladderQ_def (n : ℕ) : ladderQ n = directedIncidenceMatrix ladderTgt ladderSrc := by rfl
@[simp] theorem ladderQ_apply (n : ℕ) (v : LadderVertex n) (e : LadderEdge n) :
    ladderQ n v e = (if v = ladderSrc e then (1 : ℝ) else 0) - if v = ladderTgt e then 1 else 0 :=
  by rw [ladderQ_def, directedIncidenceMatrix_apply]
/-- Canonical unit-conductance resistor network of `L_n`. -/
noncomputable def ladderNet (n : ℕ) : ResistorNetwork (LadderVertex n) :=
  toResistorNetwork ladderTgt ladderSrc
theorem ladderNet_def (n : ℕ) : ladderNet n = toResistorNetwork ladderTgt ladderSrc := by rfl
/-- Canonical simple-graph realization of `L_n` on `Fin n × Bool`. -/
def ladderSimpleGraph (n : ℕ) : SimpleGraph (LadderVertex n) := prodBoolGraph (pathGraph n)
@[simp] theorem ladderSimpleGraph_adj (n : ℕ) (u v : LadderVertex n) :
    (ladderSimpleGraph n).Adj u v ↔
      ((pathGraph n).Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by rfl
/-- Decidable adjacency instance for `ladderSimpleGraph n`. -/
instance instDecidableRelLadderSimpleGraphAdj (n : ℕ) : DecidableRel (ladderSimpleGraph n).Adj :=
  fun u v ↦ decidable_of_iff _ (ladderSimpleGraph_adj n u v).symm
/-- `ladderSimpleGraph n` is isomorphic to the Cartesian box product `P_n □ P_2`. -/
def ladderSimpleIsoBoxProd (n : ℕ) : ladderSimpleGraph n ≃g (pathGraph n).boxProd (pathGraph 2) :=
  prodBoolIsoBoxProd (pathGraph n)
@[simp] theorem ladderSimpleIsoBoxProd_apply (n : ℕ) (u : LadderVertex n) :
    ladderSimpleIsoBoxProd n u = (u.1, if u.2 then (0 : Fin 2) else 1) := by rfl

/-- For `1 ≤ n`, `ladderMultigraph n` is connected. -/
theorem ladderMultigraph_connected {n : ℕ} (hn : 1 ≤ n) : (ladderMultigraph n).Connected :=
  prodBool_connected hn ladderSrc_inl ladderTgt_inl fun k hk ↦
    ⟨⟨k, by omega⟩, ladderSrc_inr_inl _, ladderTgt_inr_inl _⟩
/-- For `1 ≤ n`, `ladderNet n` is connected. -/
theorem ladderNet_connected {n : ℕ} (hn : 1 ≤ n) : (ladderNet n).Connected := by
  rw [ladderNet_def]
  exact (toResistorNetwork_connected_iff ladderTgt ladderSrc).mpr (ladderMultigraph_connected hn)

private lemma ladderBridge (n : ℕ) :
    SimpleBridge (ladderTgt (n := n)) (ladderSrc (n := n)) (ladderSimpleGraph n) :=
  prodBoolBridge (G := pathGraph n)
    (f := fun j : Fin (n - 1) ↦ (⟨j.1, by omega⟩ : Fin n))
    (g := fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n))
    (fun _ ↦ pathGraph_adj.mpr (.inl rfl)) (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun _ _ ⟨h1, h2⟩ ↦ by
      have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2; dsimp at h1' h2'; omega)
    (fun {a b} hab ↦ (pathGraph_adj.mp hab).elim
      (fun h ↦ .inl ⟨⟨a.1, by omega⟩, Fin.ext rfl, Fin.ext h⟩)
      (fun h ↦ .inr ⟨⟨b.1, by omega⟩, Fin.ext rfl, Fin.ext h⟩))
    ladderSrc_inl ladderTgt_inl ladderSrc_inr_inl ladderTgt_inr_inl
    ladderSrc_inr_inr ladderTgt_inr_inr

/-- Multigraph isomorphism `ladderMultigraph n ≃ Graph.ofSimpleGraph (ladderSimpleGraph n)`. -/
noncomputable def ladderMultigraphIsoSimple (n : ℕ) :
    (ladderMultigraph n).Iso (Graph.ofSimpleGraph (ladderSimpleGraph n)) :=
  mkSimpleMultigraphIso (ladderBridge n)
@[simp] theorem ladderMultigraphIsoSimple_vertexEquiv_apply (n : ℕ) (x : V(ladderMultigraph n)) :
    ((ladderMultigraphIsoSimple n).vertexEquiv x : LadderVertex n) = x.1 := by rfl
/-- Spanning-tree count equality for `L_n`. -/
theorem ladderSpanningTreeCount_eq_simple (n : ℕ) :
    (ladderMultigraph n).spanningTreeCount = (ladderSimpleGraph n).spanningTreeCount :=
  simple_spanningTreeCount_eq (ladderBridge n)
/-- Effective-resistance equality between `ladderNet n` and `ladderSimpleGraph n`. -/
theorem ladderResistance_eq_simple (n : ℕ) (u v : LadderVertex n) :
    (ladderNet n).effectiveResistance u v = (ladderSimpleGraph n).effectiveResistance 1 u v := by
  rw [ladderNet_def, effectiveResistance_def, simple_resistorNetwork_eq (ladderBridge n)]
/-- Kirchhoff-index equality between `ladderNet n` and `ladderSimpleGraph n`. -/
theorem ladderKirchhoff_eq_simple (n : ℕ) :
    (ladderNet n).kirchhoffIndex = (ladderSimpleGraph n).kirchhoffIndex := by
  rw [ladderNet_def, kirchhoffIndex_def, simple_resistorNetwork_eq (ladderBridge n)]
/-- Laplacian matrix identity `Q(L_n) * Q(L_n)ᵀ = (ladderSimpleGraph n).lapMatrix ℝ`. -/
theorem ladderQ_mul_transpose_eq_lapMatrix (n : ℕ) :
    ladderQ n * (ladderQ n)ᵀ = (ladderSimpleGraph n).lapMatrix ℝ := by
  rw [ladderQ_def, simple_lapMatrix_eq (ladderBridge n)]

end LadderGraph

/-! ### 4. Circular Ladder Graph `CL_n` -/

section CircularLadderGraph

/-- Vertices of `CL_n`: `(i, true)` = `u_{i+1}^+`, `(i, false)` = `u_{i+1}^-`. -/
abbrev CircularLadderVertex (n : ℕ) := Fin n × Bool
/-- Edges of `CL_n`: `inl i = f_i`, `inr (inl i) = e_i^+`, `inr (inr i) = e_i^-`. -/
abbrev CircularLadderEdge (n : ℕ) := Fin n ⊕ (Fin n ⊕ Fin n)

/-- Start vertex (`+1` entry in `Q`) of each edge of `CL_n`. -/
def clSrc {n : ℕ} : CircularLadderEdge n → CircularLadderVertex n
  | .inl i | .inr (.inl i) => (i, true)
  | .inr (.inr i) => (i, false)

/-- End vertex (`-1` entry in `Q`) of each edge of `CL_n`. -/
def clTgt {n : ℕ} : CircularLadderEdge n → CircularLadderVertex n
  | .inl i => (i, false)
  | .inr (.inl i) => (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩, true)
  | .inr (.inr i) => (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩, false)

@[simp] theorem clSrc_inl {n : ℕ} (i : Fin n) : clSrc (.inl i) = (i, true) := by simp [clSrc]
@[simp] theorem clSrc_inr_inl {n : ℕ} (i : Fin n) : clSrc (.inr (.inl i)) = (i, true) := by rfl
@[simp] theorem clSrc_inr_inr {n : ℕ} (i : Fin n) : clSrc (.inr (.inr i)) = (i, false) := by rfl
@[simp] theorem clTgt_inl {n : ℕ} (i : Fin n) : clTgt (.inl i) = (i, false) := by simp [clTgt]
@[simp] theorem clTgt_inr_inl {n : ℕ} (i : Fin n) :
    clTgt (.inr (.inl i)) = (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩, true) := by
  simp [clTgt]
@[simp] theorem clTgt_inr_inr {n : ℕ} (i : Fin n) :
    clTgt (.inr (.inr i)) = (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩, false) := by
  simp [clTgt]
theorem clTgt_inr_inl_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    clTgt (.inr (.inl i)) = (i + 1, true) := by simp [Fin.ext_iff, Fin.val_add]
theorem clTgt_inr_inr_add_one {n : ℕ} [NeZero n] (i : Fin n) :
    clTgt (.inr (.inr i)) = (i + 1, false) := by simp [Fin.ext_iff, Fin.val_add]

/-- Underlying undirected multigraph of `CL_n` (valid for all `1 ≤ n`). -/
def circularLadderMultigraph (n : ℕ) : Graph (CircularLadderVertex n) (CircularLadderEdge n) :=
  toMultigraph clTgt clSrc
theorem circularLadderMultigraph_def (n : ℕ) :
    circularLadderMultigraph n = toMultigraph clTgt clSrc := by rfl
/-- Oriented incidence matrix `Q(CL_n)`. -/
def circularLadderQ (n : ℕ) : Matrix (CircularLadderVertex n) (CircularLadderEdge n) ℝ :=
  directedIncidenceMatrix clTgt clSrc
theorem circularLadderQ_def (n : ℕ) : circularLadderQ n = directedIncidenceMatrix clTgt clSrc :=
  by rfl
@[simp] theorem circularLadderQ_apply (n : ℕ) (v : CircularLadderVertex n)
    (e : CircularLadderEdge n) :
    circularLadderQ n v e = (if v = clSrc e then (1 : ℝ) else 0) - if v = clTgt e then 1 else 0 :=
  by rw [circularLadderQ_def, directedIncidenceMatrix_apply]
/-- Canonical unit-conductance resistor network of `CL_n`. -/
noncomputable def circularLadderNet (n : ℕ) : ResistorNetwork (CircularLadderVertex n) :=
  toResistorNetwork clTgt clSrc
theorem circularLadderNet_def (n : ℕ) : circularLadderNet n = toResistorNetwork clTgt clSrc := by
  rfl
/-- Canonical simple-graph realization of `CL_n` on `Fin n × Bool`. -/
def circularLadderSimpleGraph (n : ℕ) : SimpleGraph (CircularLadderVertex n) :=
  prodBoolGraph (cycleGraph n)
@[simp] theorem circularLadderSimpleGraph_adj (n : ℕ) (u v : CircularLadderVertex n) :
    (circularLadderSimpleGraph n).Adj u v ↔
      ((cycleGraph n).Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by rfl
/-- Decidable adjacency instance for `circularLadderSimpleGraph n`. -/
instance instDecidableRelCircularLadderSimpleGraphAdj (n : ℕ) :
    DecidableRel (circularLadderSimpleGraph n).Adj :=
  fun u v ↦ decidable_of_iff _ (circularLadderSimpleGraph_adj n u v).symm
/-- `circularLadderSimpleGraph n` is isomorphic to the Cartesian box product `C_n □ P_2`. -/
def circularLadderSimpleIsoBoxProd (n : ℕ) :
    circularLadderSimpleGraph n ≃g (cycleGraph n).boxProd (pathGraph 2) :=
  prodBoolIsoBoxProd (cycleGraph n)
@[simp] theorem circularLadderSimpleIsoBoxProd_apply (n : ℕ) (u : CircularLadderVertex n) :
    circularLadderSimpleIsoBoxProd n u = (u.1, if u.2 then (0 : Fin 2) else 1) := by rfl

/-- For `1 ≤ n`, `circularLadderMultigraph n` is connected. -/
theorem circularLadderMultigraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (circularLadderMultigraph n).Connected :=
  prodBool_connected hn clSrc_inl clTgt_inl fun k hk ↦
    ⟨⟨k, by omega⟩, clSrc_inr_inl _, by simp [Nat.mod_eq_of_lt hk]⟩
/-- For `1 ≤ n`, `circularLadderNet n` is connected. -/
theorem circularLadderNet_connected {n : ℕ} (hn : 1 ≤ n) : (circularLadderNet n).Connected := by
  rw [circularLadderNet_def]
  exact (toResistorNetwork_connected_iff clTgt clSrc).mpr (circularLadderMultigraph_connected hn)

private lemma cl_step_adj {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ := by
  have : NeZero n := ⟨by omega⟩
  rw [show (⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin n) = i + 1 from
    Fin.ext (by simp [Fin.val_add]), cycleGraph_adj']
  right; rw [add_sub_cancel_left i 1]; change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)

private lemma circularLadderBridge {n : ℕ} (hn : 3 ≤ n) :
    SimpleBridge (clTgt (n := n)) (clSrc (n := n)) (circularLadderSimpleGraph n) :=
  prodBoolBridge (G := cycleGraph n) (f := fun j : Fin n ↦ j)
    (g := fun j : Fin n ↦ ⟨(j.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩)
    (cl_step_adj hn) (fun _ _ h ↦ h)
    (fun _ _ ⟨h1, h2⟩ ↦ fin_add_one_eq_add_one_ne hn (congrArg Fin.val h1)
      (congrArg Fin.val h2.symm).symm)
    (fun {a b} hab ↦ (cycleGraph_adj'.mp hab).elim
      (fun hsub ↦ .inr ⟨b, rfl, (fin_eq_add_one_of_sub_val (by omega) hsub).symm⟩)
      (fun hsub ↦ .inl ⟨a, rfl, (fin_eq_add_one_of_sub_val (by omega) hsub).symm⟩))
    clSrc_inl clTgt_inl clSrc_inr_inl clTgt_inr_inl clSrc_inr_inr clTgt_inr_inr

/-- For `3 ≤ n`, `circularLadderMultigraph n` is isomorphic to
`Graph.ofSimpleGraph (circularLadderSimpleGraph n)`. -/
noncomputable def circularLadderMultigraphIsoSimple {n : ℕ} (hn : 3 ≤ n) :
    (circularLadderMultigraph n).Iso (Graph.ofSimpleGraph (circularLadderSimpleGraph n)) :=
  mkSimpleMultigraphIso (circularLadderBridge hn)
@[simp] theorem circularLadderMultigraphIsoSimple_vertexEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (x : V(circularLadderMultigraph n)) :
    ((circularLadderMultigraphIsoSimple hn).vertexEquiv x : CircularLadderVertex n) = x.1 := by
  rfl
/-- For `3 ≤ n`, spanning-tree count equality for `CL_n`. -/
theorem circularLadderSpanningTreeCount_eq_simple {n : ℕ} (hn : 3 ≤ n) :
    (circularLadderMultigraph n).spanningTreeCount =
      (circularLadderSimpleGraph n).spanningTreeCount :=
  simple_spanningTreeCount_eq (circularLadderBridge hn)
/-- Effective resistance of `circularLadderNet n` matches `circularLadderSimpleGraph n`. -/
theorem circularLadderResistance_eq_simple {n : ℕ} (hn : 3 ≤ n) (u v : CircularLadderVertex n) :
    (circularLadderNet n).effectiveResistance u v =
      (circularLadderSimpleGraph n).effectiveResistance 1 u v := by
  rw [circularLadderNet_def, effectiveResistance_def,
    simple_resistorNetwork_eq (circularLadderBridge hn)]
/-- For `3 ≤ n`, Kirchhoff index of `circularLadderNet n` matches `circularLadderSimpleGraph n`. -/
theorem circularLadderKirchhoff_eq_simple {n : ℕ} (hn : 3 ≤ n) :
    (circularLadderNet n).kirchhoffIndex = (circularLadderSimpleGraph n).kirchhoffIndex := by
  rw [circularLadderNet_def, kirchhoffIndex_def,
    simple_resistorNetwork_eq (circularLadderBridge hn)]
/-- For `3 ≤ n`, `Q(CL_n) * Q(CL_n)ᵀ = (circularLadderSimpleGraph n).lapMatrix ℝ`. -/
theorem circularLadderQ_mul_transpose_eq_lapMatrix {n : ℕ} (hn : 3 ≤ n) :
    circularLadderQ n * (circularLadderQ n)ᵀ = (circularLadderSimpleGraph n).lapMatrix ℝ := by
  rw [circularLadderQ_def, simple_lapMatrix_eq (circularLadderBridge hn)]

end CircularLadderGraph

/-! ### 5. Mobius Ladder Graph `M_n` -/

section MobiusLadderGraph

/-- Vertices of `M_n`: `0..n-1` = `u_1..u_n`, `n..2n-1` = `v_1..v_n`. -/
abbrev MobiusVertex (n : ℕ) := Fin (2 * n)
/-- Edges of `M_n`: `inl j = e_j` (2n-cycle), `inr i = f_i` (spokes). -/
abbrev MobiusEdge (n : ℕ) := Fin (2 * n) ⊕ Fin n

/-- Start vertex (`+1` entry in `Q`) of each edge of `M_n`. -/
def mlSrc {n : ℕ} : MobiusEdge n → MobiusVertex n
  | .inl j => j
  | .inr i => ⟨i.1, by omega⟩

/-- End vertex (`-1` entry in `Q`) of each edge of `M_n`. -/
def mlTgt {n : ℕ} : MobiusEdge n → MobiusVertex n
  | .inl j => ⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩
  | .inr i => ⟨i.1 + n, by omega⟩

@[simp] theorem mlSrc_inl {n : ℕ} (j : Fin (2 * n)) : mlSrc (.inl j) = j := by rfl
@[simp] theorem mlSrc_inr {n : ℕ} (i : Fin n) : mlSrc (.inr i) = ⟨i.1, by omega⟩ := by rfl
@[simp] theorem mlTgt_inl {n : ℕ} (j : Fin (2 * n)) :
    mlTgt (.inl j) = ⟨(j.1 + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ := by rfl
@[simp] theorem mlTgt_inr {n : ℕ} (i : Fin n) : mlTgt (.inr i) = ⟨i.1 + n, by omega⟩ := by rfl
theorem mlTgt_inl_add_one {n : ℕ} [NeZero (2 * n)] (j : Fin (2 * n)) :
    mlTgt (.inl j) = j + 1 := by simp [Fin.ext_iff, Fin.val_add]

/-- Underlying undirected multigraph of `M_n` (valid for all `1 ≤ n`). -/
def mobiusLadderMultigraph (n : ℕ) : Graph (MobiusVertex n) (MobiusEdge n) :=
  toMultigraph mlTgt mlSrc
theorem mobiusLadderMultigraph_def (n : ℕ) :
    mobiusLadderMultigraph n = toMultigraph mlTgt mlSrc := by rfl
/-- Oriented incidence matrix `Q(M_n)`. -/
def mobiusLadderQ (n : ℕ) : Matrix (MobiusVertex n) (MobiusEdge n) ℝ :=
  directedIncidenceMatrix mlTgt mlSrc
theorem mobiusLadderQ_def (n : ℕ) : mobiusLadderQ n = directedIncidenceMatrix mlTgt mlSrc := by rfl
@[simp] theorem mobiusLadderQ_apply (n : ℕ) (v : MobiusVertex n) (e : MobiusEdge n) :
    mobiusLadderQ n v e = (if v = mlSrc e then (1 : ℝ) else 0) - if v = mlTgt e then 1 else 0 :=
  by rw [mobiusLadderQ_def, directedIncidenceMatrix_apply]
/-- Canonical unit-conductance resistor network of `M_n`. -/
noncomputable def mobiusLadderNet (n : ℕ) : ResistorNetwork (MobiusVertex n) :=
  toResistorNetwork mlTgt mlSrc
theorem mobiusLadderNet_def (n : ℕ) : mobiusLadderNet n = toResistorNetwork mlTgt mlSrc := by rfl

private lemma mobius_mod_symm {n : ℕ} (u v : Fin (2 * n))
    (h : (u.val + n) % (2 * n) = v.val) : (v.val + n) % (2 * n) = u.val := by
  have hu := u.isLt
  by_cases hlt : u.val < n
  · rw [h.symm.trans (Nat.mod_eq_of_lt (by omega)),
      show u.val + n + n = u.val + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  · rw [h.symm.trans (by rw [show u.val + n = (u.val - n) + 2 * n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]),
      show u.val - n + n = u.val by omega, Nat.mod_eq_of_lt hu]

/-- Canonical simple-graph realization of `M_n` on `Fin (2 * n)`. -/
def mobiusLadderSimpleGraph (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj u v := u ≠ v ∧ ((u - v).val = 1 ∨ (v - u).val = 1 ∨ (u.val + n) % (2 * n) = v.val)
  symm := ⟨fun u v h ↦ ⟨h.1.symm,
    h.2.elim (Or.inr ∘ Or.inl) fun h1 ↦ h1.elim Or.inl (Or.inr ∘ Or.inr ∘ mobius_mod_symm u v)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp] theorem mobiusLadderSimpleGraph_adj (n : ℕ) (u v : MobiusVertex n) :
    (mobiusLadderSimpleGraph n).Adj u v ↔
      u ≠ v ∧ ((u - v).val = 1 ∨ (v - u).val = 1 ∨ (u.val + n) % (2 * n) = v.val) := by rfl
theorem mobiusLadderSimpleGraph_adj_of_neZero {n : ℕ} [NeZero (2 * n)] (u v : MobiusVertex n) :
    (mobiusLadderSimpleGraph n).Adj u v ↔
      u ≠ v ∧ (u - v = 1 ∨ v - u = 1 ∨ (u.val + n) % (2 * n) = v.val) := by
  have hn2 : 1 < 2 * n := by have hne := NeZero.ne (2 * n); omega
  have hone : (1 : Fin (2 * n)).val = 1 := Nat.mod_eq_of_lt hn2
  rw [mobiusLadderSimpleGraph_adj]; simp only [Fin.ext_iff, hone]
/-- Decidable adjacency instance for `mobiusLadderSimpleGraph n`. -/
instance instDecidableRelMobiusLadderSimpleGraphAdj (n : ℕ) :
    DecidableRel (mobiusLadderSimpleGraph n).Adj :=
  fun u v ↦ decidable_of_iff _ (mobiusLadderSimpleGraph_adj n u v).symm

/-- For `1 ≤ n`, `mobiusLadderMultigraph n` is connected. -/
theorem mobiusLadderMultigraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLadderMultigraph n).Connected := by
  let v₀ : MobiusVertex n := ⟨0, by omega⟩
  refine toMultigraph_connected_of_base mlTgt mlSrc v₀ fun v ↦ ?_
  have hcyc : ∀ k (hk : k < 2 * n), (mobiusLadderMultigraph n).Reachable v₀ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact Graph.Reachable.refl (Set.mem_univ _)
    | succ k ih =>
      intro hk; refine (ih (by omega)).trans (toMultigraph_reachable_of_edge
        (.inl ⟨k, by omega⟩) (.inl ⟨rfl, ?_⟩))
      simp [Nat.mod_eq_of_lt hk]
  exact hcyc v.1 v.2
/-- For `1 ≤ n`, `mobiusLadderNet n` is connected. -/
theorem mobiusLadderNet_connected {n : ℕ} (hn : 1 ≤ n) : (mobiusLadderNet n).Connected := by
  rw [mobiusLadderNet_def]
  exact (toResistorNetwork_connected_iff mlTgt mlSrc).mpr (mobiusLadderMultigraph_connected hn)

private lemma mobiusLadderBridge {n : ℕ} (hn : 2 ≤ n) :
    SimpleBridge (mlTgt (n := n)) (mlSrc (n := n)) (mobiusLadderSimpleGraph n) where
  hadj e := by
    have : NeZero (2 * n) := ⟨by omega⟩
    rw [mobiusLadderSimpleGraph_adj_of_neZero]
    rcases e with j | i
    · refine ⟨?_, .inr (.inl ?_)⟩
      · rw [mlSrc_inl, mlTgt_inl]; intro h
        have hv := congrArg Fin.val h; dsimp at hv; have hj := j.isLt
        by_cases hjm : j.1 + 1 < 2 * n
        · rw [Nat.mod_eq_of_lt hjm] at hv; omega
        · rw [show j.1 + 1 = 2 * n by omega, Nat.mod_self] at hv; omega
      · rw [mlSrc_inl, mlTgt_inl_add_one]; exact add_sub_cancel_left j 1
    · refine ⟨by simp [Fin.ext_iff]; omega,
        .inr (.inr (by simp [Nat.mod_eq_of_lt (show i.1 + n < 2 * n by omega)]))⟩
  hinj e₁ e₂ h := by
    rw [Sym2.eq_iff] at h
    have hsucc_cross : ∀ (j : Fin (2 * n)) (i : Fin n),
        ((j.1 = i.1 ∧ (j.1 + 1) % (2 * n) = i.1 + n) ∨
         (j.1 = i.1 + n ∧ (j.1 + 1) % (2 * n) = i.1)) → False := fun j i hji ↦ by
      have hj := j.isLt; have hi := i.isLt
      rcases hji with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      · by_cases hjm : j.1 + 1 < 2 * n
        · rw [Nat.mod_eq_of_lt hjm] at h2; omega
        · rw [show j.1 + 1 = 2 * n by omega, Nat.mod_self] at h2; omega
    rcases e₁ with j₁ | i₁ <;> rcases e₂ with j₂ | i₂ <;>
      simp only [mlSrc_inl, mlTgt_inl, mlSrc_inr, mlTgt_inr, Fin.ext_iff] at h
    · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Sum.inl (Fin.ext h1)
      · exact False.elim (fin_add_one_eq_add_one_ne (by omega) h1 h2)
    · exact absurd h (hsucc_cross j₁ i₂)
    · exact absurd (h.imp (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩) (fun ⟨a, b⟩ ↦ ⟨b.symm, a.symm⟩))
        (hsucc_cross j₂ i₁)
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Sum.inr (Fin.ext h1)
      · omega
  hsurj {u v} huv := by
    rcases (mobiusLadderSimpleGraph_adj n u v).mp huv with ⟨_, h1 | h1 | h1⟩
    · exact ⟨.inl v, .inr ⟨rfl, mlTgt_inl v ▸ (fin_eq_add_one_of_sub_val (by omega) h1).symm⟩⟩
    · exact ⟨.inl u, .inl ⟨rfl, mlTgt_inl u ▸ (fin_eq_add_one_of_sub_val (by omega) h1).symm⟩⟩
    · by_cases hlt : u.1 < n
      · refine ⟨.inr ⟨u.1, hlt⟩, .inl ⟨rfl, Fin.ext ?_⟩⟩
        simpa [Nat.mod_eq_of_lt (show u.1 + n < 2 * n by omega)] using h1
      · have hmod : (u.1 + n) % (2 * n) = u.1 - n := by
          rw [show u.1 + n = (u.1 - n) + 2 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        refine ⟨.inr ⟨v.1, by omega⟩, .inr ⟨rfl, Fin.ext ?_⟩⟩
        simp [h1.symm.trans hmod]; omega

/-- For `2 ≤ n`, `mobiusLadderMultigraph n` is isomorphic to
`Graph.ofSimpleGraph (mobiusLadderSimpleGraph n)`. -/
noncomputable def mobiusLadderMultigraphIsoSimple {n : ℕ} (hn : 2 ≤ n) :
    (mobiusLadderMultigraph n).Iso (Graph.ofSimpleGraph (mobiusLadderSimpleGraph n)) :=
  mkSimpleMultigraphIso (mobiusLadderBridge hn)
@[simp] theorem mobiusLadderMultigraphIsoSimple_vertexEquiv_apply {n : ℕ} (hn : 2 ≤ n)
    (x : V(mobiusLadderMultigraph n)) :
    ((mobiusLadderMultigraphIsoSimple hn).vertexEquiv x : MobiusVertex n) = x.1 := by rfl
/-- For `2 ≤ n`, spanning-tree count equality for `M_n`. -/
theorem mobiusLadderSpanningTreeCount_eq_simple {n : ℕ} (hn : 2 ≤ n) :
    (mobiusLadderMultigraph n).spanningTreeCount = (mobiusLadderSimpleGraph n).spanningTreeCount :=
  simple_spanningTreeCount_eq (mobiusLadderBridge hn)
/-- For `2 ≤ n`, effective resistance in `mobiusLadderNet n` matches
`mobiusLadderSimpleGraph n`. -/
theorem mobiusLadderResistance_eq_simple {n : ℕ} (hn : 2 ≤ n) (u v : MobiusVertex n) :
    (mobiusLadderNet n).effectiveResistance u v =
      (mobiusLadderSimpleGraph n).effectiveResistance 1 u v := by
  rw [mobiusLadderNet_def, effectiveResistance_def,
    simple_resistorNetwork_eq (mobiusLadderBridge hn)]
/-- For `2 ≤ n`, Kirchhoff index of `mobiusLadderNet n` matches `mobiusLadderSimpleGraph n`. -/
theorem mobiusLadderKirchhoff_eq_simple {n : ℕ} (hn : 2 ≤ n) :
    (mobiusLadderNet n).kirchhoffIndex = (mobiusLadderSimpleGraph n).kirchhoffIndex := by
  rw [mobiusLadderNet_def, kirchhoffIndex_def, simple_resistorNetwork_eq (mobiusLadderBridge hn)]
/-- For `2 ≤ n`, `Q(M_n) * Q(M_n)ᵀ = (mobiusLadderSimpleGraph n).lapMatrix ℝ`. -/
theorem mobiusLadderQ_mul_transpose_eq_lapMatrix {n : ℕ} (hn : 2 ≤ n) :
    mobiusLadderQ n * (mobiusLadderQ n)ᵀ = (mobiusLadderSimpleGraph n).lapMatrix ℝ := by
  rw [mobiusLadderQ_def, simple_lapMatrix_eq (mobiusLadderBridge hn)]

end MobiusLadderGraph

end Papers.arxiv_2306_10497
