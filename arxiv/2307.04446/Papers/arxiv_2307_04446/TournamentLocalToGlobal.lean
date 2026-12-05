module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Klingelhoefer, Alantha Newman,
   "Bounding the Chromatic Number of Dense Digraphs by Arc Neighborhoods", arXiv:2307.04446,
   https://arxiv.org/abs/2307.04446, DOI: https://doi.org/10.1007/s00493-024-00098-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Domination
public import PaperLib.Combinatorics.Digraph.Metric

/-!
# Arc Local-to-Global Chromatic Bounds for Tournaments

This module formalizes Sections 1–2 of Klingelhoefer and Newman (*Bounding the Chromatic Number of
Dense Digraphs by Arc Neighborhoods*, arXiv:2307.04446), together with reusable spanning-subdigraph
generalizations (`D ≤ T`) for Section 3:

1. **Arc-bounded digraphs (`IsArcBounded`)**: extended and finite characterizations, monotonicity,
   converse invariance, `0`-arc-bounded tournament transitivity, and `Fin 3` witness.
2. **Shortest paths, path domination, mod-5 coloring, and local coloring lemmas**:
   `IsShortestPath`, `isTournament_dom_by_path`, reusable mod-5 coloring for `D ≤ T`, shortest-path
   slice, two-vertex neighborhood, and dominating–absorbing bounds (`1 ≤ t` and all-`t`
   `max (5 * t) 1`), plus `t = 0` erratum counterexamples.
3. **Between-sets, Hamiltonian-cycle covering, and jewel-chains**: `betweenSet`, Camion
   Hamiltonian-cycle covering, `IsJewelChain`, absence of backward arcs, and maximality.
4. **Main tournament theorems**: `tournamentNeighBound`, `tournamentArcBound`, jewel neighborhood
   bound, arc local-to-global theorem, and out-neighborhood corollary.

## Main declarations

- `IsArcBounded`, `isArcBounded_iff_chromaticNumber`,
  `isTournament_isTrans_of_isArcBounded_zero`,
  `isTournament_chromaticNumber_le_one_of_isArcBounded_zero`,
  `cycTournamentFinThree_isArcBounded_witness`
- `IsShortestPath`, `exists_isShortestPath_of_isStronglyConnected`,
  `IsShortestPath.edist_eq`, `IsShortestPath.not_adj_of_add_two_le`,
  `IsShortestPath.not_adj_arcNeighborSet_of_add_five_le`,
  `isTournament_dom_by_path`,
  `isTournament_chromaticNumber_induce_in_inter_out_le_five_mul`
- `isTournament_chromaticNumber_shortestPath_slice_le`, `_max`,
  `exists_fin_two_counterexample_lem_color5_zero`,
  `isTournament_chromaticNumber_le_of_out_in_neighborhood_bound`, `_max`,
  `exists_fin_one_counterexample_lem_KN23_zero`,
  `isTournament_chromaticNumber_le_of_dom_absorb`, `_max`,
  `exists_fin_one_counterexample_lem_dom_bounded_zero`
- `betweenSet`, `isTournament_chromaticNumber_induce_betweenSet_le`,
  `IsJewelChain`, `IsJewelChain.isCompletePair_of_lt`,
  `IsJewelChain.exists_maximal_of_exists_isCluster`
- `tournamentNeighBound`, `tournamentArcBound`,
  `isTournament_exists_out_in_neighborhood_bound_of_hasJewel`,
  `isTournament_chromaticNumber_le_tournamentArcBound`,
  `exists_chromaticNumber_bound_of_isArcBounded_tournament`,
  `exists_chromaticNumber_bound_of_outNeighborhood_bound_tournament`

## Source correspondence

- `main.tex`: `\label{thm:hltw}`
  (`exists_chromaticNumber_bound_of_outNeighborhood_bound_tournament`); `\label{thm:ours}`,
  `\label{thm:edge_loc_to_glob}` (`IsArcBounded`, `tournamentArcBound`,
  `isTournament_chromaticNumber_le_tournamentArcBound`,
  `exists_chromaticNumber_bound_of_isArcBounded_tournament`); `\label{lem:dom-by-path}`
  (`isTournament_dom_by_path`); `\label{lem:color5}`
  (`isTournament_chromaticNumber_shortestPath_slice_le`, `_max`); `\label{lem:KN23}`
  (`isTournament_chromaticNumber_le_of_out_in_neighborhood_bound`, `_max`);
  `\label{lem:dom_bounded}` (`isTournament_chromaticNumber_le_of_dom_absorb`, `_max`);
  `\label{obs:jewel}`, `\label{clm:backarc}` (`IsJewelChain`,
  `IsJewelChain.isCompletePair_of_lt`); `\label{clm:paths}`
  (`isTournament_chromaticNumber_induce_in_inter_out_le_five_mul`); `\label{lem:main}`
  (`tournamentNeighBound`, `isTournament_exists_out_in_neighborhood_bound_of_hasJewel`).

## Formalization Notes

In `main.tex`, and
`\label{lem:dom_bounded}` omit `1 ≤ t` and fail at `t = 0` on nonempty transitive tournaments.
We prove both `1 ≤ t` and all-`t` `max (5 * t) 1` bounds, plus counterexamples at `t = 0`
(`exists_fin_two_counterexample_lem_color5_zero`, `exists_fin_one_counterexample_lem_KN23_zero`,
`exists_fin_one_counterexample_lem_dom_bounded_zero`).
-/

@[expose] public section

namespace Digraph
export PaperLib.Digraph (IsDominatingSet)
end Digraph

open Digraph Finset Function Relation

universe u

namespace Papers.arxiv_2307_04446

/-! ### 1. Arc-Bounded Digraphs -/

section ArcBounded
variable {V W : Type*}

private lemma echromaticNumber_le_of_hom {D : Digraph V} {E : Digraph W} (φ : D.Hom E) :
    D.echromaticNumber ≤ E.echromaticNumber :=
  le_echromaticNumber_iff_acyclicColorable.mpr fun _ ⟨c, hc⟩ ↦
    echromaticNumber_le_iff_acyclicColorable.mpr ⟨c ∘ φ, fun a ↦
      let ψ : (D.induce ((c ∘ φ) ⁻¹' {a})).Hom (E.induce (c ⁻¹' {a})) :=
        ⟨fun x ↦ ⟨φ x.1, x.2⟩, fun h ↦ induce_adj.mpr (φ.map_rel (induce_adj.mp h))⟩
      ψ.isAcyclic_of_codomain (hc a)⟩

private def isoInduceUniv (D : Digraph V) : (D.induce Set.univ).Iso D where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := by simp [induce_adj]

/-- A digraph `D` is `t`-arc-bounded if the arc-neighborhood `D.arcNeighborSet u v` of every arc
`(u, v)` of `D` has extended chromatic number at most `t`. -/
def IsArcBounded (D : Digraph V) (t : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).echromaticNumber ≤ t
lemma isArcBounded_def (D : Digraph V) (t : ℕ) :
    IsArcBounded D t =
      ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).echromaticNumber ≤ t := rfl
@[grind =] theorem isArcBounded_iff {D : Digraph V} {t : ℕ} :
    IsArcBounded D t ↔
      ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).echromaticNumber ≤ t := .rfl

/-- On a finite loopless digraph, `IsArcBounded D t` is equivalent to bounding the `ℕ`-valued
chromatic number of every arc-neighborhood by `t`. -/
theorem isArcBounded_iff_chromaticNumber [Finite V] {D : Digraph V} (hD : D.IsLoopless) {t : ℕ} :
    IsArcBounded D t ↔
      ∀ ⦃u v : V⦄, D.Adj u v → (D.induce (D.arcNeighborSet u v)).chromaticNumber ≤ t :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by
    rw [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce _), Nat.cast_le]

/-- Being `t`-arc-bounded is hereditary under taking induced subdigraphs. -/
theorem IsArcBounded.induce {D : Digraph V} {t : ℕ} (h : IsArcBounded D t) (S : Set V) :
    IsArcBounded (D.induce S) t := fun u v huv ↦
  let φ : ((D.induce S).induce ((D.induce S).arcNeighborSet u v)).Hom
      (D.induce (D.arcNeighborSet u.1 v.1)) :=
    ⟨fun x ↦ ⟨x.1.1, by simpa [arcNeighborSet_induce] using x.2⟩,
      fun hxy ↦ by simpa [induce_adj] using hxy⟩
  (echromaticNumber_le_of_hom φ).trans (h (induce_adj.mp huv))

/-- Monotonicity of `IsArcBounded` in the threshold `t`. -/
theorem IsArcBounded.mono {D : Digraph V} {t₁ t₂ : ℕ} (h : IsArcBounded D t₁) (hle : t₁ ≤ t₂) :
    IsArcBounded D t₂ := fun _ _ huv ↦ (h huv).trans (Nat.cast_le.mpr hle)

@[simp] theorem isArcBounded_reverse_iff {D : Digraph V} {t : ℕ} :
    IsArcBounded D.reverse t ↔ IsArcBounded D t := by
  have fwd : ∀ E : Digraph V, IsArcBounded E t → IsArcBounded E.reverse t := fun E h u v huv ↦ by
    have := h ((reverse_adj E u v).mp huv)
    rwa [arcNeighborSet_reverse, ← reverse_induce, echromaticNumber_reverse]
  exact ⟨fun h ↦ by simpa using fwd D.reverse h, fwd D⟩

/-- Every `0`-arc-bounded tournament has no cyclic triangles and is therefore transitive. -/
theorem isTournament_isTrans_of_isArcBounded_zero {T : Digraph V} (hT : T.IsTournament)
    (h0 : IsArcBounded T 0) : IsTrans V T.Adj :=
  hT.isTrans_iff_not_exists_isCyclicTriangle.mpr fun ⟨_, _, _, w, _, _, _, _, huv, hvw, hwu⟩ ↦
    (acyclicColorable_zero_iff.mp
      ((echromaticNumber_le_iff_acyclicColorable (n := 0)).mp (h0 huv))).false ⟨w, hvw, hwu⟩

private lemma isArcBounded_zero_ofLinearOrder (l : LinearOrder V) :
    IsArcBounded (ofLinearOrder l) 0 := fun _ _ huv ↦
  (echromaticNumber_le_iff_acyclicColorable (n := 0)).mpr <| acyclicColorable_zero_iff.mpr
    ⟨fun w ↦ @lt_asymm V l.toPreorder _ _ huv (@lt_trans V l.toPreorder _ _ _
      (mem_arcNeighborSet_iff.mp w.2).1 (mem_arcNeighborSet_iff.mp w.2).2)⟩

/-- Every `0`-arc-bounded tournament on an arbitrary vertex type has chromatic number at most `1`.
-/
theorem isTournament_chromaticNumber_le_one_of_isArcBounded_zero {T : Digraph V}
    (hT : T.IsTournament) (h0 : IsArcBounded T 0) : T.chromaticNumber ≤ 1 := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · exact (hT.chromaticNumber_eq_one_of_isTrans
      (isTournament_isTrans_of_isArcBounded_zero hT h0)).le

/-- Nontrivial positive and negative witnesses on `Fin 3` for `IsArcBounded`. -/
theorem cycTournamentFinThree_isArcBounded_witness :
    IsArcBounded cycTournamentFinThree 1 ∧ ¬ IsArcBounded cycTournamentFinThree 0 := by
  refine ⟨fun u v _ ↦ (echromaticNumber_le_iff_acyclicColorable (n := 1)).mpr
      (acyclicColorable_one_iff.mpr fun x hx ↦ ?_), fun h0 ↦ not_isTrans_cycTournamentFinThree
      (isTournament_isTrans_of_isArcBounded_zero isTournament_cycTournamentFinThree h0)⟩
  have hsub : Subsingleton (cycTournamentFinThree.arcNeighborSet u v) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
      rw [mem_arcNeighborSet_iff] at ha hb
      fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> simp_all⟩
  obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hx
  have hxy' : cycTournamentFinThree.Adj x.1 y.1 := induce_adj.mp hxy
  rw [Subsingleton.elim x y] at hxy'
  exact isTournament_cycTournamentFinThree.isLoopless.not_adj_self y.1 hxy'

end ArcBounded

/-! ### 2. Shortest Paths, Path Domination, Mod-5 Coloring, and Local Coloring Lemmas -/

section ShortestPathsAndMod5
variable {V : Type*}

/-- A sequence `p : Fin (k + 1) → V` is a shortest directed path in `D` if consecutive vertices
are joined by arcs of `D` and `D.edist (p 0) (p (Fin.last k)) = k`. -/
def IsShortestPath (D : Digraph V) {k : ℕ} (p : Fin (k + 1) → V) : Prop :=
  (∀ i : Fin k, D.Adj (p i.castSucc) (p i.succ)) ∧ D.edist (p 0) (p (Fin.last k)) = k
lemma isShortestPath_def (D : Digraph V) {k : ℕ} (p : Fin (k + 1) → V) :
    IsShortestPath D p =
      ((∀ i : Fin k, D.Adj (p i.castSucc) (p i.succ)) ∧ D.edist (p 0) (p (Fin.last k)) = k) := rfl
@[grind =] theorem isShortestPath_iff {D : Digraph V} {k : ℕ} {p : Fin (k + 1) → V} :
    IsShortestPath D p ↔
      (∀ i : Fin k, D.Adj (p i.castSucc) (p i.succ)) ∧ D.edist (p 0) (p (Fin.last k)) = k := .rfl

private lemma edist_le_sub_of_chain {D : Digraph V} {k : ℕ} {p : Fin (k + 1) → V}
    (hp : ∀ i : Fin k, D.Adj (p i.castSucc) (p i.succ)) {a b : Fin (k + 1)} (hab : a ≤ b) :
    D.edist (p a) (p b) ≤ ((b.1 - a.1 : ℕ) : ℕ∞) := by
  have haux : ∀ (d : ℕ) (a b : Fin (k + 1)), a.1 + d = b.1 → D.edist (p a) (p b) ≤ d := by
    intro d; induction d with
    | zero => intro a b h; simp [show a = b from Fin.ext (by omega)]
    | succ d ih =>
      intro a b h; let c : Fin (k + 1) := ⟨a.1 + d, by omega⟩
      have hcb : D.Adj (p c) (p b) := by
        simpa [show (⟨a.1 + d, by omega⟩ : Fin k).castSucc = c from Fin.ext rfl,
          show (⟨a.1 + d, by omega⟩ : Fin k).succ = b from Fin.ext (by simp; omega)]
          using hp ⟨a.1 + d, by omega⟩
      exact (D.edist_triangle _ _ _).trans <| (add_le_add (ih a c rfl) (edist_le_of_adj hcb)
        ).trans_eq (by rw [Nat.cast_add, Nat.cast_one])
  exact haux (b.1 - a.1) a b (Nat.add_sub_of_le hab)

/-- Along a shortest directed path `p`, the extended distance from `p a` to `p b` (`a ≤ b`) is
exactly `b.1 - a.1`. -/
theorem IsShortestPath.edist_eq {D : Digraph V} {k : ℕ} {p : Fin (k + 1) → V}
    (hp : IsShortestPath D p) {a b : Fin (k + 1)} (hab : a ≤ b) :
    D.edist (p a) (p b) = ((b.1 - a.1 : ℕ) : ℕ∞) := by
  have hle : D.edist (p a) (p b) ≤ ((b.1 - a.1 : ℕ) : ℕ∞) := edist_le_sub_of_chain hp.1 hab
  have h0a : D.edist (p 0) (p a) ≤ (a.1 : ℕ∞) := by
    simpa using edist_le_sub_of_chain hp.1 (Fin.zero_le a)
  have hbk : D.edist (p b) (p (Fin.last k)) ≤ ((k - b.1 : ℕ) : ℕ∞) := by
    simpa using edist_le_sub_of_chain hp.1 (Fin.le_last b)
  lift D.edist (p a) (p b) to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle with d hd
  have htri : (k : ℕ∞) ≤ (a.1 : ℕ∞) + (d : ℕ∞) + ((k - b.1 : ℕ) : ℕ∞) :=
    hp.2.symm.trans_le <| (D.edist_triangle _ _ _).trans <|
      (add_le_add_right (D.edist_triangle _ _ _) _).trans <|
        (add_le_add h0a (add_le_add (hd ▸ le_rfl) hbk)).trans_eq (add_assoc _ _ _).symm
  have hge : k ≤ a.1 + d + (k - b.1) := by exact_mod_cast htri
  have hd_le : d ≤ b.1 - a.1 := by exact_mod_cast hle
  have : a.1 ≤ b.1 := hab; have : b.1 ≤ k := Nat.le_of_lt_succ b.2
  exact congrArg Nat.cast (by omega : d = b.1 - a.1)

/-- Every shortest directed path is vertex-injective. -/
theorem IsShortestPath.injective {D : Digraph V} {k : ℕ} {p : Fin (k + 1) → V}
    (hp : IsShortestPath D p) : Injective p := by
  have hle_eq : ∀ {x y : Fin (k + 1)}, x ≤ y → p x = p y → x = y := fun {x y} hxy heq ↦ by
    have : y.1 - x.1 = 0 := Nat.cast_eq_zero.mp (by rw [← hp.edist_eq hxy, heq, edist_self])
    have : x.1 ≤ y.1 := hxy; exact Fin.ext (by omega)
  intro a b hab; rcases le_total a b with h | h
  exacts [hle_eq h hab, (hle_eq h hab.symm).symm]

/-- A shortest directed path has no forward chords: `a.1 + 2 ≤ b.1 → ¬ D.Adj (p a) (p b)`. -/
theorem IsShortestPath.not_adj_of_add_two_le {D : Digraph V} {k : ℕ} {p : Fin (k + 1) → V}
    (hp : IsShortestPath D p) {a b : Fin (k + 1)} (hab : a.1 + 2 ≤ b.1) : ¬ D.Adj (p a) (p b) := by
  intro hadj
  have : b.1 - a.1 ≤ 1 := by
    exact_mod_cast
      (hp.edist_eq (Fin.le_iff_val_le_val.mpr (by omega))).symm.trans_le (edist_le_of_adj hadj)
  omega

/-- Every pair `(u, v)` in a strongly connected digraph is joined by a shortest directed path
`p : Fin (D.dist u v + 1) → V` with `p 0 = u` and `p (Fin.last (D.dist u v)) = v`. -/
theorem exists_isShortestPath_of_isStronglyConnected {D : Digraph V} (hD : D.IsStronglyConnected)
    (u v : V) :
    ∃ p : Fin (D.dist u v + 1) → V,
      IsShortestPath D p ∧ p 0 = u ∧ p (Fin.last (D.dist u v)) = v := by
  obtain ⟨q, -, hqlen⟩ := hD.exists_isPath_length_eq_dist u v
  have hvlen : q.vertices.length = D.dist u v + 1 :=
    (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v q).trans (congrArg (· + 1) hqlen)
  let p : Fin (D.dist u v + 1) → V := fun i ↦ q.vertices[i.1]'(by omega)
  have hp0 : p 0 = u := @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ u v q
  have hplast : p (Fin.last (D.dist u v)) = v := by
    have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ u v q
      (@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ u v q)
    rw [List.getLast_eq_getElem] at hgl; simpa [p, Fin.last, hvlen] using hgl
  refine ⟨p, ⟨fun i ↦ ?_, by rw [hp0, hplast, hD.natCast_dist_eq_edist u v]⟩, hp0, hplast⟩
  simpa [p] using List.isChain_iff_getElem.mp (isChain_vertices q) i.1 (by omega)

/-- Nontrivial positive and negative witnesses on `Fin 3` for `IsShortestPath`. -/
theorem cycTournamentFinThree_isShortestPath_witness :
    IsShortestPath cycTournamentFinThree (k := 1) ![0, 1] ∧
      ¬ IsShortestPath cycTournamentFinThree (k := 1) ![0, 2] :=
  ⟨⟨fun i ↦ by fin_cases i; decide, edist_eq_one_of_adj_of_ne (by decide) (by decide)⟩,
    fun h ↦ absurd (h.1 0) (by decide)⟩

/-- **Path-domination lemma** for tournaments along a shortest path `p` of length `k`:
(1) `N⁻(p 0) ∩ N⁺(p k) ⊆ ⋃ i, N(e_i)`; (2) if `3 ≤ k`, every `p j` lies in some `N(e_i)`;
(3) if `k = 2`, `p 0 ∈ N(p 1, p 2)` and `p 2 ∈ N(p 0, p 1)`. -/
theorem isTournament_dom_by_path {T : Digraph V} (hT : T.IsTournament) {k : ℕ}
    {p : Fin (k + 1) → V} (hp : IsShortestPath T p) :
    (∀ v ∈ T.inNeighborSet (p 0) ∩ T.outNeighborSet (p (Fin.last k)),
        ∃ i : Fin k, v ∈ T.arcNeighborSet (p i.castSucc) (p i.succ)) ∧
      (3 ≤ k → ∀ j : Fin (k + 1),
        ∃ i : Fin k, p j ∈ T.arcNeighborSet (p i.castSucc) (p i.succ)) ∧
      (∀ hk : k = 2,
        p 0 ∈ T.arcNeighborSet (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) ∧
        p ⟨2, by omega⟩ ∈ T.arcNeighborSet (p 0) (p ⟨1, by omega⟩)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hv0, hvk⟩
    rw [mem_inNeighborSet_iff] at hv0; rw [mem_outNeighborSet_iff] at hvk
    let A : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ T.Adj v (p j)
    have h0A : (0 : Fin (k + 1)) ∈ A := by simp [A, hv0]
    let m := A.max' ⟨0, h0A⟩
    have hm_adj : T.Adj v (p m) := (Finset.mem_filter.mp (Finset.max'_mem A ⟨0, h0A⟩)).2
    have hm_lt : m.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ m.2) fun h ↦
      hT.isOriented.not_adj_symm hvk ((Fin.ext h : m = Fin.last k) ▸ hm_adj)
    let i : Fin k := ⟨m.1, hm_lt⟩
    have hnot_succ : ¬ T.Adj v (p i.succ) := fun hadj ↦ by
      have hle : i.succ.1 ≤ m.1 := Finset.le_max' A i.succ (by simp [A, hadj])
      simp only [Fin.val_succ, i] at hle; omega
    have hv_ne : v ≠ p i.succ := fun heq ↦
      hT.isOriented.not_adj_symm (hp.1 i) (by rwa [show i.castSucc = m from Fin.ext rfl, ← heq])
    exact ⟨i, mem_arcNeighborSet_iff.mpr ⟨(hT.adj_iff_not_adj hv_ne.symm).mpr hnot_succ,
      (show i.castSucc = m from Fin.ext rfl).symm ▸ hm_adj⟩⟩
  · intro hk j
    by_cases hj : j.1 + 2 ≤ k
    · let i : Fin k := ⟨j.1 + 1, by omega⟩
      exact ⟨i, mem_arcNeighborSet_iff.mpr
        ⟨(hT.adj_iff_not_adj (hp.injective.ne fun h ↦ by
            have := congrArg Fin.val h; simp [i] at this; omega)).mpr
            (hp.not_adj_of_add_two_le (by simp [i])),
          by simpa [show (⟨j.1, by omega⟩ : Fin k).castSucc = j from Fin.ext rfl,
            show (⟨j.1, by omega⟩ : Fin k).succ = i.castSucc from Fin.ext (by simp [i])]
            using hp.1 ⟨j.1, by omega⟩⟩⟩
    · let i : Fin k := ⟨j.1 - 2, by omega⟩
      exact ⟨i, mem_arcNeighborSet_iff.mpr
        ⟨by simpa [show (⟨j.1 - 1, by omega⟩ : Fin k).castSucc = i.succ from
              Fin.ext (by simp [i]; omega),
            show (⟨j.1 - 1, by omega⟩ : Fin k).succ = j from Fin.ext (by simp; omega)]
            using hp.1 ⟨j.1 - 1, by omega⟩,
          (hT.adj_iff_not_adj (hp.injective.ne fun h ↦ by
            have := congrArg Fin.val h; simp [i] at this; omega)).mpr
            (hp.not_adj_of_add_two_le (by simp [i]; omega))⟩⟩
  · intro hk
    have h20 : T.Adj (p ⟨2, by omega⟩) (p 0) :=
      (hT.adj_iff_not_adj (hp.injective.ne (by simp [Fin.ext_iff]))).mpr
        (hp.not_adj_of_add_two_le (by simp))
    exact ⟨mem_arcNeighborSet_iff.mpr ⟨h20, by
        simpa [show (⟨0, by omega⟩ : Fin k).castSucc = 0 from Fin.ext rfl,
          show (⟨0, by omega⟩ : Fin k).succ = ⟨1, by omega⟩ from Fin.ext rfl]
          using hp.1 ⟨0, by omega⟩⟩,
      mem_arcNeighborSet_iff.mpr ⟨by
        simpa [show (⟨1, by omega⟩ : Fin k).castSucc = ⟨1, by omega⟩ from Fin.ext rfl,
          show (⟨1, by omega⟩ : Fin k).succ = ⟨2, by omega⟩ from Fin.ext rfl]
          using hp.1 ⟨1, by omega⟩, h20⟩⟩

/-- Along any shortest directed path `p`, there is no arc from the arc-neighborhood of the `i`-th
arc to the arc-neighborhood of the `j`-th arc whenever `i.1 + 5 ≤ j.1`. -/
theorem IsShortestPath.not_adj_arcNeighborSet_of_add_five_le {D : Digraph V} {k : ℕ}
    {p : Fin (k + 1) → V} (hp : IsShortestPath D p) {i j : Fin k} (hij : i.1 + 5 ≤ j.1)
    {x y : V} (hx : x ∈ D.arcNeighborSet (p i.castSucc) (p i.succ))
    (hy : y ∈ D.arcNeighborSet (p j.castSucc) (p j.succ)) : ¬ D.Adj x y := by
  intro hxy
  have h1 : D.edist (p 0) (p i.succ) ≤ ((i.1 + 1 : ℕ) : ℕ∞) := by
    simpa using edist_le_sub_of_chain hp.1 (Fin.zero_le i.succ)
  have h5 : D.edist (p j.castSucc) (p (Fin.last k)) ≤ ((k - j.1 : ℕ) : ℕ∞) := by
    simpa using edist_le_sub_of_chain hp.1 (Fin.le_last j.castSucc)
  have htot : (k : ℕ∞) ≤ ((i.1 + 1 + 1 + 1 + 1 + (k - j.1) : ℕ) : ℕ∞) :=
    hp.2.symm.trans_le <| (D.edist_triangle _ _ _).trans <|
      (add_le_add_right ((D.edist_triangle _ _ _).trans <| add_le_add_right
        ((D.edist_triangle _ _ _).trans <| add_le_add_right (D.edist_triangle _ _ _) _) _) _).trans
      <| (add_le_add h1 (add_le_add (edist_le_of_adj (mem_arcNeighborSet_iff.mp hx).1)
        (add_le_add (edist_le_of_adj hxy) (add_le_add
          (edist_le_of_adj (mem_arcNeighborSet_iff.mp hy).2) h5)))).trans_eq (by push_cast; ac_rfl)
  have : k ≤ i.1 + 1 + 1 + 1 + 1 + (k - j.1) := by exact_mod_cast htot
  omega

private lemma acyclicColorable_five_mul_of_subset_iUnion_arcNeighborSet {T D : Digraph V}
    (hDT : D ≤ T) {k d : ℕ} {p : Fin (k + 1) → V} (hp : IsShortestPath T p)
    (harc : ∀ i : Fin k,
      (D.induce (T.arcNeighborSet (p i.castSucc) (p i.succ))).AcyclicColorable d)
    {S : Set V} (hS : S ⊆ ⋃ i : Fin k, T.arcNeighborSet (p i.castSucc) (p i.succ)) :
    (D.induce S).AcyclicColorable (5 * d) := by
  choose col hcol using harc
  choose idx hidx using fun w : S ↦ Set.mem_iUnion.mp (hS w.2)
  let f : S → Fin (5 * d) := fun w ↦
    finProdFinEquiv (⟨(idx w).1 % 5, Nat.mod_lt _ (by omega)⟩, col (idx w) ⟨w.1, hidx w⟩)
  refine ⟨f, fun a x₀ hx₀ ↦ ?_⟩
  obtain ⟨⟨r, b₀⟩, rfl⟩ := finProdFinEquiv.surjective a
  let R := ((D.induce S).induce (f ⁻¹' {finProdFinEquiv (r, b₀)})).Adj
  have hmod_eq : ∀ u : f ⁻¹' {finProdFinEquiv (r, b₀)}, (idx u.1).1 % 5 = r.1 := fun u ↦
    congrArg Fin.val (congrArg Prod.fst (finProdFinEquiv.injective u.2))
  have hmono : ∀ {u v : f ⁻¹' {finProdFinEquiv (r, b₀)}}, R u v → (idx v.1).1 ≤ (idx u.1).1 := by
    intro u v huv; by_contra hlt
    exact hp.not_adj_arcNeighborSet_of_add_five_le
      (by have := hmod_eq u; have := hmod_eq v; omega) (hidx u.1) (hidx v.1)
      (hDT (by simpa [R, induce_adj] using huv))
  have hmono_rt : ∀ {u v : f ⁻¹' {finProdFinEquiv (r, b₀)}},
      ReflTransGen R u v → (idx v.1).1 ≤ (idx u.1).1 := fun huv ↦ by
    induction huv with | refl => exact le_rfl | tail _ hstep ih => exact (hmono hstep).trans ih
  let i₀ : Fin k := idx x₀.1
  have hcol_eq : ∀ (u : f ⁻¹' {finProdFinEquiv (r, b₀)}) (hu : idx u.1 = i₀),
      col i₀ ⟨u.1.1, hu ▸ hidx u.1⟩ = b₀ := fun u hu ↦
    ((by rintro _ rfl; rfl : ∀ (i' : Fin k) (h : idx u.1 = i'),
      col i' ⟨u.1.1, h ▸ hidx u.1⟩ = col (idx u.1) ⟨u.1.1, hidx u.1⟩) i₀ hu).trans
      (congrArg Prod.snd (finProdFinEquiv.injective u.2))
  have hlift : ∀ {y z : f ⁻¹' {finProdFinEquiv (r, b₀)}},
      TransGen R y z → ReflTransGen R x₀ y → ReflTransGen R z x₀ →
      ∀ (hy : idx y.1 = i₀) (hz : idx z.1 = i₀),
        TransGen ((D.induce (T.arcNeighborSet (p i₀.castSucc) (p i₀.succ))).induce
          (col i₀ ⁻¹' {b₀})).Adj
          ⟨⟨y.1.1, hy ▸ hidx y.1⟩, hcol_eq y hy⟩ ⟨⟨z.1.1, hz ▸ hidx z.1⟩, hcol_eq z hz⟩ := by
    intro y z hyz; induction hyz with
    | @single z hadj => intro _ _ _ _; exact .single (by simpa [R, induce_adj] using hadj)
    | @tail w z hyw hwz ih =>
      intro hxy hzx hy _
      have hw : idx w.1 = i₀ := Fin.ext (le_antisymm
        (hmono_rt (hxy.trans hyw.to_reflTransGen)) (hmono_rt (ReflTransGen.head hwz hzx)))
      exact (ih hxy (ReflTransGen.head hwz hzx) hy hw).tail (by simpa [R, induce_adj] using hwz)
  exact hcol i₀ b₀ ⟨⟨x₀.1.1, hidx x₀.1⟩, hcol_eq x₀ rfl⟩ (hlift hx₀ .refl .refl rfl rfl)

/-- **Reusable mod-5 coloring bound** for spanning subdigraphs `D ≤ T` of a strongly connected
finite tournament `T`: if every arc-neighborhood of `T` has `D`-chromatic number at most `d`, then
`T.inNeighborSet u ∩ T.outNeighborSet v` has `D`-chromatic number at most `5 * d`. -/
theorem isTournament_chromaticNumber_induce_in_inter_out_le_five_mul [Finite V] {T D : Digraph V}
    (hT : T.IsTournament) (hT_sc : T.IsStronglyConnected) (hDT : D ≤ T) {d : ℕ}
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d)
    (u v : V) :
    (D.induce (T.inNeighborSet u ∩ T.outNeighborSet v)).chromaticNumber ≤ 5 * d := by
  obtain ⟨p, hp, hp0, hplast⟩ := exists_isShortestPath_of_isStronglyConnected hT_sc u v
  have hDloop : D.IsLoopless := hT.isLoopless.anti hDT
  rw [Digraph.chromaticNumber_le_iff_acyclicColorable (hDloop.induce _)]
  exact acyclicColorable_five_mul_of_subset_iUnion_arcNeighborSet hDT hp
    (fun i ↦ (Digraph.chromaticNumber_le_iff_acyclicColorable (hDloop.induce _)).mp
      (harc (hp.1 i)))
    fun w hw ↦ Set.mem_iUnion.mpr ((isTournament_dom_by_path hT hp).1 w
      ⟨by rw [hp0]; exact hw.1, by rw [hplast]; exact hw.2⟩)

/-- **Shortest-path slice coloring (`1 ≤ t`)**: in a finite `t`-arc-bounded tournament `T`
(`1 ≤ t`), any shortest path slice `(N⁻(p 0) ∩ N⁺(p (Fin.last k))) ∪ range p` has chromatic
number at most `5 * t`. -/
theorem isTournament_chromaticNumber_shortestPath_slice_le [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {t : ℕ} (ht : 1 ≤ t) (harc : IsArcBounded T t) {k : ℕ}
    {p : Fin (k + 1) → V} (hp : IsShortestPath T p) :
    (T.induce ((T.inNeighborSet (p 0) ∩ T.outNeighborSet (p (Fin.last k))) ∪
      Set.range p)).chromaticNumber ≤ 5 * t := by
  have harc_nat := (isArcBounded_iff_chromaticNumber hT.isLoopless).mp harc
  let S : Set V := (T.inNeighborSet (p 0) ∩ T.outNeighborSet (p (Fin.last k))) ∪ Set.range p
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · have hsub : S ⊆ {p 0} := by
        rintro w (⟨h1, h2⟩ | ⟨j, rfl⟩)
        · exact (hT.isOriented.not_adj_symm (mem_outNeighborSet_iff.mp h2)
            (mem_inNeighborSet_iff.mp h1)).elim
        · fin_cases j; rfl
      exact (chromaticNumber_induce_mono hT.isLoopless hsub).trans <|
        (chromaticNumber_induce_le_ncard hT.isLoopless _).trans (by rw [Set.ncard_singleton]; omega)
    · have hsub : S ⊆ T.arcNeighborSet (p 0) (p (Fin.last 1)) ∪ Set.range p := by
        rintro w (hw | hw)
        · obtain ⟨i, hi⟩ := (isTournament_dom_by_path hT hp).1 w hw; fin_cases i; exact .inl hi
        · exact .inr hw
      have hcard : (Set.range p).ncard ≤ 2 :=
        (Set.ncard_le_ncard (by rintro _ ⟨j, rfl⟩; fin_cases j <;> simp :
          Set.range p ⊆ {p 0, p 1}) (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans
          (by simp))
      have hle := (chromaticNumber_induce_mono hT.isLoopless hsub).trans <|
        (chromaticNumber_induce_union_le hT.isLoopless _ _).trans <|
          Nat.add_le_add (harc_nat (hp.1 0))
            ((chromaticNumber_induce_le_ncard hT.isLoopless _).trans hcard)
      change (T.induce S).chromaticNumber ≤ 5 * t; omega
    · let e0 : Set V := T.arcNeighborSet (p 0) (p ⟨1, by omega⟩)
      let e1 : Set V := T.arcNeighborSet (p ⟨1, by omega⟩) (p ⟨2, by omega⟩)
      have hsub : S ⊆ (e0 ∪ e1) ∪ {p ⟨1, by omega⟩} := by
        rintro w (hw | ⟨j, rfl⟩)
        · obtain ⟨i, hi⟩ := (isTournament_dom_by_path hT hp).1 w hw
          fin_cases i; exacts [.inl (.inl hi), .inl (.inr hi)]
        · obtain ⟨h0, h2⟩ := (isTournament_dom_by_path hT hp).2.2 rfl
          fin_cases j; exacts [.inl (.inr h0), .inr rfl, .inl (.inl h2)]
      have he0 : (T.induce e0).chromaticNumber ≤ t := harc_nat (by simpa using hp.1 0)
      have he1 : (T.induce e1).chromaticNumber ≤ t := harc_nat (by simpa using hp.1 1)
      have hmid : (T.induce ({p ⟨1, by omega⟩} : Set V)).chromaticNumber ≤ 1 :=
        (chromaticNumber_induce_le_ncard hT.isLoopless _).trans_eq (Set.ncard_singleton _)
      have h12 := (chromaticNumber_induce_mono hT.isLoopless hsub).trans <|
        (chromaticNumber_induce_union_le hT.isLoopless _ _).trans <|
          Nat.add_le_add (chromaticNumber_induce_union_le hT.isLoopless _ _) hmid
      change (T.induce S).chromaticNumber ≤ 5 * t; omega
  · rw [Digraph.chromaticNumber_le_iff_acyclicColorable (hT.isLoopless.induce _)]
    refine acyclicColorable_five_mul_of_subset_iUnion_arcNeighborSet le_rfl hp
      (fun i ↦ (Digraph.chromaticNumber_le_iff_acyclicColorable (hT.isLoopless.induce _)).mp
        (harc_nat (hp.1 i))) ?_
    rintro w (hw | ⟨j, rfl⟩)
    exacts [Set.mem_iUnion.mpr ((isTournament_dom_by_path hT hp).1 w hw),
      Set.mem_iUnion.mpr ((isTournament_dom_by_path hT hp).2.1 hk3 j)]

/-- **Shortest-path slice coloring (all `t : ℕ`)**: for any `t : ℕ`, the slice has chromatic
number at most `max (5 * t) 1`. -/
theorem isTournament_chromaticNumber_shortestPath_slice_le_max [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {t : ℕ} (harc : IsArcBounded T t) {k : ℕ} {p : Fin (k + 1) → V}
    (hp : IsShortestPath T p) :
    (T.induce ((T.inNeighborSet (p 0) ∩ T.outNeighborSet (p (Fin.last k))) ∪
      Set.range p)).chromaticNumber ≤ max (5 * t) 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact (hT.chromaticNumber_induce_le _).trans
      ((isTournament_chromaticNumber_le_one_of_isArcBounded_zero hT harc).trans (le_max_right _ _))
  · exact (isTournament_chromaticNumber_shortestPath_slice_le hT ht harc hp).trans
      (le_max_left _ _)

/-- **Erratum counterexample at `t = 0` for the shortest-path slice lemma** on `Fin 2`. -/
theorem exists_fin_two_counterexample_lem_color5_zero :
    ∃ (T : Digraph (Fin 2)) (p : Fin 2 → Fin 2),
      T.IsTournament ∧ IsArcBounded T 0 ∧ IsShortestPath T p ∧
        5 * 0 < (T.induce ((T.inNeighborSet (p 0) ∩ T.outNeighborSet (p (Fin.last 1))) ∪
          Set.range p)).chromaticNumber := by
  let T : Digraph (Fin 2) := ofLinearOrder inferInstance
  have hT := isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 2))
  refine ⟨T, id, hT, isArcBounded_zero_ofLinearOrder _,
    ⟨fun i ↦ by fin_cases i; exact (ofLinearOrder_adj _ _ _).mpr (by decide),
      edist_eq_one_of_adj_of_ne ((ofLinearOrder_adj _ _ _).mpr (by decide)) (by decide)⟩, ?_⟩
  rw [Set.range_id, Set.union_univ, (isoInduceUniv T).chromaticNumber_eq,
    hT.chromaticNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)]; omega

/-- **Two-vertex neighborhood chromatic bound (all `t : ℕ`)**: if a strongly connected finite
`t`-arc-bounded tournament `T` has vertices `u, v` with out- and in-neighborhood chromatic numbers
bounded by `g t`, then `T.chromaticNumber ≤ 2 * g t + max (5 * t) 1`. -/
theorem isTournament_chromaticNumber_le_of_out_in_neighborhood_bound_max [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (hT_sc : T.IsStronglyConnected) {t : ℕ} (harc : IsArcBounded T t)
    {u v : V} {g : ℕ → ℕ}
    (hu : (T.induce (T.outNeighborSet u)).chromaticNumber ≤ g t)
    (hv : (T.induce (T.inNeighborSet v)).chromaticNumber ≤ g t) :
    T.chromaticNumber ≤ 2 * g t + max (5 * t) 1 := by
  obtain ⟨p, hp, hp0, hplast⟩ := exists_isShortestPath_of_isStronglyConnected hT_sc u v
  let S : Set V :=
    (T.inNeighborSet (p 0) ∩ T.outNeighborSet (p (Fin.last (T.dist u v)))) ∪ Set.range p
  have hcov : Set.univ ⊆ (T.outNeighborSet u ∪ T.inNeighborSet v) ∪ S := by
    intro w _
    by_cases hwu : w = u; · exact .inr (.inr ⟨0, hp0.trans hwu.symm⟩)
    by_cases hwv : w = v; · exact .inr (.inr ⟨Fin.last (T.dist u v), hplast.trans hwv.symm⟩)
    by_cases huw : T.Adj u w; · exact .inl (.inl (mem_outNeighborSet_iff.mpr huw))
    by_cases hwv_adj : T.Adj w v; · exact .inl (.inr (mem_inNeighborSet_iff.mpr hwv_adj))
    exact .inr (.inl ⟨by rw [hp0, mem_inNeighborSet_iff]; exact (hT.adj_iff_not_adj hwu).mpr huw,
      by rw [hplast, mem_outNeighborSet_iff]; exact (hT.adj_iff_not_adj (Ne.symm hwv)).mpr hwv_adj⟩)
  have hS : (T.induce S).chromaticNumber ≤ max (5 * t) 1 :=
    isTournament_chromaticNumber_shortestPath_slice_le_max hT harc hp
  have htot : T.chromaticNumber ≤ (T.induce (T.outNeighborSet u)).chromaticNumber +
      (T.induce (T.inNeighborSet v)).chromaticNumber + (T.induce S).chromaticNumber :=
    (isoInduceUniv T).chromaticNumber_eq.symm.trans_le <|
      (chromaticNumber_induce_mono hT.isLoopless hcov).trans <|
        (chromaticNumber_induce_union_le hT.isLoopless _ _).trans
          (Nat.add_le_add_right (chromaticNumber_induce_union_le hT.isLoopless _ _) _)
  omega

/-- **Two-vertex neighborhood chromatic bound (`1 ≤ t`)**: `T.chromaticNumber ≤ 2 * g t + 5 * t`.
-/
theorem isTournament_chromaticNumber_le_of_out_in_neighborhood_bound [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (hT_sc : T.IsStronglyConnected) {t : ℕ} (ht : 1 ≤ t)
    (harc : IsArcBounded T t) {u v : V} {g : ℕ → ℕ}
    (hu : (T.induce (T.outNeighborSet u)).chromaticNumber ≤ g t)
    (hv : (T.induce (T.inNeighborSet v)).chromaticNumber ≤ g t) :
    T.chromaticNumber ≤ 2 * g t + 5 * t := by
  simpa [Nat.max_eq_left (by omega : 1 ≤ 5 * t)] using
    isTournament_chromaticNumber_le_of_out_in_neighborhood_bound_max hT hT_sc harc hu hv

/-- **Erratum counterexample at `t = 0` for the two-vertex neighborhood lemma** on `Fin 1`. -/
theorem exists_fin_one_counterexample_lem_KN23_zero :
    ∃ (T : Digraph (Fin 1)) (u v : Fin 1) (g : ℕ → ℕ),
      T.IsTournament ∧ T.IsStronglyConnected ∧ IsArcBounded T 0 ∧
        (T.induce (T.outNeighborSet u)).chromaticNumber ≤ g 0 ∧
        (T.induce (T.inNeighborSet v)).chromaticNumber ≤ g 0 ∧
        2 * g 0 + 5 * 0 < T.chromaticNumber := by
  let T : Digraph (Fin 1) := ofLinearOrder inferInstance
  have hT := isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 1))
  have : IsEmpty (T.outNeighborSet 0) :=
    ⟨fun x ↦ by simpa [T, Subsingleton.elim x.1 0] using x.2⟩
  have : IsEmpty (T.inNeighborSet 0) :=
    ⟨fun x ↦ by simpa [T, Subsingleton.elim x.1 0] using x.2⟩
  refine ⟨T, 0, 0, fun _ ↦ 0, hT, isStronglyConnected_of_subsingleton T,
    isArcBounded_zero_ofLinearOrder _, by simp, by simp, ?_⟩
  dsimp only; rw [hT.chromaticNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)]; omega

/-- **Dominating–absorbing chromatic bound (all `t : ℕ`)**: if a strongly connected finite
`t`-arc-bounded tournament `T` has a dominating set `S_dom` and an absorbing set `S_abs`, then
`T.chromaticNumber ≤ max (5 * t) 1 * S_abs.ncard * S_dom.ncard`. -/
theorem isTournament_chromaticNumber_le_of_dom_absorb_max [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (hT_sc : T.IsStronglyConnected) {t : ℕ} (harc : IsArcBounded T t)
    {S_dom S_abs : Set V} (hdom : T.IsDominatingSet S_dom) (habs : T.IsAbsorbingSet S_abs) :
    T.chromaticNumber ≤ max (5 * t) 1 * S_abs.ncard * S_dom.ncard := by
  cases nonempty_fintype V; classical
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · choose p hp hp0 hplast using fun u v : V ↦
      exists_isShortestPath_of_isStronglyConnected hT_sc u v
    let slice : V × V → Set V := fun q ↦
      (T.inNeighborSet (p q.1 q.2 0) ∩ T.outNeighborSet (p q.1 q.2 (Fin.last (T.dist q.1 q.2)))) ∪
        Set.range (p q.1 q.2)
    let I : Finset (V × V) := S_abs.toFinset ×ˢ S_dom.toFinset
    have hcov : Set.univ ⊆ ⋃ q ∈ I, slice q := by
      intro v _
      by_cases hv_abs : v ∈ S_abs
      · obtain ⟨w, hw⟩ := Digraph.IsDominatingSet.nonempty_of_nonempty hdom
        exact Set.mem_iUnion₂.mpr ⟨(v, w), Finset.mem_product.mpr
          ⟨Set.mem_toFinset.mpr hv_abs, Set.mem_toFinset.mpr hw⟩, .inr ⟨0, hp0 v w⟩⟩
      by_cases hv_dom : v ∈ S_dom
      · obtain ⟨u, hu⟩ := Digraph.IsDominatingSet.nonempty_of_nonempty
          (isAbsorbingSet_iff_isDominatingSet_reverse.mp habs)
        exact Set.mem_iUnion₂.mpr ⟨(u, v), Finset.mem_product.mpr
          ⟨Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hv_dom⟩,
          .inr ⟨Fin.last (T.dist u v), hplast u v⟩⟩
      obtain ⟨u, hu, hvu⟩ := habs v hv_abs; obtain ⟨w, hw, hwv⟩ := hdom v hv_dom
      exact Set.mem_iUnion₂.mpr ⟨(u, w), Finset.mem_product.mpr
        ⟨Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hw⟩,
        .inl ⟨by rw [hp0 u w, mem_inNeighborSet_iff]; exact hvu,
          by rw [hplast u w, mem_outNeighborSet_iff]; exact hwv⟩⟩
    calc T.chromaticNumber ≤ ∑ q ∈ I, (T.induce (slice q)).chromaticNumber :=
          (isoInduceUniv T).chromaticNumber_eq.symm.trans_le <|
            (chromaticNumber_induce_mono hT.isLoopless hcov).trans
              (chromaticNumber_induce_biUnion_le I hT.isLoopless slice)
      _ ≤ ∑ _q ∈ I, max (5 * t) 1 :=
          Finset.sum_le_sum fun q _ ↦
            isTournament_chromaticNumber_shortestPath_slice_le_max hT harc (hp q.1 q.2)
      _ = max (5 * t) 1 * S_abs.ncard * S_dom.ncard := by
          simp only [Finset.sum_const, smul_eq_mul, I, Finset.card_product,
            ← Set.ncard_eq_toFinset_card']; ring

/-- **Dominating–absorbing chromatic bound (`1 ≤ t`)**:
`T.chromaticNumber ≤ 5 * t * S_abs.ncard * S_dom.ncard`. -/
theorem isTournament_chromaticNumber_le_of_dom_absorb [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (hT_sc : T.IsStronglyConnected) {t : ℕ} (ht : 1 ≤ t)
    (harc : IsArcBounded T t) {S_dom S_abs : Set V}
    (hdom : T.IsDominatingSet S_dom) (habs : T.IsAbsorbingSet S_abs) :
    T.chromaticNumber ≤ 5 * t * S_abs.ncard * S_dom.ncard := by
  simpa [Nat.max_eq_left (by omega : 1 ≤ 5 * t)] using
    isTournament_chromaticNumber_le_of_dom_absorb_max hT hT_sc harc hdom habs

/-- **Erratum counterexample at `t = 0` for the dominating–absorbing lemma** on `Fin 1`. -/
theorem exists_fin_one_counterexample_lem_dom_bounded_zero :
    ∃ (T : Digraph (Fin 1)) (S_dom S_abs : Set (Fin 1)),
      T.IsTournament ∧ T.IsStronglyConnected ∧ IsArcBounded T 0 ∧
        T.IsDominatingSet S_dom ∧ T.IsAbsorbingSet S_abs ∧
        5 * 0 * S_abs.ncard * S_dom.ncard < T.chromaticNumber := by
  let T : Digraph (Fin 1) := ofLinearOrder inferInstance
  have hT := isTournament_ofLinearOrder (inferInstance : LinearOrder (Fin 1))
  refine ⟨T, Set.univ, Set.univ, hT, isStronglyConnected_of_subsingleton T,
    isArcBounded_zero_ofLinearOrder _, PaperLib.Digraph.isDominatingSet_univ T,
    isAbsorbingSet_univ T, ?_⟩
  rw [hT.chromaticNumber_eq_one_of_isTrans (isTrans_ofLinearOrder _)]; omega

end ShortestPathsAndMod5

/-! ### 3. Between-Sets, Hamiltonian-Cycle Covering, and Jewel-Chains -/

section BetweenSetAndJewelChains
variable {V : Type*}

/-- The between-set `N^±(S)` of a vertex subset `S` in `D`: all vertices outside `S` having both
an in-neighbor in `S` and an out-neighbor in `S`. -/
def betweenSet (D : Digraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ (∃ u ∈ S, D.Adj u v) ∧ (∃ w ∈ S, D.Adj v w)}
lemma betweenSet_def (D : Digraph V) (S : Set V) :
    betweenSet D S = {v | v ∉ S ∧ (∃ u ∈ S, D.Adj u v) ∧ (∃ w ∈ S, D.Adj v w)} := rfl
@[simp, grind =] theorem mem_betweenSet_iff {D : Digraph V} {S : Set V} {v : V} :
    v ∈ betweenSet D S ↔ v ∉ S ∧ (∃ u ∈ S, D.Adj u v) ∧ (∃ w ∈ S, D.Adj v w) := .rfl
@[simp] theorem betweenSet_reverse (D : Digraph V) (S : Set V) :
    betweenSet D.reverse S = betweenSet D S := by
  ext v; simp only [mem_betweenSet_iff, reverse_adj]; tauto

/-- **Hamiltonian-cycle covering of `N^±(S)`** for a spanning subdigraph `D ≤ T` of a finite
tournament `T`: if `S` induces a strongly connected subtournament of size at least `3` and every
arc-neighborhood of `T` has `D`-chromatic number at most `d`, then
`(D.induce (betweenSet T S)).chromaticNumber ≤ S.ncard * d`. -/
theorem isTournament_chromaticNumber_induce_betweenSet_le [Finite V] {T D : Digraph V}
    (hT : T.IsTournament) (hDT : D ≤ T) {S : Set V}
    (hS_sc : (T.induce S).IsStronglyConnected) (hS_card : 3 ≤ S.ncard) {d : ℕ}
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d) :
    (D.induce (betweenSet T S)).chromaticNumber ≤ S.ncard * d := by
  cases nonempty_fintype V; classical
  let m : ℕ := Fintype.card S
  have hm_eq : m = S.ncard := (Nat.card_eq_fintype_card (α := S)).symm.trans (Nat.card_coe_set_eq S)
  obtain ⟨C⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle (by omega : 1 ≤ m)).mp <|
    ((hT.induce S).isStronglyConnected_iff_exists_hamiltonian_cycle (by omega)).mp
      (isStronglyConnected_iff_quiver.mp hS_sc)
  have hsurj : Surjective C.vertex :=
    ((Fintype.bijective_iff_injective_and_card C.vertex).mpr ⟨C.injective, Fintype.card_fin m⟩).2
  let succIdx : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hcov : betweenSet T S ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin m)),
      T.arcNeighborSet (C.vertex i).1 (C.vertex (succIdx i)).1 := by
    intro z hz
    obtain ⟨hzS, ⟨u, huS, huz⟩, ⟨w, hwS, hzw⟩⟩ := mem_betweenSet_iff.mp hz
    obtain ⟨i₀, hi₀⟩ := hsurj ⟨u, huS⟩; obtain ⟨j₀, hj₀⟩ := hsurj ⟨w, hwS⟩
    have hstep_ex : ∃ i : Fin m, T.Adj z (C.vertex i).1 ∧ ¬ T.Adj z (C.vertex (succIdx i)).1 := by
      by_contra hall; push Not at hall
      have hprop : ∀ n : ℕ, T.Adj z (C.vertex ⟨(j₀.1 + n) % m, Nat.mod_lt _ (by omega)⟩).1 := by
        intro n; induction n with
        | zero =>
          rw [show (⟨(j₀.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j₀ from
            Fin.ext (by simp [Nat.mod_eq_of_lt j₀.2]), hj₀]; exact hzw
        | succ n ih =>
          simpa [show succIdx ⟨(j₀.1 + n) % m, Nat.mod_lt _ (by omega)⟩ =
              ⟨(j₀.1 + (n + 1)) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext (by
                dsimp only [succIdx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])]
            using hall _ ih
      have hi₀_eq : (⟨(j₀.1 + (i₀.1 + m - j₀.1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ :=
        Fin.ext (by dsimp only; rw [show j₀.1 + (i₀.1 + m - j₀.1) = i₀.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
      exact hT.isOriented.not_adj_symm (by simpa [hi₀] using huz) (hi₀_eq ▸ hprop (i₀.1 + m - j₀.1))
    obtain ⟨i, hzi, hnot⟩ := hstep_ex
    have hne : (C.vertex (succIdx i)).1 ≠ z := fun heq ↦ hzS (heq ▸ (C.vertex (succIdx i)).2)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i,
      mem_arcNeighborSet_iff.mpr ⟨(hT.adj_iff_not_adj hne).mpr hnot, hzi⟩⟩
  have hDloop : D.IsLoopless := hT.isLoopless.anti hDT
  calc (D.induce (betweenSet T S)).chromaticNumber
      ≤ ∑ i : Fin m,
          (D.induce (T.arcNeighborSet (C.vertex i).1 (C.vertex (succIdx i)).1)).chromaticNumber :=
        (chromaticNumber_induce_mono hDloop hcov).trans
          (chromaticNumber_induce_biUnion_le Finset.univ hDloop _)
    _ ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ ↦ harc (induce_adj.mp (C.adj_step i))
    _ = S.ncard * d := by simp [hm_eq]

/-- A jewel-chain of length `p` in `(T, D)` with cluster parameters `(k, l)` is a sequence
`X : Fin p → Set V` of pairwise disjoint `(k, l)`-clusters of `D` such that `X i` is complete to
`X (i + 1)` in `T` for every `i + 1 < p`. -/
def IsJewelChain (T D : Digraph V) (k l : ℕ) {p : ℕ} (X : Fin p → Set V) : Prop :=
  (∀ i : Fin p, D.IsCluster k l (X i)) ∧ Pairwise (Disjoint on X) ∧
    ∀ (i : Fin p) (h : i.1 + 1 < p), T.IsCompletePair (X i) (X ⟨i.1 + 1, h⟩)
lemma isJewelChain_def (T D : Digraph V) (k l : ℕ) {p : ℕ} (X : Fin p → Set V) :
    IsJewelChain T D k l X =
      ((∀ i : Fin p, D.IsCluster k l (X i)) ∧ Pairwise (Disjoint on X) ∧
        ∀ (i : Fin p) (h : i.1 + 1 < p), T.IsCompletePair (X i) (X ⟨i.1 + 1, h⟩)) := rfl
@[grind =] theorem isJewelChain_iff {T D : Digraph V} {k l p : ℕ} {X : Fin p → Set V} :
    IsJewelChain T D k l X ↔
      (∀ i : Fin p, D.IsCluster k l (X i)) ∧ Pairwise (Disjoint on X) ∧
        ∀ (i : Fin p) (h : i.1 + 1 < p), T.IsCompletePair (X i) (X ⟨i.1 + 1, h⟩) := .rfl

/-- **Absence of backward arcs in a jewel-chain**: if `T` is a finite tournament, `D ≤ T`, every
arc-neighborhood of `T` has `D`-chromatic number at most `d`, and `X` is a jewel-chain of
`(d + 1, l)`-clusters of `D` in `T`, then `T.IsCompletePair (X i) (X j)` holds for all `i < j`. -/
theorem IsJewelChain.isCompletePair_of_lt [Finite V] {T D : Digraph V} (hT : T.IsTournament)
    (hDT : D ≤ T) {d l p : ℕ} {X : Fin p → Set V}
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d)
    (hX : IsJewelChain T D (d + 1) l X) {i j : Fin p} (hij : i < j) :
    T.IsCompletePair (X i) (X j) := by
  have hDloop : D.IsLoopless := hT.isLoopless.anti hDT
  suffices haux : ∀ (m : ℕ) (i j : Fin p), i < j → j.1 - i.1 = m →
      T.IsCompletePair (X i) (X j) from haux (j.1 - i.1) i j hij rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i j hij hm
    by_cases h1 : j.1 = i.1 + 1
    · simpa [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext h1] using hX.2.2 i (by omega)
    · have hgt : i.1 + 1 < j.1 := by have : i.1 < j.1 := hij; omega
      let i₁ : Fin p := ⟨i.1 + 1, by omega⟩
      have hcomp2 := ih (j.1 - i₁.1) (by simp only [i₁]; omega) i₁ j (Fin.lt_def.mpr hgt) rfl
      refine hT.isCompletePair_iff.mpr ⟨hX.2.1 hij.ne, fun v hv u hu ↦ ?_⟩
      by_contra hnv
      have hne : u ≠ v := fun heq ↦ Set.disjoint_left.mp (hX.2.1 hij.ne) hv (heq.symm ▸ hu)
      have hsub : X i₁ ⊆ T.arcNeighborSet u v := fun w hw ↦ mem_arcNeighborSet_iff.mpr
        ⟨(hT.isCompletePair_iff.mp (hX.2.2 i (by omega))).2 v hv w hw,
          (hT.isCompletePair_iff.mp hcomp2).2 w hw u hu⟩
      have hge := ((isCluster_iff_chromaticNumber hDloop).mp (hX.1 i₁)).1
      have hle := (chromaticNumber_induce_mono hDloop hsub).trans
        (harc ((hT.adj_iff_not_adj hne).mpr hnv))
      omega

private lemma isJewelChain_reverse {T D : Digraph V} {k l p : ℕ} {X : Fin p → Set V}
    (hX : IsJewelChain T D k l X) :
    IsJewelChain T.reverse D.reverse k l (fun i : Fin p ↦ X ⟨p - 1 - i.1, by omega⟩) := by
  refine ⟨fun i ↦ isCluster_reverse_iff.mpr (hX.1 _),
    fun i j hij ↦ hX.2.1 fun h ↦
      hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
    fun i hi ↦ ?_⟩
  rw [isCompletePair_reverse_iff]
  simpa [show (⟨p - 1 - (i.1 + 1) + 1, by omega⟩ : Fin p) = ⟨p - 1 - i.1, by omega⟩ from
    Fin.ext (by dsimp; omega)] using hX.2.2 ⟨p - 1 - (i.1 + 1), by omega⟩ (by dsimp; omega)

private lemma exists_isJewelChain_prepend [Finite V] {T D : Digraph V} (hT : T.IsTournament)
    (hDT : D ≤ T) {d l p : ℕ} (hp : 1 ≤ p) {X : Fin p → Set V}
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d)
    (hX : IsJewelChain T D (d + 1) l X) {S : Set V}
    (hS_sub : S ⊆ {v | v ∉ X ⟨0, hp⟩ ∧ ∀ x ∈ X ⟨0, hp⟩, T.Adj v x})
    (hS_cl : D.IsCluster (d + 1) l S) :
    ∃ X' : Fin (p + 1) → Set V, IsJewelChain T D (d + 1) l X' := by
  have hdisj_S : ∀ j : Fin p, Disjoint S (X j) := fun j ↦ Set.disjoint_left.mpr fun v hvS hvj ↦ by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · exact (hS_sub hvS).1 ((Fin.ext hj0 : j = ⟨0, hp⟩) ▸ hvj)
    · have hcomp := hX.isCompletePair_of_lt hT hDT harc (i := ⟨0, hp⟩) (j := j)
        (Fin.lt_def.mpr hjpos)
      obtain ⟨x, hx⟩ := (hX.1 ⟨0, hp⟩).nonempty_of_pos (Nat.succ_pos d)
      exact hT.isOriented.not_adj_symm
        ((hT.isCompletePair_iff.mp hcomp).2 x hx v hvj) ((hS_sub hvS).2 x hx)
  let X' : Fin (p + 1) → Set V := fun i ↦ if hi : i.1 = 0 then S else X ⟨i.1 - 1, by omega⟩
  refine ⟨X', fun i ↦ by dsimp only [X']; split_ifs; exacts [hS_cl, hX.1 _], fun i j hij ↦ ?_,
    fun i hi ↦ ?_⟩
  · dsimp only [Function.onFun, X']; split_ifs
    · exact (hij (Fin.ext (by omega))).elim
    · exact hdisj_S _
    · exact (hdisj_S _).symm
    · exact hX.2.1 fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  · dsimp only [X']; split_ifs with h1 h2 h2
    · simp at h2
    · rw [show (⟨(⟨i.1 + 1, hi⟩ : Fin (p + 1)).1 - 1, by omega⟩ : Fin p) = ⟨0, hp⟩ from
        Fin.ext (by dsimp; omega)]
      exact hT.isCompletePair_iff.mpr ⟨hdisj_S ⟨0, hp⟩, fun v hv x hx ↦ (hS_sub hv).2 x hx⟩
    · simp at h2
    · simpa [show (⟨(⟨i.1 - 1, by omega⟩ : Fin p).1 + 1, by dsimp; omega⟩ : Fin p) =
          ⟨(⟨i.1 + 1, hi⟩ : Fin (p + 1)).1 - 1, by dsimp; omega⟩ from Fin.ext (by dsimp; omega)]
        using hX.2.2 ⟨i.1 - 1, by omega⟩ (by dsimp; omega)

/-- **Maximal jewel-chain existence**: if `T` is a finite tournament, `D ≤ T`, every
arc-neighborhood of `T` has `D`-chromatic number at most `d`, and `D` contains a `(d + 1, l)`-
cluster, then there is a nonempty jewel-chain `X` of length `p ≥ 1` whose strict in-dominator set
before `X 0` and strict out-dominator set after `X (p - 1)` contain no `(d + 1, l)`-cluster. -/
theorem IsJewelChain.exists_maximal_of_exists_isCluster [Finite V] {T D : Digraph V}
    (hT : T.IsTournament) (hDT : D ≤ T) {d l : ℕ}
    (harc : ∀ ⦃x y : V⦄, T.Adj x y → (D.induce (T.arcNeighborSet x y)).chromaticNumber ≤ d)
    (hex : ∃ S : Set V, D.IsCluster (d + 1) l S) :
    ∃ (p : ℕ) (hp : 1 ≤ p) (X : Fin p → Set V),
      IsJewelChain T D (d + 1) l X ∧
      (¬ ∃ S : Set V, S ⊆ {v | v ∉ X ⟨0, hp⟩ ∧ ∀ x ∈ X ⟨0, hp⟩, T.Adj v x} ∧
        D.IsCluster (d + 1) l S) ∧
      (¬ ∃ S : Set V, S ⊆ {v | v ∉ X ⟨p - 1, by omega⟩ ∧ ∀ x ∈ X ⟨p - 1, by omega⟩, T.Adj x v} ∧
        D.IsCluster (d + 1) l S) := by
  cases nonempty_fintype V; classical
  have hcard_le : ∀ {q : ℕ} {X : Fin q → Set V},
      IsJewelChain T D (d + 1) l X → q ≤ Fintype.card V := fun hX ↦ by
    choose f hf using fun i ↦ (hX.1 i).nonempty_of_pos (Nat.succ_pos d)
    simpa using Fintype.card_le_of_injective f fun i j hij ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hX.2.1 hne) (hf i) (hij ▸ hf j)
  obtain ⟨S₀, hS₀⟩ := hex
  have h1_chain : IsJewelChain T D (d + 1) l (fun _ : Fin 1 ↦ S₀) :=
    ⟨fun _ ↦ hS₀, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun i h ↦ by omega⟩
  have h1_le := hcard_le h1_chain
  let P : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun q ↦
    1 ≤ q ∧ ∃ X : Fin q → Set V, IsJewelChain T D (d + 1) l X
  have h1P : 1 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), le_rfl, fun _ ↦ S₀, h1_chain⟩
  let p := P.max' ⟨1, h1P⟩
  obtain ⟨hp, X, hX⟩ := (Finset.mem_filter.mp (Finset.max'_mem P ⟨1, h1P⟩)).2
  have hno_succ : ¬ ∃ X' : Fin (p + 1) → Set V, IsJewelChain T D (d + 1) l X' := fun ⟨X', hX'⟩ ↦ by
    have := Finset.le_max' P (p + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_le hX')), by omega, X', hX'⟩)
    omega
  refine ⟨p, hp, X, hX, fun ⟨S, hS_sub, hS_cl⟩ ↦
      hno_succ (exists_isJewelChain_prepend hT hDT hp harc hX hS_sub hS_cl),
    fun ⟨S, hS_sub, hS_cl⟩ ↦ ?_⟩
  have harc_rev : ∀ ⦃x y : V⦄, T.reverse.Adj x y →
      (D.reverse.induce (T.reverse.arcNeighborSet x y)).chromaticNumber ≤ d := fun x y hxy ↦ by
    rw [arcNeighborSet_reverse, ← reverse_induce, chromaticNumber_reverse]
    exact harc ((reverse_adj T x y).mp hxy)
  have hX_rev := isJewelChain_reverse hX
  obtain ⟨X', hX'⟩ := exists_isJewelChain_prepend (isTournament_reverse_iff.mpr hT)
    (reverse_mono hDT) hp harc_rev hX_rev
    (show S ⊆ {v | v ∉ X ⟨p - 1 - 0, by omega⟩ ∧ ∀ x ∈ X ⟨p - 1 - 0, by omega⟩, T.reverse.Adj v x}
      by simpa [reverse_adj] using hS_sub) (isCluster_reverse_iff.mpr hS_cl)
  exact hno_succ ⟨_, by simpa using isJewelChain_reverse hX'⟩

/-- Nontrivial positive and negative witnesses on `Fin 3` for `IsJewelChain`. -/
theorem exists_fin_three_isJewelChain_witness :
    IsJewelChain cycTournamentFinThree cycTournamentFinThree 2 3 (fun _ : Fin 1 ↦ Set.univ) ∧
      ¬ IsJewelChain (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))
          (ofLinearOrder (inferInstance : LinearOrder (Fin 3))) 2 3 (fun _ : Fin 1 ↦ Set.univ) := by
  have hw := exists_fin_three_domination_and_cluster_witnesses
  exact ⟨⟨fun _ ↦ hw.2.2.2.2.1, fun i j h ↦ (h (Subsingleton.elim i j)).elim, fun i h ↦ by omega⟩,
    fun h ↦ hw.2.2.2.2.2 (h.1 0)⟩

end BetweenSetAndJewelChains

/-! ### 4. Main Arc Local-to-Global Theorems for Tournaments -/

section TournamentLocalToGlobal
variable {V : Type*}

/-- Explicit computable bound `g(t)` on the chromatic number of an out- or in-neighborhood attained
in a `t`-arc-bounded tournament containing a `(t + 1, domClusterL 1 (t + 1))`-cluster. -/
def tournamentNeighBound (t : ℕ) : ℕ :=
  2 * domClusterL 1 (t + 1) * t + 5 * t * (domClusterK 1 (t + 1)) ^ 2
lemma tournamentNeighBound_def (t : ℕ) :
    tournamentNeighBound t =
      2 * domClusterL 1 (t + 1) * t + 5 * t * (domClusterK 1 (t + 1)) ^ 2 := rfl
@[simp] theorem tournamentNeighBound_zero : tournamentNeighBound 0 = 0 := by
  simp [tournamentNeighBound_def]

/-- Explicit computable global chromatic-number bound `f(t)` for `t`-arc-bounded tournaments. -/
def tournamentArcBound (t : ℕ) : ℕ := max 1 (2 * tournamentNeighBound t + 5 * t)
lemma tournamentArcBound_def (t : ℕ) :
    tournamentArcBound t = max 1 (2 * tournamentNeighBound t + 5 * t) := rfl
@[simp] theorem tournamentArcBound_zero : tournamentArcBound 0 = 1 := by
  simp [tournamentArcBound_def]

private lemma isTournament_chromaticNumber_le_of_not_exists_isCluster [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {t : ℕ} (ht : 1 ≤ t) (harc : IsArcBounded T t)
    (hno : ¬ ∃ C : Set V, T.IsCluster (t + 1) (domClusterL 1 (t + 1)) C) :
    T.chromaticNumber ≤ 5 * t * (domClusterK 1 (t + 1)) ^ 2 := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · obtain ⟨C, hCchi⟩ := exists_scc_chromaticNumber_eq hT.isLoopless
    let TC := T.induce C.carrier; have hTC := hT.induce C.carrier
    have hTC_no : ¬ ∃ S' : Set C.carrier, TC.IsCluster (t + 1) (domClusterL 1 (t + 1)) S' :=
      fun ⟨S', hS'⟩ ↦ hno ⟨Subtype.val '' S', hS'.induce_image⟩
    have hdom_le : TC.outDominationNumber ≤ domClusterK 1 (t + 1) := by
      by_contra hgt; exact hTC_no (exists_isCluster_of_outDominationNumber_ge hTC.isOriented
        hTC.indepNum_le_one (Nat.le_of_not_lt fun hlt ↦ hgt hlt.le))
    have habs_le : TC.absorbingNumber ≤ domClusterK 1 (t + 1) := by
      by_contra hgt
      obtain ⟨S', hS'⟩ := exists_isCluster_of_outDominationNumber_ge
        (isOriented_reverse_iff.mpr hTC.isOriented)
        (isTournament_reverse_iff.mpr hTC).indepNum_le_one
        (Nat.le_of_not_lt fun hlt ↦ hgt hlt.le)
      exact hTC_no ⟨S', isCluster_reverse_iff.mp hS'⟩
    obtain ⟨S_dom, hS_dom, hS_dom_card⟩ := exists_isDominatingSet_ncard_eq_outDominationNumber TC
    obtain ⟨S_abs, hS_abs, hS_abs_card⟩ := exists_isAbsorbingSet_ncard_eq_absorbingNumber TC
    rw [← hCchi]
    refine (isTournament_chromaticNumber_le_of_dom_absorb hTC (isStronglyConnected_induce_scc C) ht
      (harc.induce C.carrier) hS_dom hS_abs).trans ?_
    rw [hS_abs_card, hS_dom_card, sq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (5 * t) habs_le) hdom_le

private lemma inNeighborSet_chromaticNumber_le_of_maximal_cluster [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {t : ℕ} (ht : 1 ≤ t) (harc : IsArcBounded T t) {S : Set V}
    (hS : T.IsCluster (t + 1) (domClusterL 1 (t + 1)) S)
    (hmax : ¬ ∃ C : Set V, C ⊆ {w | w ∉ S ∧ ∀ x ∈ S, T.Adj w x} ∧
      T.IsCluster (t + 1) (domClusterL 1 (t + 1)) C) {v : V} (hv : v ∈ S) :
    (T.induce (T.inNeighborSet v)).chromaticNumber ≤ tournamentNeighBound t := by
  let Y : Set V := {w | w ∉ S ∧ ∀ x ∈ S, T.Adj w x}
  have hsub : T.inNeighborSet v ⊆ (S ∪ betweenSet T S) ∪ Y := by
    intro w hw; rw [mem_inNeighborSet_iff] at hw
    by_cases hwS : w ∈ S; · exact .inl (.inl hwS)
    by_cases hex : ∃ x ∈ S, T.Adj x w
    · exact .inl (.inr (mem_betweenSet_iff.mpr ⟨hwS, hex, ⟨v, hv, hw⟩⟩))
    · push Not at hex
      exact .inr ⟨hwS, fun x hx ↦
        (hT.adj_iff_not_adj (show w ≠ x from fun heq ↦ hwS (heq ▸ hx))).mpr (hex x hx)⟩
  have hS_chi : (T.induce S).chromaticNumber ≤ domClusterL 1 (t + 1) * t :=
    (chromaticNumber_induce_le_ncard hT.isLoopless S).trans <| hS.2.2.1.trans <|
      (Nat.mul_one _).symm.trans_le (Nat.mul_le_mul_left _ ht)
  have hbet_chi : (T.induce (betweenSet T S)).chromaticNumber ≤ domClusterL 1 (t + 1) * t :=
    (isTournament_chromaticNumber_induce_betweenSet_le hT le_rfl hS.2.2.2
      (hS.three_le_ncard_of_two_le hT.isOriented (by omega))
      ((isArcBounded_iff_chromaticNumber hT.isLoopless).mp harc)).trans
      (Nat.mul_le_mul_right t hS.2.2.1)
  have hY_chi : (T.induce Y).chromaticNumber ≤ 5 * t * (domClusterK 1 (t + 1)) ^ 2 :=
    isTournament_chromaticNumber_le_of_not_exists_isCluster (hT.induce Y) ht (harc.induce Y)
      fun ⟨C', hC'⟩ ↦ hmax ⟨Subtype.val '' C', fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, hC'.induce_image⟩
  have htot := (chromaticNumber_induce_mono hT.isLoopless hsub).trans <|
    (chromaticNumber_induce_union_le hT.isLoopless _ _).trans
      (Nat.add_le_add_right (chromaticNumber_induce_union_le hT.isLoopless _ _) _)
  rw [tournamentNeighBound_def]; linarith

/-- **Jewel-chain neighborhood bound**: for every `t : ℕ`, any finite `t`-arc-bounded tournament
`T` containing a `(t + 1, domClusterL 1 (t + 1))`-cluster admits vertices `u, v` with
`(T.induce (T.outNeighborSet u)).chromaticNumber ≤ tournamentNeighBound t` and
`(T.induce (T.inNeighborSet v)).chromaticNumber ≤ tournamentNeighBound t`. -/
theorem isTournament_exists_out_in_neighborhood_bound_of_hasJewel [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {t : ℕ} (harc : IsArcBounded T t)
    (hjewel : ∃ S : Set V, T.IsCluster (t + 1) (domClusterL 1 (t + 1)) S) :
    ∃ u v : V,
      (T.induce (T.outNeighborSet u)).chromaticNumber ≤ tournamentNeighBound t ∧
      (T.induce (T.inNeighborSet v)).chromaticNumber ≤ tournamentNeighBound t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨S, hS⟩ := hjewel
    have : Nonempty V := let ⟨x, _⟩ := hS.nonempty_of_pos (Nat.succ_pos 0); ⟨x⟩
    have hacyc := hT.isTrans_iff_isAcyclic.mp (isTournament_isTrans_of_isArcBounded_zero hT harc)
    obtain ⟨u, hu⟩ := hacyc.exists_isSink; obtain ⟨v, hv⟩ := hacyc.exists_isSource
    have : IsEmpty (T.outNeighborSet u) :=
      isSink_iff_outNeighborSet_eq_empty.mp hu ▸ inferInstanceAs (IsEmpty (∅ : Set V))
    have : IsEmpty (T.inNeighborSet v) :=
      isSource_iff_inNeighborSet_eq_empty.mp hv ▸ inferInstanceAs (IsEmpty (∅ : Set V))
    exact ⟨u, v, by simp, by simp⟩
  · obtain ⟨p, hp, X, hX, hmax_left, hmax_right⟩ :=
      IsJewelChain.exists_maximal_of_exists_isCluster hT le_rfl
        ((isArcBounded_iff_chromaticNumber hT.isLoopless).mp harc) hjewel
    obtain ⟨v, hv⟩ := (hX.1 ⟨0, hp⟩).nonempty_of_pos (Nat.succ_pos t)
    obtain ⟨u, hu⟩ := (hX.1 ⟨p - 1, by omega⟩).nonempty_of_pos (Nat.succ_pos t)
    have hu_bound : (T.induce (T.outNeighborSet u)).chromaticNumber ≤ tournamentNeighBound t := by
      have hrev := inNeighborSet_chromaticNumber_le_of_maximal_cluster
        (isTournament_reverse_iff.mpr hT) ht (isArcBounded_reverse_iff.mpr harc)
        (isCluster_reverse_iff.mpr (hX.1 ⟨p - 1, by omega⟩))
        (by simpa only [reverse_adj, isCluster_reverse_iff] using hmax_right) hu
      rwa [inNeighborSet_reverse, ← reverse_induce, chromaticNumber_reverse] at hrev
    exact ⟨u, v, hu_bound,
      inNeighborSet_chromaticNumber_le_of_maximal_cluster hT ht harc (hX.1 ⟨0, hp⟩) hmax_left hv⟩

/-- **Arc local-to-global theorem for tournaments (explicit bound)**: every finite `t`-arc-bounded
tournament `T` satisfies `T.chromaticNumber ≤ tournamentArcBound t`. -/
theorem isTournament_chromaticNumber_le_tournamentArcBound [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {t : ℕ} (harc : IsArcBounded T t) :
    T.chromaticNumber ≤ tournamentArcBound t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [tournamentArcBound_zero]
    exact isTournament_chromaticNumber_le_one_of_isArcBounded_zero hT harc
  · rcases isEmpty_or_nonempty V with _ | _
    · simp
    · obtain ⟨C, hCchi⟩ := exists_scc_chromaticNumber_eq hT.isLoopless
      let TC := T.induce C.carrier; have hTC := hT.induce C.carrier
      have hTC_arc := harc.induce C.carrier; rw [← hCchi]
      by_cases hjewel : ∃ S : Set C.carrier, TC.IsCluster (t + 1) (domClusterL 1 (t + 1)) S
      · obtain ⟨u, v, hu, hv⟩ :=
          isTournament_exists_out_in_neighborhood_bound_of_hasJewel hTC hTC_arc hjewel
        exact (isTournament_chromaticNumber_le_of_out_in_neighborhood_bound hTC
          (isStronglyConnected_induce_scc C) ht hTC_arc hu hv).trans (le_max_right _ _)
      · exact (isTournament_chromaticNumber_le_of_not_exists_isCluster hTC ht hTC_arc hjewel).trans
          (by rw [tournamentArcBound_def, tournamentNeighBound_def]; omega)

/-- **Arc local-to-global theorem for tournaments (Klingelhoefer–Newman)**: there exists
`f : ℕ → ℕ` such that every finite `t`-arc-bounded tournament `T` satisfies
`T.chromaticNumber ≤ f t`. -/
theorem exists_chromaticNumber_bound_of_isArcBounded_tournament :
    ∃ f : ℕ → ℕ, ∀ (t : ℕ) {V : Type u} [Finite V] {T : Digraph V},
      T.IsTournament → IsArcBounded T t → T.chromaticNumber ≤ f t :=
  ⟨tournamentArcBound, fun _ _ _ _ hT harc ↦
    isTournament_chromaticNumber_le_tournamentArcBound hT harc⟩

/-- **Out-neighborhood local-to-global theorem for tournaments (Harutyunyan–Le–Thomassé–Wu)**:
there exists `f : ℕ → ℕ` such that every finite tournament `T` with all vertex out-neighborhoods
having chromatic number at most `t` satisfies `T.chromaticNumber ≤ f t`. -/
theorem exists_chromaticNumber_bound_of_outNeighborhood_bound_tournament :
    ∃ f : ℕ → ℕ, ∀ (t : ℕ) {V : Type u} [Finite V] {T : Digraph V},
      T.IsTournament →
      (∀ v : V, (T.induce (T.outNeighborSet v)).chromaticNumber ≤ t) →
      T.chromaticNumber ≤ f t := by
  refine ⟨tournamentArcBound, fun t V _ T hT hout ↦
    isTournament_chromaticNumber_le_tournamentArcBound hT ?_⟩
  rw [isArcBounded_iff_chromaticNumber hT.isLoopless]
  exact fun u v _ ↦ (chromaticNumber_induce_mono hT.isLoopless Set.inter_subset_left).trans (hout v)

end TournamentLocalToGlobal

end Papers.arxiv_2307_04446
