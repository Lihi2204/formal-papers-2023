module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2305_17814.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2305_17814.PreviousResults
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Disproof of the $\alpha$-Graph Half of Theorem 7.5 (Section 7.2)

Literal Theorem 7.5 (`thm:c:3con`) of the paper asserts that every cubic $3$-connected bipartite
planar graph is both an $i$-graph and an $\alpha$-graph. While the $i$-graph half holds (see
`Papers.arxiv_2305_17814.PlanarDuality`), the $\alpha$-graph half is false because the induced
subgraph closure lemma for $i$-graphs fails for $\alpha$-graphs.

This module constructs the explicit 14-vertex cubic $3$-connected bipartite planar graph
`counterexample14Graph` (two copies of $Q_3 - v$ joined by a planar 3-edge matching), verifies all
four standing hypotheses directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers,
proves the $Q_3 - v$ completion obstruction for $\alpha$-graphs
(`alphaGraph_Q3_minus_v_common_neighbor`), deduces `not_isAlphaGraph_counterexample14Graph`, and
establishes both the disproof (`thm_c_3con_alpha_disproof`) and standing-hypothesis non-vacuity
(`thm_c_3con_hypotheses_nonvacuous`).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2305_17814

open SimpleGraph Equiv Equiv.Perm TauCeti

public section

/-! ## The 14-Vertex Counterexample Graph -/

private def counterexample14AdjDir (u v : Fin 14) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 0, 2 | 0, 3 | 1, 4 | 1, 5 | 2, 4 | 2, 6 | 3, 5 | 3, 6 => true
  | 7, 8 | 7, 9 | 7, 10 | 8, 11 | 8, 12 | 9, 11 | 9, 13 | 10, 12 | 10, 13 => true
  | 4, 11 | 5, 12 | 6, 13 => true
  | _, _ => false

private def counterexample14Adj (u v : Fin 14) : Bool :=
  counterexample14AdjDir u v || counterexample14AdjDir v u

private lemma counterexample14Adj_symm :
    ∀ u v : Fin 14, counterexample14Adj u v = counterexample14Adj v u := by
  decide

private lemma counterexample14Adj_irrefl :
    ∀ u : Fin 14, counterexample14Adj u u = false := by
  decide

/-- The 14-vertex cubic $3$-connected bipartite planar graph formed by joining two copies of
$Q_3 - v$ (on vertices `0..6` and `7..13`) via the planar 3-edge matching `(4, 11)`, `(5, 12)`,
`(6, 13)`. -/
def counterexample14Graph : SimpleGraph (Fin 14) where
  Adj u v := counterexample14Adj u v = true
  symm := ⟨fun u v h ↦ by rwa [counterexample14Adj_symm u v] at h⟩
  loopless := ⟨fun u h ↦ by rw [counterexample14Adj_irrefl u] at h; exact Bool.false_ne_true h⟩

/-- Explicit undirected edge-set characterization of adjacency in `counterexample14Graph`. -/
theorem counterexample14Graph_adj_iff (u v : Fin 14) :
    counterexample14Graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5), s(2, 4), s(2, 6), s(3, 5),
        s(3, 6), s(7, 8), s(7, 9), s(7, 10), s(8, 11), s(8, 12), s(9, 11), s(9, 13),
        s(10, 12), s(10, 13), s(4, 11), s(5, 12), s(6, 13)} : Finset (Sym2 (Fin 14))) := by
  change counterexample14Adj u v = true ↔ _
  revert u v
  decide

/-- Computable decidability of adjacency in `counterexample14Graph`. -/
instance instDecidableRelCounterexample14GraphAdj :
    DecidableRel counterexample14Graph.Adj := fun u v ↦
  decidable_of_iff _ (counterexample14Graph_adj_iff u v).symm

/-! ## Cubic Regularity and Bipartiteness -/

/-- `counterexample14Graph` is $3$-regular. -/
theorem counterexample14Graph_isRegularOfDegree_three :
    counterexample14Graph.IsRegularOfDegree 3 := by
  intro v
  rw [← counterexample14Graph.card_neighborFinset_eq_degree]
  have hfilt : counterexample14Graph.neighborFinset v =
      Finset.univ.filter fun w : Fin 14 ↦ counterexample14Adj v w = true := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp [counterexample14Graph]
  rw [hfilt]
  revert v
  decide

private def counterexample14Color (v : Fin 14) : Fin 2 :=
  match v.1 with
  | 0 | 4 | 5 | 6 | 8 | 9 | 10 => 0
  | _ => 1

private lemma counterexample14Color_valid :
    ∀ u v : Fin 14, counterexample14Adj u v = true →
      counterexample14Color u ≠ counterexample14Color v := by
  decide

/-- `counterexample14Graph` is bipartite, witnessed by the 2-coloring with color classes
`{0, 4, 5, 6, 8, 9, 10}` and `{1, 2, 3, 7, 11, 12, 13}`. -/
theorem counterexample14Graph_isBipartite :
    counterexample14Graph.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk counterexample14Color fun {u v} h ↦ counterexample14Color_valid u v h⟩

/-! ## 3-Vertex-Connectivity -/

private def baseVert (a b : Fin 14) : Fin 14 :=
  if (0 : Fin 14) ≠ a ∧ (0 : Fin 14) ≠ b then 0
  else if (1 : Fin 14) ≠ a ∧ (1 : Fin 14) ≠ b then 1
  else 2

private lemma baseVert_not_mem (a b : Fin 14) :
    baseVert a b ∉ ({a, b} : Set (Fin 14)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  revert a b
  decide

private def bfsStep (a b : Fin 14) (vis : List (Fin 14)) : List (Fin 14) :=
  (List.finRange 14).filter fun w ↦
    vis.elem w || (w != a && w != b && vis.any fun x ↦ counterexample14Adj x w)

private def bfsN (a b : Fin 14) : ℕ → List (Fin 14)
  | 0 => [baseVert a b]
  | n + 1 => bfsStep a b (bfsN a b n)

private lemma bfsStep_sound (a b : Fin 14) {vis : List (Fin 14)}
    (hvis : ∀ x ∈ vis, ∃ hx : x ∉ ({a, b} : Set (Fin 14)),
      (counterexample14Graph.induce ({a, b} : Set (Fin 14))ᶜ).Reachable
        ⟨baseVert a b, baseVert_not_mem a b⟩ ⟨x, hx⟩) :
    ∀ w ∈ bfsStep a b vis, ∃ hw : w ∉ ({a, b} : Set (Fin 14)),
      (counterexample14Graph.induce ({a, b} : Set (Fin 14))ᶜ).Reachable
        ⟨baseVert a b, baseVert_not_mem a b⟩ ⟨w, hw⟩ := by
  intro w hw
  simp only [bfsStep, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
    List.elem_eq_mem, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at hw
  rcases hw with hw_vis | ⟨⟨hwa, hwb⟩, x, hx_vis, hx_adj⟩
  · exact hvis w hw_vis
  · obtain ⟨hx_not, hx_reach⟩ := hvis x hx_vis
    have hw_not : w ∉ ({a, b} : Set (Fin 14)) := by
      simp [hwa, hwb]
    refine ⟨hw_not, hx_reach.trans ?_⟩
    exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.induce_adj]; exact hx_adj)

private lemma bfsN_sound (a b : Fin 14) (n : ℕ) :
    ∀ w ∈ bfsN a b n, ∃ hw : w ∉ ({a, b} : Set (Fin 14)),
      (counterexample14Graph.induce ({a, b} : Set (Fin 14))ᶜ).Reachable
        ⟨baseVert a b, baseVert_not_mem a b⟩ ⟨w, hw⟩ := by
  induction n with
  | zero =>
    intro w hw
    simp only [bfsN, List.mem_singleton] at hw
    subst hw
    exact ⟨baseVert_not_mem a b, SimpleGraph.Reachable.refl _⟩
  | succ n ih =>
    exact bfsStep_sound a b ih

private def bfsCovers (a b : Fin 14) : Bool :=
  let vis := bfsN a b 6
  (List.finRange 14).all fun w ↦ w == a || w == b || vis.elem w

private lemma bfsCovers_all :
    ∀ a b : Fin 14, a ≤ b → bfsCovers a b = true := by
  decide

private lemma preconnected_induce_compl_pair (a b : Fin 14) :
    (counterexample14Graph.induce ({a, b} : Set (Fin 14))ᶜ).Preconnected := by
  wlog hab : a ≤ b generalizing a b
  · have hswap : ({a, b} : Set (Fin 14)) = {b, a} := Set.pair_comm a b
    rw [hswap]
    exact this b a (le_of_not_ge hab)
  have hcov := bfsCovers_all a b hab
  have hreach_base : ∀ v : (({a, b} : Set (Fin 14))ᶜ : Set (Fin 14)),
      (counterexample14Graph.induce ({a, b} : Set (Fin 14))ᶜ).Reachable
        ⟨baseVert a b, baseVert_not_mem a b⟩ v := by
    rintro ⟨w, hw⟩
    have hmem : w ∈ bfsN a b 6 := by
      simp only [bfsCovers, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
        beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hcov
      have hw' := hcov w
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      rcases hw' with (rfl | rfl) | hmem
      · exact (hw.1 rfl).elim
      · exact (hw.2 rfl).elim
      · exact hmem
    obtain ⟨_, hreach⟩ := bfsN_sound a b 6 w hmem
    exact hreach
  intro u v
  exact (hreach_base u).symm.trans (hreach_base v)

/-- `counterexample14Graph` is $3$-vertex-connected. -/
theorem counterexample14Graph_isVertexConnected_three :
    counterexample14Graph.IsVertexConnected 3 := by
  classical
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  · intro s hs u v
    have hs_lt : s.toFinset.card < 3 := by
      have h1 : (s.toFinset.card : ℕ∞) = s.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      rw [← h1] at hs
      exact_mod_cast hs
    have hex : ∃ a b : Fin 14, s ⊆ ({a, b} : Set (Fin 14)) ∧
        u.1 ∉ ({a, b} : Set (Fin 14)) ∧ v.1 ∉ ({a, b} : Set (Fin 14)) := by
      have hle : s.toFinset.card ≤ 2 := by omega
      interval_cases hcard : s.toFinset.card
      · have hs_empty : s = ∅ := by
          simpa using Finset.card_eq_zero.mp hcard
        have hne : (Finset.univ \ ({u.1, v.1} : Finset (Fin 14))).Nonempty := by
          rw [← Finset.card_pos]
          have hsub : ({u.1, v.1} : Finset (Fin 14)) ⊆ Finset.univ := Finset.subset_univ _
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
          have h2 : ({u.1, v.1} : Finset (Fin 14)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨a, ha⟩ := hne
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at ha
        exact ⟨a, a, by simp [hs_empty], by simp [Ne.symm ha.1], by simp [Ne.symm ha.2]⟩
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        have hs_eq : s = {a} := by
          ext x
          simpa [ha] using (Set.mem_toFinset (s := s) (a := x)).symm
        exact ⟨a, a, by simp [hs_eq], by simpa [hs_eq] using u.2, by simpa [hs_eq] using v.2⟩
      · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hcard
        have hs_eq : s = {a, b} := by
          ext x
          simpa [hab] using (Set.mem_toFinset (s := s) (a := x)).symm
        exact ⟨a, b, by simp [hs_eq], by simpa [hs_eq] using u.2, by simpa [hs_eq] using v.2⟩
    obtain ⟨a, b, hsub, hu_not, hv_not⟩ := hex
    have hreach := preconnected_induce_compl_pair a b ⟨u.1, hu_not⟩ ⟨v.1, hv_not⟩
    let f : counterexample14Graph.induce ({a, b} : Set (Fin 14))ᶜ →g
        counterexample14Graph.induce sᶜ :=
      { toFun := fun x ↦ ⟨x.1, fun hxs ↦ x.2 (hsub hxs)⟩
        map_rel' := fun h ↦ h }
    exact hreach.map f

/-! ## Planar Rotation System and Planarity -/

private def rotNbr (u v : Fin 14) : Fin 14 :=
  match u.1, v.1 with
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 5 | 1, 5 => 4 | 1, 4 => 0
  | 2, 0 => 4 | 2, 4 => 6 | 2, 6 => 0
  | 3, 0 => 6 | 3, 6 => 5 | 3, 5 => 0
  | 4, 1 => 11 | 4, 11 => 2 | 4, 2 => 1
  | 5, 3 => 12 | 5, 12 => 1 | 5, 1 => 3
  | 6, 2 => 13 | 6, 13 => 3 | 6, 3 => 2
  | 7, 8 => 10 | 7, 10 => 9 | 7, 9 => 8
  | 8, 7 => 11 | 8, 11 => 12 | 8, 12 => 7
  | 9, 7 => 13 | 9, 13 => 11 | 9, 11 => 7
  | 10, 7 => 12 | 10, 12 => 13 | 10, 13 => 7
  | 11, 9 => 4 | 11, 4 => 8 | 11, 8 => 9
  | 12, 8 => 5 | 12, 5 => 10 | 12, 10 => 8
  | 13, 10 => 6 | 13, 6 => 9 | 13, 9 => 10
  | _, _ => v

private lemma rotNbr_adj :
    ∀ u v : Fin 14, counterexample14Adj u v = true →
      counterexample14Adj u (rotNbr u v) = true := by
  decide

private lemma rotNbr_cube :
    ∀ u v : Fin 14, counterexample14Adj u v = true →
      rotNbr u (rotNbr u (rotNbr u v)) = v := by
  decide

private lemma rotNbr_same_orbit :
    ∀ u v₁ v₂ : Fin 14, counterexample14Adj u v₁ = true → counterexample14Adj u v₂ = true →
      v₂ = v₁ ∨ v₂ = rotNbr u v₁ ∨ v₂ = rotNbr u (rotNbr u v₁) := by
  decide

private def counterexample14RotPerm : Perm counterexample14Graph.Dart where
  toFun d := ⟨(d.fst, rotNbr d.fst d.snd), rotNbr_adj d.fst d.snd d.adj⟩
  invFun d := ⟨(d.fst, rotNbr d.fst (rotNbr d.fst d.snd)),
    rotNbr_adj d.fst _ (rotNbr_adj d.fst d.snd d.adj)⟩
  left_inv d := by
    cases d with | mk p hp =>
    exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (rotNbr_cube p.1 p.2 hp))
  right_inv d := by
    cases d with | mk p hp =>
    exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (rotNbr_cube p.1 p.2 hp))

private lemma counterexample14RotPerm_fst (d : counterexample14Graph.Dart) :
    (counterexample14RotPerm d).fst = d.fst := rfl

private lemma counterexample14RotPerm_sameCycle (d₁ d₂ : counterexample14Graph.Dart)
    (h : d₁.fst = d₂.fst) : counterexample14RotPerm.SameCycle d₁ d₂ := by
  have horb := rotNbr_same_orbit d₁.fst d₁.snd d₂.snd d₁.adj (h ▸ d₂.adj)
  rcases horb with h0 | h1 | h2
  · refine ⟨0, SimpleGraph.Dart.ext _ _ (Prod.ext h h0.symm)⟩
  · refine ⟨1, ?_⟩
    simp only [zpow_one]
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h h1.symm)
  · refine ⟨2, ?_⟩
    have h2' : (counterexample14RotPerm ^ (2 : ℤ)) d₁ =
        counterexample14RotPerm (counterexample14RotPerm d₁) := by
      rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, Perm.mul_apply]
    rw [h2']
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h h2.symm)

private def faceId (u v : Fin 14) : Fin 9 :=
  match u.1, v.1 with
  | 0, 1 | 2, 0 | 4, 2 | 1, 4 => 0
  | 0, 2 | 3, 0 | 6, 3 | 2, 6 => 1
  | 0, 3 | 1, 0 | 5, 1 | 3, 5 => 2
  | 1, 5 | 4, 1 | 11, 4 | 8, 11 | 12, 8 | 5, 12 => 3
  | 2, 4 | 6, 2 | 13, 6 | 9, 13 | 11, 9 | 4, 11 => 4
  | 3, 6 | 5, 3 | 12, 5 | 10, 12 | 13, 10 | 6, 13 => 5
  | 7, 8 | 10, 7 | 12, 10 | 8, 12 => 6
  | 7, 10 | 9, 7 | 13, 9 | 10, 13 => 7
  | _, _ => 8

private def faceRepPair (i : Fin 9) : Fin 14 × Fin 14 :=
  match i.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 5) | 4 => (2, 4) | 5 => (3, 6)
  | 6 => (7, 8) | 7 => (7, 10) | _ => (7, 9)

private def faceNextPair (p : Fin 14 × Fin 14) : Fin 14 × Fin 14 :=
  (rotNbr p.1 p.2, p.1)

private lemma faceId_next :
    ∀ u v : Fin 14, counterexample14Adj u v = true →
      faceId (rotNbr u v) u = faceId u v := by
  decide

private lemma faceRepPair_adj :
    ∀ i : Fin 9, counterexample14Adj (faceRepPair i).1 (faceRepPair i).2 = true := by
  decide

private lemma faceId_faceRepPair :
    ∀ i : Fin 9, faceId (faceRepPair i).1 (faceRepPair i).2 = i := by
  decide

private lemma faceNextPair_reaches_rep :
    ∀ u v : Fin 14, counterexample14Adj u v = true →
      ∃ k : Fin 6, faceNextPair^[k.1] (u, v) = faceRepPair (faceId u v) := by
  decide

private lemma facePerm_iterate_toProd (k : ℕ) (d : counterexample14Graph.Dart) :
    (((dartRev counterexample14Graph * counterexample14RotPerm) ^ k) d).toProd =
      faceNextPair^[k] d.toProd := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

private lemma orbitCount_facePerm_eq_nine :
    orbitCount (dartRev counterexample14Graph * counterexample14RotPerm) = 9 := by
  let φ : Perm counterexample14Graph.Dart :=
    dartRev counterexample14Graph * counterexample14RotPerm
  have hinv : ∀ d : counterexample14Graph.Dart, faceId (φ d).fst (φ d).snd = faceId d.fst d.snd :=
    fun d ↦ faceId_next d.fst d.snd d.adj
  have hinv_zpow : ∀ (k : ℤ) (d : counterexample14Graph.Dart),
      faceId ((φ ^ k) d).fst ((φ ^ k) d).snd = faceId d.fst d.snd := by
    intro k
    induction k using Int.induction_on with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [zpow_add_one, Perm.mul_apply, ih, hinv]
    | pred k ih =>
      intro d
      rw [zpow_sub_one, Perm.mul_apply, ih]
      have h := hinv (φ⁻¹ d)
      rw [Perm.inv_def, φ.apply_symm_apply] at h
      exact h.symm
  have hsc_id : ∀ d₁ d₂ : counterexample14Graph.Dart,
      φ.SameCycle d₁ d₂ → faceId d₁.fst d₁.snd = faceId d₂.fst d₂.snd := by
    rintro d₁ d₂ ⟨k, rfl⟩
    exact (hinv_zpow k d₁).symm
  let rep : Fin 9 → counterexample14Graph.Dart := fun i ↦ ⟨faceRepPair i, faceRepPair_adj i⟩
  have hreach : ∀ d : counterexample14Graph.Dart, φ.SameCycle d (rep (faceId d.fst d.snd)) := by
    intro d
    obtain ⟨k, hk⟩ := faceNextPair_reaches_rep d.fst d.snd d.adj
    refine ⟨(k.1 : ℤ), ?_⟩
    rw [zpow_natCast]
    exact SimpleGraph.Dart.ext _ _ ((facePerm_iterate_toProd k.1 d).trans hk)
  let e : Quotient (SameCycle.setoid φ) ≃ Fin 9 :=
    { toFun := Quotient.lift (fun d ↦ faceId d.fst d.snd) hsc_id
      invFun := fun i ↦ ⟦rep i⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound (hreach d).symm
      right_inv := fun i ↦ faceId_faceRepPair i }
  rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_dart_counterexample14Graph :
    Nat.card counterexample14Graph.Dart = 42 := by
  rw [Nat.card_eq_fintype_card, counterexample14Graph.dart_card_eq_twice_card_edges,
    ← counterexample14Graph.sum_degrees_eq_twice_card_edges]
  have hsum : ∑ v : Fin 14, counterexample14Graph.degree v = ∑ _v : Fin 14, 3 :=
    Finset.sum_congr rfl fun v _ ↦ counterexample14Graph_isRegularOfDegree_three v
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma orbitCount_rot_eq_fourteen :
    orbitCount counterexample14RotPerm = 14 := by
  have hinv_zpow : ∀ (k : ℤ) (d : counterexample14Graph.Dart),
      ((counterexample14RotPerm ^ k) d).fst = d.fst := by
    intro k
    induction k using Int.induction_on with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [zpow_add_one, Perm.mul_apply, ih, counterexample14RotPerm_fst]
    | pred k ih =>
      intro d
      rw [zpow_sub_one, Perm.mul_apply, ih]
      have h := counterexample14RotPerm_fst (counterexample14RotPerm⁻¹ d)
      rw [Perm.inv_def, counterexample14RotPerm.apply_symm_apply] at h
      exact h.symm
  have hsc : ∀ d₁ d₂ : counterexample14Graph.Dart,
      counterexample14RotPerm.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := fun d₁ d₂ ↦
    ⟨fun ⟨k, hk⟩ ↦ by rw [← hk, hinv_zpow], counterexample14RotPerm_sameCycle d₁ d₂⟩
  have hnoiso : ∀ v : Fin 14, ∃ w : Fin 14, counterexample14Graph.Adj v w := by
    intro v
    have hpos : 0 < (counterexample14Graph.neighborFinset v).card := by
      rw [counterexample14Graph.card_neighborFinset_eq_degree,
        counterexample14Graph_isRegularOfDegree_three v]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (counterexample14Graph.mem_neighborFinset v w).mp hw⟩
  let e : Quotient (SameCycle.setoid counterexample14RotPerm) ≃ Fin 14 :=
    { toFun := Quotient.lift (fun d ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
      invFun := fun v ↦ ⟦⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
      right_inv := fun _ ↦ rfl }
  rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Explicit genus-zero planar rotation system on `counterexample14Graph` with 14 vertices, 21
edges (42 darts), and 9 faces (six 4-cycles and three 6-cycles). -/
def counterexample14Rotation : SimpleGraph.PlanarRotation counterexample14Graph where
  rot := counterexample14RotPerm
  fst_rot := counterexample14RotPerm_fst
  sameCycle_of_fst_eq := counterexample14RotPerm_sameCycle
  euler_eq_two := by
    have hV := orbitCount_rot_eq_fourteen
    have hD := card_dart_counterexample14Graph
    have hE2 := (dartRev_isPerfectMatching counterexample14Graph).two_mul_orbitCount
    have hF := orbitCount_facePerm_eq_nine
    omega

/-- `counterexample14Graph` is Wagner-planar. -/
theorem counterexample14Graph_isWagnerPlanar :
    counterexample14Graph.IsWagnerPlanar :=
  counterexample14Rotation.isWagnerPlanar
    (counterexample14Graph_isVertexConnected_three.connected (by decide))
    ⟨⟨(0, 1), by change counterexample14Adj 0 1 = true; decide⟩⟩

/-! ## Structural Obstruction for $\alpha$-Graphs -/

/-- Any induced copy of $Q_3 - v$ in an $\alpha$-graph `alphaGraph H` completes to a $3$-cube:
the three degree-2 vertices `B₁₂`, `B₁₃`, `B₂₃` necessarily share a common neighbor `Z` in
`alphaGraph H`. -/
theorem alphaGraph_Q3_minus_v_common_neighbor {V : Type*} [Finite V] (H : SimpleGraph V)
    {X A₁ A₂ A₃ B₁₂ B₁₃ B₂₃ : AlphaSet H}
    (hXA₁ : (alphaGraph H).Adj X A₁) (hXA₂ : (alphaGraph H).Adj X A₂)
    (hXA₃ : (alphaGraph H).Adj X A₃)
    (hA₁B₁₂ : (alphaGraph H).Adj A₁ B₁₂) (hA₂B₁₂ : (alphaGraph H).Adj A₂ B₁₂)
    (hA₁B₁₃ : (alphaGraph H).Adj A₁ B₁₃) (hA₃B₁₃ : (alphaGraph H).Adj A₃ B₁₃)
    (hA₂B₂₃ : (alphaGraph H).Adj A₂ B₂₃) (hA₃B₂₃ : (alphaGraph H).Adj A₃ B₂₃)
    (hXB₁₂ : ¬ (alphaGraph H).Adj X B₁₂) (hXB₁₂_ne : X ≠ B₁₂)
    (hXB₁₃ : ¬ (alphaGraph H).Adj X B₁₃) (hXB₁₃_ne : X ≠ B₁₃)
    (hXB₂₃ : ¬ (alphaGraph H).Adj X B₂₃) (hXB₂₃_ne : X ≠ B₂₃)
    (hA₁₂ : ¬ (alphaGraph H).Adj A₁ A₂) (hA₁₂_ne : A₁ ≠ A₂)
    (hA₁₃ : ¬ (alphaGraph H).Adj A₁ A₃) (hA₁₃_ne : A₁ ≠ A₃)
    (hA₂₃ : ¬ (alphaGraph H).Adj A₂ A₃) (hA₂₃_ne : A₂ ≠ A₃) :
    ∃ Z : AlphaSet H,
      (alphaGraph H).Adj B₁₂ Z ∧ (alphaGraph H).Adj B₁₃ Z ∧ (alphaGraph H).Adj B₂₃ Z := by
  classical
  have hX_ids : H.IsIndepDominatingSet (X.1 : Set V) := X.2.isIndepDominatingSet_of_indepNum
  have hA₁_ids : H.IsIndepDominatingSet (A₁.1 : Set V) := A₁.2.isIndepDominatingSet_of_indepNum
  have hA₂_ids : H.IsIndepDominatingSet (A₂.1 : Set V) := A₂.2.isIndepDominatingSet_of_indepNum
  have hA₃_ids : H.IsIndepDominatingSet (A₃.1 : Set V) := A₃.2.isIndepDominatingSet_of_indepNum
  have hB₁₂_ids : H.IsIndepDominatingSet (B₁₂.1 : Set V) := B₁₂.2.isIndepDominatingSet_of_indepNum
  have hB₁₃_ids : H.IsIndepDominatingSet (B₁₃.1 : Set V) := B₁₃.2.isIndepDominatingSet_of_indepNum
  have hB₂₃_ids : H.IsIndepDominatingSet (B₂₃.1 : Set V) := B₂₃.2.isIndepDominatingSet_of_indepNum
  obtain ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hx₁₂, hy₁, hy₂, hy₁₂, hxy₁, hxy₂, _, _, hy₁y₂_nadj,
      hA₁eq, hA₂eq, hB₁₂eq⟩ :=
    slideAdj_C4_struct hX_ids hA₁_ids hA₂_ids hB₁₂_ids
      (alphaGraph_adj.mp hXA₁) (alphaGraph_adj.mp hA₁B₁₂)
      (alphaGraph_adj.mp hXA₂) (alphaGraph_adj.mp hA₂B₁₂)
      (fun h ↦ hXB₁₂ (alphaGraph_adj.mpr h)) (fun h ↦ hA₁₂ (alphaGraph_adj.mpr h))
      (fun h ↦ hXB₁₂_ne (Subtype.ext h)) (fun h ↦ hA₁₂_ne (Subtype.ext h))
  obtain ⟨x₁', x₃, y₁', y₃, hx₁', hx₃, hx₁₃', hy₁', hy₃, hy₁₃', _, hxy₃, _, _, hy₁y₃_nadj',
      hA₁eq', hA₃eq, hB₁₃eq'⟩ :=
    slideAdj_C4_struct hX_ids hA₁_ids hA₃_ids hB₁₃_ids
      (alphaGraph_adj.mp hXA₁) (alphaGraph_adj.mp hA₁B₁₃)
      (alphaGraph_adj.mp hXA₃) (alphaGraph_adj.mp hA₃B₁₃)
      (fun h ↦ hXB₁₃ (alphaGraph_adj.mpr h)) (fun h ↦ hA₁₃ (alphaGraph_adj.mpr h))
      (fun h ↦ hXB₁₃_ne (Subtype.ext h)) (fun h ↦ hA₁₃_ne (Subtype.ext h))
  obtain ⟨rfl, rfl⟩ := SlideAdj.unique_witness hx₁ hy₁ hA₁eq hx₁' hy₁' hA₁eq'
  obtain ⟨x₂', x₃', y₂', y₃', hx₂', hx₃', hx₂₃', hy₂', hy₃', hy₂₃', _, _, _, _, hy₂y₃_nadj',
      hA₂eq', hA₃eq', hB₂₃eq'⟩ :=
    slideAdj_C4_struct hX_ids hA₂_ids hA₃_ids hB₂₃_ids
      (alphaGraph_adj.mp hXA₂) (alphaGraph_adj.mp hA₂B₂₃)
      (alphaGraph_adj.mp hXA₃) (alphaGraph_adj.mp hA₃B₂₃)
      (fun h ↦ hXB₂₃ (alphaGraph_adj.mpr h)) (fun h ↦ hA₂₃ (alphaGraph_adj.mpr h))
      (fun h ↦ hXB₂₃_ne (Subtype.ext h)) (fun h ↦ hA₂₃_ne (Subtype.ext h))
  obtain ⟨rfl, rfl⟩ := SlideAdj.unique_witness hx₂ hy₂ hA₂eq hx₂' hy₂' hA₂eq'
  obtain ⟨rfl, rfl⟩ := SlideAdj.unique_witness hx₃ hy₃ hA₃eq hx₃' hy₃' hA₃eq'
  let R : Finset V := ((X.1.erase x₁).erase x₂).erase x₃
  let Zfin : Finset V := insert y₁ (insert y₂ (insert y₃ R))
  have hy_not_R : ∀ (y : V), y ∉ X.1 → y ∉ R := fun y hy hmem ↦
    hy (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)))
  have hy_nadj_R : ∀ w ∈ R, ¬ H.Adj y₁ w ∧ ¬ H.Adj y₂ w ∧ ¬ H.Adj y₃ w := by
    intro w hw
    simp only [R, Finset.mem_erase] at hw
    rcases hw with ⟨hwx₃, hwx₂, hwx₁, hwX⟩
    have h1 : ¬ H.Adj y₁ w :=
      A₁.2.1 (hA₁eq ▸ Finset.mem_insert_self y₁ _)
        (hA₁eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx₁, hwX⟩))
        (fun h ↦ hy₁ (h ▸ hwX))
    have h2 : ¬ H.Adj y₂ w :=
      A₂.2.1 (hA₂eq ▸ Finset.mem_insert_self y₂ _)
        (hA₂eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx₂, hwX⟩))
        (fun h ↦ hy₂ (h ▸ hwX))
    have h3 : ¬ H.Adj y₃ w :=
      A₃.2.1 (hA₃eq ▸ Finset.mem_insert_self y₃ _)
        (hA₃eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx₃, hwX⟩))
        (fun h ↦ hy₃ (h ▸ hwX))
    exact ⟨h1, h2, h3⟩
  have hZ_indep : H.IsIndepSet (Zfin : Set V) := by
    intro u hu v hv huv hadj
    simp only [Zfin, Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | rfl | rfl | huR
    · rcases hv with rfl | rfl | rfl | hvR
      · exact huv rfl
      · exact hy₁y₂_nadj hadj
      · exact hy₁y₃_nadj' hadj
      · exact (hy_nadj_R v hvR).1 hadj
    · rcases hv with rfl | rfl | rfl | hvR
      · exact hy₁y₂_nadj hadj.symm
      · exact huv rfl
      · exact hy₂y₃_nadj' hadj
      · exact (hy_nadj_R v hvR).2.1 hadj
    · rcases hv with rfl | rfl | rfl | hvR
      · exact hy₁y₃_nadj' hadj.symm
      · exact hy₂y₃_nadj' hadj.symm
      · exact huv rfl
      · exact (hy_nadj_R v hvR).2.2 hadj
    · rcases hv with rfl | rfl | rfl | hvR
      · exact (hy_nadj_R u huR).1 hadj.symm
      · exact (hy_nadj_R u huR).2.1 hadj.symm
      · exact (hy_nadj_R u huR).2.2 hadj.symm
      · exact X.2.1
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huR)))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvR)))
          huv hadj
  have hZ_card : Zfin.card = H.indepNum := by
    have h3_le : 3 ≤ X.1.card := by
      have hsub : ({x₁, x₂, x₃} : Finset V) ⊆ X.1 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      have hc : ({x₁, x₂, x₃} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hx₂₃']
        · simp [hx₁₂, hx₁₃']
      exact hc ▸ Finset.card_le_card hsub
    have hR_card : R.card = X.1.card - 3 := by
      have hx₂'mem : x₂ ∈ X.1.erase x₁ := Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂⟩
      have hx₃'mem : x₃ ∈ (X.1.erase x₁).erase x₂ :=
        Finset.mem_erase.mpr ⟨hx₂₃'.symm, Finset.mem_erase.mpr ⟨hx₁₃'.symm, hx₃⟩⟩
      rw [show R = ((X.1.erase x₁).erase x₂).erase x₃ from rfl,
        Finset.card_erase_of_mem hx₃'mem, Finset.card_erase_of_mem hx₂'mem,
        Finset.card_erase_of_mem hx₁]
      omega
    have hy₃_not : y₃ ∉ R := hy_not_R y₃ hy₃
    have hy₂_not : y₂ ∉ insert y₃ R := by
      simp [hy₂₃', hy_not_R y₂ hy₂]
    have hy₁_not : y₁ ∉ insert y₂ (insert y₃ R) := by
      simp [hy₁₂, hy₁₃', hy_not_R y₁ hy₁]
    have hXcard : X.1.card = H.indepNum := X.2.card_eq
    rw [show Zfin = insert y₁ (insert y₂ (insert y₃ R)) from rfl,
      Finset.card_insert_of_notMem hy₁_not, Finset.card_insert_of_notMem hy₂_not,
      Finset.card_insert_of_notMem hy₃_not, hR_card]
    omega
  let Z : AlphaSet H := ⟨Zfin, hZ_indep, hZ_card⟩
  refine ⟨Z, ?_, ?_, ?_⟩
  · rw [alphaGraph_adj, slideAdj_iff_insert_erase]
    refine ⟨x₃, hB₁₂eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hx₂₃'.symm, Finset.mem_erase.mpr ⟨hx₁₃'.symm, hx₃⟩⟩)),
      y₃, ?_, hxy₃, ?_⟩
    · rw [hB₁₂eq]
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨hy₁₃'.symm, hy₂₃'.symm, fun _ _ h ↦ hy₃ h⟩
    · ext z
      simp only [Z, Zfin, R, hB₁₂eq, Finset.mem_insert, Finset.mem_erase]
      have hy₁x₃ : y₁ ≠ x₃ := fun h ↦ hy₁ (h ▸ hx₃)
      have hy₂x₃ : y₂ ≠ x₃ := fun h ↦ hy₂ (h ▸ hx₃)
      constructor
      · rintro (rfl | rfl | rfl | ⟨hz₃, hz₂, hz₁, hzX⟩)
        · exact Or.inr ⟨hy₁x₃, Or.inl rfl⟩
        · exact Or.inr ⟨hy₂x₃, Or.inr (Or.inl rfl)⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz₃, Or.inr (Or.inr ⟨hz₂, hz₁, hzX⟩)⟩
      · rintro (rfl | ⟨hz₃, rfl | rfl | ⟨hz₂, hz₁, hzX⟩⟩)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨hz₃, hz₂, hz₁, hzX⟩))
  · rw [alphaGraph_adj, slideAdj_iff_insert_erase]
    refine ⟨x₂, hB₁₃eq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hx₂₃', Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂⟩⟩)),
      y₂, ?_, hxy₂, ?_⟩
    · rw [hB₁₃eq']
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨hy₁₂.symm, hy₂₃', fun _ _ h ↦ hy₂ h⟩
    · ext z
      simp only [Z, Zfin, R, hB₁₃eq', Finset.mem_insert, Finset.mem_erase]
      have hy₁x₂ : y₁ ≠ x₂ := fun h ↦ hy₁ (h ▸ hx₂)
      have hy₃x₂ : y₃ ≠ x₂ := fun h ↦ hy₃ (h ▸ hx₂)
      constructor
      · rintro (rfl | rfl | rfl | ⟨hz₃, hz₂, hz₁, hzX⟩)
        · exact Or.inr ⟨hy₁x₂, Or.inl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy₃x₂, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨hz₂, Or.inr (Or.inr ⟨hz₃, hz₁, hzX⟩)⟩
      · rintro (rfl | ⟨hz₂, rfl | rfl | ⟨hz₃, hz₁, hzX⟩⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr ⟨hz₃, hz₂, hz₁, hzX⟩))
  · rw [alphaGraph_adj, slideAdj_iff_insert_erase]
    refine ⟨x₁, hB₂₃eq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hx₁₃', Finset.mem_erase.mpr ⟨hx₁₂, hx₁⟩⟩)),
      y₁, ?_, hxy₁, ?_⟩
    · rw [hB₂₃eq']
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨hy₁₂, hy₁₃', fun _ _ h ↦ hy₁ h⟩
    · ext z
      simp only [Z, Zfin, R, hB₂₃eq', Finset.mem_insert, Finset.mem_erase]
      have hy₂x₁ : y₂ ≠ x₁ := fun h ↦ hy₂ (h ▸ hx₁)
      have hy₃x₁ : y₃ ≠ x₁ := fun h ↦ hy₃ (h ▸ hx₁)
      constructor
      · rintro (rfl | rfl | rfl | ⟨hz₃, hz₂, hz₁, hzX⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy₂x₁, Or.inl rfl⟩
        · exact Or.inr ⟨hy₃x₁, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨hz₁, Or.inr (Or.inr ⟨hz₃, hz₂, hzX⟩)⟩
      · rintro (rfl | ⟨hz₁, rfl | rfl | ⟨hz₃, hz₂, hzX⟩⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr ⟨hz₃, hz₂, hz₁, hzX⟩))

private lemma c14_adj {u v : Fin 14} (h : counterexample14Adj u v = true) :
    counterexample14Graph.Adj u v := h

private lemma c14_not_adj {u v : Fin 14} (h : counterexample14Adj u v = false) :
    ¬ counterexample14Graph.Adj u v := fun hadj ↦ by
  change counterexample14Adj u v = true at hadj
  rw [h] at hadj
  exact Bool.false_ne_true hadj

/-- `counterexample14Graph` is not an $\alpha$-graph: vertices `0..6` induce a copy of $Q_3 - v$
whose degree-2 vertices `4`, `5`, `6` have no common neighbor. -/
theorem not_isAlphaGraph_counterexample14Graph :
    ¬ IsAlphaGraph counterexample14Graph := by
  intro h
  rcases isAlphaGraph_iff.mp h with ⟨n, H, ⟨e⟩⟩
  obtain ⟨Z, h4Z, h5Z, h6Z⟩ :=
    alphaGraph_Q3_minus_v_common_neighbor H
      (X := e 0) (A₁ := e 1) (A₂ := e 2) (A₃ := e 3)
      (B₁₂ := e 4) (B₁₃ := e 5) (B₂₃ := e 6)
      (e.map_rel_iff.mpr (c14_adj (by decide))) (e.map_rel_iff.mpr (c14_adj (by decide)))
      (e.map_rel_iff.mpr (c14_adj (by decide))) (e.map_rel_iff.mpr (c14_adj (by decide)))
      (e.map_rel_iff.mpr (c14_adj (by decide))) (e.map_rel_iff.mpr (c14_adj (by decide)))
      (e.map_rel_iff.mpr (c14_adj (by decide))) (e.map_rel_iff.mpr (c14_adj (by decide)))
      (e.map_rel_iff.mpr (c14_adj (by decide)))
      (fun h' ↦ c14_not_adj (by decide) (e.map_rel_iff.mp h')) (e.injective.ne (by decide))
      (fun h' ↦ c14_not_adj (by decide) (e.map_rel_iff.mp h')) (e.injective.ne (by decide))
      (fun h' ↦ c14_not_adj (by decide) (e.map_rel_iff.mp h')) (e.injective.ne (by decide))
      (fun h' ↦ c14_not_adj (by decide) (e.map_rel_iff.mp h')) (e.injective.ne (by decide))
      (fun h' ↦ c14_not_adj (by decide) (e.map_rel_iff.mp h')) (e.injective.ne (by decide))
      (fun h' ↦ c14_not_adj (by decide) (e.map_rel_iff.mp h')) (e.injective.ne (by decide))
  have h4 : counterexample14Adj 4 (e.symm Z) = true := by
    change counterexample14Graph.Adj 4 (e.symm Z)
    rw [← e.map_rel_iff, e.apply_symm_apply]; exact h4Z
  have h5 : counterexample14Adj 5 (e.symm Z) = true := by
    change counterexample14Graph.Adj 5 (e.symm Z)
    rw [← e.map_rel_iff, e.apply_symm_apply]; exact h5Z
  have h6 : counterexample14Adj 6 (e.symm Z) = true := by
    change counterexample14Graph.Adj 6 (e.symm Z)
    rw [← e.map_rel_iff, e.apply_symm_apply]; exact h6Z
  have hno : ∀ z : Fin 14, ¬ (counterexample14Adj 4 z = true ∧
      counterexample14Adj 5 z = true ∧ counterexample14Adj 6 z = true) := by
    decide
  exact hno (e.symm Z) ⟨h4, h5, h6⟩

/-! ## Headline Disproof and Non-Vacuity -/

/-- Disproof of the literal $\alpha$-graph claim for cubic $3$-connected bipartite planar graphs:
there exists a finite cubic $3$-connected bipartite planar graph (`counterexample14Graph`) that is
not an $\alpha$-graph. -/
theorem thm_c_3con_alpha_disproof :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → G.IsVertexConnected 3 →
        G.IsBipartite → G.IsWagnerPlanar → IsAlphaGraph G) := by
  intro h
  exact not_isAlphaGraph_counterexample14Graph
    (h 14 counterexample14Graph
      counterexample14Graph_isRegularOfDegree_three
      counterexample14Graph_isVertexConnected_three
      counterexample14Graph_isBipartite
      counterexample14Graph_isWagnerPlanar)

/-- Non-vacuity of the standing hypotheses: there exists a finite cubic $3$-connected bipartite
planar graph (`counterexample14Graph`). -/
theorem thm_c_3con_hypotheses_nonvacuous :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ G.IsVertexConnected 3 ∧
        G.IsBipartite ∧ G.IsWagnerPlanar :=
  ⟨14, counterexample14Graph, instDecidableRelCounterexample14GraphAdj,
    counterexample14Graph_isRegularOfDegree_three,
    counterexample14Graph_isVertexConnected_three,
    counterexample14Graph_isBipartite,
    counterexample14Graph_isWagnerPlanar⟩

end

end Papers.arxiv_2305_17814
