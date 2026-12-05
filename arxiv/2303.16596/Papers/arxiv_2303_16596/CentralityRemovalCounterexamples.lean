module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.CentralityRemoval

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Unconditioned and Weak-Only Centrality Removal Statements

Explicit genuine-carrier counterexamples demonstrating why the unconditioned and weak-only
formulations of Theorem A.1, Lemma B.1, and Corollary A.1 require positive survival probability
and local convergence in probability, from Remco van der Hofstad and Manish Pandey,
*Connectivity of random graphs after centrality-based vertex removal* (`arXiv:2303.16596v1`),
proved under standard Lean axioms.

## Main declarations

- `erratum_killedGraph_zero_survival`: cycle graphs `C_{n+3}` converge locally in probability to
  the infinite line `ℤ` where `degree = 2 > 1`, so `V(G_n(deg, 1)) = ∅`.
- `erratum_killedGraph_weakOnly_positive_survival`: local weak convergence with positive survival
  probability fails to yield local weak convergence of `G_n(deg, 1)` to `killedCondLimitMeasure`.
- `erratum_giant_upperBound_weakOnly`: local weak convergence fails to yield the giant-component
  probability upper bound even with `0`-radius constant centrality `R ≡ 0 ≤ 1`.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Theorem A.1 (lines 154--156), Corollary A.1 (lines 161--165),
  and Lemma B.1 (lines 588--594).

## Formalization notes

- `erratum_killedGraph_zero_survival` and `erratum_killedGraph_weakOnly_positive_survival`:
  Theorem A.1 and Lemma B.1 require both positive survival probability
  `0 < μ.real {x | R.evalClassUniv x ≤ r}` and local convergence in probability.
- `erratum_giant_upperBound_weakOnly`: Corollary A.1 requires local convergence in probability
  rather than local weak convergence.
-/

public section

namespace Papers.arxiv_2303_16596

open BoundedContinuousFunction Filter Graph MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 6. Genuine-Carrier Counterexamples for Unconditioned and Weak-Only Errata -/

private theorem integral_two_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x y : α) (f : α → ℝ) :
    ∫ z, f z ∂(a • Measure.dirac x + b • Measure.dirac y) =
      a.toReal * f x + b.toReal * f y := by
  rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure ha)
      ((integrable_dirac eNorm_lt_top).smul_measure hb),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]

private def simpleGraphIso {α : Type*} (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).toSimpleGraph ≃g H where
  toFun x := x.1
  invFun x := ⟨x, Graph.vertexSet_ofSimpleGraph H ▸ Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    change H.Adj u.1 v.1 ↔ (Graph.ofSimpleGraph H).toSimpleGraph.Adj u v
    rw [Graph.toSimpleGraph_adj, Graph.ofSimpleGraph_adj_iff]
    exact ⟨fun h ↦ ⟨fun heq ↦ H.ne_of_adj h (congrArg Subtype.val heq), h⟩, fun h ↦ h.2⟩

private theorem ofSimpleGraph_edgeMultiplicity_one {α : Type*} {H : SimpleGraph α} {x y : α}
    (h : H.Adj x y) :
    (Graph.ofSimpleGraph H).edgeMultiplicity x y = 1 := by
  rw [edgeMultiplicity_def]
  have hl : (Graph.ofSimpleGraph H).linkEdgeSet x y = {s(x, y)} := by
    ext e; simp only [mem_linkEdgeSet_iff, Graph.ofSimpleGraph_isLink, Set.mem_singleton_iff]
    exact ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, he ▸ h⟩⟩
  rw [hl, Set.ncard_singleton]

private theorem ofSimpleGraph_edgeMultiplicity_zero {α : Type*} {H : SimpleGraph α} {x y : α}
    (h : ¬ H.Adj x y) :
    (Graph.ofSimpleGraph H).edgeMultiplicity x y = 0 := by
  rw [edgeMultiplicity_def]
  have hl : (Graph.ofSimpleGraph H).linkEdgeSet x y = ∅ := by
    ext e; simp only [mem_linkEdgeSet_iff, Graph.ofSimpleGraph_isLink, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨rfl, ha⟩; exact h ha
  rw [hl, Set.ncard_empty]

private theorem killedGraph_eq_self_of_forall_le {N : ℕ} (R : StrictlyLocalCentrality.{0, 0} N)
    (r : ℝ) {α : Type} {β : Type} (G : Graph α β) (hR : ∀ v ∈ V(G), R.eval G v ≤ r) :
    killedGraph G R r = G := by
  refine Graph.ext (by
    ext v; simp only [mem_vertexSet_killedGraph, and_iff_left_iff_imp]; exact hR v) fun e u v ↦ ?_
  rw [killedGraph_def, deleteVerts_isLink]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, not_lt.mpr (hR u h.left_mem), not_lt.mpr (hR v h.right_mem)⟩⟩

private theorem killedClassSurv_of_forall_le {N : ℕ} (R : StrictlyLocalCentrality.{0, 0} N)
    (r : ℝ) {α : Type} {β : Type} (G : Graph α β) (hloc : G.IsLocallyFinite) (o : α)
    (ho : o ∈ V(G)) (hR : ∀ v ∈ V(G), R.eval G v ≤ r) :
    killedClassSurv R r (rootedComponentClass G hloc o ho) =
      rootedComponentClass G hloc o ho := by
  rw [killedClassSurv_rootedComponentClass R r G hloc o ho (hR o ho),
    RootedMultigraphClass.eq_iff_forall_ball_eq]; intro l
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass, rootedComponentClass_eq_iff_of_connected
      ((killedGraph G R r).ballSubgraph_connected
        ((mem_vertexSet_killedGraph G R r o).mpr ⟨ho, hR o ho⟩) l)
      (G.ballSubgraph_connected ho l)]
  have hVeq : V(killedGraph G R r) = V(G) := by
    ext v; rw [mem_vertexSet_killedGraph]; exact ⟨And.left, fun hv ↦ ⟨hv, hR v hv⟩⟩
  have hiso : IsRootedMultigraphIso (killedGraph G R r) o G o :=
    (isRootedMultigraphIso_def _ _ _ _).mpr ⟨(mem_vertexSet_killedGraph G R r o).mpr ⟨ho, hR o ho⟩,
      ho,
      { toFun := fun x ↦ ⟨x.1, hVeq ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hVeq.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl },
      rfl,
      fun x y ↦ isInducedSubgraph_edgeMultiplicity_eq (killedGraph_isInducedSubgraph G R r)
        x.2 y.2⟩
  exact hiso.ballSubgraph (killedGraph_isLocallyFinite hloc R r) hloc l

private theorem rootedComponentClass_eq_of_component_iso {α β γ : Type} {G : Graph α β}
    (hloc : G.IsLocallyFinite) {H : SimpleGraph γ} [Finite γ] (hH : H.Connected)
    (e : γ → α) (he_mem : ∀ c, e c ∈ V(G)) (he_inj : Function.Injective e)
    (he_link_one : ∀ c₁ c₂, H.Adj c₁ c₂ → G.edgeMultiplicity (e c₁) (e c₂) = 1)
    (he_link_zero : ∀ c₁ c₂, ¬ H.Adj c₁ c₂ → G.edgeMultiplicity (e c₁) (e c₂) = 0)
    (he_closed : ∀ c x, G.Adj (e c) x → x ∈ Set.range e) (o : γ) :
    rootedComponentClass G hloc (e o) (he_mem o) =
      rootedComponentClass (Graph.ofSimpleGraph H) (Graph.IsLocallyFinite.of_finite_edgeSet _)
        o (Graph.vertexSet_ofSimpleGraph H ▸ Set.mem_univ o) := by
  let C := (G.connectedComponentOf (e o) (he_mem o)).1
  have hCG : C ≤i G := (G.connectedComponentOf (e o) (he_mem o)).2.isInducedSubgraph
  have hreach : ∀ {u v : γ}, H.Walk u v → G.Reachable (e u) (e v) := fun p ↦ by
    induction p with
    | nil => exact Graph.Reachable.refl (he_mem _)
    | @cons a b _ h _ ih =>
        have hm : 0 < G.edgeMultiplicity (e a) (e b) := by rw [he_link_one a b h]; omega
        rw [edgeMultiplicity_def] at hm
        obtain ⟨eb, heb⟩ := Set.nonempty_of_ncard_ne_zero hm.ne'
        exact ((mem_linkEdgeSet_iff _ _ _ _).mp heb).reachable.trans ih
  have hmem_range : ∀ c, e c ∈ V(C) := fun c ↦
    (G.mem_vertexSet_connectedComponentOf_iff (he_mem o)).mpr (hreach (hH.preconnected o c).some)
  have hV_eq : V(C) = Set.range e := Set.Subset.antisymm (fun x hx ↦ by
    rw [mem_vertexSet_connectedComponentOf_iff] at hx
    exact hx.elim fun p ↦ by
      clear hx; revert p
      suffices h : ∀ {u y : α} (p : G.Walk u y), u ∈ Set.range e → y ∈ Set.range e from
        fun p ↦ h p ⟨o, rfl⟩
      intro u y p; induction p with
      | nil => exact id
      | @cons _ z _ _ h _ ih => rintro ⟨c, rfl⟩; exact ih (he_closed c z h.adj))
    (by rintro _ ⟨c, rfl⟩; exact hmem_range c)
  rw [rootedComponentClass_eq_iff, Graph.Connected.connectedComponentOf_eq_self
    (Graph.connected_iff_toSimpleGraph_connected.mpr ((simpleGraphIso H).connected_iff.mpr hH))]
  let φ : V(Graph.ofSimpleGraph H) ≃ V(C) := Equiv.ofBijective (fun c ↦ ⟨e c.1, hmem_range c.1⟩)
    ⟨fun _ _ h ↦ Subtype.ext (he_inj (Subtype.mk.inj h)),
     fun v ↦ by
       have hc' : v.1 ∈ Set.range e := hV_eq ▸ v.2
       exact ⟨⟨hc'.choose, Graph.vertexSet_ofSimpleGraph H ▸ Set.mem_univ _⟩,
         Subtype.ext hc'.choose_spec⟩⟩
  have hφ_val (z : V(Graph.ofSimpleGraph H)) : (φ z).1 = e z.1 := rfl
  refine ((isRootedMultigraphIso_def _ _ _ _).mpr
    ⟨Graph.vertexSet_ofSimpleGraph H ▸ Set.mem_univ o, hmem_range o, φ, rfl, fun x y ↦ ?_⟩).symm
  rw [isInducedSubgraph_edgeMultiplicity_eq hCG (φ x).2 (φ y).2, hφ_val x, hφ_val y]
  by_cases hxy : H.Adj x.1 y.1
  · rw [ofSimpleGraph_edgeMultiplicity_one hxy, he_link_one x.1 y.1 hxy]
  · rw [ofSimpleGraph_edgeMultiplicity_zero hxy, he_link_zero x.1 y.1 hxy]

private def lineSimpleGraph : SimpleGraph ℤ where
  Adj a b := a - b = 1 ∨ b - a = 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

private theorem lineGraph_isLocallyFinite :
    (Graph.ofSimpleGraph lineSimpleGraph).IsLocallyFinite := by
  refine (isLocallyFinite_iff _).mpr fun a _ ↦ ?_
  refine ((Set.finite_singleton s(a, a - 1)).insert s(a, a + 1)).subset fun e ⟨y, hy⟩ ↦ ?_
  rw [Graph.ofSimpleGraph_isLink] at hy
  rcases hy with ⟨rfl, h1 | h1⟩
  · right; simp [show y = a - 1 by omega]
  · left; simp [show y = a + 1 by omega]

private theorem lineSimpleGraph_walk_natAbs {a b : ℤ} (p : lineSimpleGraph.Walk a b) :
    (a - b).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x z y h q ih =>
      have h1 : (x - z).natAbs = 1 := by rcases h with hxz | hzx <;> omega
      rw [SimpleGraph.Walk.length_cons]; omega

private theorem lineSimpleGraph_exists_walk (n : ℕ) (a : ℤ) :
    (∃ p : lineSimpleGraph.Walk a (a + n), p.length = n) ∧
      (∃ q : lineSimpleGraph.Walk a (a - n), q.length = n) := by
  induction n generalizing a with
  | zero => exact ⟨⟨.copy .nil rfl (by simp), by simp⟩, ⟨.copy .nil rfl (by simp), by simp⟩⟩
  | succ n ih =>
      obtain ⟨p, hp⟩ := (ih (a + 1)).1; obtain ⟨q, hq⟩ := (ih (a - 1)).2
      have h1 : lineSimpleGraph.Adj a (a + 1) := Or.inr (by ring)
      have h2 : lineSimpleGraph.Adj a (a - 1) := Or.inl (by ring)
      exact ⟨⟨.cons h1 (p.copy rfl (by push_cast; ring)),
          by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hp]⟩,
        ⟨.cons h2 (q.copy rfl (by push_cast; ring)),
          by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hq]⟩⟩

private theorem cycleSimpleGraph_walk_exists_int {m : ℕ} {u v : Fin (m + 3)}
    (p : (SimpleGraph.cycleGraph (m + 3)).Walk u v) :
    ∃ a : ℤ, a.natAbs ≤ p.length ∧ v = u + a • (1 : Fin (m + 3)) := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons x z y h q ih =>
      obtain ⟨a', ha', hy⟩ := ih
      rcases (SimpleGraph.cycleGraph_adj).mp h with h1 | h1
      · refine ⟨a' - 1, by rw [SimpleGraph.Walk.length_cons]; omega, ?_⟩
        have hz : z = x - 1 := by rw [← h1]; abel
        rw [hy, hz, sub_smul, one_smul]; abel
      · refine ⟨a' + 1, by rw [SimpleGraph.Walk.length_cons]; omega, ?_⟩
        have hz : z = x + 1 := by rw [← h1]; abel
        rw [hy, hz, add_smul, one_smul]; abel

private theorem zsmul_one_eq_zero_iff (n : ℕ) [NeZero n] (c : ℤ) :
    c • (1 : Fin n) = 0 ↔ ((n : ℤ) ∣ c) := by
  rw [← (ZMod.finEquiv n).injective.eq_iff, map_zero, map_zsmul (ZMod.finEquiv n) c 1, map_one,
    zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem cycleGraph_ball_eq_lineGraph {m k : ℕ} (hm : 2 * k ≤ m) (o : Fin (m + 3)) :
    RootedMultigraphClass.ball k
        (rootedComponentClass (Graph.ofSimpleGraph (SimpleGraph.cycleGraph (m + 3)))
          (Graph.IsLocallyFinite.of_finite_edgeSet _) o
          (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ o)) =
      RootedMultigraphClass.ball k
        (rootedComponentClass (Graph.ofSimpleGraph lineSimpleGraph) lineGraph_isLocallyFinite 0
          (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)) := by
  let C := Graph.ofSimpleGraph (SimpleGraph.cycleGraph (m + 3))
  let L := Graph.ofSimpleGraph lineSimpleGraph
  have hoC : o ∈ V(C) := Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ o
  have h0L : (0 : ℤ) ∈ V(L) := Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0
  rw [RootedMultigraphClass.ball_rootedComponentClass,
    RootedMultigraphClass.ball_rootedComponentClass,
    rootedComponentClass_eq_iff_of_connected (C.ballSubgraph_connected hoC k)
      (L.ballSubgraph_connected h0L k)]
  let φ₀ : ℤ → Fin (m + 3) := fun a ↦ o + a • (1 : Fin (m + 3))
  let hφ₀_hom : lineSimpleGraph →g SimpleGraph.cycleGraph (m + 3) :=
    ⟨φ₀, fun {a b} hab ↦ (SimpleGraph.cycleGraph_adj).mpr (hab.imp
      (fun h1 ↦ by simp [φ₀, add_sub_add_left_eq_sub, ← sub_smul, h1])
      (fun h1 ↦ by simp [φ₀, add_sub_add_left_eq_sub, ← sub_smul, h1]))⟩
  have hL_ball : ∀ a : ℤ, a ∈ L.closedBallSet 0 k ↔ a.natAbs ≤ k := fun a ↦ by
    rw [mem_closedBallSet_iff]
    refine ⟨fun ⟨_, _, hed⟩ ↦ ?_,
      fun ha ↦ ⟨h0L, Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ _, ?_⟩⟩
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed)
      have hlin : (0 - a).natAbs ≤ p.length := by
        simpa [simpleGraphIso] using
          lineSimpleGraph_walk_natAbs (p.map (simpleGraphIso lineSimpleGraph).toHom)
      rw [← hp] at hed
      exact_mod_cast le_trans (Nat.cast_le.mpr (by simpa using hlin)) hed
    · refine le_trans ?_ (Nat.cast_le.mpr ha)
      rcases Int.natAbs_eq a with ha_pos | ha_neg
      · obtain ⟨p, hp⟩ := (lineSimpleGraph_exists_walk a.natAbs 0).1
        let hw := (p.copy rfl (show (0 : ℤ) + a.natAbs = a by omega)).map
          (simpleGraphIso lineSimpleGraph).symm.toHom
        have hlen : hw.length = a.natAbs := by simp [hw, hp]
        exact (SimpleGraph.edist_le hw).trans_eq (by rw [hlen])
      · obtain ⟨q, hq⟩ := (lineSimpleGraph_exists_walk a.natAbs 0).2
        let hw := (q.copy rfl (show (0 : ℤ) - a.natAbs = a by omega)).map
          (simpleGraphIso lineSimpleGraph).symm.toHom
        have hlen : hw.length = a.natAbs := by simp [hw, hq]
        exact (SimpleGraph.edist_le hw).trans_eq (by rw [hlen])
  have hC_ball : ∀ v : Fin (m + 3), v ∈ C.closedBallSet o k →
      ∃ a : ℤ, a.natAbs ≤ k ∧ v = φ₀ a := fun v hv ↦ by
    obtain ⟨_, _, hed⟩ := mem_closedBallSet_iff.mp hv
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed)
    obtain ⟨a, ha, hv_eq⟩ := cycleSimpleGraph_walk_exists_int
      (p.map (simpleGraphIso (SimpleGraph.cycleGraph (m + 3))).toHom)
    have ha' : a.natAbs ≤ p.length := by simpa using ha
    have hv' : v = φ₀ a := by simpa [simpleGraphIso, φ₀] using hv_eq
    exact ⟨a, by exact_mod_cast le_trans (Nat.cast_le.mpr ha') (hp ▸ hed), hv'⟩
  have hmem_map : ∀ {a : ℤ}, a ∈ V(L.ballSubgraph 0 k) → φ₀ a ∈ V(C.ballSubgraph o k) := by
    intro a ha; rw [vertexSet_ballSubgraph] at ha ⊢
    obtain ⟨_, _, hed⟩ := mem_closedBallSet_iff.mp ha
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed)
    refine mem_closedBallSet_iff.mpr ⟨hoC, Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ _, ?_⟩
    let pw := ((p.map (simpleGraphIso lineSimpleGraph).toHom).map hφ₀_hom).map
      (simpleGraphIso (SimpleGraph.cycleGraph (m + 3))).symm.toHom
    have hφa_mem : φ₀ a ∈ V(C) := Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ _
    let pwc : C.toSimpleGraph.Walk ⟨o, hoC⟩ ⟨φ₀ a, hφa_mem⟩ := pw.copy
      (Subtype.ext (by simp [simpleGraphIso, hφ₀_hom, φ₀]))
      (Subtype.ext (by simp [simpleGraphIso, hφ₀_hom, φ₀]))
    have hlen : pwc.length = p.length := by
      dsimp only [pwc, pw]
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_map,
        SimpleGraph.Walk.length_map]
    exact le_trans (SimpleGraph.edist_le pwc) (by rw [hlen, hp]; exact hed)
  have hinj : ∀ a b : ℤ, a.natAbs ≤ k → b.natAbs ≤ k → (φ₀ a = φ₀ b ↔ a = b) := fun a b ha hb ↦
    ⟨fun heq ↦ by
      have hdvd := (zsmul_one_eq_zero_iff (m + 3) (a - b)).mp (by
        rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel heq))
      by_contra hne
      have hle := Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr hne)
      rw [Int.natAbs_natCast] at hle; omega, congrArg φ₀⟩
  have hadj : ∀ a b : ℤ, a.natAbs ≤ k → b.natAbs ≤ k →
      ((SimpleGraph.cycleGraph (m + 3)).Adj (φ₀ a) (φ₀ b) ↔ lineSimpleGraph.Adj a b) :=
    fun a b ha hb ↦ ⟨fun h ↦ by
      rcases (SimpleGraph.cycleGraph_adj).mp h with h1 | h1
      · left
        have h1' : a • (1 : Fin (m + 3)) - b • 1 = 1 := by
          simpa [φ₀, add_sub_add_left_eq_sub] using h1
        have hdvd := (zsmul_one_eq_zero_iff (m + 3) (a - b - 1)).mp (by
          rw [sub_smul, sub_smul, one_smul]; exact sub_eq_zero.mpr h1')
        by_contra hne
        have hle := Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr hne)
        rw [Int.natAbs_natCast] at hle; omega
      · right
        have h1' : b • (1 : Fin (m + 3)) - a • 1 = 1 := by
          simpa [φ₀, add_sub_add_left_eq_sub] using h1
        have hdvd := (zsmul_one_eq_zero_iff (m + 3) (b - a - 1)).mp (by
          rw [sub_smul, sub_smul, one_smul]; exact sub_eq_zero.mpr h1')
        by_contra hne
        have hle := Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr hne)
        rw [Int.natAbs_natCast] at hle; omega,
      fun h ↦ show (SimpleGraph.cycleGraph (m + 3)).Adj (hφ₀_hom a) (hφ₀_hom b) from
        hφ₀_hom.map_adj h⟩
  let f : V(L.ballSubgraph 0 k) → V(C.ballSubgraph o k) := fun a ↦ ⟨φ₀ a.1, hmem_map a.2⟩
  have hbij : Function.Bijective f :=
    ⟨fun a b hab ↦ Subtype.ext ((hinj a.1 b.1 ((hL_ball a.1).mp ((vertexSet_ballSubgraph L 0 k) ▸
      a.2)) ((hL_ball b.1).mp ((vertexSet_ballSubgraph L 0 k) ▸ b.2))).mp (Subtype.mk.inj hab)),
     fun v ↦ let ⟨a, ha, hv⟩ := hC_ball v.1 ((vertexSet_ballSubgraph C o k) ▸ v.2)
       ⟨⟨a, (vertexSet_ballSubgraph L 0 k).symm ▸ (hL_ball a).mpr ha⟩, Subtype.ext hv.symm⟩⟩
  refine ((isRootedMultigraphIso_def _ _ _ _).mpr ⟨L.self_mem_vertexSet_ballSubgraph h0L k,
    C.self_mem_vertexSet_ballSubgraph hoC k, Equiv.ofBijective f hbij,
    Subtype.ext (by simp [f, φ₀]), fun x y ↦ ?_⟩).symm
  change (L.ballSubgraph 0 k).edgeMultiplicity x.1 y.1 =
    (C.ballSubgraph o k).edgeMultiplicity (φ₀ x.1) (φ₀ y.1)
  rw [isInducedSubgraph_edgeMultiplicity_eq (ballSubgraph_isInducedSubgraph L 0 k) x.2 y.2,
    isInducedSubgraph_edgeMultiplicity_eq (ballSubgraph_isInducedSubgraph C o k)
      (hmem_map x.2) (hmem_map y.2)]
  have hadj_xy := hadj x.1 y.1 ((hL_ball x.1).mp ((vertexSet_ballSubgraph L 0 k) ▸ x.2))
    ((hL_ball y.1).mp ((vertexSet_ballSubgraph L 0 k) ▸ y.2))
  by_cases hxy : lineSimpleGraph.Adj x.1 y.1
  · rw [ofSimpleGraph_edgeMultiplicity_one hxy,
      ofSimpleGraph_edgeMultiplicity_one (hadj_xy.mpr hxy)]
  · rw [ofSimpleGraph_edgeMultiplicity_zero hxy,
      ofSimpleGraph_edgeMultiplicity_zero (fun hc ↦ hxy (hadj_xy.mp hc))]

private theorem tendsto_cycleGraph_empiricalAvg (f : RootedMultigraphClass →ᵇ ℝ) :
    Tendsto (fun n ↦ (Graph.ofSimpleGraph (SimpleGraph.cycleGraph (n + 3))).empiricalRootedAvg
        (Graph.IsLocallyFinite.of_finite_edgeSet _) f)
      atTop (nhds (f (rootedComponentClass (Graph.ofSimpleGraph lineSimpleGraph)
        lineGraph_isLocallyFinite 0 (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)))) := by
  let μLine := rootedComponentClass (Graph.ofSimpleGraph lineSimpleGraph)
    lineGraph_isLocallyFinite 0 (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp f.continuous μLine ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨2 * k, fun n hn ↦ ?_⟩
  let C := Graph.ofSimpleGraph (SimpleGraph.cycleGraph (n + 3))
  have hC : C.IsLocallyFinite := Graph.IsLocallyFinite.of_finite_edgeSet _
  have hV_eq : V(C) = Set.univ := Graph.vertexSet_ofSimpleGraph _
  have : Finite V(C) := Set.toFinite _
  have : Fintype V(C) := Fintype.ofFinite _
  have hcard : Nat.card V(C) = n + 3 := by
    rw [hV_eq]; simp
  have hpt : ∀ v : V(C), |f (rootedComponentClass C hC v.1 v.2) - f μLine| < ε := fun v ↦ by
    simpa [Real.dist_eq] using hcont _ (lt_of_le_of_lt
      ((RootedMultigraphClass.dist_le_one_div_add_one_iff
        (rootedComponentClass C hC v.1 v.2) μLine k).mpr (cycleGraph_ball_eq_lineGraph hn v.1)) hk)
  rw [empiricalRootedAvg_def, Real.dist_eq, tsum_fintype]
  have hdiff : (∑ v : V(C), f (rootedComponentClass C hC v.1 v.2)) / (Nat.card V(C) : ℝ) -
      f μLine =
      (∑ v : V(C), (f (rootedComponentClass C hC v.1 v.2) - f μLine)) / (Nat.card V(C) : ℝ) := by
    have hc : (Nat.card V(C) : ℝ) ≠ 0 := by rw [hcard]; positivity
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
    field_simp [hc]
  have hc_pos : (0 : ℝ) < Nat.card V(C) := by rw [hcard]; positivity
  rw [hdiff, abs_div, abs_of_pos hc_pos]
  calc |∑ v : V(C), (f (rootedComponentClass C hC v.1 v.2) - f μLine)| / (Nat.card V(C) : ℝ)
    _ ≤ (∑ v : V(C), |f (rootedComponentClass C hC v.1 v.2) - f μLine|) / (Nat.card V(C) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ < (∑ _v : V(C), ε) / (Nat.card V(C) : ℝ) := div_lt_div_of_pos_right
        (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hV_eq ▸ Set.mem_univ 0⟩, Finset.mem_univ _⟩
          fun v _ ↦ hpt v) hc_pos
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hcard]
        have hc : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hc]

/-- Counterexample for Erratum 1 (zero survival limit): deterministic `C_{n+3}` converges locally
in probability to `δ_{line}` where `degree = 2 > 1`, so `V(G_n(deg, 1)) = ∅`. -/
theorem erratum_killedGraph_zero_survival :
    ∃ (G : ∀ n : ℕ, Unit → Graph (Fin (n + 3)) (Sym2 (Fin (n + 3))))
      (hloc : ∀ n ω, (G n ω).IsLocallyFinite) (μ : ProbabilityMeasure RootedMultigraphClass),
      (∀ n ω, V(G n ω).Finite ∧ V(G n ω).Nonempty) ∧
      TendstoLocallyInProb (fun _ ↦ Measure.dirac ()) G hloc μ ∧
      (∀ M : ℕ, Tendsto (fun n ↦ (Measure.dirac ()).real {ω | Nat.card V(G n ω) < M})
        atTop (nhds 0)) ∧
      (μ : Measure RootedMultigraphClass).real
        {x | (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} = 0 ∧
      ∀ n ω, V(killedGraph (G n ω) degreeStrictlyLocalCentrality.{0, 0} 1) = ∅ := by
  let G : ∀ n : ℕ, Unit → Graph (Fin (n + 3)) (Sym2 (Fin (n + 3))) :=
    fun n _ ↦ Graph.ofSimpleGraph (SimpleGraph.cycleGraph (n + 3))
  have hloc : ∀ n ω, (G n ω).IsLocallyFinite :=
    fun _ _ ↦ Graph.IsLocallyFinite.of_finite_edgeSet _
  let μLine := rootedComponentClass (Graph.ofSimpleGraph lineSimpleGraph)
    lineGraph_isLocallyFinite 0 (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  let μ : ProbabilityMeasure RootedMultigraphClass := ⟨Measure.dirac μLine, inferInstance⟩
  refine ⟨G, hloc, μ, fun _ _ ↦ ⟨Set.toFinite _, ⟨0, Graph.vertexSet_ofSimpleGraph _ ▸
      Set.mem_univ 0⟩⟩, ?_, fun M ↦ ?_, ?_, fun n ω ↦ ?_⟩
  · rw [tendstoLocallyInProb_iff_forall_bcf
      (fun _ _ ↦ Set.toFinite _) (fun _ _ ↦ ⟨0, Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0⟩)]
    intro f ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_cycleGraph_empiricalAvg f)) ε hε
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
    have hnot : () ∉ {ω : Unit | ε ≤ |(G n ω).empiricalRootedAvg (hloc n ω) f -
        ∫ x, f x ∂(μ : Measure RootedMultigraphClass)|} := by
      rw [Set.mem_ofPred_eq, not_le]
      have hint : ∫ x, f x ∂(μ : Measure RootedMultigraphClass) = f μLine :=
        integral_dirac _ μLine
      rw [hint]; simpa [G, Real.dist_eq] using hN₀ n hn
    simp [Measure.dirac_real_apply, Set.indicator_of_notMem hnot]
  · refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn ↦ ?_
    have hcard : Nat.card V(G n ()) = n + 3 := by
      rw [Graph.vertexSet_ofSimpleGraph]; simp
    have hsempty : {ω : Unit | Nat.card V(G n ω) < M} = ∅ := by
      ext ⟨⟩; simp [hcard]; omega
    rw [hsempty]; simp
  · have hdeg2 : (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv μLine = 2 := by
      dsimp [μLine]
      rw [StrictlyLocalCentrality.evalClassUniv_rootedComponentClass,
        degreeStrictlyLocalCentrality_eval]
      have hnb : (lineSimpleGraph.neighborSet 0 : Set ℤ) = {-1, 1} := by
        ext a; simp only [SimpleGraph.mem_neighborSet, lineSimpleGraph, Set.mem_insert_iff,
          Set.mem_singleton_iff]; omega
      have : Finite (lineSimpleGraph.neighborSet 0) :=
        Set.Finite.to_subtype (hnb ▸ (Set.finite_singleton 1).insert (-1))
      have : Fintype (lineSimpleGraph.neighborSet 0) := Fintype.ofFinite _
      have hc : (lineSimpleGraph.neighborSet 0).ncard = 2 := by rw [hnb, Set.ncard_pair (by omega)]
      have hfc : Fintype.card (lineSimpleGraph.neighborSet 0) = 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hc]
      rw [Graph.degree_ofSimpleGraph, ← SimpleGraph.card_neighborSet_eq_degree, hfc]
      norm_num
    have hnot : μLine ∉ {x : RootedMultigraphClass |
        (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} := by
      rw [Set.mem_ofPred_eq, hdeg2]; norm_num
    simp [μ, Measure.dirac_real_apply, Set.indicator_of_notMem hnot]
  · ext v
    rw [mem_vertexSet_killedGraph, degreeStrictlyLocalCentrality_eval, Graph.degree_ofSimpleGraph,
      SimpleGraph.cycleGraph_degree_three_le]
    simp only [Set.mem_empty_iff_false, iff_false, not_and, not_le]; intro _; norm_num

private abbrev k1Graph : Graph (Fin 1) (Sym2 (Fin 1)) :=
  Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin 1))
private abbrev k2Graph : Graph (Fin 2) (Sym2 (Fin 2)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
private abbrev k3Graph : Graph (Fin 3) (Sym2 (Fin 3)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))

private def erratumWeakAdj (n : ℕ)
    (u v : (Fin 2 ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) × Fin 3)) : Prop :=
  match u, v with
  | .inl (.inl i), .inl (.inl j) => i ≠ j
  | .inr (i, a), .inr (j, b) => i = j ∧ a ≠ b
  | _, _ => False

private noncomputable def erratumWeakBaseGraph (n : ℕ) :
    Graph ((Fin 2 ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) × Fin 3))
      (Sym2 ((Fin 2 ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) × Fin 3))) :=
  Graph.ofSimpleGraph
    { Adj := erratumWeakAdj n
      symm := ⟨fun u v h ↦ by
        rcases u with (i | i) | ⟨i, a⟩ <;> rcases v with (j | j) | ⟨j, b⟩ <;>
          simp_all [erratumWeakAdj, eq_comm]⟩
      loopless := ⟨fun u h ↦ by rcases u with (i | i) | ⟨i, a⟩ <;> simp [erratumWeakAdj] at h⟩ }

private theorem erratumWeakBaseGraph_isLink (n : ℕ)
    {e : Sym2 ((Fin 2 ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) × Fin 3))}
    {u v : (Fin 2 ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) × Fin 3)} :
    (erratumWeakBaseGraph n).IsLink e u v ↔ e = s(u, v) ∧ erratumWeakAdj n u v := by
  rw [erratumWeakBaseGraph, Graph.ofSimpleGraph_isLink]
  exact ⟨fun ⟨he, h⟩ ↦ ⟨he, by subst he; simpa only [SimpleGraph.mem_edgeSet] using h⟩,
    fun ⟨he, h⟩ ↦ ⟨he, by subst he; simpa only [SimpleGraph.mem_edgeSet] using h⟩⟩

/-- Counterexample for Erratum 1 (local weak convergence only, positive survival). -/
theorem erratum_killedGraph_weakOnly_positive_survival :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (α β : ℕ → Type) (G : ∀ n, Ω → Graph (α n) (β n))
      (hloc : ∀ n ω, (G n ω).IsLocallyFinite) (μ : ProbabilityMeasure RootedMultigraphClass),
      (∀ n ω, V(G n ω).Finite ∧ V(G n ω).Nonempty) ∧
      (∀ n ω, V(killedGraph (G n ω) degreeStrictlyLocalCentrality.{0, 0} 1).Nonempty) ∧
      TendstoLocallyWeakly (fun _ ↦ P₀) G hloc μ ∧
      0 < (μ : Measure RootedMultigraphClass).real
        {x | (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} ∧
      ¬ TendstoLocallyWeakly (fun _ ↦ P₀)
        (fun n ω ↦ killedGraph (G n ω) degreeStrictlyLocalCentrality.{0, 0} 1)
        (fun n ω ↦ killedGraph_isLocallyFinite (hloc n ω) _ _)
        (killedCondLimitMeasure degreeStrictlyLocalCentrality.{0, 0} 1 μ) := by
  let P₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_iff.mpr (by
    simp [P₀, one_div, ENNReal.inv_two_add_inv_two])
  let α : ℕ → Type := fun n ↦ (Fin 2 ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) × Fin 3)
  let β : ℕ → Type := fun n ↦ Sym2 (α n)
  let Vset : ∀ n, Bool → Set (α n) := fun n ω ↦ match ω with
    | false => {v | match v with | .inl (.inl _) => True | .inr _ => True | _ => False}
    | true => {v | match v with | .inl (.inr _) => True | .inr _ => True | _ => False}
  let G : ∀ n, Bool → Graph (α n) (β n) := fun n ω ↦ (erratumWeakBaseGraph n).induce (Vset n ω)
  have hloc : ∀ n ω, (G n ω).IsLocallyFinite :=
    fun n ω ↦ (Graph.IsLocallyFinite.of_finite_edgeSet _).induce _
  let μ₁ := rootedComponentClass k1Graph (Graph.IsLocallyFinite.of_finite_edgeSet _) 0
    (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  let μ₂ := rootedComponentClass k2Graph (Graph.IsLocallyFinite.of_finite_edgeSet _) 0
    (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  let μ₃ := rootedComponentClass k3Graph (Graph.IsLocallyFinite.of_finite_edgeSet _) 0
    (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  let μ : ProbabilityMeasure RootedMultigraphClass :=
    ⟨(1 / 8 : ℝ≥0∞) • Measure.dirac μ₁ + (7 / 8 : ℝ≥0∞) • Measure.dirac μ₃,
      isProbabilityMeasure_iff.mpr (by
        have h18 : (1 / 8 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
        have h78 : (7 / 8 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
        simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
          smul_eq_mul, mul_one]
        rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h18, h78⟩)
          ENNReal.one_ne_top, ENNReal.toReal_add h18 h78]
        norm_num)⟩
  have hK1_conn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩
  have hG_link_one : ∀ n ω (u v : α n), u ∈ V(G n ω) → v ∈ V(G n ω) →
      erratumWeakAdj n u v → (G n ω).edgeMultiplicity u v = 1 :=
    fun n ω u v hu hv hadj ↦ by
      rw [isInducedSubgraph_edgeMultiplicity_eq
          ⟨(erratumWeakBaseGraph n).induce_le (Graph.vertexSet_ofSimpleGraph _ ▸ Set.subset_univ _),
            fun _ _ _ h hx hy ↦ by rw [induce_isLink]; exact ⟨h, hx, hy⟩⟩ hu hv,
        erratumWeakBaseGraph, ofSimpleGraph_edgeMultiplicity_one hadj]
  have hG_link_zero : ∀ n ω (u v : α n), u ∈ V(G n ω) → v ∈ V(G n ω) →
      ¬ erratumWeakAdj n u v → (G n ω).edgeMultiplicity u v = 0 :=
    fun n ω u v hu hv hadj ↦ by
      rw [isInducedSubgraph_edgeMultiplicity_eq
          ⟨(erratumWeakBaseGraph n).induce_le (Graph.vertexSet_ofSimpleGraph _ ▸ Set.subset_univ _),
            fun _ _ _ h hx hy ↦ by rw [induce_isLink]; exact ⟨h, hx, hy⟩⟩ hu hv,
        erratumWeakBaseGraph, ofSimpleGraph_edgeMultiplicity_zero hadj]
  have hmem_inl_inr : ∀ n (i : Fin (n + 1)), .inl (.inr i) ∈ V(G n true) := fun n i ↦ by
    simp [G, Vset]
  have hmem_inl_inl : ∀ n (i : Fin 2), .inl (.inl i) ∈ V(G n false) := fun n i ↦ by
    simp [G, Vset]
  have hmem_inr : ∀ n ω (i : Fin (n + 1)) (a : Fin 3), .inr (i, a) ∈ V(G n ω) := fun n ω i a ↦ by
    cases ω <;> simp [G, Vset]
  have hcls₁ : ∀ n (i : Fin (n + 1)) (hv : .inl (.inr i) ∈ V(G n true)),
      rootedComponentClass (G n true) (hloc n true) (.inl (.inr i)) hv = μ₁ := fun n i _ ↦
    rootedComponentClass_eq_of_component_iso (hloc n true) hK1_conn (fun _ ↦ .inl (.inr i))
      (fun _ ↦ hmem_inl_inr n i) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun _ _ h ↦ False.elim h)
      (fun _ _ _ ↦ hG_link_zero n true _ _ (hmem_inl_inr n i) (hmem_inl_inr n i)
        (by simp [erratumWeakAdj]))
      (fun _ x hx ↦ by
        obtain ⟨e, he⟩ := hx; rw [induce_isLink, erratumWeakBaseGraph_isLink] at he
        rcases x with (j | j) | ⟨j, b⟩ <;> simp [erratumWeakAdj] at he) 0
  have hcls₂ : ∀ n (i : Fin 2) (hv : .inl (.inl i) ∈ V(G n false)),
      rootedComponentClass (G n false) (hloc n false) (.inl (.inl i)) hv = μ₂ := fun n i _ ↦ by
    have hsw : rootedComponentClass (G n false) (hloc n false)
        (.inl (.inl (Equiv.swap 0 i 0))) (hmem_inl_inl n (Equiv.swap 0 i 0)) = μ₂ :=
      rootedComponentClass_eq_of_component_iso (hloc n false) SimpleGraph.connected_top
        (fun j ↦ .inl (.inl (Equiv.swap 0 i j))) (fun j ↦ hmem_inl_inl n (Equiv.swap 0 i j))
        (fun _ _ h ↦ (Equiv.swap 0 i).injective (Sum.inl.inj (Sum.inl.inj h)))
        (fun a b h ↦ hG_link_one n false _ _ (hmem_inl_inl n _) (hmem_inl_inl n _)
          (by simpa [erratumWeakAdj, (Equiv.swap 0 i).injective.ne_iff] using h))
        (fun a b h ↦ hG_link_zero n false _ _ (hmem_inl_inl n _) (hmem_inl_inl n _)
          (by simpa [erratumWeakAdj, (Equiv.swap 0 i).injective.ne_iff] using h))
        (fun _ x hx ↦ by
          obtain ⟨e, he⟩ := hx; rw [induce_isLink, erratumWeakBaseGraph_isLink] at he
          rcases x with (j | j) | ⟨j, b⟩
          · exact ⟨Equiv.swap 0 i j, by simp⟩
          · simp [erratumWeakAdj] at he
          · simp [erratumWeakAdj] at he) 0
    simpa [Equiv.swap_apply_left] using hsw
  have hcls₃ : ∀ n ω (i : Fin (n + 1)) (a : Fin 3) (hv : .inr (i, a) ∈ V(G n ω)),
      rootedComponentClass (G n ω) (hloc n ω) (.inr (i, a)) hv = μ₃ := fun n ω i a _ ↦ by
    have hsw : rootedComponentClass (G n ω) (hloc n ω)
        (.inr (i, Equiv.swap 0 a 0)) (hmem_inr n ω i (Equiv.swap 0 a 0)) = μ₃ :=
      rootedComponentClass_eq_of_component_iso (hloc n ω) SimpleGraph.connected_top
        (fun b ↦ .inr (i, Equiv.swap 0 a b)) (fun b ↦ hmem_inr n ω i (Equiv.swap 0 a b))
        (fun _ _ h ↦ (Equiv.swap 0 a).injective (Prod.ext_iff.mp (Sum.inr.inj h)).2)
        (fun b₁ b₂ h ↦ hG_link_one n ω _ _ (hmem_inr n ω i _) (hmem_inr n ω i _)
          (by simpa [erratumWeakAdj, (Equiv.swap 0 a).injective.ne_iff] using h))
        (fun b₁ b₂ h ↦ hG_link_zero n ω _ _ (hmem_inr n ω i _) (hmem_inr n ω i _)
          (by simpa [erratumWeakAdj, (Equiv.swap 0 a).injective.ne_iff] using h))
        (fun _ x hx ↦ by
          obtain ⟨e, he⟩ := hx; rw [induce_isLink, erratumWeakBaseGraph_isLink] at he
          rcases x with (j | j) | ⟨j, b⟩
          · simp [erratumWeakAdj] at he
          · simp [erratumWeakAdj] at he
          · exact ⟨Equiv.swap 0 a b, by simp [he.1.2.1]⟩) 0
    simpa [Equiv.swap_apply_left] using hsw
  have hdeg₁ : (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv μ₁ = 0 := by
    dsimp [μ₁]; rw [StrictlyLocalCentrality.evalClassUniv_rootedComponentClass,
      degreeStrictlyLocalCentrality_eval, Graph.degree_ofSimpleGraph, SimpleGraph.bot_degree]; simp
  have hdeg₂ : (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv μ₂ = 1 := by
    dsimp [μ₂]; rw [StrictlyLocalCentrality.evalClassUniv_rootedComponentClass,
      degreeStrictlyLocalCentrality_eval, Graph.degree_ofSimpleGraph]
    have hnb : ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℕ) = 1 := by decide
    simp [hnb]
  have hdeg₃ : (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv μ₃ = 2 := by
    dsimp [μ₃]; rw [StrictlyLocalCentrality.evalClassUniv_rootedComponentClass,
      degreeStrictlyLocalCentrality_eval, Graph.degree_ofSimpleGraph]
    have hnb : ((⊤ : SimpleGraph (Fin 3)).degree 0 : ℕ) = 2 := by decide
    simp [hnb]
  have hev_eval : ∀ n ω (v : α n) (hv : v ∈ V(G n ω)),
      (degreeStrictlyLocalCentrality.{0, 0}).eval (G n ω) v =
        (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv
          (rootedComponentClass (G n ω) (hloc n ω) v hv) := fun n ω v hv ↦
    ((degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv_rootedComponentClass
      (G n ω) (hloc n ω) v hv).symm
  have hsurv_pos : 0 < (μ : Measure RootedMultigraphClass).real
      {x | (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} := by
    have h1 : μ₁ ∈ {x : RootedMultigraphClass |
        (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} := by
      rw [Set.mem_ofPred_eq, hdeg₁]; norm_num
    have h3 : μ₃ ∉ {x : RootedMultigraphClass |
        (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} := by
      rw [Set.mem_ofPred_eq, hdeg₃]; norm_num
    simp [μ, Measure.real_def, h1, h3]
  refine ⟨Bool, inferInstance, P₀, hP₀, α, β, G, hloc, μ,
    fun n ω ↦ ⟨Set.toFinite _, ?_⟩, fun n ω ↦ ?_, ?_, hsurv_pos, ?_⟩
  · cases ω <;> [exact ⟨.inl (.inl 0), hmem_inl_inl n 0⟩; exact ⟨.inl (.inr 0), hmem_inl_inr n 0⟩]
  · cases ω
    · refine ⟨.inl (.inl 0), (mem_vertexSet_killedGraph _ _ _ _).mpr ⟨hmem_inl_inl n 0, ?_⟩⟩
      rw [hev_eval n false (.inl (.inl 0)) (hmem_inl_inl n 0), hcls₂ n 0 _, hdeg₂]
    · refine ⟨.inl (.inr 0), (mem_vertexSet_killedGraph _ _ _ _).mpr ⟨hmem_inl_inr n 0, ?_⟩⟩
      rw [hev_eval n true (.inl (.inr 0)) (hmem_inl_inr n 0), hcls₁ n 0 _, hdeg₁]; norm_num
  · rw [tendstoLocallyWeakly_iff]; intro f
    have havg_f : ∀ n, (G n false).empiricalRootedAvg (hloc n false) f =
        (2 * f μ₂ + (3 * (n + 1 : ℝ)) * f μ₃) / (3 * (n : ℝ) + 5) := fun n ↦ by
      let e : Fin 2 ⊕ (Fin (n + 1) × Fin 3) ≃ V(G n false) :=
        ⟨fun | .inl i => ⟨.inl (.inl i), trivial⟩ | .inr p => ⟨.inr p, trivial⟩,
         fun | ⟨.inl (.inl i), _⟩ => .inl i | ⟨.inr p, _⟩ => .inr p
             | ⟨.inl (.inr _), h⟩ => False.elim h,
         fun | .inl _ => rfl | .inr _ => rfl,
         fun | ⟨.inl (.inl _), _⟩ => rfl | ⟨.inr _, _⟩ => rfl
             | ⟨.inl (.inr _), h⟩ => False.elim h⟩
      have hcard : (Nat.card V(G n false) : ℝ) = 3 * (n : ℝ) + 5 := by
        rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]; simp; ring
      have : Finite V(G n false) := Set.toFinite _
      have : Fintype V(G n false) := Fintype.ofFinite _
      rw [empiricalRootedAvg_def, hcard, ← e.tsum_eq, tsum_fintype]
      simp [e, Fintype.sum_sum_type, hcls₂, hcls₃]; ring
    have havg_t : ∀ n, (G n true).empiricalRootedAvg (hloc n true) f =
        (1 / 4 : ℝ) * f μ₁ + (3 / 4 : ℝ) * f μ₃ := fun n ↦ by
      let e : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 3) ≃ V(G n true) :=
        ⟨fun | .inl i => ⟨.inl (.inr i), trivial⟩ | .inr p => ⟨.inr p, trivial⟩,
         fun | ⟨.inl (.inr i), _⟩ => .inl i | ⟨.inr p, _⟩ => .inr p
             | ⟨.inl (.inl _), h⟩ => False.elim h,
         fun | .inl _ => rfl | .inr _ => rfl,
         fun | ⟨.inl (.inr _), _⟩ => rfl | ⟨.inr _, _⟩ => rfl
             | ⟨.inl (.inl _), h⟩ => False.elim h⟩
      have hcard : (Nat.card V(G n true) : ℝ) = 4 * ((n : ℝ) + 1) := by
        rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]; simp; ring
      have : Finite V(G n true) := Set.toFinite _
      have : Fintype V(G n true) := Fintype.ofFinite _
      rw [empiricalRootedAvg_def, hcard, ← e.tsum_eq, tsum_fintype]
      simp [e, Fintype.sum_sum_type, hcls₁, hcls₃]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]
    have hint_P : ∀ n, ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂P₀ =
        (1 / 2 : ℝ) * (G n false).empiricalRootedAvg (hloc n false) f +
          (1 / 2 : ℝ) * (G n true).empiricalRootedAvg (hloc n true) f := fun n ↦ by
      dsimp [P₀]; rw [integral_two_dirac _ _ (by simp) (by simp)]
      simp [ENNReal.toReal_inv]
    have hint_μ : ∫ x, f x ∂(μ : Measure RootedMultigraphClass) =
        (1 / 8 : ℝ) * f μ₁ + (7 / 8 : ℝ) * f μ₃ := by
      dsimp [μ]
      rw [integral_two_dirac _ _ (ENNReal.div_ne_top (by simp) (by simp))
        (ENNReal.div_ne_top (by simp) (by simp))]
      simp [ENNReal.toReal_div]
    have ht_f : Tendsto (fun n ↦ (G n false).empiricalRootedAvg (hloc n false) f)
        atTop (nhds (f μ₃)) := by
      simp_rw [havg_f]
      have h_eq : (fun n : ℕ ↦ (2 * f μ₂ + 3 * ((n : ℝ) + 1) * f μ₃) / (3 * (n : ℝ) + 5)) =
          fun n : ℕ ↦ (2 * f μ₂ * ((n : ℝ) + 1)⁻¹ + 3 * f μ₃) / (3 + 2 * ((n : ℝ) + 1)⁻¹) := by
        ext n; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn]; ring
      rw [h_eq]
      have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).atTop_add
            tendsto_const_nhds)
      have ht := (((tendsto_const_nhds (x := 2 * f μ₂)).mul ht_inv).add
          (tendsto_const_nhds (x := 3 * f μ₃))).div
        ((tendsto_const_nhds (x := (3 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul ht_inv)) (by norm_num)
      simpa [Pi.div_def] using ht
    simp_rw [hint_P, havg_t, hint_μ]
    rw [show (1 / 8 : ℝ) * f μ₁ + (7 / 8 : ℝ) * f μ₃ =
        (1 / 2 : ℝ) * f μ₃ + (1 / 2 : ℝ) * ((1 / 4 : ℝ) * f μ₁ + (3 / 4 : ℝ) * f μ₃) by ring]
    exact ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht_f).add tendsto_const_nhds
  · intro hbad
    let f₀ := RootedMultigraphClass.ballIndicatorBCF 1 μ₁
    have hball_k1 : k1Graph.ballSubgraph 0 1 = k1Graph := by
      refine Graph.ext (Set.Subset.antisymm (k1Graph.closedBallSet_subset_vertexSet 0 1)
        fun v hv ↦ Subsingleton.elim v 0 ▸ k1Graph.self_mem_closedBallSet hv 1) fun e u v ↦ ?_
      simp [k1Graph, ballSubgraph, induce_isLink]
    have hball_μ₁ : RootedMultigraphClass.ball 1 μ₁ = μ₁ := by
      dsimp [μ₁]
      rw [RootedMultigraphClass.ball_rootedComponentClass,
        rootedComponentClass_eq_iff_of_connected
          (k1Graph.ballSubgraph_connected (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0) 1)
          (Graph.connected_iff_toSimpleGraph_connected.mpr
            ((simpleGraphIso _).connected_iff.mpr hK1_conn)),
        hball_k1]
      exact IsRootedMultigraphIso.refl k1Graph (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
    have hne12 : RootedMultigraphClass.ball 1 μ₂ ≠ μ₁ := fun hb ↦ by
      have hb' : RootedMultigraphClass.ball 1 μ₂ = RootedMultigraphClass.ball 1 μ₁ := by
        rw [hb, hball_μ₁]
      have heq := (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv_eq_of_ball_eq hb'
      rw [hdeg₁, hdeg₂] at heq; norm_num at heq
    have hf₀1 : f₀ μ₁ = 1 := RootedMultigraphClass.ballIndicatorBCF_eq_one hball_μ₁
    have hf₀2 : f₀ μ₂ = 0 := RootedMultigraphClass.ballIndicatorBCF_eq_zero hne12
    have hK_f : ∀ n,
        (killedGraph (G n false) degreeStrictlyLocalCentrality.{0, 0} 1).empiricalRootedAvg
          (killedGraph_isLocallyFinite (hloc n false) _ _) f₀ = 0 := fun n ↦ by
      let K := killedGraph (G n false) degreeStrictlyLocalCentrality.{0, 0} 1
      have hK_loc := killedGraph_isLocallyFinite (hloc n false)
        degreeStrictlyLocalCentrality.{0, 0} 1
      have hV : V(K) = Set.range (fun i : Fin 2 ↦ .inl (.inl i)) := Set.Subset.antisymm
        (fun v hv ↦ by
          rw [mem_vertexSet_killedGraph] at hv
          rcases v with (i | i) | ⟨i, a⟩
          · exact ⟨i, rfl⟩
          · simp [G, Vset] at hv
          · exfalso; have h2 := hv.2; rw [hev_eval n false _ hv.1, hcls₃ n false i a _, hdeg₃] at h2
            norm_num at h2)
        (by rintro _ ⟨i, rfl⟩
            rw [mem_vertexSet_killedGraph, hev_eval n false (.inl (.inl i)) (hmem_inl_inl n i),
              hcls₂ n i _, hdeg₂]
            exact ⟨hmem_inl_inl n i, le_refl _⟩)
      have hconst : ∀ v : V(K), rootedComponentClass K hK_loc v.1 v.2 = μ₂ := fun v ↦ by
        have hv_r : v.1 ∈ Set.range (fun i : Fin 2 ↦ .inl (.inl i)) := hV ▸ v.2
        obtain ⟨i, hi⟩ := hv_r
        have : v = ⟨.inl (.inl i), hV ▸ ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
        rw [this]
        have hsw : rootedComponentClass K hK_loc (.inl (.inl (Equiv.swap 0 i 0)))
            (hV ▸ ⟨Equiv.swap 0 i 0, rfl⟩) = μ₂ :=
          rootedComponentClass_eq_of_component_iso hK_loc SimpleGraph.connected_top
            (fun j ↦ .inl (.inl (Equiv.swap 0 i j))) (fun j ↦ hV ▸ ⟨Equiv.swap 0 i j, rfl⟩)
            (fun _ _ h ↦ (Equiv.swap 0 i).injective (Sum.inl.inj (Sum.inl.inj h)))
            (fun a b h ↦ by
              rw [isInducedSubgraph_edgeMultiplicity_eq (killedGraph_isInducedSubgraph _ _ _)
                (hV ▸ ⟨Equiv.swap 0 i a, rfl⟩) (hV ▸ ⟨Equiv.swap 0 i b, rfl⟩)]
              exact hG_link_one n false _ _ (hmem_inl_inl n _) (hmem_inl_inl n _)
                (by simpa [erratumWeakAdj, (Equiv.swap 0 i).injective.ne_iff] using h))
            (fun a b h ↦ by
              rw [isInducedSubgraph_edgeMultiplicity_eq (killedGraph_isInducedSubgraph _ _ _)
                (hV ▸ ⟨Equiv.swap 0 i a, rfl⟩) (hV ▸ ⟨Equiv.swap 0 i b, rfl⟩)]
              exact hG_link_zero n false _ _ (hmem_inl_inl n _) (hmem_inl_inl n _)
                (by simpa [erratumWeakAdj, (Equiv.swap 0 i).injective.ne_iff] using h))
            (fun _ x hx ↦ by
              have hxK := hx.right_mem; rw [hV] at hxK; rcases hxK with ⟨j, rfl⟩
              exact ⟨Equiv.swap 0 i j, by simp⟩) 0
        simpa [Equiv.swap_apply_left] using hsw
      change K.empiricalRootedAvg hK_loc f₀ = 0
      rw [empiricalRootedAvg_def]; simp_rw [hconst, hf₀2]; simp
    have hK_t : ∀ n,
        (killedGraph (G n true) degreeStrictlyLocalCentrality.{0, 0} 1).empiricalRootedAvg
          (killedGraph_isLocallyFinite (hloc n true) _ _) f₀ = 1 := fun n ↦ by
      let K := killedGraph (G n true) degreeStrictlyLocalCentrality.{0, 0} 1
      have hK_loc := killedGraph_isLocallyFinite (hloc n true)
        degreeStrictlyLocalCentrality.{0, 0} 1
      have hV : V(K) = Set.range (fun i : Fin (n + 1) ↦ .inl (.inr i)) := Set.Subset.antisymm
        (fun v hv ↦ by
          rw [mem_vertexSet_killedGraph] at hv
          rcases v with (i | i) | ⟨i, a⟩
          · simp [G, Vset] at hv
          · exact ⟨i, rfl⟩
          · exfalso; have h2 := hv.2; rw [hev_eval n true _ hv.1, hcls₃ n true i a _, hdeg₃] at h2
            norm_num at h2)
        (by rintro _ ⟨i, rfl⟩
            rw [mem_vertexSet_killedGraph, hev_eval n true (.inl (.inr i)) (hmem_inl_inr n i),
              hcls₁ n i _, hdeg₁]
            exact ⟨hmem_inl_inr n i, by norm_num⟩)
      have hconst : ∀ v : V(K), rootedComponentClass K hK_loc v.1 v.2 = μ₁ := fun v ↦ by
        have hv_r : v.1 ∈ Set.range (fun i : Fin (n + 1) ↦ .inl (.inr i)) := hV ▸ v.2
        obtain ⟨i, hi⟩ := hv_r
        have : v = ⟨.inl (.inr i), hV ▸ ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
        rw [this]
        exact rootedComponentClass_eq_of_component_iso hK_loc hK1_conn (fun _ ↦ .inl (.inr i))
          (fun _ ↦ hV ▸ ⟨i, rfl⟩) (fun _ _ _ ↦ Subsingleton.elim _ _)
          (fun _ _ h ↦ False.elim h)
          (fun _ _ _ ↦ by
            rw [isInducedSubgraph_edgeMultiplicity_eq (killedGraph_isInducedSubgraph _ _ _)
              (hV ▸ ⟨i, rfl⟩) (hV ▸ ⟨i, rfl⟩)]
            exact hG_link_zero n true _ _ (hmem_inl_inr n i) (hmem_inl_inr n i)
              (by simp [erratumWeakAdj]))
          (fun _ x hx ↦ by
            exfalso
            obtain ⟨e, he⟩ := hx
            rw [killedGraph_def, deleteVerts_isLink] at he
            have heG := he.1
            rw [induce_isLink, erratumWeakBaseGraph_isLink] at heG
            rcases x with (j | j) | ⟨j, b⟩ <;> simp [erratumWeakAdj] at heG) 0
      have : Finite V(K) := by rw [hV]; exact (Set.finite_range _).to_subtype
      have : Fintype V(K) := Fintype.ofFinite _
      have hneK : V(K).Nonempty := ⟨.inl (.inr 0), hV ▸ ⟨0, rfl⟩⟩
      have hKc : (Nat.card V(K) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨hneK.to_subtype, inferInstance⟩).ne'
      change K.empiricalRootedAvg hK_loc f₀ = 1
      rw [empiricalRootedAvg_def]; simp_rw [hconst, hf₀1]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card, div_self hKc]
    have ht_bad := (tendstoLocallyWeakly_iff _ _ _ _).mp hbad f₀
    have hint_lhs : ∀ n,
        ∫ ω, (killedGraph (G n ω) degreeStrictlyLocalCentrality.{0, 0} 1).empiricalRootedAvg
          (killedGraph_isLocallyFinite (hloc n ω) _ _) f₀ ∂P₀ = 1 / 2 := fun _ ↦ by
      dsimp [P₀]; rw [integral_two_dirac _ _ (by simp) (by simp), hK_f, hK_t]
      simp [ENNReal.toReal_inv]
    have hint_rhs :
        ∫ x, f₀ x ∂(killedCondLimitMeasure degreeStrictlyLocalCentrality.{0, 0} 1 μ :
          Measure RootedMultigraphClass) = 1 := by
      rw [integral_killedCondLimitMeasure _ 1 μ hsurv_pos f₀]
      have h0 : pullbackKilledZeroBCF degreeStrictlyLocalCentrality.{0, 0} 1 f₀ μ₃ = 0 := by
        rw [pullbackKilledZeroBCF_apply, hdeg₃]; split_ifs with h <;> [linarith; rfl]
      have h1 : pullbackKilledZeroBCF degreeStrictlyLocalCentrality.{0, 0} 1 f₀ μ₁ = 1 := by
        rw [pullbackKilledZeroBCF_apply, hdeg₁, ite_eq_left_iff.mpr (by norm_num)]
        dsimp [μ₁]
        rw [killedClassSurv_of_forall_le _ _ k1Graph _ _ _ (fun _ _ ↦ by
          rw [degreeStrictlyLocalCentrality_eval, Graph.degree_ofSimpleGraph,
            SimpleGraph.bot_degree]; norm_num), hf₀1]
      have hnum : ∫ x, pullbackKilledZeroBCF degreeStrictlyLocalCentrality.{0, 0} 1 f₀ x
          ∂(μ : Measure RootedMultigraphClass) = 1 / 8 := by
        dsimp [μ]
        rw [integral_two_dirac _ _ (ENNReal.div_ne_top (by simp) (by simp))
          (ENNReal.div_ne_top (by simp) (by simp)), h1, h0]
        simp [ENNReal.toReal_div]
      have hden : (μ : Measure RootedMultigraphClass).real
          {x | (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} = 1 / 8 := by
        have h1m : μ₁ ∈ {x : RootedMultigraphClass |
            (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} := by
          rw [Set.mem_ofPred_eq, hdeg₁]; norm_num
        have h3m : μ₃ ∉ {x : RootedMultigraphClass |
            (degreeStrictlyLocalCentrality.{0, 0}).evalClassUniv x ≤ 1} := by
          rw [Set.mem_ofPred_eq, hdeg₃]; norm_num
        simp [μ, Measure.real_def, h1m, h3m]
      rw [hnum, hden]; norm_num
    simp_rw [hint_lhs, hint_rhs] at ht_bad
    linarith [tendsto_const_nhds_iff.mp ht_bad]

/-- Counterexample for Erratum 2 (giant upper bound fails under local weak convergence only). -/
theorem erratum_giant_upperBound_weakOnly :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (α β : ℕ → Type) (G : ∀ n, Ω → Graph (α n) (β n))
      (hloc : ∀ n ω, (G n ω).IsLocallyFinite) (μ : ProbabilityMeasure RootedMultigraphClass),
      (∀ n ω, V(G n ω).Finite ∧ V(G n ω).Nonempty) ∧
      (∀ M : ℕ, Tendsto (fun n ↦ P₀.real {ω | Nat.card V(G n ω) < M}) atTop (nhds 0)) ∧
      TendstoLocallyWeakly (fun _ ↦ P₀) G hloc μ ∧
      let R := constStrictlyLocalCentrality.{0, 0} 0 le_rfl
      let ζ := (μ : Measure RootedMultigraphClass).real
        {x | R.evalClassUniv x ≤ 1 ∧
          RootedMultigraphClass.componentENCard (killedClassSurv R 1 x) = ⊤}
      ∀ n : ℕ, P₀.real {ω |
        ((killedGraph (G n ω) R 1).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ≤
          ζ + 1 / 4} = 1 / 2 := by
  let P₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_iff.mpr (by
    simp [P₀, one_div, ENNReal.inv_two_add_inv_two])
  let G : ∀ n, Bool → Graph (Fin (n + 3)) (Sym2 (Fin (n + 3))) := fun n ω ↦
    if ω then Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin (n + 3)))
    else Graph.ofSimpleGraph (SimpleGraph.cycleGraph (n + 3))
  have hloc : ∀ n ω, (G n ω).IsLocallyFinite :=
    fun _ _ ↦ Graph.IsLocallyFinite.of_finite_edgeSet _
  let μLine := rootedComponentClass (Graph.ofSimpleGraph lineSimpleGraph)
    lineGraph_isLocallyFinite 0 (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  let μIso := rootedComponentClass k1Graph (Graph.IsLocallyFinite.of_finite_edgeSet _) 0
    (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  let μ : ProbabilityMeasure RootedMultigraphClass :=
    ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac μLine + (1 / 2 : ℝ≥0∞) • Measure.dirac μIso,
      isProbabilityMeasure_iff.mpr (by simp [one_div, ENNReal.inv_two_add_inv_two])⟩
  have hK1_conn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩
  refine ⟨Bool, inferInstance, P₀, hP₀, fun n ↦ Fin (n + 3), fun n ↦ Sym2 (Fin (n + 3)),
    G, hloc, μ, fun n ω ↦ ⟨Set.toFinite _,
      ⟨0, by cases ω <;> simp [G, Graph.vertexSet_ofSimpleGraph]⟩⟩,
    fun M ↦ tendsto_atTop_of_eventually_const (i₀ := M) fun n hn ↦ ?_, ?_, ?_⟩
  · have hcard : ∀ ω, Nat.card V(G n ω) = n + 3 := fun ω ↦ by
      cases ω <;> simp [G, Graph.vertexSet_ofSimpleGraph, Nat.card_eq_fintype_card]
    have hsempty : {ω : Bool | Nat.card V(G n ω) < M} = ∅ := by
      ext ω; rw [Set.mem_ofPred_eq, hcard]; simp; omega
    rw [hsempty]; simp
  · rw [tendstoLocallyWeakly_iff]; intro f
    have hIso : ∀ n, (Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin (n + 3)))).empiricalRootedAvg
        (Graph.IsLocallyFinite.of_finite_edgeSet _) f = f μIso := fun n ↦ by
      let H := Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin (n + 3)))
      have hconst : ∀ v : V(H), rootedComponentClass H (Graph.IsLocallyFinite.of_finite_edgeSet _)
          v.1 v.2 = μIso := fun v ↦
        rootedComponentClass_eq_of_component_iso _ hK1_conn (fun _ ↦ v.1)
          (fun _ ↦ v.2)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
          (fun _ _ h ↦ False.elim h)
          (fun _ _ _ ↦ ofSimpleGraph_edgeMultiplicity_zero (by simp))
          (fun _ x hx ↦ by
            obtain ⟨e, he⟩ := hx; rw [Graph.ofSimpleGraph_isLink] at he; simp at he) 0
      change H.empiricalRootedAvg (Graph.IsLocallyFinite.of_finite_edgeSet _) f = f μIso
      rw [empiricalRootedAvg_def]; simp_rw [hconst]
      have : Finite V(H) := Set.toFinite _
      have : Fintype V(H) := Fintype.ofFinite _
      have hneH : V(H).Nonempty := ⟨0, Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0⟩
      have hHc : (Nat.card V(H) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨hneH.to_subtype, inferInstance⟩).ne'
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, mul_div_cancel_left₀ _ hHc]
    have hint_P : ∀ n, ∫ ω, (G n ω).empiricalRootedAvg (hloc n ω) f ∂P₀ =
        (1 / 2 : ℝ) * (Graph.ofSimpleGraph (SimpleGraph.cycleGraph (n + 3))).empiricalRootedAvg
            (Graph.IsLocallyFinite.of_finite_edgeSet _) f +
          (1 / 2 : ℝ) * f μIso := fun n ↦ by
      dsimp [P₀]; rw [integral_two_dirac _ _ (by simp) (by simp)]
      simp [G, hIso, ENNReal.toReal_inv]
    have hint_μ : ∫ x, f x ∂(μ : Measure RootedMultigraphClass) =
        (1 / 2 : ℝ) * f μLine + (1 / 2 : ℝ) * f μIso := by
      dsimp [μ]; rw [integral_two_dirac _ _ (by simp) (by simp)]
      simp [ENNReal.toReal_inv]
    simp_rw [hint_P, hint_μ]
    exact ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (tendsto_cycleGraph_empiricalAvg f)).add tendsto_const_nhds
  · intro R ζ n
    have hkill_eq : ∀ {α₀ β₀ : Type} (H : Graph α₀ β₀), killedGraph H R 1 = H := fun H ↦
      killedGraph_eq_self_of_forall_le R 1 H fun _ _ ↦ by simp [R]
    have hR0 : ∀ x, R.evalClassUniv x ≤ 1 := fun x ↦ by
      obtain ⟨M, rfl⟩ := exists_lift_rep.{0, 0} x
      rw [R.evalClassUniv_rootedComponentClass]; simp [R]
    have hLine_inf : RootedMultigraphClass.componentENCard (killedClassSurv R 1 μLine) = ⊤ := by
      dsimp [μLine]
      rw [killedClassSurv_of_forall_le R 1 _ _ _ _ fun _ _ ↦ by simp [R]]
      rw [RootedMultigraphClass.componentENCard_rootedComponentClass]
      have hconn : (Graph.ofSimpleGraph lineSimpleGraph).Connected :=
        Graph.connected_iff_toSimpleGraph_connected.mpr
          ((simpleGraphIso lineSimpleGraph).connected_iff.mpr
            ⟨fun a b ↦ by
              have hw : ∀ x : ℤ, lineSimpleGraph.Reachable 0 x := fun x ↦ by
                rcases Int.natAbs_eq x with hx | hx
                · obtain ⟨p, _⟩ := (lineSimpleGraph_exists_walk x.natAbs 0).1
                  exact ⟨p.copy rfl (by omega)⟩
                · obtain ⟨q, _⟩ := (lineSimpleGraph_exists_walk x.natAbs 0).2
                  exact ⟨q.copy rfl (by omega)⟩
              exact (hw a).symm.trans (hw b)⟩)
      rw [hconn.connectedComponentOf_eq_self, Graph.vertexSet_ofSimpleGraph]
      exact Set.Infinite.encard_eq Set.infinite_univ
    have hIso_fin : RootedMultigraphClass.componentENCard (killedClassSurv R 1 μIso) ≠ ⊤ := by
      dsimp [μIso]
      rw [killedClassSurv_of_forall_le R 1 _ _ _ _ fun _ _ ↦ by simp [R]]
      rw [RootedMultigraphClass.componentENCard_rootedComponentClass]
      have hconn : k1Graph.Connected := Graph.connected_iff_toSimpleGraph_connected.mpr
        ((simpleGraphIso _).connected_iff.mpr hK1_conn)
      rw [hconn.connectedComponentOf_eq_self]
      exact (Set.toFinite _).encard_lt_top.ne
    have hζ : ζ = 1 / 2 := by
      have h1 : μLine ∈ {x | R.evalClassUniv x ≤ 1 ∧
          RootedMultigraphClass.componentENCard (killedClassSurv R 1 x) = ⊤} :=
        ⟨hR0 μLine, hLine_inf⟩
      have h2 : μIso ∉ {x | R.evalClassUniv x ≤ 1 ∧
          RootedMultigraphClass.componentENCard (killedClassSurv R 1 x) = ⊤} :=
        fun h ↦ hIso_fin h.2
      simp [ζ, μ, Measure.real_def, h1, h2]
    have hcard_n : ∀ ω, (Nat.card V(G n ω) : ℝ) = n + 3 := fun ω ↦ by
      cases ω <;> simp [G, Graph.vertexSet_ofSimpleGraph, Nat.card_eq_fintype_card]
    have hmax_f : (killedGraph (G n false) R 1).maxComponentCard = n + 3 := by
      rw [hkill_eq]
      change (Graph.ofSimpleGraph (SimpleGraph.cycleGraph (n + 3))).maxComponentCard = n + 3
      let C := Graph.ofSimpleGraph (SimpleGraph.cycleGraph (n + 3))
      have hconn : C.Connected := Graph.connected_iff_toSimpleGraph_connected.mpr
        ((simpleGraphIso _).connected_iff.mpr SimpleGraph.connected_cycleGraph_add_one)
      have : Finite V(C) := Set.toFinite _
      refine le_antisymm
        (by simpa [C, Graph.vertexSet_ofSimpleGraph] using C.maxComponentCard_le_ncard_vertexSet)
        ?_
      have hle := C.ncard_connectedComponentOf_le_maxComponentCard
        (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ (0 : Fin (n + 3)))
      rw [hconn.connectedComponentOf_eq_self] at hle
      simpa [C, Graph.vertexSet_ofSimpleGraph] using hle
    have hmax_t : (killedGraph (G n true) R 1).maxComponentCard ≤ 1 := by
      rw [hkill_eq, Graph.maxComponentCard_def]
      have : Nonempty (G n true).ConnectedComponent :=
        ⟨(G n true).connectedComponentOf 0 (by simp [G, Graph.vertexSet_ofSimpleGraph])⟩
      refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨C, _, rfl⟩
      obtain ⟨v, hv⟩ := C.property.nonempty
      have hV : V(C.1) = {v} := Set.Subset.antisymm (fun w hw ↦ by
        rw [C.eq_connectedComponentOf hv, mem_vertexSet_connectedComponentOf_iff] at hw
        exact hw.elim fun p ↦ by
          induction p with
          | nil => rfl
          | @cons _ _ _ _ h _ _ =>
              simp [G] at h)
        (Set.singleton_subset_iff.mpr hv)
      dsimp only; rw [hV, Set.ncard_singleton]
    have hset : {ω : Bool |
        ((killedGraph (G n ω) R 1).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ≤
          ζ + 1 / 4} = {true} := by
      ext ω; cases ω
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false, not_le,
          hmax_f, hcard_n false, hζ]
        have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        push_cast; rw [div_self hpos.ne']; norm_num
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true, hcard_n true, hζ]
        calc ((killedGraph (G n true) R 1).maxComponentCard : ℝ) / ((n : ℝ) + 3)
          _ ≤ 1 / ((n : ℝ) + 3) := div_le_div_of_nonneg_right (by exact_mod_cast hmax_t)
              (by positivity)
          _ ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          _ ≤ 1 / 2 + 1 / 4 := by norm_num
    rw [hset]
    simp [P₀, Measure.real_def]

end Papers.arxiv_2303_16596
