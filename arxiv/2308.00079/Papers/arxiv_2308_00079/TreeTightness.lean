module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import Papers.arxiv_2308_00079.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Tree Tightness and Cycle Counterexample for the Local Marginal Polytope Relaxation

This file formalizes Theorem 2.1 (`thm:thightness_tree`) and Example A.1
(`ex:counterexample_LMP`) of Kenis, Laude, and Patrinos (2023), *Convex relaxations for
large-scale graphically structured nonconvex problems with spherical constraints: An optimal
transport approach* (`arXiv:2308.00079`):

* `exists_joint_measure_of_isDirectedTree`: any family of pairwise couplings along a directed
  tree glues to a global probability measure with the prescribed vertex and edge marginals,
  proved by induction on the number of vertices via leaf peeling and conditional gluing.
* `localMarginalVal_eq_mrfPrimalVal_of_isDirectedTree`: tightness
  `(R-P) = global = (P)` of the local marginal polytope relaxation on trees (Theorem 2.1).
* `cycleEdges`, `circleGridPoint`, `counterexampleUnaryCost`, `counterexample_LMP_primal_eq`,
  `counterexample_LMP_local_le`, `counterexample_LMP_not_tight`: the `K`-cycle counterexample
  (`K ≥ 3`) on `S¹` showing strict relaxation gap `(R-P) ≤ π < 2(K - 1)π / K = (P)`
  (Example A.1).

All proofs rely solely on standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2308_00079

/-! ### Part 1: Tree gluing of pairwise couplings -/

section TreeGluing

private lemma walk_not_mem_of_degree_one {V : Type*} {G : SimpleGraph V} {v w : V}
    (hdeg : ∀ u, G.Adj v u → u = w) {a b : V} (ha : a ≠ v) (hb : b ≠ v)
    (p : G.Walk a b) (hp : p.IsPath) : v ∉ p.support := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact ha.symm
  | @cons x y z hxy q ih =>
    intro hmem
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem_q
    · exact ha rfl
    · by_cases hy : y = v
      · subst hy
        cases q with
        | nil => exact hb rfl
        | @cons _ u _ hvu q' =>
          have hxu : x = u := (hdeg x hxy.symm).trans (hdeg u hvu).symm
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact hnodup.1 (Or.inr (hxu ▸ SimpleGraph.Walk.start_mem_support q'))
      · exact ih hy hb hp.of_cons hmem_q

private def liftWalkToSubtype {V : Type*} {G : SimpleGraph V} {v : V} :
    ∀ {a b : V} (ha : a ≠ v) (hb : b ≠ v) (p : G.Walk a b),
      v ∉ p.support → (G.induce {u : V | u ≠ v}).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, hb, .cons (v := y) hxy q, hv =>
    have hy : y ≠ v := fun h ↦
      hv (List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support q))
    .cons (SimpleGraph.induce_adj.mpr hxy)
      (liftWalkToSubtype hy hb q fun h ↦ hv (List.mem_cons_of_mem _ h))

private lemma isDirectedTree_remove_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (V × V)} (hT : IsDirectedTree E) {v w : V}
    (hvw : (underlyingSimpleGraph E).Adj v w)
    (huniq : ∀ u, (underlyingSimpleGraph E).Adj v u → u = w) :
    let V' := {u : V // u ≠ v}
    let E' : Finset (V' × V') := Finset.univ.filter (fun e ↦ (e.1.1, e.2.1) ∈ E)
    IsDirectedTree E' := by
  intro V' E'
  obtain ⟨hT1, hT2, hT3⟩ := isDirectedTree_iff.mp hT
  have hE'_mem : ∀ e : V' × V', e ∈ E' ↔ (e.1.1, e.2.1) ∈ E := fun e ↦ by simp [E']
  refine isDirectedTree_iff.mpr ⟨?_, ?_, ?_⟩
  · intro e he hEq
    exact hT1 (e.1.1, e.2.1) ((hE'_mem e).mp he) (congrArg Subtype.val hEq)
  · intro a b hab hba
    exact hT2 a.1 b.1 ((hE'_mem (a, b)).mp hab) ((hE'_mem (b, a)).mp hba)
  · have hgraph_eq :
        underlyingSimpleGraph E' = (underlyingSimpleGraph E).induce {u : V | u ≠ v} := by
      ext a b
      simp only [underlyingSimpleGraph_adj, SimpleGraph.induce_adj, hE'_mem]
      exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (Subtype.ext heq), h⟩,
        fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg Subtype.val heq), h⟩⟩
    rw [hgraph_eq]
    have : Nonempty V' := ⟨⟨w, hvw.ne.symm⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun a b ↦ ?_, fun a c hc ↦ ?_⟩
    · obtain ⟨p⟩ := hT3.connected a.1 b.1
      let q := p.toPath
      exact ⟨liftWalkToSubtype a.2 b.2 q.1 (walk_not_mem_of_degree_one huniq a.2 b.2 q.1 q.2)⟩
    · let emb : (underlyingSimpleGraph E).induce {u : V | u ≠ v} ↪g underlyingSimpleGraph E :=
        SimpleGraph.Embedding.induce {u : V | u ≠ v}
      exact hT3.isAcyclic (c.map emb.toHom) (hc.map emb.injective)

private lemma probabilityMeasure_map_eq_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} {f : α → β} :
    μ.map f = ν ↔ μ.toMeasure.map f = ν.toMeasure := by
  constructor
  · intro h; rw [← h, ProbabilityMeasure.toMeasure_map]
  · intro h
    apply Subtype.ext
    change (μ.map f).toMeasure = ν.toMeasure
    rw [ProbabilityMeasure.toMeasure_map, h]

private lemma exists_joint_measure_of_isDirectedTree_aux {Ω : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V],
      Fintype.card V = n →
      ∀ (E : Finset (V × V)), IsDirectedTree E →
      ∀ (μV : V → ProbabilityMeasure Ω) (μE : ∀ e ∈ E, ProbabilityMeasure (Ω × Ω)),
      (∀ e (he : e ∈ E),
        TauCeti.IsCoupling (μE e he).toMeasure (μV e.1).toMeasure (μV e.2).toMeasure) →
      ∃ μ : ProbabilityMeasure (V → Ω),
        (∀ u : V, μ.map (fun x ↦ x u) = μV u) ∧
        ∀ e (he : e ∈ E), μ.map (fun x ↦ (x e.1, x e.2)) = μE e he := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard
    exact absurd hcard (Fintype.card_pos.ne')
  | succ n ih =>
    intro V _ _ hcard E hT μV μE hμE
    obtain ⟨hT1, hT2, hT3⟩ := isDirectedTree_iff.mp hT
    by_cases hsub : Subsingleton V
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      let T : Ω → (V → Ω) := fun ω _ ↦ ω
      have hT_meas : Measurable T := measurable_pi_iff.mpr fun _ ↦ measurable_id
      refine ⟨(μV v₀).map T, fun u ↦ ?_, fun e he ↦ absurd (Subsingleton.elim e.1 e.2) (hT1 e he)⟩
      rw [Subsingleton.elim u v₀, probabilityMeasure_map_eq_iff, ProbabilityMeasure.toMeasure_map,
        Measure.map_map (measurable_pi_apply v₀) hT_meas]
      exact Measure.map_id
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      classical
      let G := underlyingSimpleGraph E
      obtain ⟨v, hv_deg⟩ := hT3.exists_vert_degree_one_of_nontrivial
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv_deg
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hv_deg
      have hvw : G.Adj v w :=
        (SimpleGraph.mem_neighborFinset G v w).mp (hw_eq ▸ Finset.mem_singleton_self w)
      have huniq : ∀ u, G.Adj v u → u = w := fun u hu ↦ by
        have hm := (SimpleGraph.mem_neighborFinset G v u).mpr hu
        rwa [hw_eq, Finset.mem_singleton] at hm
      let V' := {u : V // u ≠ v}
      let w' : V' := ⟨w, hvw.ne.symm⟩
      have : Nonempty V' := ⟨w'⟩
      have hcard' : Fintype.card V' = n := by
        have h1 : Fintype.card V' = Fintype.card V - 1 := by simp [V']
        omega
      let E' : Finset (V' × V') := Finset.univ.filter (fun e ↦ (e.1.1, e.2.1) ∈ E)
      obtain ⟨μ', hμ'V, hμ'E⟩ := ih hcard' E' (isDirectedTree_remove_leaf hT hvw huniq)
        (fun u ↦ μV u.1) (fun e he ↦ μE (e.1.1, e.2.1) (Finset.mem_filter.mp he).2)
        (fun e he ↦ hμE (e.1.1, e.2.1) (Finset.mem_filter.mp he).2)
      have hσ_ex : ∃ σ : Measure (Ω × Ω), IsProbabilityMeasure σ ∧
          σ.fst = (μV w).toMeasure ∧ σ.snd = (μV v).toMeasure ∧
          (∀ h : (v, w) ∈ E, σ.map Prod.swap = (μE (v, w) h).toMeasure) ∧
          (∀ h : (w, v) ∈ E, σ = (μE (w, v) h).toMeasure) := by
        rcases (underlyingSimpleGraph_adj.mp hvw).2 with h1 | h2
        · refine ⟨(μE (v, w) h1).toMeasure.map Prod.swap,
            ⟨by rw [Measure.map_apply measurable_swap .univ, Set.preimage_univ, measure_univ]⟩,
            ?_, ?_, ?_, ?_⟩
          · rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
            exact (hμE (v, w) h1).snd_eq
          · rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
            exact (hμE (v, w) h1).fst_eq
          · intro _
            rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
          · intro h2'; exact absurd h2' (hT2 v w h1)
        · exact ⟨(μE (w, v) h2).toMeasure, inferInstance, (hμE (w, v) h2).fst_eq,
            (hμE (w, v) h2).snd_eq, fun h1' ↦ absurd h2 (hT2 v w h1'), fun _ ↦ rfl⟩
      obtain ⟨σ, hσ_prob, hσ_fst, hσ_snd, hσ_vw, hσ_wv⟩ := hσ_ex
      let π : Measure ((V' → Ω) × Ω) := μ'.toMeasure.map (fun x : V' → Ω ↦ (x, x w'))
      have hπ_meas : Measurable (fun x : V' → Ω ↦ (x, x w')) :=
        measurable_id.prodMk (measurable_pi_apply w')
      have hπ_fst : π.fst = μ'.toMeasure := by
        rw [Measure.fst, Measure.map_map measurable_fst hπ_meas]
        exact Measure.map_id
      have hπ_snd : π.snd = (μV w).toMeasure := by
        rw [Measure.snd, Measure.map_map measurable_snd hπ_meas]
        exact probabilityMeasure_map_eq_iff.mp (hμ'V w')
      obtain ⟨γ, hγπ, hγσ⟩ :=
        MeasureTheory.Measure.exists_glue_of_standardBorel_right (hπσ := hπ_snd.trans hσ_fst.symm)
      have hγ_prob : IsProbabilityMeasure γ := ⟨by
        have h1 : γ univ = γ.snd univ := by
          rw [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ]
        rw [h1, hγσ, measure_univ]⟩
      have hae_eq : ∀ᵐ p : (V' → Ω) × Ω × Ω ∂γ, p.1 w' = p.2.1 := by
        have hdiag : MeasurableSet (Set.diagonal Ω) := isClosed_diagonal.measurableSet
        have hmeas_q : Measurable (fun q : (V' → Ω) × Ω ↦ (q.1 w', q.2)) :=
          ((measurable_pi_apply w').comp measurable_fst).prodMk measurable_snd
        have hset : {p : (V' → Ω) × Ω × Ω | p.1 w' = p.2.1}ᶜ =
            (Prod.map id Prod.fst) ⁻¹' ((fun q : (V' → Ω) × Ω ↦ (q.1 w', q.2)) ⁻¹'
              (Set.diagonal Ω)ᶜ) := by ext p; simp [Set.diagonal]
        rw [ae_iff]
        change γ {p : (V' → Ω) × Ω × Ω | p.1 w' = p.2.1}ᶜ = 0
        rw [hset, ← Measure.map_apply (measurable_id.prodMap measurable_fst) (hmeas_q hdiag.compl),
          hγπ, Measure.map_apply hπ_meas (hmeas_q hdiag.compl)]
        have hempty : (fun x : V' → Ω ↦ (x, x w')) ⁻¹'
            ((fun q : (V' → Ω) × Ω ↦ (q.1 w', q.2)) ⁻¹' (Set.diagonal Ω)ᶜ) = ∅ := by
          ext x; simp [Set.diagonal]
        rw [hempty, measure_empty]
      have hγ_edge : γ.map (fun p : (V' → Ω) × Ω × Ω ↦ (p.1 w', p.2.2)) = σ := by
        have hcongr : (fun p : (V' → Ω) × Ω × Ω ↦ (p.1 w', p.2.2)) =ᵐ[γ]
            (fun p : (V' → Ω) × Ω × Ω ↦ (p.2.1, p.2.2)) := by
          filter_upwards [hae_eq] with p hp; exact Prod.ext hp rfl
        rw [Measure.map_congr hcongr]; exact hγσ
      let extMap : (V' → Ω) × Ω × Ω → (V → Ω) :=
        fun p u ↦ if h : u = v then p.2.2 else p.1 ⟨u, h⟩
      have hext_meas : Measurable extMap := measurable_pi_iff.mpr fun u ↦ by
        by_cases h : u = v
        · simp only [extMap, h, ↓reduceDIte]
          exact measurable_snd.comp measurable_snd
        · simp only [extMap, h, ↓reduceDIte]
          exact (measurable_pi_apply (⟨u, h⟩ : V')).comp measurable_fst
      let μ_meas : Measure (V → Ω) := γ.map extMap
      have : IsProbabilityMeasure μ_meas :=
        ⟨by rw [Measure.map_apply hext_meas .univ, Set.preimage_univ, measure_univ]⟩
      have hγ_fst : γ.map Prod.fst = μ'.toMeasure := by
        have hcomp : (Prod.fst : (V' → Ω) × Ω × Ω → V' → Ω) =
            Prod.fst ∘ Prod.map id Prod.fst := rfl
        rw [hcomp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hγπ]
        exact hπ_fst
      let μ_prob : ProbabilityMeasure (V → Ω) := ⟨μ_meas, inferInstance⟩
      refine ⟨μ_prob, fun u ↦ ?_, fun e he ↦ ?_⟩
      · rw [probabilityMeasure_map_eq_iff]
        change μ_meas.map (fun x ↦ x u) = (μV u).toMeasure
        rw [Measure.map_map (measurable_pi_apply u) hext_meas]
        by_cases hu : u = v
        · subst hu
          have hfun : ((fun x : V → Ω ↦ x u) ∘ extMap) = Prod.snd ∘ Prod.snd := by
            ext p; simp [extMap]
          rw [hfun, ← Measure.map_map measurable_snd measurable_snd]
          exact (congrArg Measure.snd hγσ).trans hσ_snd
        · have hfun : ((fun x : V → Ω ↦ x u) ∘ extMap) =
              (fun x : V' → Ω ↦ x ⟨u, hu⟩) ∘ Prod.fst := by funext p; simp [extMap, hu]
          rw [hfun, ← Measure.map_map (measurable_pi_apply (⟨u, hu⟩ : V')) measurable_fst, hγ_fst]
          exact probabilityMeasure_map_eq_iff.mp (hμ'V ⟨u, hu⟩)
      · rw [probabilityMeasure_map_eq_iff]
        change μ_meas.map (fun x ↦ (x e.1, x e.2)) = (μE e he).toMeasure
        rw [Measure.map_map ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2)) hext_meas]
        by_cases h1 : e.1 = v
        · have h2 : e.2 = w :=
            huniq e.2 (underlyingSimpleGraph_adj.mpr ⟨h1 ▸ hT1 e he, Or.inl (by rwa [← h1])⟩)
          have he_eq : e = (v, w) := Prod.ext h1 h2
          subst he_eq
          have hfun : ((fun x : V → Ω ↦ (x v, x w)) ∘ extMap) =
              Prod.swap ∘ (fun p : (V' → Ω) × Ω × Ω ↦ (p.1 w', p.2.2)) := by
            funext p; simp [extMap, w', hvw.ne.symm]
          have hmeas_edge : Measurable (fun p : (V' → Ω) × Ω × Ω ↦ (p.1 w', p.2.2)) :=
            ((measurable_pi_apply w').comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd)
          rw [hfun, ← Measure.map_map measurable_swap hmeas_edge, hγ_edge]
          exact hσ_vw he
        · by_cases h2 : e.2 = v
          · have h1_eq : e.1 = w :=
              huniq e.1 (underlyingSimpleGraph_adj.mpr
                ⟨(h2 ▸ hT1 e he).symm, Or.inr (by rwa [← h2])⟩)
            have he_eq : e = (w, v) := Prod.ext h1_eq h2
            subst he_eq
            have hfun : ((fun x : V → Ω ↦ (x w, x v)) ∘ extMap) =
                (fun p : (V' → Ω) × Ω × Ω ↦ (p.1 w', p.2.2)) := by
              funext p; simp [extMap, w', hvw.ne.symm]
            rw [hfun, hγ_edge]
            exact hσ_wv he
          · let e' : V' × V' := (⟨e.1, h1⟩, ⟨e.2, h2⟩)
            have he' : e' ∈ E' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
            have hfun : ((fun x : V → Ω ↦ (x e.1, x e.2)) ∘ extMap) =
                (fun x : V' → Ω ↦ (x e'.1, x e'.2)) ∘ Prod.fst := by
              funext p; simp [extMap, h1, h2, e']
            rw [hfun, ← Measure.map_map
              ((measurable_pi_apply e'.1).prodMk (measurable_pi_apply e'.2)) measurable_fst,
              hγ_fst]
            exact probabilityMeasure_map_eq_iff.mp (hμ'E e' he')

/-- Any family of vertex marginals and pairwise edge couplings on a directed tree extends to a
joint probability measure on `V → Ω` with the prescribed vertex and edge marginals. -/
theorem exists_joint_measure_of_isDirectedTree {V Ω : Type*} [Finite V]
    [Nonempty V] [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) (hT : IsDirectedTree E)
    (μV : V → ProbabilityMeasure Ω)
    (μE : ∀ e ∈ E, ProbabilityMeasure (Ω × Ω))
    (hμE : ∀ e (he : e ∈ E),
      TauCeti.IsCoupling (μE e he).toMeasure (μV e.1).toMeasure (μV e.2).toMeasure) :
    ∃ μ : ProbabilityMeasure (V → Ω),
      (∀ u : V, μ.map (fun x ↦ x u) = μV u) ∧
      ∀ e (he : e ∈ E), μ.map (fun x ↦ (x e.1, x e.2)) = μE e he := by
  have := Fintype.ofFinite V
  exact exists_joint_measure_of_isDirectedTree_aux (Fintype.card V) rfl E hT μV μE hμE

end TreeGluing

/-! ### Part 2: Tightness of the local marginal polytope relaxation on trees (Theorem 2.1) -/

section TreeTightness

private lemma ereal_le_of_forall_pos_le_add {a : EReal} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((r + ε : ℝ) : EReal)) : a ≤ (r : EReal) := by
  cases a with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top (r + 1)))
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε)

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  cases a with
  | bot => exact absurd rfl ha
  | top => rw [EReal.top_add_of_ne_bot hb]; simp
  | coe x =>
    cases b with
    | bot => exact absurd rfl hb
    | top => rw [EReal.add_top_of_ne_bot ha]; simp
    | coe y => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ereal_sum_eq_top_of_mem_eq_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) {j : ι} (hj : j ∈ s) (htop : f j = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_sum_ne_bot _ fun i hi ↦ hf i (Finset.mem_of_mem_erase hi))

/-- Theorem 2.1 (`thm:thightness_tree`): when `(V, E)` is a directed tree, the local marginal
polytope relaxation `(R-P)` is tight: `(R-P) = global = (P)`. -/
theorem localMarginalVal_eq_mrfPrimalVal_of_isDirectedTree {V Ω : Type*} [Fintype V]
    [Nonempty V] [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V)) (hT : IsDirectedTree E)
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) :
    localMarginalVal E fV fE = globalMarginalVal E fV fE ∧
      localMarginalVal E fV fE = mrfPrimalVal E fV fE := by
  have hle := localMarginalVal_le_globalMarginalVal E hfV hfE
  have hglob := globalMarginalVal_eq_mrfPrimalVal E hfV hfE
  suffices hge : globalMarginalVal E fV fE ≤ localMarginalVal E fV fE by
    have heq := le_antisymm hle hge
    exact ⟨heq, heq.trans hglob⟩
  rw [localMarginalVal_def]
  refine le_iInf fun μV ↦ ?_
  rw [localMarginalEnergy_def]
  have hV_ne_bot : ∀ u ∈ (Finset.univ : Finset V),
      erealIntegral (μV u).toMeasure (fV u) ≠ ⊥ := fun u _ ↦ by
    obtain ⟨c, hc⟩ := bddBelow_of_lsc (hfV u)
    exact erealIntegral_ne_bot (measurable_of_lsc (hfV u)) hc
  have hE_ne_bot : ∀ e ∈ E, otCost (fE e) (μV e.1) (μV e.2) ≠ ⊥ := fun e he ↦ by
    obtain ⟨c, hc⟩ := bddBelow_of_lsc (hfE e he)
    rw [otCost_def]
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot c)
      (le_iInf₂ fun π _ ↦ coe_le_erealIntegral (measurable_of_lsc (hfE e he)) hc)
  have hsumV_ne_bot : (∑ u : V, erealIntegral (μV u).toMeasure (fV u)) ≠ ⊥ :=
    ereal_sum_ne_bot _ hV_ne_bot
  have hsumE_ne_bot : (∑ e ∈ E, otCost (fE e) (μV e.1) (μV e.2)) ≠ ⊥ :=
    ereal_sum_ne_bot _ hE_ne_bot
  by_cases htopV : (∑ u : V, erealIntegral (μV u).toMeasure (fV u)) = ⊤
  · rw [htopV, EReal.top_add_of_ne_bot hsumE_ne_bot]; exact le_top
  by_cases htopE : ∃ e ∈ E, otCost (fE e) (μV e.1) (μV e.2) = ⊤
  · obtain ⟨e, he, htop⟩ := htopE
    rw [ereal_sum_eq_top_of_mem_eq_top E hE_ne_bot he htop, EReal.add_top_of_ne_bot hsumV_ne_bot]
    exact le_top
  push Not at htopE
  set sV : ℝ := (∑ u : V, erealIntegral (μV u).toMeasure (fV u)).toReal
  have hsV : (sV : EReal) = ∑ u : V, erealIntegral (μV u).toMeasure (fV u) :=
    EReal.coe_toReal htopV hsumV_ne_bot
  let cE : V × V → ℝ := fun e ↦ (otCost (fE e) (μV e.1) (μV e.2)).toReal
  have hcE : ∀ e ∈ E, (cE e : EReal) = otCost (fE e) (μV e.1) (μV e.2) := fun e he ↦
    EReal.coe_toReal (htopE e he) (hE_ne_bot e he)
  have hrhs : ∑ u : V, erealIntegral (μV u).toMeasure (fV u) +
      ∑ e ∈ E, otCost (fE e) (μV e.1) (μV e.2) = ((sV + ∑ e ∈ E, cE e : ℝ) : EReal) := by
    rw [EReal.coe_add, ereal_coe_finset_sum, hsV]
    congr 1
    exact Finset.sum_congr rfl fun e he ↦ (hcE e he).symm
  rw [hrhs]
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / ((E.card : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hex_e : ∀ e ∈ E, ∃ π : ProbabilityMeasure (Ω × Ω),
      TauCeti.IsCoupling π.toMeasure (μV e.1).toMeasure (μV e.2).toMeasure ∧
      erealIntegral π.toMeasure (fE e) ≤ ((cE e + δ : ℝ) : EReal) := by
    intro e he
    have hlt : otCost (fE e) (μV e.1) (μV e.2) < ((cE e + δ : ℝ) : EReal) := by
      rw [← hcE e he, EReal.coe_lt_coe_iff]; linarith
    rw [otCost_def] at hlt
    obtain ⟨π, hπ_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hπ, hval⟩ := iInf_lt_iff.mp hπ_lt
    exact ⟨π, hπ, hval.le⟩
  choose μE hμE_prop using hex_e
  obtain ⟨μ, hμV, hμE⟩ := exists_joint_measure_of_isDirectedTree E hT μV μE
    (fun e he ↦ (hμE_prop e he).1)
  refine (show globalMarginalVal E fV fE ≤ erealIntegral μ.toMeasure (mrfEnergy E fV fE) by
    rw [globalMarginalVal_def]; exact iInf_le _ μ).trans ?_
  have hbV : ∀ u ∈ (Finset.univ : Finset V), ∃ c : ℝ, ∀ x : V → Ω, c ≤ fV u (x u) := fun u _ ↦ by
    obtain ⟨c, hc⟩ := bddBelow_of_lsc (hfV u); exact ⟨c, fun x ↦ hc (x u)⟩
  have hbE : ∀ e ∈ E, ∃ c : ℝ, ∀ x : V → Ω, c ≤ fE e (x e.1, x e.2) := fun e he ↦ by
    obtain ⟨c, hc⟩ := bddBelow_of_lsc (hfE e he); exact ⟨c, fun x ↦ hc (x e.1, x e.2)⟩
  have h1 := erealIntegral_finset_sum Finset.univ (μ := μ.toMeasure)
    (fun u x ↦ fV u (x u))
    (fun u _ ↦ (measurable_of_lsc (hfV u)).comp (measurable_pi_apply u)) hbV
  have h2 := erealIntegral_finset_sum E (μ := μ.toMeasure)
    (fun e x ↦ fE e (x e.1, x e.2))
    (fun e he ↦ (measurable_of_lsc (hfE e he)).comp
      ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))) hbE
  choose bV hbV' using fun u : V ↦ bddBelow_of_lsc (hfV u)
  choose bE hbE' using fun e : E ↦ bddBelow_of_lsc (hfE e.1 e.2)
  have hF_eq : mrfEnergy E fV fE =
      fun x ↦ ∑ u : V, fV u (x u) + ∑ e ∈ E, fE e (x e.1, x e.2) :=
    funext (mrfEnergy_def E fV fE)
  have hadd := erealIntegral_add (μ := μ.toMeasure)
    (f := fun x : V → Ω ↦ ∑ u : V, fV u (x u))
    (g := fun x : V → Ω ↦ ∑ e ∈ E, fE e (x e.1, x e.2))
    (Finset.measurable_sum _ fun u _ ↦ (measurable_of_lsc (hfV u)).comp (measurable_pi_apply u))
    (Finset.measurable_sum _ fun e he ↦ (measurable_of_lsc (hfE e he)).comp
      ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2)))
    (cf := ∑ u : V, bV u) (fun x ↦ Finset.sum_le_sum fun u _ ↦ hbV' u (x u))
    (cg := ∑ e ∈ E.attach, bE e) (fun x ↦ by
      rw [← Finset.sum_attach E (fun e ↦ fE e (x e.1, x e.2))]
      exact Finset.sum_le_sum fun e _ ↦ hbE' e (x e.1.1, x e.1.2))
  rw [hF_eq, hadd, h1, h2]
  have hsum_V : ∑ u : V, erealIntegral μ.toMeasure (fun x ↦ fV u (x u)) = (sV : EReal) := by
    rw [hsV]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← probabilityMeasure_map_eq_iff.mp (hμV u),
      erealIntegral_map (measurable_pi_apply u) (measurable_of_lsc (hfV u))]
    rfl
  have hsum_E : ∑ e ∈ E, erealIntegral μ.toMeasure (fun x ↦ fE e (x e.1, x e.2)) ≤
      ((∑ e ∈ E, (cE e + δ) : ℝ) : EReal) := by
    rw [ereal_coe_finset_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hmap : erealIntegral μ.toMeasure (fun x ↦ fE e (x e.1, x e.2)) =
        erealIntegral (μE e he).toMeasure (fE e) := by
      rw [← probabilityMeasure_map_eq_iff.mp (hμE e he),
        erealIntegral_map ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))
          (measurable_of_lsc (hfE e he))]
      rfl
    rw [hmap]
    exact (hμE_prop e he).2
  rw [hsum_V]
  refine (add_le_add_right hsum_E _).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard_δ : (E.card : ℝ) * δ ≤ ε := by
    have hpos : (0 : ℝ) < (E.card : ℝ) + 1 := by positivity
    rw [show (E.card : ℝ) * δ = ε * ((E.card : ℝ) / ((E.card : ℝ) + 1)) by
      dsimp only [δ]; ring]
    have hfrac : (E.card : ℝ) / ((E.card : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    nlinarith
  linarith

end TreeTightness

/-! ### Part 3: Cycle counterexample on `S¹` (Example A.1) -/

section CycleCounterexample

private lemma fin_val_add_one_of_lt {K : ℕ} [NeZero K] (hK : 2 ≤ K) {k : Fin K}
    (hlt : k.val + 1 < K) : (k + 1).val = k.val + 1 := by
  have h1 : (1 : Fin K).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]

private lemma fin_val_add_one_of_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {k : Fin K}
    (heq : k.val + 1 = K) : (k + 1).val = 0 := by
  have h1 : (1 : Fin K).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, heq, Nat.mod_self]

/-- Directed edge set of the `K`-cycle on `Fin K` with edges `(k, k + 1)` (`ex:counterexample_LMP`).
-/
def cycleEdges (K : ℕ) [NeZero K] : Finset (Fin K × Fin K) :=
  Finset.univ.image (fun k : Fin K ↦ (k, k + 1))

/-- Membership characterization of `cycleEdges`. -/
@[simp]
theorem mem_cycleEdges {K : ℕ} [NeZero K] {e : Fin K × Fin K} :
    e ∈ cycleEdges K ↔ e.2 = e.1 + 1 := by
  simp only [cycleEdges, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk], fun h ↦ ⟨e.1, Prod.ext rfl h.symm⟩⟩

private lemma sum_cycleEdges {K : ℕ} [NeZero K] {M : Type*} [AddCommMonoid M]
    (g : Fin K × Fin K → M) :
    ∑ e ∈ cycleEdges K, g e = ∑ k : Fin K, g (k, k + 1) := by
  rw [cycleEdges, Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)]

private lemma circleVec_mem_sphere (θ : ℝ) :
    WithLp.toLp 2 ![Real.cos θ, Real.sin θ] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])]

/-- Equally spaced grid point `y_j = (cos(j π / K), sin(j π / K))` on the unit circle `S¹`
(`ex:counterexample_LMP`). -/
def circleGridPoint (K : ℕ) (j : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos ((j : ℝ) * Real.pi / (K : ℝ)),
    Real.sin ((j : ℝ) * Real.pi / (K : ℝ))], circleVec_mem_sphere _⟩

private lemma inner_circleGridPoint (K i j : ℕ) :
    ⟪(circleGridPoint K i : EuclideanSpace ℝ (Fin 2)),
      (circleGridPoint K j : EuclideanSpace ℝ (Fin 2))⟫ =
      Real.cos (((i : ℝ) - (j : ℝ)) * Real.pi / (K : ℝ)) := by
  simp only [circleGridPoint, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show ((i : ℝ) - (j : ℝ)) * Real.pi / (K : ℝ) =
      (i : ℝ) * Real.pi / (K : ℝ) - (j : ℝ) * Real.pi / (K : ℝ) by ring, Real.cos_sub]
  ring

private lemma circleGridPoint_add_K {K : ℕ} (hK : K ≠ 0) (j : ℕ) :
    circleGridPoint K (j + K) = -circleGridPoint K j := by
  apply Subtype.ext
  ext idx
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hθ : ((j + K : ℕ) : ℝ) * Real.pi / (K : ℝ) =
      (j : ℝ) * Real.pi / (K : ℝ) + Real.pi := by push_cast; field_simp
  fin_cases idx
  · change Real.cos (((j + K : ℕ) : ℝ) * Real.pi / (K : ℝ)) =
      -Real.cos ((j : ℝ) * Real.pi / (K : ℝ))
    rw [hθ, Real.cos_add_pi]
  · change Real.sin (((j + K : ℕ) : ℝ) * Real.pi / (K : ℝ)) =
      -Real.sin ((j : ℝ) * Real.pi / (K : ℝ))
    rw [hθ, Real.sin_add_pi]

private lemma circleGridPoint_K_add {K : ℕ} (hK : K ≠ 0) (j : ℕ) :
    circleGridPoint K (K + j) = -circleGridPoint K j := by
  rw [Nat.add_comm, circleGridPoint_add_K hK j]

private lemma circleGridPoint_add_two_mul_K {K : ℕ} (hK : K ≠ 0) (j : ℕ) :
    circleGridPoint K (j + 2 * K) = circleGridPoint K j := by
  rw [show j + 2 * K = j + K + K by omega, circleGridPoint_add_K hK,
    circleGridPoint_add_K hK, neg_neg]

private lemma sphereDist_circleGridPoint_succ {K : ℕ} (hK : 1 ≤ K) (j : ℕ) :
    TauCeti.sphereDist (circleGridPoint K j) (circleGridPoint K (j + 1)) =
      Real.pi / (K : ℝ) := by
  rw [TauCeti.sphereDist_def, inner_circleGridPoint]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (((j : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi / (K : ℝ)) = -(Real.pi / (K : ℝ)) := by
    push_cast; ring
  rw [h1, Real.cos_neg, Real.arccos_cos (by positivity)
    (div_le_self Real.pi_pos.le (by exact_mod_cast hK))]

private lemma sphereDist_circleGridPoint_neg_succ {K : ℕ} (hK : 1 ≤ K) (j : ℕ) :
    TauCeti.sphereDist (circleGridPoint K j) (circleGridPoint K (K + (j + 1))) =
      ((K : ℝ) - 1) / (K : ℝ) * Real.pi := by
  have hK0 : K ≠ 0 := by omega
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0
  rw [circleGridPoint_K_add hK0, TauCeti.sphereDist_neg_right, sphereDist_circleGridPoint_succ hK]
  field_simp

private lemma sphereDist_circleGridPoint_succ_neg {K : ℕ} (hK : 1 ≤ K) (j : ℕ) :
    TauCeti.sphereDist (circleGridPoint K (K + j)) (circleGridPoint K (j + 1)) =
      ((K : ℝ) - 1) / (K : ℝ) * Real.pi := by
  have hK0 : K ≠ 0 := by omega
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0
  rw [circleGridPoint_K_add hK0, TauCeti.sphereDist_neg_left, sphereDist_circleGridPoint_succ hK]
  field_simp

private lemma sphereDist_circleGridPoint_neg_neg_succ {K : ℕ} (hK : 1 ≤ K) (j : ℕ) :
    TauCeti.sphereDist (circleGridPoint K (K + j)) (circleGridPoint K (K + (j + 1))) =
      Real.pi / (K : ℝ) := by
  have hK0 : K ≠ 0 := by omega
  rw [circleGridPoint_K_add hK0, circleGridPoint_K_add hK0, TauCeti.sphereDist_neg_left,
    TauCeti.sphereDist_neg_right, sphereDist_circleGridPoint_succ hK]
  ring

/-- Finite-valued lower semicontinuous unary penalty `f_k(x)` enforcing `x ∈ {y_k, y_{K+k}}`
with penalty `4π` outside the pair (`ex:counterexample_LMP`). -/
def counterexampleUnaryCost (K : ℕ) (k : Fin K)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  if x = circleGridPoint K k.val ∨ x = circleGridPoint K (K + k.val) then 0 else 4 * Real.pi

/-- Definitional unfolding of `counterexampleUnaryCost`. -/
theorem counterexampleUnaryCost_def (K : ℕ) (k : Fin K)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    counterexampleUnaryCost K k x =
      if x = circleGridPoint K k.val ∨ x = circleGridPoint K (K + k.val) then 0
      else 4 * Real.pi :=
  (rfl)

/-- `counterexampleUnaryCost K k` is lower semicontinuous since `{y_k, y_{K+k}}` is closed. -/
theorem lowerSemicontinuous_counterexampleUnaryCost (K : ℕ) (k : Fin K) :
    LowerSemicontinuous (counterexampleUnaryCost K k) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {circleGridPoint K k.val, circleGridPoint K (K + k.val)}
  have hS_closed : IsClosed S :=
    ((Set.finite_singleton _).union (Set.finite_singleton _)).isClosed
  by_cases hy0 : y < 0
  · have hset : counterexampleUnaryCost K k ⁻¹' Set.Ioi y = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true,
        counterexampleUnaryCost_def]
      split_ifs <;> linarith [Real.pi_pos]
    rw [hset]; exact isOpen_univ
  · push Not at hy0
    by_cases hy4 : y < 4 * Real.pi
    · have hset : counterexampleUnaryCost K k ⁻¹' Set.Ioi y = Sᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, counterexampleUnaryCost_def, S]
        by_cases hx : x = circleGridPoint K k.val ∨ x = circleGridPoint K (K + k.val)
        · simp [hx, not_lt_of_ge hy0]
        · simp [hx, hy4]
      rw [hset]; exact hS_closed.isOpen_compl
    · push Not at hy4
      have hset : counterexampleUnaryCost K k ⁻¹' Set.Ioi y = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false,
          counterexampleUnaryCost_def]
        split_ifs <;> linarith [Real.pi_pos]
      rw [hset]; exact isOpen_empty

private lemma cycle_edge_cost_of_feasible {K : ℕ} [NeZero K] (hK : 3 ≤ K)
    {x : Fin K → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hx : ∀ k : Fin K, x k = circleGridPoint K k.val ∨ x k = circleGridPoint K (K + k.val))
    (k : Fin K) :
    TauCeti.sphereDist (x k) (x (k + 1)) = Real.pi / (K : ℝ) ∨
      TauCeti.sphereDist (x k) (x (k + 1)) = ((K : ℝ) - 1) / (K : ℝ) * Real.pi := by
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  have hK0 : K ≠ 0 := by omega
  by_cases hlt : k.val + 1 < K
  · have hval := fin_val_add_one_of_lt hK2 hlt
    rcases hx k with hk | hk <;> rcases hx (k + 1) with hk1 | hk1
    · left; rw [hk, hk1, hval, sphereDist_circleGridPoint_succ hK1]
    · right; rw [hk, hk1, hval, sphereDist_circleGridPoint_neg_succ hK1]
    · right; rw [hk, hk1, hval, sphereDist_circleGridPoint_succ_neg hK1]
    · left; rw [hk, hk1, hval, sphereDist_circleGridPoint_neg_neg_succ hK1]
  · have hk_last : k.val + 1 = K := by omega
    have hval := fin_val_add_one_of_eq hK2 hk_last
    have hy0 : circleGridPoint K 0 = circleGridPoint K (K + (k.val + 1)) := by
      rw [hk_last, ← two_mul, show 2 * K = 0 + 2 * K by omega,
        circleGridPoint_add_two_mul_K hK0]
    have hyK : circleGridPoint K (K + 0) = circleGridPoint K (k.val + 1) := by
      rw [Nat.add_zero, hk_last]
    rcases hx k with hk | hk <;> rcases hx (k + 1) with hk1 | hk1
    · right; rw [hk, hk1, hval, hy0, sphereDist_circleGridPoint_neg_succ hK1]
    · left; rw [hk, hk1, hval, hyK, sphereDist_circleGridPoint_succ hK1]
    · left; rw [hk, hk1, hval, hy0, sphereDist_circleGridPoint_neg_neg_succ hK1]
    · right; rw [hk, hk1, hval, hyK, sphereDist_circleGridPoint_succ_neg hK1]

private lemma exists_large_edge_of_feasible {K : ℕ} [NeZero K] (hK : 3 ≤ K)
    {x : Fin K → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hx : ∀ k : Fin K, x k = circleGridPoint K k.val ∨ x k = circleGridPoint K (K + k.val)) :
    ∃ k : Fin K,
      TauCeti.sphereDist (x k) (x (k + 1)) = ((K : ℝ) - 1) / (K : ℝ) * Real.pi := by
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  have hK0 : K ≠ 0 := by omega
  have hpi_lt : Real.pi / (K : ℝ) < ((K : ℝ) - 1) / (K : ℝ) * Real.pi := by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith [div_pos Real.pi_pos hKpos, show ((K : ℝ) - 1) / (K : ℝ) * Real.pi =
      ((K : ℝ) - 1) * (Real.pi / (K : ℝ)) by ring]
  suffices hmain : ∀ y : Fin K → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ k, y k = circleGridPoint K k.val ∨ y k = circleGridPoint K (K + k.val)) →
      y 0 = circleGridPoint K 0 →
      ∃ k : Fin K, TauCeti.sphereDist (y k) (y (k + 1)) = ((K : ℝ) - 1) / (K : ℝ) * Real.pi by
    rcases hx 0 with h0 | h0
    · exact hmain x hx (by simpa using h0)
    · have hnx : ∀ k, -x k = circleGridPoint K k.val ∨ -x k = circleGridPoint K (K + k.val) := by
        intro k
        rcases hx k with hk | hk
        · right; rw [hk, circleGridPoint_K_add hK0]
        · left; rw [hk, circleGridPoint_K_add hK0, neg_neg]
      have hn0 : -x 0 = circleGridPoint K 0 := by
        rw [h0, Fin.val_zero, circleGridPoint_K_add hK0, neg_neg]
      obtain ⟨k, hk⟩ := hmain (fun k ↦ -x k) hnx hn0
      refine ⟨k, ?_⟩
      simpa [TauCeti.sphereDist_neg_left, TauCeti.sphereDist_neg_right] using hk
  intro y hy hy0
  by_contra hno
  push Not at hno
  have hall : ∀ k : Fin K, TauCeti.sphereDist (y k) (y (k + 1)) = Real.pi / (K : ℝ) := fun k ↦
    (cycle_edge_cost_of_feasible hK hy k).resolve_right (hno k)
  have hbranch : ∀ j (hj : j < K), y ⟨j, hj⟩ = circleGridPoint K j := by
    intro j
    induction j with
    | zero => intro _; simpa using hy0
    | succ j ih =>
      intro hj
      have hj' : j < K := by omega
      have hsucc : (⟨j, hj'⟩ : Fin K) + 1 = ⟨j + 1, hj⟩ := Fin.ext (fin_val_add_one_of_lt hK2 hj)
      have hd := hall ⟨j, hj'⟩
      rw [ih hj', hsucc] at hd
      rcases hy ⟨j + 1, hj⟩ with hyes | hbad
      · exact hyes
      · rw [hbad, sphereDist_circleGridPoint_neg_succ hK1] at hd
        exact absurd hd.symm hpi_lt.ne
  let klast : Fin K := ⟨K - 1, by omega⟩
  have hlast_succ : klast + 1 = 0 :=
    Fin.ext (by rw [fin_val_add_one_of_eq hK2 (by simp [klast]; omega), Fin.val_zero])
  have hd := hall klast
  rw [hbranch (K - 1) (by omega), hlast_succ, hy0] at hd
  have hwrap : circleGridPoint K 0 = circleGridPoint K (K + ((K - 1) + 1)) := by
    rw [show K - 1 + 1 = K by omega, ← two_mul, show 2 * K = 0 + 2 * K by omega,
      circleGridPoint_add_two_mul_K hK0]
  rw [hwrap, sphereDist_circleGridPoint_neg_succ hK1] at hd
  exact hpi_lt.ne hd.symm

/-- Constrained minimum of the `K`-cycle geodesic energy over configurations
`x_k ∈ {y_k, y_{K+k}}` equals `2(K - 1)π / K`, attained by `x*_k = y_k` (`ex:counterexample_LMP`).
-/
theorem counterexample_LMP_constrained_min (K : ℕ) [NeZero K] (hK : 3 ≤ K) :
    (∀ x : Fin K → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ k, x k = circleGridPoint K k.val ∨ x k = circleGridPoint K (K + k.val)) →
      2 * ((K : ℝ) - 1) / (K : ℝ) * Real.pi ≤
        ∑ e ∈ cycleEdges K, TauCeti.sphereDist (x e.1) (x e.2)) ∧
    ∑ e ∈ cycleEdges K,
      TauCeti.sphereDist (circleGridPoint K e.1.val) (circleGridPoint K e.2.val) =
      2 * ((K : ℝ) - 1) / (K : ℝ) * Real.pi := by
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  have hK0 : K ≠ 0 := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_le : Real.pi / (K : ℝ) ≤ ((K : ℝ) - 1) / (K : ℝ) * Real.pi := by
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith [div_pos Real.pi_pos hKpos, show ((K : ℝ) - 1) / (K : ℝ) * Real.pi =
      ((K : ℝ) - 1) * (Real.pi / (K : ℝ)) by ring]
  constructor
  · intro x hx
    rw [sum_cycleEdges]
    obtain ⟨k₀, hk₀⟩ := exists_large_edge_of_feasible hK hx
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin K ↦ TauCeti.sphereDist (x k) (x (k + 1)))
      (Finset.mem_univ k₀), hk₀]
    have hrest : ((K : ℝ) - 1) * (Real.pi / (K : ℝ)) ≤
        ∑ k ∈ Finset.univ.erase k₀, TauCeti.sphereDist (x k) (x (k + 1)) := by
      calc ((K : ℝ) - 1) * (Real.pi / (K : ℝ))
          = ((Finset.univ.erase k₀).card : ℝ) * (Real.pi / (K : ℝ)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub hK1, Nat.cast_one]
        _ = ∑ _k ∈ Finset.univ.erase k₀, (Real.pi / (K : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.univ.erase k₀, TauCeti.sphereDist (x k) (x (k + 1)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rcases cycle_edge_cost_of_feasible hK hx k with h1 | h2
            · exact le_of_eq h1.symm
            · rw [h2]; exact hpi_le
    linarith [show ((K : ℝ) - 1) / (K : ℝ) * Real.pi + ((K : ℝ) - 1) * (Real.pi / (K : ℝ)) =
      2 * ((K : ℝ) - 1) / (K : ℝ) * Real.pi by ring]
  · rw [sum_cycleEdges]
    let klast : Fin K := ⟨K - 1, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ
      (fun k : Fin K ↦ TauCeti.sphereDist (circleGridPoint K k.val)
        (circleGridPoint K (k + 1).val)) (Finset.mem_univ klast)]
    have hlast_term :
        TauCeti.sphereDist (circleGridPoint K klast.val) (circleGridPoint K (klast + 1).val) =
          ((K : ℝ) - 1) / (K : ℝ) * Real.pi := by
      rw [fin_val_add_one_of_eq hK2 (by simp [klast]; omega)]
      have hy0 : circleGridPoint K 0 = circleGridPoint K (K + (klast.val + 1)) := by
        simp only [klast]
        rw [show K - 1 + 1 = K by omega, ← two_mul, show 2 * K = 0 + 2 * K by omega,
          circleGridPoint_add_two_mul_K hK0]
      rw [hy0, sphereDist_circleGridPoint_neg_succ hK1]
    have hother : ∑ k ∈ Finset.univ.erase klast,
        TauCeti.sphereDist (circleGridPoint K k.val) (circleGridPoint K (k + 1).val) =
        ((K : ℝ) - 1) * (Real.pi / (K : ℝ)) := by
      have hterm : ∀ k ∈ Finset.univ.erase klast,
          TauCeti.sphereDist (circleGridPoint K k.val) (circleGridPoint K (k + 1).val) =
            Real.pi / (K : ℝ) := fun k hk ↦ by
        have hne : k ≠ klast := (Finset.mem_erase.mp hk).1
        have hlt : k.val + 1 < K := by
          have : k.val ≠ K - 1 := fun h ↦ hne (Fin.ext h)
          omega
        rw [fin_val_add_one_of_lt hK2 hlt, sphereDist_circleGridPoint_succ hK1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ klast), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hK1, Nat.cast_one]
    rw [hlast_term, hother]
    ring

/-- Example A.1 (`ex:counterexample_LMP`, primal value): for `K ≥ 3`, the unlifted primal value
`(P)` on the `K`-cycle equals `2(K - 1)π / K`. -/
theorem counterexample_LMP_primal_eq (K : ℕ) [NeZero K] (hK : 3 ≤ K) :
    mrfPrimalVal (cycleEdges K) (counterexampleUnaryCost K)
      (fun _ p ↦ TauCeti.sphereDist p.1 p.2) =
      ((2 * ((K : ℝ) - 1) / (K : ℝ) * Real.pi : ℝ) : EReal) := by
  have hcon := counterexample_LMP_constrained_min K hK
  rw [mrfPrimalVal_def]
  refine le_antisymm ?_ ?_
  · let xStar : Fin K → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun k ↦ circleGridPoint K k.val
    refine (iInf_le _ xStar).trans (le_of_eq ?_)
    rw [EReal.coe_eq_coe_iff, mrfEnergy_def]
    have hunary : ∑ u : Fin K, counterexampleUnaryCost K u (xStar u) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp [counterexampleUnaryCost_def, xStar]
    rw [hunary, zero_add]
    exact hcon.2
  · refine le_iInf fun x ↦ ?_
    rw [EReal.coe_le_coe_iff, mrfEnergy_def]
    have hunary_nn : ∀ u : Fin K, 0 ≤ counterexampleUnaryCost K u (x u) := fun u ↦ by
      rw [counterexampleUnaryCost_def]; split_ifs <;> linarith [Real.pi_pos]
    by_cases hfeas : ∀ k : Fin K,
        x k = circleGridPoint K k.val ∨ x k = circleGridPoint K (K + k.val)
    · have hunary_nonneg : 0 ≤ ∑ u : Fin K, counterexampleUnaryCost K u (x u) :=
        Finset.sum_nonneg fun u _ ↦ hunary_nn u
      linarith [hcon.1 x hfeas]
    · push Not at hfeas
      obtain ⟨k₀, hk₀⟩ := hfeas
      have hk₀_cost : counterexampleUnaryCost K k₀ (x k₀) = 4 * Real.pi := by
        rw [counterexampleUnaryCost_def, ite_eq_right_iff]
        rintro (h1 | h2)
        · exact absurd h1 hk₀.1
        · exact absurd h2 hk₀.2
      have hunary_ge : 4 * Real.pi ≤ ∑ u : Fin K, counterexampleUnaryCost K u (x u) :=
        hk₀_cost.symm.le.trans (Finset.single_le_sum
          (f := fun u : Fin K ↦ counterexampleUnaryCost K u (x u))
          (fun u _ ↦ hunary_nn u) (Finset.mem_univ k₀))
      have hedge_nonneg : 0 ≤ ∑ e ∈ cycleEdges K, TauCeti.sphereDist (x e.1) (x e.2) :=
        Finset.sum_nonneg fun e _ ↦ TauCeti.sphereDist_nonneg _ _
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle2 : 2 * ((K : ℝ) - 1) / (K : ℝ) * Real.pi ≤ 2 * Real.pi := by
        have h1 : ((K : ℝ) - 1) / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr (by linarith)
        nlinarith [Real.pi_pos, show 2 * ((K : ℝ) - 1) / (K : ℝ) * Real.pi =
          2 * (((K : ℝ) - 1) / (K : ℝ)) * Real.pi by ring]
      linarith [Real.pi_pos]

private lemma isProbabilityMeasure_half_dirac {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ,
    Set.indicator_univ, Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma erealIntegral_half_dirac_of_nonneg {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : α) {f : α → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    erealIntegral ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) f =
      (((f a + f b) / 2 : ℝ) : EReal) := by
  have := isProbabilityMeasure_half_dirac a b
  rw [erealIntegral_eq_add_lintegral_sub hf_meas hf_nonneg]
  simp only [EReal.coe_zero, zero_add, sub_zero]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
  have h1 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (f a) + (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (f b) =
      ENNReal.ofReal ((f a + f b) / 2) := by
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hf_nonneg a))
        (mul_nonneg (by positivity) (hf_nonneg b))]
    congr 1; ring
  rw [h1, EReal.coe_ennreal_ofReal, max_eq_left (by linarith [hf_nonneg a, hf_nonneg b])]

/-- Example A.1 (`ex:counterexample_LMP`, relaxation upper bound): for `K ≥ 3`, the local
marginal polytope relaxation `(R-P)` on the `K`-cycle is at most `π`. -/
theorem counterexample_LMP_local_le (K : ℕ) [NeZero K] (hK : 3 ≤ K) :
    localMarginalVal (cycleEdges K) (counterexampleUnaryCost K)
      (fun _ p ↦ TauCeti.sphereDist p.1 p.2) ≤ (Real.pi : EReal) := by
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  have hK0 : K ≠ 0 := by omega
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let μStar : Fin K → ProbabilityMeasure S1 := fun k ↦
    ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac (circleGridPoint K k.val) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (circleGridPoint K (K + k.val)),
      isProbabilityMeasure_half_dirac _ _⟩
  rw [localMarginalVal_def]
  refine (iInf_le _ μStar).trans ?_
  rw [localMarginalEnergy_def]
  have hunary : ∑ u : Fin K,
      erealIntegral (μStar u).toMeasure (counterexampleUnaryCost K u) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hnn : ∀ x, 0 ≤ counterexampleUnaryCost K u x := fun x ↦ by
      rw [counterexampleUnaryCost_def]; split_ifs <;> linarith [Real.pi_pos]
    dsimp only [μStar, ProbabilityMeasure.toMeasure]
    rw [erealIntegral_half_dirac_of_nonneg _ _
      (measurable_of_lsc (lowerSemicontinuous_counterexampleUnaryCost K u)) hnn]
    simp [counterexampleUnaryCost_def]
  have hedge : ∀ k : Fin K,
      otCost (fun p : S1 × S1 ↦ TauCeti.sphereDist p.1 p.2) (μStar k) (μStar (k + 1)) ≤
        ((Real.pi / (K : ℝ) : ℝ) : EReal) := by
    intro k
    rw [otCost_def]
    let πk : ProbabilityMeasure (S1 × S1) :=
      ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac (circleGridPoint K k.val, circleGridPoint K (k.val + 1)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac
          (circleGridPoint K (K + k.val), circleGridPoint K (K + (k.val + 1))),
        isProbabilityMeasure_half_dirac _ _⟩
    have hcoup : TauCeti.IsCoupling πk.toMeasure (μStar k).toMeasure (μStar (k + 1)).toMeasure := by
      refine ⟨?_, ?_⟩
      · dsimp only [πk, μStar, ProbabilityMeasure.toMeasure]
        rw [Measure.fst, Measure.map_add, Measure.map_smul, Measure.map_smul,
          Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
        · exact measurable_fst.aemeasurable
        · exact measurable_fst.aemeasurable
        · exact measurable_fst
      · dsimp only [πk, μStar, ProbabilityMeasure.toMeasure]
        rw [Measure.snd, Measure.map_add, Measure.map_smul, Measure.map_smul,
          Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
        · by_cases hlt : k.val + 1 < K
          · rw [fin_val_add_one_of_lt hK2 hlt]
          · have hk_last : k.val + 1 = K := by omega
            have hval := fin_val_add_one_of_eq hK2 hk_last
            have h1 : circleGridPoint K (k.val + 1) = circleGridPoint K (K + (k + 1).val) := by
              rw [hk_last, hval, Nat.add_zero]
            have h2 : circleGridPoint K (K + (k.val + 1)) = circleGridPoint K (k + 1).val := by
              rw [hk_last, hval, ← two_mul, show 2 * K = 0 + 2 * K by omega,
                circleGridPoint_add_two_mul_K hK0]
            rw [h1, h2, add_comm]
        · exact measurable_snd.aemeasurable
        · exact measurable_snd.aemeasurable
        · exact measurable_snd
    refine (iInf₂_le πk hcoup).trans (le_of_eq ?_)
    dsimp only [πk, ProbabilityMeasure.toMeasure]
    rw [erealIntegral_half_dirac_of_nonneg _ _ TauCeti.continuous_sphereDist.measurable
      (fun p ↦ TauCeti.sphereDist_nonneg p.1 p.2),
      sphereDist_circleGridPoint_succ hK1, sphereDist_circleGridPoint_neg_neg_succ hK1]
    congr 1; ring
  rw [hunary, zero_add, sum_cycleEdges]
  calc ∑ k : Fin K, otCost (fun p : S1 × S1 ↦ TauCeti.sphereDist p.1 p.2)
          (μStar k) (μStar (k + 1))
      ≤ ∑ _k : Fin K, ((Real.pi / (K : ℝ) : ℝ) : EReal) :=
        Finset.sum_le_sum fun k _ ↦ hedge k
    _ = ((∑ _k : Fin K, (Real.pi / (K : ℝ)) : ℝ) : EReal) := (ereal_coe_finset_sum _ _).symm
    _ = (Real.pi : EReal) := by
        congr 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0
        field_simp

/-- Example A.1 (`ex:counterexample_LMP`, strict relaxation gap): for `K ≥ 3`, the local marginal
polytope relaxation on the `K`-cycle is strictly smaller than the primal value `(P)`. -/
theorem counterexample_LMP_not_tight (K : ℕ) [NeZero K] (hK : 3 ≤ K) :
    localMarginalVal (cycleEdges K) (counterexampleUnaryCost K)
      (fun _ p ↦ TauCeti.sphereDist p.1 p.2) <
      mrfPrimalVal (cycleEdges K) (counterexampleUnaryCost K)
        (fun _ p ↦ TauCeti.sphereDist p.1 p.2) := by
  rw [counterexample_LMP_primal_eq K hK]
  refine (counterexample_LMP_local_le K hK).trans_lt ?_
  rw [EReal.coe_lt_coe_iff]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hgt : 1 < 2 * ((K : ℝ) - 1) / (K : ℝ) := by rw [one_lt_div hKpos]; linarith
  nlinarith [Real.pi_pos]

end CycleCounterexample

end Papers.arxiv_2308_00079

end
