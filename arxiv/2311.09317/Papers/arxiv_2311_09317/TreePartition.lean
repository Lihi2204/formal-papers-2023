module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_09317.Lemma3

import PaperLib.Combinatorics.LabeledTree.Cayley
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Spanning-Tree Decomposition and `S₀` Bound (`TreePartition`)

Spanning-tree union bound, coordinate-partition symmetrization via `Equiv.Perm (Fin r)`, Cayley
tree counting, and the unified small-component probability estimate (`(\ref{suma})`,
`(\ref{suma++++})`, `(\ref{S_T})`, `(\ref{2023-10-30+6})`, `(\ref{2023-10-30+5})`) for both i.i.d.
and non-i.i.d. random community superpositions (proved under standard Lean axioms):

1. **Lifted spanning trees on `initFinset n k`**: `initEmb`, `liftInitTree`, acyclicity, edge count
   `k - 1`, and spanning-tree cover of `isConnectedComponentOf (initFinset n k)`.
2. **Minimum-layer edge partition union bound**:
   `superpositionGraphLaw_real_isConnectedComponentOf_initFinset_le`.
3. **`Perm (Fin r)` symmetrization and `S_T` upper bound**:
   `sum_strictMono_surjective_prod_le`, `sum_randomCommunityLaw_fromEdgeSet_le_of_weighted_log`,
   and `superpositionGraphLaw_real_isConnectedComponentOf_initFinset_le_of_bound`.

## Source correspondence

Corresponds to the spanning-tree decomposition, ordered-partition counting, `Stirling`/`(\ref{S_T})`
and `(\ref{2023-10-30+5})` estimates in the proofs of `S_0 = o(1)` in Lemma `\ref{Lemma_1}` and
Lemma `\ref{Lemma_1*}` (`main.tex`, lines 636–834 and 1369–1559,
`arXiv:2311.09317`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators ENNReal Nat

/-! ### 1. Lifted spanning trees on `initFinset n k` -/

section LiftedTrees

/-- Canonical embedding `Fin k ↪ Fin n` onto `initFinset n k` for `k ≤ n`. -/
def initEmb {n k : ℕ} (hkn : k ≤ n) : Fin k ↪ Fin n where
  toFun i := ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

/-- Definitional unfolding of `Papers.arxiv_2311_09317.initEmb`. -/
theorem initEmb_def {n k : ℕ} (hkn : k ≤ n) (i : Fin k) :
    initEmb hkn i = ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ := by
  rfl

/-- Lift of a graph `T` on `Fin k` onto `Fin n` along `initEmb hkn`. -/
def liftInitTree {n k : ℕ} (hkn : k ≤ n) (T : SimpleGraph (Fin k)) : SimpleGraph (Fin n) :=
  T.map (initEmb hkn)

/-- Definitional unfolding of `Papers.arxiv_2311_09317.liftInitTree`. -/
theorem liftInitTree_def {n k : ℕ} (hkn : k ≤ n) (T : SimpleGraph (Fin k)) :
    liftInitTree hkn T = T.map (initEmb hkn) := by
  rfl

private lemma liftInitTree_adj_iff {n k : ℕ} (hkn : k ≤ n) (T : SimpleGraph (Fin k))
    (u v : Fin n) :
    (liftInitTree hkn T).Adj u v ↔
      ∃ a b : Fin k, T.Adj a b ∧ initEmb hkn a = u ∧ initEmb hkn b = v := by
  simp only [liftInitTree_def, SimpleGraph.map_adj]

private lemma liftInitTree_adj_map {n k : ℕ} (hkn : k ≤ n) (T : SimpleGraph (Fin k))
    {a : Fin k} {v : Fin n} (hadj : (liftInitTree hkn T).Adj (initEmb hkn a) v) :
    ∃ b : Fin k, T.Adj a b ∧ initEmb hkn b = v := by
  obtain ⟨a', b', hab, ha', hb'⟩ := (liftInitTree_adj_iff hkn T _ _).mp hadj
  obtain rfl := (initEmb hkn).injective ha'
  exact ⟨b', hab, hb'⟩

private lemma exists_walk_of_liftInitTree_walk {n k : ℕ} {hkn : k ≤ n}
    {T : SimpleGraph (Fin k)} {u v : Fin n} (p : (liftInitTree hkn T).Walk u v) :
    ∀ a : Fin k, u = initEmb hkn a →
      ∃ b : Fin k, v = initEmb hkn b ∧ ∃ q : T.Walk a b,
        q.length = p.length ∧
        q.edges.map (Sym2.map (initEmb hkn)) = p.edges ∧
        q.support.map (initEmb hkn) = p.support := by
  induction p with
  | nil =>
    intro a ha
    exact ⟨a, ha, .nil, rfl, rfl, by simp [ha]⟩
  | @cons u y z hadj rest ih =>
    intro a ha
    subst ha
    obtain ⟨b, hab, hb⟩ := liftInitTree_adj_map hkn T hadj
    obtain ⟨c, hc, q, hqlen, hqedges, hqsupp⟩ := ih b hb.symm
    refine ⟨c, hc, .cons hab q, ?_, ?_, ?_⟩
    · simp [hqlen]
    · simp [SimpleGraph.Walk.edges_cons, Sym2.map_mk, hb, hqedges]
    · simp [SimpleGraph.Walk.support_cons, hqsupp]

/-- Lifting along `initEmb` preserves acyclicity. -/
theorem liftInitTree_isAcyclic {n k : ℕ} (hkn : k ≤ n) {T : SimpleGraph (Fin k)}
    (hT : T.IsAcyclic) : (liftInitTree hkn T).IsAcyclic := by
  intro x p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ y _ hadj rest =>
    obtain ⟨a, b, _, rfl, _⟩ := (liftInitTree_adj_iff hkn T x y).mp hadj
    let p0 : (liftInitTree hkn T).Walk (initEmb hkn a) (initEmb hkn a) :=
      SimpleGraph.Walk.cons hadj rest
    obtain ⟨c, hc, q, hqlen, hqedges, hqsupp⟩ := exists_walk_of_liftInitTree_walk p0 a rfl
    obtain rfl : c = a := (initEmb hkn).injective hc.symm
    have hq_nodup : q.edges.Nodup := by
      have hp_nodup : p0.edges.Nodup := hp.isTrail.edges_nodup
      rw [← hqedges] at hp_nodup
      exact hp_nodup.of_map _
    have hq_ne : q ≠ SimpleGraph.Walk.nil := by
      intro hnil
      subst hnil
      simp [p0] at hqlen hlen
    have hq_tail : q.support.tail.Nodup := by
      have hp_tail : p0.support.tail.Nodup := hp.support_nodup
      have htail_eq : q.support.tail.map (initEmb hkn) = p0.support.tail := by
        rw [List.map_tail, hqsupp]
      rw [← htail_eq] at hp_tail
      exact hp_tail.of_map _
    exact hT q ((SimpleGraph.Walk.isCycle_def q).mpr
      ⟨(SimpleGraph.Walk.isTrail_def q).mpr hq_nodup, hq_ne, hq_tail⟩)

/-- If `T` is a tree on `Fin k` (`k ≤ n`), then `(liftInitTree hkn T).edgeFinset.card = k - 1`. -/
theorem card_edgeFinset_liftInitTree {n k : ℕ} (hkn : k ≤ n) {T : SimpleGraph (Fin k)}
    [DecidableRel (liftInitTree hkn T).Adj] (hT : T.IsTree) :
    (liftInitTree hkn T).edgeFinset.card = k - 1 := by
  classical
  have himg : (liftInitTree hkn T).edgeSet = Sym2.map (initEmb hkn) '' T.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, liftInitTree_adj_iff, Set.mem_image]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨s(a, b), hab, rfl⟩
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, b, he', rfl, rfl⟩
      · exact ⟨b, a, he'.symm, rfl, rfl⟩
  have hncard_lift : (liftInitTree hkn T).edgeSet.ncard = T.edgeSet.ncard := by
    rw [himg]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective (initEmb hkn).injective)
  have htree := SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mp hT
  have hcardT : T.edgeSet.ncard + 1 = k := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using htree.2
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, hncard_lift]
  omega

/-- Every `G` with `isConnectedComponentOf (initFinset n k) G` (`2 ≤ k ≤ n`) contains the lift
of some tree `T` on `Fin k` and has no cut edges leaving `initFinset n k`. -/
theorem isConnectedComponentOf_initFinset_exists_tree {n k : ℕ} (hkn : k ≤ n)
    {G : SimpleGraph (Fin n)} (hG : isConnectedComponentOf (initFinset n k) G) :
    ∃ T : {T : SimpleGraph (Fin k) // T.IsTree},
      liftInitTree hkn T.1 ≤ G ∧ hasNoCutEdges (initFinset n k) G := by
  classical
  rw [isConnectedComponentOf_def] at hG
  rcases hG with ⟨_, hconn, hcut⟩
  let e : Fin k ≃ ↥(initFinset n k : Set (Fin n)) :=
    { toFun := fun i ↦ ⟨initEmb hkn i, Finset.mem_coe.mpr (mem_initFinset_iff.mpr i.2)⟩
      invFun := fun x ↦ ⟨x.1.1, mem_initFinset_iff.mp (Finset.mem_coe.mp x.2)⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun x ↦ Subtype.ext (Fin.ext rfl) }
  let H : SimpleGraph (Fin k) := (G.induce (initFinset n k : Set (Fin n))).comap e
  have hiso : H ≃g G.induce (initFinset n k : Set (Fin n)) :=
    { toEquiv := e
      map_rel_iff' := by intro a b; rfl }
  have hHconn : H.Connected := hiso.connected_iff.mpr hconn
  obtain ⟨T, hTH, hTtree⟩ := hHconn.exists_isTree_le
  refine ⟨⟨T, hTtree⟩, fun u v huv ↦ ?_, hcut⟩
  obtain ⟨a, b, hab, rfl, rfl⟩ := (liftInitTree_adj_iff hkn T u v).mp huv
  exact hTH hab

end LiftedTrees

/-! ### 2. Minimum-layer edge-partition union bound -/

section UnionBound

/-- Edge subset of `T` mapped to part `j : Fin r` by a labeling `g : T.edgeFinset → Fin r`. -/
def fiberEdges {n : ℕ} [DecidableEq (Fin n)] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    {r : ℕ} (g : T.edgeFinset → Fin r) (j : Fin r) : Finset (Sym2 (Fin n)) :=
  (T.edgeFinset.attach.filter (fun e ↦ g e = j)).image Subtype.val

/-- Definitional unfolding of `Papers.arxiv_2311_09317.fiberEdges`. -/
theorem fiberEdges_def {n : ℕ} [DecidableEq (Fin n)] (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] {r : ℕ} (g : T.edgeFinset → Fin r) (j : Fin r) :
    fiberEdges T g j = (T.edgeFinset.attach.filter (fun e ↦ g e = j)).image Subtype.val := by
  rfl

/-- `fiberEdges T g j` is a subset of `T.edgeFinset`. -/
theorem fiberEdges_subset {n : ℕ} [DecidableEq (Fin n)] (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] {r : ℕ} (g : T.edgeFinset → Fin r) (j : Fin r) :
    fiberEdges T g j ⊆ T.edgeFinset := by
  intro e he
  rw [fiberEdges_def, Finset.mem_image] at he
  obtain ⟨e', _, rfl⟩ := he
  exact e'.2

/-- For surjective `g`, every `fiberEdges T g j` is nonempty. -/
theorem fiberEdges_nonempty {n : ℕ} [DecidableEq (Fin n)] (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] {r : ℕ} {g : T.edgeFinset → Fin r} (hg : Function.Surjective g)
    (j : Fin r) : (fiberEdges T g j).Nonempty := by
  obtain ⟨e, he⟩ := hg j
  exact ⟨e.1, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_attach _ e, he⟩, rfl⟩⟩

private lemma fiberEdges_comp_perm {n : ℕ} [DecidableEq (Fin n)] (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] {r : ℕ} (perm : Equiv.Perm (Fin r)) (g : T.edgeFinset → Fin r)
    (j : Fin r) :
    fiberEdges T (fun e ↦ perm.symm (g e)) j = fiberEdges T g (perm j) := by
  ext e
  simp only [fiberEdges_def, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact ⟨e', (Equiv.symm_apply_eq perm).mp he', rfl⟩
  · rintro ⟨e', he', rfl⟩
    exact ⟨e', (Equiv.symm_apply_eq perm).mpr he', rfl⟩

private lemma adj_of_mem_edgeSet_fromEdgeSet_sub {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    (hle : G₁ ≤ G₂) {e : Sym2 (Fin n)} (he : e ∈ G₁.edgeSet) : e ∈ G₂.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  exact hle he

/-- Union bound over spanning trees `T`, part counts `r ∈ [1, k - 1]`, strictly increasing layer
vectors `t : Fin r → Fin m`, and surjective edge labelings `g` for
`(superpositionGraphLaw n m μ).real {G | isConnectedComponentOf (initFinset n k) G}`
(`(\ref{suma})`). -/
theorem superpositionGraphLaw_real_isConnectedComponentOf_initFinset_le
    {n m k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (μ : Fin m → Measure (ℕ × unitInterval))
    [∀ i, IsProbabilityMeasure (μ i)]
    [Fintype {T : SimpleGraph (Fin k) // T.IsTree}]
    [∀ T : SimpleGraph (Fin k), DecidableRel (liftInitTree hkn T).Adj] :
    (superpositionGraphLaw n m μ).real {G | isConnectedComponentOf (initFinset n k) G} ≤
      ∑ T : {T : SimpleGraph (Fin k) // T.IsTree},
        ∑ r ∈ Finset.Icc 1 (k - 1),
          ∑ t : {t : Fin r → Fin m // StrictMono t},
            ∑ g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
              (∏ j : Fin r, (randomCommunityLaw n (μ (t.1 j))).real
                {H | SimpleGraph.fromEdgeSet
                  (fiberEdges (liftInitTree hkn T.1) g.1 j : Set (Sym2 (Fin n))) ≤ H}) *
              (Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).real
                {G | hasNoCutEdgesOn (initFinset n k)
                  (Finset.univ.filter fun i ↦ ∀ j, t.1 j ≠ i) G} := by
  classical
  let ν : ∀ i : Fin m, Measure (SimpleGraph (Fin n)) := fun i ↦ randomCommunityLaw n (μ i)
  let E_T (T : {T : SimpleGraph (Fin k) // T.IsTree}) : Finset (Sym2 (Fin n)) :=
    (liftInitTree hkn T.1).edgeFinset
  let A (T : {T : SimpleGraph (Fin k) // T.IsTree}) (r : ℕ)
      (t : {t : Fin r → Fin m // StrictMono t})
      (g : {g : (E_T T) → Fin r // Function.Surjective g}) :
      Set (Fin m → SimpleGraph (Fin n)) :=
    {G | (∀ j : Fin r, SimpleGraph.fromEdgeSet
            (fiberEdges (liftInitTree hkn T.1) g.1 j : Set (Sym2 (Fin n))) ≤ G (t.1 j)) ∧
      (∀ i : Fin m, (∀ j, t.1 j ≠ i) → hasNoCutEdges (initFinset n k) (G i))}
  have hpre : superpositionGraph (n := n) (m := m) ⁻¹'
      {G | isConnectedComponentOf (initFinset n k) G} ⊆
      ⋃ T : {T : SimpleGraph (Fin k) // T.IsTree},
        ⋃ r ∈ Finset.Icc 1 (k - 1),
          ⋃ t : {t : Fin r → Fin m // StrictMono t},
            ⋃ g : {g : (E_T T) → Fin r // Function.Surjective g}, A T r t g := by
    intro G hG
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hG
    obtain ⟨T, hTle, hcut⟩ := isConnectedComponentOf_initFinset_exists_tree hkn hG
    rw [hasNoCutEdges_def] at hcut
    have hEcard : (E_T T).card = k - 1 := card_edgeFinset_liftInitTree hkn T.2
    have hE_ne : (E_T T).attach.Nonempty := by
      rw [Finset.attach_nonempty_iff, ← Finset.card_pos, hEcard]
      omega
    have hex : ∀ e : (E_T T), ∃ i : Fin m, e.1 ∈ (G i).edgeSet := fun e ↦ by
      have he_sup : e.1 ∈ (superpositionGraph G).edgeSet :=
        adj_of_mem_edgeSet_fromEdgeSet_sub hTle ((liftInitTree hkn T.1).mem_edgeFinset.mp e.2)
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with | _ u v =>
      obtain ⟨i, hi⟩ := (superpositionGraph_adj G u v).mp he_sup
      exact ⟨i, hi⟩
    choose π hπ using hex
    let S : Finset (Fin m) := Finset.univ.image π
    let r : ℕ := S.card
    have hr1 : 1 ≤ r := Finset.one_le_card.mpr (Finset.image_nonempty.mpr hE_ne)
    have hrk : r ≤ k - 1 := by
      calc r ≤ (E_T T).attach.card := Finset.card_image_le
        _ = (E_T T).card := Finset.card_attach
        _ = k - 1 := hEcard
    let iso : Fin r ≃o S := S.orderIsoOfFin rfl
    let t : {t : Fin r → Fin m // StrictMono t} :=
      ⟨fun j ↦ (iso j).1, fun a b hab ↦ iso.strictMono hab⟩
    let g : {g : (E_T T) → Fin r // Function.Surjective g} :=
      ⟨fun e ↦ iso.symm ⟨π e, Finset.mem_image_of_mem π (Finset.mem_univ e)⟩, fun j ↦ by
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp (iso j).2
        refine ⟨e, ?_⟩
        apply iso.injective
        exact Subtype.ext (by simp [he])⟩
    refine Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr1, hrk⟩, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨g, ?_⟩⟩⟩⟩⟩
    refine ⟨fun j ↦ ?_, fun i _ ↦ (hasNoCutEdges_def _ _).mpr fun u hu v hv hadj ↦
      hcut u hu v hv ((superpositionGraph_adj G u v).mpr ⟨i, hadj⟩)⟩
    rw [SimpleGraph.fromEdgeSet_le]
    rintro e' ⟨he'_fib, _⟩
    rw [Finset.mem_coe, fiberEdges_def, Finset.mem_image] at he'_fib
    obtain ⟨e'', he''_flt, rfl⟩ := he'_fib
    have hg_eq : g.1 e'' = j := (Finset.mem_filter.mp he''_flt).2
    have ht_eq : t.1 j = π e'' := by
      have h1 := congrArg (fun x ↦ (iso x).1) hg_eq
      simpa [t, g] using h1.symm
    exact ht_eq ▸ hπ e''
  rw [superpositionGraphLaw_def, measureReal_def,
    Measure.map_apply (measurable_superpositionGraph n m) (Set.toFinite _).measurableSet,
    ← measureReal_def]
  have hmono : (Measure.pi ν).real
      (superpositionGraph (n := n) (m := m) ⁻¹' {G | isConnectedComponentOf (initFinset n k) G}) ≤
      (Measure.pi ν).real
        (⋃ T : {T : SimpleGraph (Fin k) // T.IsTree},
          ⋃ r ∈ Finset.Icc 1 (k - 1),
            ⋃ t : {t : Fin r → Fin m // StrictMono t},
              ⋃ g : {g : (E_T T) → Fin r // Function.Surjective g}, A T r t g) :=
    measureReal_mono hpre (measure_ne_top _ _)
  have hub1 : (Measure.pi ν).real
        (⋃ T : {T : SimpleGraph (Fin k) // T.IsTree},
          ⋃ r ∈ Finset.Icc 1 (k - 1),
            ⋃ t : {t : Fin r → Fin m // StrictMono t},
              ⋃ g : {g : (E_T T) → Fin r // Function.Surjective g}, A T r t g) ≤
      ∑ T : {T : SimpleGraph (Fin k) // T.IsTree},
        ∑ r ∈ Finset.Icc 1 (k - 1),
          ∑ t : {t : Fin r → Fin m // StrictMono t},
            ∑ g : {g : (E_T T) → Fin r // Function.Surjective g},
              (Measure.pi ν).real (A T r t g) := by
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    exact measureReal_iUnion_fintype_le _
  refine hmono.trans (hub1.trans_eq ?_)
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  have hprod := measure_pi_real_prod_compl ν t.2.injective
    (fun j : Fin r ↦ {H : SimpleGraph (Fin n) |
      SimpleGraph.fromEdgeSet (fiberEdges (liftInitTree hkn T.1) g.1 j : Set (Sym2 (Fin n))) ≤ H})
    (fun _ : Fin m ↦ {H : SimpleGraph (Fin n) | hasNoCutEdges (initFinset n k) H})
  have hfact : ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ∀ j : Fin r, t.1 j ≠ i),
        (ν i).real {H | hasNoCutEdges (initFinset n k) H} =
      (Measure.pi ν).real
        {G | hasNoCutEdgesOn (initFinset n k) (Finset.univ.filter fun i ↦ ∀ j, t.1 j ≠ i) G} :=
    (measure_pi_real_hasNoCutEdgesOn (initFinset n k)
      (Finset.univ.filter fun i : Fin m ↦ ∀ j : Fin r, t.1 j ≠ i) μ).symm
  rw [← hfact]
  exact hprod

end UnionBound

/-! ### 3. `Equiv.Perm (Fin r)` symmetrization and `S_T` upper bound -/

section SymmetrizationAndST

private lemma strictMono_eq_of_image_eq {r m : ℕ} {t₁ t₂ : Fin r → Fin m}
    (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (him : Finset.univ.image t₁ = Finset.univ.image t₂) : t₁ = t₂ := by
  have hval : ∀ j : ℕ, ∀ hj : j < r, t₁ ⟨j, hj⟩ = t₂ ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hmem₂ : t₁ ⟨j, hj⟩ ∈ Finset.univ.image t₂ := by
        rw [← him]
        exact Finset.mem_image_of_mem t₁ (Finset.mem_univ _)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem₂
      have hjk : j ≤ k.1 := by
        by_contra hlt
        have hklt : k.1 < j := Nat.lt_of_not_le hlt
        have hkeq : t₁ k = t₂ k := ih k.1 hklt k.2
        have hlt₁ : t₁ k < t₁ ⟨j, hj⟩ := ht₁ (Fin.mk_lt_mk.mpr hklt)
        rw [hkeq, hk] at hlt₁
        exact lt_irrefl _ hlt₁
      have h1 : t₂ ⟨j, hj⟩ ≤ t₁ ⟨j, hj⟩ := by
        rw [← hk]
        exact ht₂.monotone (Fin.mk_le_mk.mpr hjk)
      have hmem₁ : t₂ ⟨j, hj⟩ ∈ Finset.univ.image t₁ := by
        rw [him]
        exact Finset.mem_image_of_mem t₂ (Finset.mem_univ _)
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmem₁
      have hjl : j ≤ l.1 := by
        by_contra hlt
        have hllt : l.1 < j := Nat.lt_of_not_le hlt
        have hleq : t₁ l = t₂ l := ih l.1 hllt l.2
        have hlt₂ : t₂ l < t₂ ⟨j, hj⟩ := ht₂ (Fin.mk_lt_mk.mpr hllt)
        rw [← hleq, hl] at hlt₂
        exact lt_irrefl _ hlt₂
      have h2 : t₁ ⟨j, hj⟩ ≤ t₂ ⟨j, hj⟩ := by
        rw [← hl]
        exact ht₁.monotone (Fin.mk_le_mk.mpr hjl)
      exact le_antisymm h2 h1
  funext ⟨j, hj⟩
  exact hval j hj

/-- `Equiv.Perm (Fin r)` symmetrization inequality for strictly increasing layer tuples and
surjective edge colorings:
`(r !) * ∑_{t : StrictMono} ∑_{g : Surjective} ∏ j, a (t j) (fiberEdges T g j) ≤
  ∑_{g : Surjective} ∏ j, ∑ i, a i (fiberEdges T g j)`. -/
theorem sum_strictMono_surjective_prod_le {n m r : ℕ} [DecidableEq (Fin n)]
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (a : Fin m → Finset (Sym2 (Fin n)) → ℝ) (ha : ∀ i E, 0 ≤ a i E) :
    (r ! : ℝ) *
        ∑ t : {t : Fin r → Fin m // StrictMono t},
          ∑ g : {g : T.edgeFinset → Fin r // Function.Surjective g},
            ∏ j : Fin r, a (t.1 j) (fiberEdges T g.1 j) ≤
      ∑ g : {g : T.edgeFinset → Fin r // Function.Surjective g},
        ∏ j : Fin r, ∑ i : Fin m, a i (fiberEdges T g.1 j) := by
  classical
  let LHS : ℝ :=
    ∑ t : {t : Fin r → Fin m // StrictMono t},
      ∑ g : {g : T.edgeFinset → Fin r // Function.Surjective g},
        ∏ j : Fin r, a (t.1 j) (fiberEdges T g.1 j)
  let RHS : ℝ :=
    ∑ g : {g : T.edgeFinset → Fin r // Function.Surjective g},
      ∑ t : Fin r → Fin m, ∏ j : Fin r, a (t j) (fiberEdges T g.1 j)
  have hRHS_eq : RHS =
      ∑ g : {g : T.edgeFinset → Fin r // Function.Surjective g},
        ∏ j : Fin r, ∑ i : Fin m, a i (fiberEdges T g.1 j) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact (Fintype.prod_sum fun j i ↦ a i (fiberEdges T g.1 j)).symm
  rw [← hRHS_eq]
  let f : Equiv.Perm (Fin r) × {t : Fin r → Fin m // StrictMono t} ×
      {g : T.edgeFinset → Fin r // Function.Surjective g} →
      {g : T.edgeFinset → Fin r // Function.Surjective g} × (Fin r → Fin m) :=
    fun ⟨perm, t, g⟩ ↦
      (⟨fun e ↦ perm.symm (g.1 e), perm.symm.surjective.comp g.2⟩, fun j ↦ t.1 (perm j))
  have hf_inj : Function.Injective f := by
    rintro ⟨perm₁, t₁, g₁⟩ ⟨perm₂, t₂, g₂⟩ heq
    have hg_eq : (fun e ↦ perm₁.symm (g₁.1 e)) = (fun e ↦ perm₂.symm (g₂.1 e)) :=
      congrArg (fun x ↦ x.1.1) heq
    have ht_eq : (fun j ↦ t₁.1 (perm₁ j)) = (fun j ↦ t₂.1 (perm₂ j)) :=
      congrArg Prod.snd heq
    have him₁ : Finset.univ.image (fun j ↦ t₁.1 (perm₁ j)) = Finset.univ.image t₁.1 := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨perm₁ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨perm₁.symm j, by simpa using hj⟩⟩
    have him₂ : Finset.univ.image (fun j ↦ t₂.1 (perm₂ j)) = Finset.univ.image t₂.1 := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨perm₂ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨perm₂.symm j, by simpa using hj⟩⟩
    have ht_im : Finset.univ.image t₁.1 = Finset.univ.image t₂.1 := by
      rw [← him₁, ← him₂, ht_eq]
    have ht₁₂ : t₁ = t₂ := Subtype.ext (strictMono_eq_of_image_eq t₁.2 t₂.2 ht_im)
    subst ht₁₂
    have hperm₁₂ : perm₁ = perm₂ := Equiv.ext fun j ↦ t₁.2.injective (congrFun ht_eq j)
    subst hperm₁₂
    have hg₁₂ : g₁ = g₂ := Subtype.ext (funext fun e ↦ perm₁.symm.injective (congrFun hg_eq e))
    subst hg₁₂
    rfl
  have hterm : ∀ x : Equiv.Perm (Fin r) × {t : Fin r → Fin m // StrictMono t} ×
      {g : T.edgeFinset → Fin r // Function.Surjective g},
      ∏ j : Fin r, a ((f x).2 j) (fiberEdges T (f x).1.1 j) =
        ∏ j : Fin r, a (x.2.1.1 j) (fiberEdges T x.2.2.1 j) := by
    rintro ⟨perm, t, g⟩
    dsimp only [f]
    have hrew : ∀ j : Fin r,
        a (t.1 (perm j)) (fiberEdges T (fun e ↦ perm.symm (g.1 e)) j) =
          a (t.1 (perm j)) (fiberEdges T g.1 (perm j)) := fun j ↦ by
      rw [fiberEdges_comp_perm T perm g.1 j]
    rw [Finset.prod_congr rfl fun j _ ↦ hrew j]
    exact Fintype.prod_equiv perm _ _ fun _ ↦ rfl
  have hsum_eq : (r ! : ℝ) * LHS =
      ∑ x : Equiv.Perm (Fin r) × {t : Fin r → Fin m // StrictMono t} ×
        {g : T.edgeFinset → Fin r // Function.Surjective g},
        ∏ j : Fin r, a ((f x).2 j) (fiberEdges T (f x).1.1 j) := by
    calc (r ! : ℝ) * LHS
        = ∑ _perm : Equiv.Perm (Fin r), LHS := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
      _ = ∑ x : Equiv.Perm (Fin r) × {t : Fin r → Fin m // StrictMono t} ×
            {g : T.edgeFinset → Fin r // Function.Surjective g},
            ∏ j : Fin r, a (x.2.1.1 j) (fiberEdges T x.2.2.1 j) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Fintype.sum_prod_type]
      _ = ∑ x, ∏ j : Fin r, a ((f x).2 j) (fiberEdges T (f x).1.1 j) := by
          refine Finset.sum_congr rfl fun x _ ↦ (hterm x).symm
  rw [hsum_eq]
  calc ∑ x : Equiv.Perm (Fin r) × {t : Fin r → Fin m // StrictMono t} ×
          {g : T.edgeFinset → Fin r // Function.Surjective g},
          ∏ j : Fin r, a ((f x).2 j) (fiberEdges T (f x).1.1 j)
      = ∑ y ∈ (Finset.univ : Finset _).image f,
          ∏ j : Fin r, a (y.2 j) (fiberEdges T y.1.1 j) := by
          symm
          exact Finset.sum_image fun x₁ _ x₂ _ h ↦ hf_inj h
    _ ≤ ∑ y : {g : T.edgeFinset → Fin r // Function.Surjective g} × (Fin r → Fin m),
          ∏ j : Fin r, a (y.2 j) (fiberEdges T y.1.1 j) :=
        Finset.sum_le_univ_sum_of_nonneg fun y ↦ Finset.prod_nonneg fun j _ ↦ ha _ _
    _ = RHS := Fintype.sum_prod_type _

/-- Average-weighted edge-inclusion moment bound for any nonempty edge subset `E` of an acyclic
graph `T` (`E.card + 1 ≤ n`):
`∑ i, (randomCommunityLaw n (μ i)).real {fromEdgeSet E ≤ H} ≤
  m * (log 2 + M) / (n * φ n * log (n + 1))`. -/
theorem sum_randomCommunityLaw_fromEdgeSet_le_of_weighted_log
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i {p | n < p.1} = 0)
    {psi : ℕ → ℝ} {M : ℝ} (hpsi1 : psi 1 = 1) (hpsi_ge : ∀ j, 1 ≤ psi j)
    (hquot : ∀ ⦃j l : ℕ⦄, 1 ≤ j → j ≤ l →
      (j : ℝ) / (psi j * Real.log ((j : ℝ) + 1)) ≤
        (l : ℝ) / (psi l * Real.log ((l : ℝ) + 1)))
    (hint : Integrable (fun p ↦ sizeDegLogWeight p * psi p.1) (communityAvgMeasure μ))
    (hbd : ∫ p, sizeDegLogWeight p * psi p.1 ∂(communityAvgMeasure μ) ≤ M)
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsAcyclic)
    {E : Finset (Sym2 (Fin n))} (hET : E ⊆ T.edgeFinset) (hne : E.Nonempty)
    (hEn : E.card + 1 ≤ n) :
    ∑ i : Fin m, (randomCommunityLaw n (μ i)).real
        {H | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ H} ≤
      ((m : ℝ) * (Real.log 2 + M)) / ((n : ℝ) * psi n * Real.log ((n : ℝ) + 1)) := by
  have ha1 : 1 ≤ E.card := Finset.one_le_card.mpr hne
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have havg_supp : (communityAvgMeasure μ) {p | n < p.1} = 0 :=
    communityAvgMeasure_supp μ hsupp
  have _ : IsProbabilityMeasure (communityAvgMeasure μ) :=
    isProbabilityMeasure_communityAvgMeasure (by omega : m ≠ 0) μ
  have hmom := integral_size_pow_mul_density_pow_le (μ := communityAvgMeasure μ)
    hn ha1 hpsi1 hpsi_ge hquot hint hbd havg_supp
  have hint_pow : ∀ i : Fin m,
      Integrable (fun p : ℕ × unitInterval ↦
        ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card) (μ i) := by
    intro i
    have hcont : Continuous (fun p : ℕ × unitInterval ↦
        ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card) :=
      (((continuous_of_discreteTopology.comp continuous_fst).div_const (n : ℝ)).pow _).mul
        ((continuous_subtype_val.comp continuous_snd).pow _)
    have hae : ∀ᵐ p ∂(μ i), p.1 ≤ n := by
      rw [ae_iff]
      simpa only [not_le] using hsupp i
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with p hp
    have hpn : (p.1 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hp)
    have hnn : 0 ≤ ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card :=
      mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hnpos.le) _) (pow_nonneg p.2.2.1 _)
    rw [Real.norm_of_nonneg hnn]
    exact (mul_le_mul (pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) hnpos.le) hpn)
      (pow_le_one₀ p.2.2.1 p.2.2.2) (pow_nonneg p.2.2.1 _) zero_le_one).trans_eq (mul_one _)
  have hint_df : ∀ i : Fin m,
      Integrable (fun p : ℕ × unitInterval ↦
        ((p.1.descFactorial (E.card + 1) : ℝ) / (n.descFactorial (E.card + 1) : ℝ)) *
          (p.2 : ℝ) ^ E.card) (μ i) := by
    intro i
    have hcont : Continuous (fun p : ℕ × unitInterval ↦
        ((p.1.descFactorial (E.card + 1) : ℝ) / (n.descFactorial (E.card + 1) : ℝ)) *
          (p.2 : ℝ) ^ E.card) :=
      (((continuous_of_discreteTopology (f := fun x : ℕ ↦
          (x.descFactorial (E.card + 1) : ℝ) /
            (n.descFactorial (E.card + 1) : ℝ))).comp continuous_fst)).mul
        ((continuous_subtype_val.comp continuous_snd).pow _)
    refine (hint_pow i).mono' hcont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂(μ i), p.1 ≤ n := by
      rw [ae_iff]
      simpa only [not_le] using hsupp i
    filter_upwards [hae] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg p.2.2.1 _))]
    exact mul_le_mul_of_nonneg_right (descFactorial_div_descFactorial_le_pow_div_pow hp)
      (pow_nonneg p.2.2.1 _)
  have hsingle : ∀ i : Fin m,
      (randomCommunityLaw n (μ i)).real
          {H | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ H} ≤
        ∫ p, ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(μ i) := by
    intro i
    refine (randomCommunityLaw_real_fromEdgeSet_le_of_isAcyclic (μ i) (hsupp i) hT hET hne
      hEn).trans ?_
    refine integral_mono_ae (hint_df i) (hint_pow i) ?_
    have hae : ∀ᵐ p ∂(μ i), p.1 ≤ n := by
      rw [ae_iff]
      simpa only [not_le] using hsupp i
    filter_upwards [hae] with p hp
    exact mul_le_mul_of_nonneg_right (descFactorial_div_descFactorial_le_pow_div_pow hp)
      (pow_nonneg p.2.2.1 _)
  have hsum_eq : ∑ i : Fin m,
        ∫ p, ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(μ i) =
      ((m : ℝ) / (n : ℝ) ^ (E.card + 1)) *
        ∫ p, (p.1 : ℝ) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(communityAvgMeasure μ) := by
    have havg := integral_communityAvgMeasure μ hint_pow
    have h1 : ∑ i : Fin m, ∫ p, ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(μ i) =
      (m : ℝ) * ∫ p,
        ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(communityAvgMeasure μ) := by
      rw [havg, ← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul]
    have h2 :
        ∫ p, ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(communityAvgMeasure μ) =
        ((n : ℝ) ^ (E.card + 1))⁻¹ *
          ∫ p, (p.1 : ℝ) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(communityAvgMeasure μ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [div_pow]
      ring
    rw [h1, h2, ← mul_assoc, div_eq_mul_inv]
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hpsin_pos : 0 < psi n := by linarith [hpsi_ge n]
  calc ∑ i : Fin m, (randomCommunityLaw n (μ i)).real
          {H | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ H}
      ≤ ∑ i : Fin m,
          ∫ p, ((p.1 : ℝ) / (n : ℝ)) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(μ i) :=
        Finset.sum_le_sum fun i _ ↦ hsingle i
    _ = ((m : ℝ) / (n : ℝ) ^ (E.card + 1)) *
          ∫ p, (p.1 : ℝ) ^ (E.card + 1) * (p.2 : ℝ) ^ E.card ∂(communityAvgMeasure μ) := hsum_eq
    _ ≤ ((m : ℝ) / (n : ℝ) ^ (E.card + 1)) *
          (((n : ℝ) ^ E.card / (psi n * Real.log ((n : ℝ) + 1))) * (Real.log 2 + M)) := by
        gcongr
    _ = ((m : ℝ) * (Real.log 2 + M)) / ((n : ℝ) * psi n * Real.log ((n : ℝ) + 1)) := by
        rw [pow_succ']
        field_simp [hnpos.ne', hpsin_pos.ne', hlogn_pos.ne']

/-- Unified `S_0` component-probability upper bound for `initFinset n k` (`2 ≤ k ≤ n`):
`(superpositionGraphLaw n m μ).real {G | isConnectedComponentOf (initFinset n k) G} ≤
  C_cut * k ^ (k - 2) * ∑ r ∈ Icc 1 (k - 1),
    (r ^ (k - 1) / r!) * (m (log 2 + M) / (n φ n log(n+1)))^r`. -/
theorem superpositionGraphLaw_real_isConnectedComponentOf_initFinset_le_of_bound
    {n m k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i {p | n < p.1} = 0)
    {psi : ℕ → ℝ} {M : ℝ} (hpsi1 : psi 1 = 1) (hpsi_ge : ∀ j, 1 ≤ psi j)
    (hquot : ∀ ⦃j l : ℕ⦄, 1 ≤ j → j ≤ l →
      (j : ℝ) / (psi j * Real.log ((j : ℝ) + 1)) ≤
        (l : ℝ) / (psi l * Real.log ((l : ℝ) + 1)))
    (hint : Integrable (fun p ↦ sizeDegLogWeight p * psi p.1) (communityAvgMeasure μ))
    (hbd : ∫ p, sizeDegLogWeight p * psi p.1 ∂(communityAvgMeasure μ) ≤ M)
    {C_cut : ℝ} (hC_cut : 0 ≤ C_cut)
    (hcut : ∀ (r : ℕ) (t : Fin r → Fin m),
      1 ≤ r → r ≤ k - 1 → Function.Injective t →
      (Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).real
        {G | hasNoCutEdgesOn (initFinset n k)
          (Finset.univ.filter fun i ↦ ∀ j, t j ≠ i) G} ≤ C_cut) :
    (superpositionGraphLaw n m μ).real {G | isConnectedComponentOf (initFinset n k) G} ≤
      C_cut * (k : ℝ) ^ (k - 2) *
        ∑ r ∈ Finset.Icc 1 (k - 1),
          ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) *
            (((m : ℝ) * (Real.log 2 + M)) / ((n : ℝ) * psi n * Real.log ((n : ℝ) + 1))) ^ r := by
  classical
  have hn1 : 1 ≤ n := by omega
  let a : Fin m → Finset (Sym2 (Fin n)) → ℝ := fun i E ↦
    (randomCommunityLaw n (μ i)).real
      {H | SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))) ≤ H}
  have ha_nn : ∀ i E, 0 ≤ a i E := fun _ _ ↦ measureReal_nonneg
  let Z : ℝ := ((m : ℝ) * (Real.log 2 + M)) / ((n : ℝ) * psi n * Real.log ((n : ℝ) + 1))
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ ∫ p, sizeDegLogWeight p * psi p.1 ∂(communityAvgMeasure μ) :=
      integral_nonneg fun p ↦ mul_nonneg (sizeDegLogWeight_nonneg p) (by linarith [hpsi_ge p.1])
    exact h0.trans hbd
  have hZ_nn : 0 ≤ Z := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hpsin : 0 ≤ psi n := by linarith [hpsi_ge n]
    have hlogn1 : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
    positivity
  have hbase := superpositionGraphLaw_real_isConnectedComponentOf_initFinset_le hk2 hkn μ
  have htree_step : ∀ T : {T : SimpleGraph (Fin k) // T.IsTree},
      ∑ r ∈ Finset.Icc 1 (k - 1),
        ∑ t : {t : Fin r → Fin m // StrictMono t},
          ∑ g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
            (∏ j : Fin r, a (t.1 j) (fiberEdges (liftInitTree hkn T.1) g.1 j)) *
            (Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).real
              {G | hasNoCutEdgesOn (initFinset n k)
                (Finset.univ.filter fun i ↦ ∀ j, t.1 j ≠ i) G} ≤
      C_cut * ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) * Z ^ r := by
    intro T
    have hTacyc : (liftInitTree hkn T.1).IsAcyclic := liftInitTree_isAcyclic hkn T.2.isAcyclic
    have hEcard : (liftInitTree hkn T.1).edgeFinset.card = k - 1 :=
      card_edgeFinset_liftInitTree hkn T.2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
    have hcut_step :
        ∑ t : {t : Fin r → Fin m // StrictMono t},
          ∑ g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
            (∏ j : Fin r, a (t.1 j) (fiberEdges (liftInitTree hkn T.1) g.1 j)) *
            (Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).real
              {G | hasNoCutEdgesOn (initFinset n k)
                (Finset.univ.filter fun i ↦ ∀ j, t.1 j ≠ i) G} ≤
        C_cut * ∑ t : {t : Fin r → Fin m // StrictMono t},
          ∑ g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
            ∏ j : Fin r, a (t.1 j) (fiberEdges (liftInitTree hkn T.1) g.1 j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [mul_comm C_cut _]
      exact mul_le_mul_of_nonneg_left (hcut r t.1 hr1 hrk t.2.injective)
        (Finset.prod_nonneg fun j _ ↦ ha_nn _ _)
    have hsymm := sum_strictMono_surjective_prod_le (r := r) (liftInitTree hkn T.1) a ha_nn
    have hr_fac_pos : (0 : ℝ) < (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hsum_Z :
        ∑ g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
          ∏ j : Fin r, ∑ i : Fin m, a i (fiberEdges (liftInitTree hkn T.1) g.1 j) ≤
        (r : ℝ) ^ (k - 1) * Z ^ r := by
      have hterm :
          ∀ g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
            ∏ j : Fin r, ∑ i : Fin m, a i (fiberEdges (liftInitTree hkn T.1) g.1 j) ≤ Z ^ r := by
        intro g
        calc ∏ j : Fin r, ∑ i : Fin m, a i (fiberEdges (liftInitTree hkn T.1) g.1 j)
            ≤ ∏ _j : Fin r, Z := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ha_nn _ _)
                fun j _ ↦ ?_
              have hsub := fiberEdges_subset (liftInitTree hkn T.1) g.1 j
              have hne := fiberEdges_nonempty (liftInitTree hkn T.1) g.2 j
              have hEn : (fiberEdges (liftInitTree hkn T.1) g.1 j).card + 1 ≤ n := by
                have hle := Finset.card_le_card hsub
                omega
              exact sum_randomCommunityLaw_fromEdgeSet_le_of_weighted_log hn1 hm μ hsupp
                hpsi1 hpsi_ge hquot hint hbd hTacyc hsub hne hEn
          _ = Z ^ r := by simp
      have hcnt :
          (Finset.univ : Finset
            {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g}).card ≤
          r ^ (k - 1) := by
        have hbij :
            (Finset.univ : Finset
              {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g}).card =
            (Finset.univ.filter fun g : (liftInitTree hkn T.1).edgeFinset → Fin r ↦
              Function.Surjective g).card := by
          rw [Finset.card_univ, Fintype.card_subtype]
        have hrhs : Fintype.card (liftInitTree hkn T.1).edgeFinset =
            (liftInitTree hkn T.1).edgeFinset.card := Fintype.card_coe _
        rw [hbij, ← hEcard, ← hrhs]
        exact card_surjective_fun_le_pow r
      calc ∑ g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
              ∏ j : Fin r, ∑ i : Fin m, a i (fiberEdges (liftInitTree hkn T.1) g.1 j)
          ≤ ∑ _g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
              Z ^ r := Finset.sum_le_sum fun g _ ↦ hterm g
        _ = ((Finset.univ : Finset
              {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g}).card : ℝ) *
              Z ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) ^ (k - 1) * Z ^ r := by
            gcongr
            exact_mod_cast hcnt
    have hdiv :
        ∑ t : {t : Fin r → Fin m // StrictMono t},
          ∑ g : {g : (liftInitTree hkn T.1).edgeFinset → Fin r // Function.Surjective g},
            ∏ j : Fin r, a (t.1 j) (fiberEdges (liftInitTree hkn T.1) g.1 j) ≤
        ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) * Z ^ r := by
      have h1 := (le_div_iff₀' hr_fac_pos).mpr (hsymm.trans hsum_Z)
      refine h1.trans_eq ?_
      ring
    exact hcut_step.trans (mul_le_mul_of_nonneg_left hdiv hC_cut)
  have h_ne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hcayley :
      (Finset.univ : Finset {T : SimpleGraph (Fin k) // T.IsTree}).card = k ^ (k - 2) := by
    rw [Finset.card_univ]
    simpa [Fintype.card_fin] using SimpleGraph.fintypeCard_isTree (Fin k)
  calc (superpositionGraphLaw n m μ).real {G | isConnectedComponentOf (initFinset n k) G}
      ≤ ∑ T : {T : SimpleGraph (Fin k) // T.IsTree},
          C_cut * ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) * Z ^ r :=
        hbase.trans (Finset.sum_le_sum fun T _ ↦ htree_step T)
    _ = (k : ℝ) ^ (k - 2) *
          (C_cut * ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) * Z ^ r) := by
        rw [Finset.sum_const, hcayley, nsmul_eq_mul, Nat.cast_pow]
    _ = C_cut * (k : ℝ) ^ (k - 2) *
          ∑ r ∈ Finset.Icc 1 (k - 1), ((r : ℝ) ^ (k - 1) / (r ! : ℝ)) * Z ^ r := by ring

end SymmetrizationAndST

end Papers.arxiv_2311_09317

end
