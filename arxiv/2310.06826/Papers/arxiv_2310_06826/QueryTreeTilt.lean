module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs

import Papers.arxiv_2310_06826.CriticalEdges
import Papers.arxiv_2310_06826.EntropyAndDensity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card

/-!
# Adaptive Query-Tree Exponential Tilting and Fixed-Tuple Bounds (`arXiv:2310.06826`)

Adaptive good-tuple encoding, decision-tree exponential-tilting martingale conservation, and
fixed-tuple probability upper bounds under standard Lean axioms for Endre Csóka and András
Pongrácz, *Finding cliques and dense subgraphs using edge queries*
(`ECs_AP_cliques.tex`, `arXiv:2310.06826`, DOI:
`10.1016/j.disc.2026.115226`).

## Main declarations

- `Papers.arxiv_2310_06826.pairVerts`, `Papers.arxiv_2310_06826.liftPair`,
  `Papers.arxiv_2310_06826.liftPair_mem_queriedPairs`,
  `Papers.arxiv_2310_06826.firstQueryIdx`, `Papers.arxiv_2310_06826.firstQueryRound`,
  `Papers.arxiv_2310_06826.firstQueryIdx_lt_totalQueries`,
  `Papers.arxiv_2310_06826.firstQueryRound_lt`:
  unordered pair endpoint sets, lifted subgraph pairs, and first-query trace indexing.
- `Papers.arxiv_2310_06826.stepQueryVerts`,
  `Papers.arxiv_2310_06826.treeTiltWeight`,
  `Papers.arxiv_2310_06826.treeMarkedPairs`,
  `Papers.arxiv_2310_06826.sum_treeTiltWeight_eq_pow`,
  `Papers.arxiv_2310_06826.treeMarkedPairs_eq_nonCritical`:
  adaptive decision-tree exponential tilt weight, exact finite-cube conservation over
  `SimpleGraph (Fin n)`, and exact identification of marked edges with non-critical pairs.
- `Papers.arxiv_2310_06826.IsGoodTupleFor`,
  `Papers.arxiv_2310_06826.erdosRenyiHalf_real_goodTuple_clique_le`,
  `Papers.arxiv_2310_06826.erdosRenyiHalf_real_goodTuple_dense_le`:
  good-tuple event and fixed-tuple Markov / exponential-tilting probability upper bounds.

## Source correspondence

- Section 3, Proposition `\label{prop:ineqcl}`, lines 767–819:
  `treeTiltWeight`, `treeMarkedPairs`, `sum_treeTiltWeight_eq_pow`,
  `treeMarkedPairs_eq_nonCritical`, `IsGoodTupleFor`,
  `erdosRenyiHalf_real_goodTuple_clique_le`.
- Section 4, Proposition `\label{prop:ineqde}`, lines 862–916:
  `erdosRenyiHalf_real_goodTuple_dense_le`.
-/

public section

namespace Papers.arxiv_2310_06826

open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### Pair Vertices, Lifted Pairs, and Trace Indexing -/

/-- The two-element vertex set of an unordered distinct pair `e : VertexPair n`. -/
def pairVerts {n : ℕ} (e : VertexPair n) : Finset (Fin n) :=
  Sym2.lift ⟨fun a b ↦ ({a, b} : Finset (Fin n)), fun a b ↦ Finset.pair_comm a b⟩
    (e : Sym2 (Fin n))

@[simp]
theorem mem_pairVerts_iff {n : ℕ} (e : VertexPair n) (v : Fin n) :
    v ∈ pairVerts e ↔ v ∈ (e : Sym2 (Fin n)) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b => simp [pairVerts, Sym2.mem_iff]

/-- Lifts a vertex pair on `Fin N` into `Fin n` along an equivalence `Fin N ≃ T`. -/
def liftPair {N n : ℕ} {T : Finset (Fin n)} (eT : Fin N ≃ ↥(T : Set (Fin n)))
    (e : VertexPair N) : VertexPair n :=
  ⟨Sym2.map (fun x ↦ (eT x : Fin n)) (e : Sym2 (Fin N)), by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hs ⊢
    exact fun heq ↦ hs (eT.injective (Subtype.ext heq))⟩

@[simp]
theorem coe_liftPair {N n : ℕ} {T : Finset (Fin n)} (eT : Fin N ≃ ↥(T : Set (Fin n)))
    (e : VertexPair N) :
    (liftPair eT e : Sym2 (Fin n)) = Sym2.map (fun x ↦ (eT x : Fin n)) (e : Sym2 (Fin N)) := by
  rfl

theorem liftPair_injective {N n : ℕ} {T : Finset (Fin n)}
    (eT : Fin N ≃ ↥(T : Set (Fin n))) : Function.Injective (liftPair eT) := by
  rintro ⟨s₁, _⟩ ⟨s₂, _⟩ h
  exact Subtype.ext <|
    Sym2.map.injective (Subtype.val_injective.comp eT.injective) (congrArg Subtype.val h)

theorem mem_coe_liftPair_iff {N n : ℕ} {T : Finset (Fin n)} (eT : Fin N ≃ ↥(T : Set (Fin n)))
    (e : VertexPair N) (x : Fin N) :
    (eT x : Fin n) ∈ (liftPair eT e : Sym2 (Fin n)) ↔ x ∈ (e : Sym2 (Fin N)) := by
  rw [coe_liftPair, Sym2.mem_map]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ (eT.injective (Subtype.ext heq)) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

theorem pairVerts_liftPair_subset {N n : ℕ} {T : Finset (Fin n)}
    (eT : Fin N ≃ ↥(T : Set (Fin n))) (e : VertexPair N) :
    pairVerts (liftPair eT e) ⊆ T := by
  intro v hv
  rw [mem_pairVerts_iff, coe_liftPair, Sym2.mem_map] at hv
  rcases hv with ⟨x, _, rfl⟩
  exact (eT x).2

/-- When `alg` uncovers `T` on `G`, every lifted vertex pair `liftPair eT e₀` belongs to
`alg.queriedPairs G`. -/
theorem liftPair_mem_queriedPairs {n r N : ℕ} {alg : RoundQueryAlg n r}
    {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} (eT : Fin N ≃ ↥(T : Set (Fin n)))
    (hunc : alg.Uncovers G T) (e₀ : VertexPair N) :
    liftPair eT e₀ ∈ alg.queriedPairs G := by
  rcases e₀ with ⟨s₀, hs₀⟩
  induction s₀ using Sym2.ind with | _ u v =>
  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs₀
  have heuv : (eT u : Fin n) ≠ (eT v : Fin n) :=
    fun heq ↦ huv (eT.injective (Subtype.ext heq))
  rw [RoundQueryAlg.uncovers_iff] at hunc
  convert hunc (eT u : Fin n) (eT u).2 (eT v : Fin n) (eT v).2 heuv using 1
  apply Subtype.ext; simp [coe_liftPair, coe_mkVertexPair]

/-- Index of the first occurrence of pair `e` in `alg.trace G`. -/
noncomputable def firstQueryIdx {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) (e : VertexPair n) : ℕ :=
  ((alg.trace G).map Prod.fst).idxOf e

theorem firstQueryIdx_def {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) (e : VertexPair n) :
    firstQueryIdx alg G e = ((alg.trace G).map Prod.fst).idxOf e := by rfl

/-- Zero-indexed round number of the first occurrence of `e` in `alg.trace G`. -/
noncomputable def firstQueryRound {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) (e : VertexPair n) : ℕ :=
  (((alg.trace G)[firstQueryIdx alg G e]?).map fun p ↦ p.2.val).getD 0

theorem firstQueryRound_def {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) (e : VertexPair n) :
    firstQueryRound alg G e =
      (((alg.trace G)[firstQueryIdx alg G e]?).map fun p ↦ p.2.val).getD 0 := by rfl

/-- Total number of queries executed by `alg` on `G` equals `(alg.trace G).length`. -/
theorem totalQueries_eq_trace_length {n : ℕ} :
    {r : ℕ} → (alg : RoundQueryAlg n r) → (G : SimpleGraph (Fin n)) →
      alg.totalQueries G = (alg.trace G).length
  | 0, .done _, _ => by simp
  | _ + 1, .step queries next, G => by
      rw [RoundQueryAlg.totalQueries_step, RoundQueryAlg.trace_step, List.length_append,
        List.length_map, List.length_map, totalQueries_eq_trace_length]

theorem firstQueryIdx_lt_totalQueries {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) {e : VertexPair n} (he : e ∈ alg.queriedPairs G) :
    firstQueryIdx alg G e < alg.totalQueries G := by
  rw [RoundQueryAlg.mem_queriedPairs] at he
  rcases he with ⟨t, ht⟩
  have hmem : e ∈ (alg.trace G).map Prod.fst := List.mem_map.mpr ⟨(e, t), ht, rfl⟩
  rw [firstQueryIdx_def, totalQueries_eq_trace_length]
  simpa [List.length_map] using List.idxOf_lt_length_iff.mpr hmem

theorem firstQueryRound_lt {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) {e : VertexPair n} (he : e ∈ alg.queriedPairs G) :
    firstQueryRound alg G e < r := by
  have hlt := firstQueryIdx_lt_totalQueries alg G he
  rw [totalQueries_eq_trace_length] at hlt
  rw [firstQueryRound_def, List.getElem?_eq_getElem hlt]
  exact ((alg.trace G)[firstQueryIdx alg G e]'hlt).2.isLt

/-! ### Adaptive Query-Tree Tilt Weight and Finite-Cube Conservation -/

/-- Endpoints of the encoded matching steps in `s` that fall within the current batch
`[offset, offset + queries.length)`. -/
def stepQueryVerts {n M : ℕ} (s : Fin M → ℕ) (queries : List (VertexPair n))
    (offset : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin M)).biUnion fun j ↦
    if h : offset ≤ s j ∧ s j < offset + queries.length then
      pairVerts (queries[s j - offset]'(by omega))
    else ∅

theorem mem_stepQueryVerts_iff {n M : ℕ} (s : Fin M → ℕ) (queries : List (VertexPair n))
    (offset : ℕ) (v : Fin n) :
    v ∈ stepQueryVerts s queries offset ↔
      ∃ j : Fin M, ∃ h : offset ≤ s j ∧ s j < offset + queries.length,
        v ∈ pairVerts (queries[s j - offset]'(by omega)) := by
  simp only [stepQueryVerts, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with h
    · exact ⟨j, h, hj⟩
    · simp at hj
  · rintro ⟨j, h, hj⟩
    exact ⟨j, by simp [h, hj]⟩

/-- Recursive exponential-tilting martingale weight along the decision tree of `alg`. -/
noncomputable def treeTiltWeight {n M : ℕ} (q : ℝ) (s : Fin M → ℕ) :
    {r : ℕ} → RoundQueryAlg n r → Finset (VertexPair n) → Finset (Fin n) → ℕ →
      SimpleGraph (Fin n) → ℝ
  | 0, .done _, _, _, _, _ => 1
  | _ + 1, .step queries next, seen, V_curr, offset, G =>
      let fresh := queries.toFinset \ seen
      let V_next := V_curr ∪ stepQueryVerts s queries offset
      let marked := fresh.filter fun e ↦ pairVerts e ⊆ V_next
      (∏ e ∈ marked, if queryEdge G e then 2 * q else 2 * (1 - q)) *
        treeTiltWeight q s (next fun i ↦ queryEdge G (queries.get i))
          (seen ∪ fresh) V_next (offset + queries.length) G

@[simp]
theorem treeTiltWeight_done {n M : ℕ} (q : ℝ) (s : Fin M → ℕ) (out : Finset (Fin n))
    (seen : Finset (VertexPair n)) (V_curr : Finset (Fin n)) (offset : ℕ)
    (G : SimpleGraph (Fin n)) :
    treeTiltWeight q s (.done out) seen V_curr offset G = 1 := by rfl

theorem treeTiltWeight_step {n M r : ℕ} (q : ℝ) (s : Fin M → ℕ)
    (queries : List (VertexPair n)) (next : (Fin queries.length → Bool) → RoundQueryAlg n r)
    (seen : Finset (VertexPair n)) (V_curr : Finset (Fin n)) (offset : ℕ)
    (G : SimpleGraph (Fin n)) :
    treeTiltWeight q s (.step queries next) seen V_curr offset G =
      (∏ e ∈ (queries.toFinset \ seen).filter
            (fun e ↦ pairVerts e ⊆ V_curr ∪ stepQueryVerts s queries offset),
          if queryEdge G e then 2 * q else 2 * (1 - q)) *
        treeTiltWeight q s (next fun i ↦ queryEdge G (queries.get i))
          (seen ∪ (queries.toFinset \ seen))
          (V_curr ∪ stepQueryVerts s queries offset) (offset + queries.length) G := by rfl

/-- Total finset of marked vertex pairs collected along the execution of `alg` on `G`. -/
noncomputable def treeMarkedPairs {n M : ℕ} (s : Fin M → ℕ) :
    {r : ℕ} → RoundQueryAlg n r → Finset (VertexPair n) → Finset (Fin n) → ℕ →
      SimpleGraph (Fin n) → Finset (VertexPair n)
  | 0, .done _, _, _, _, _ => ∅
  | _ + 1, .step queries next, seen, V_curr, offset, G =>
      let fresh := queries.toFinset \ seen
      let V_next := V_curr ∪ stepQueryVerts s queries offset
      let marked := fresh.filter fun e ↦ pairVerts e ⊆ V_next
      marked ∪ treeMarkedPairs s (next fun i ↦ queryEdge G (queries.get i))
        (seen ∪ fresh) V_next (offset + queries.length) G

@[simp]
theorem treeMarkedPairs_done {n M : ℕ} (s : Fin M → ℕ) (out : Finset (Fin n))
    (seen : Finset (VertexPair n)) (V_curr : Finset (Fin n)) (offset : ℕ)
    (G : SimpleGraph (Fin n)) :
    treeMarkedPairs s (.done out) seen V_curr offset G = ∅ := by rfl

theorem treeMarkedPairs_step {n M r : ℕ} (s : Fin M → ℕ)
    (queries : List (VertexPair n)) (next : (Fin queries.length → Bool) → RoundQueryAlg n r)
    (seen : Finset (VertexPair n)) (V_curr : Finset (Fin n)) (offset : ℕ)
    (G : SimpleGraph (Fin n)) :
    treeMarkedPairs s (.step queries next) seen V_curr offset G =
      (queries.toFinset \ seen).filter
          (fun e ↦ pairVerts e ⊆ V_curr ∪ stepQueryVerts s queries offset) ∪
        treeMarkedPairs s (next fun i ↦ queryEdge G (queries.get i))
          (seen ∪ (queries.toFinset \ seen))
          (V_curr ∪ stepQueryVerts s queries offset) (offset + queries.length) G := by rfl

private theorem disjoint_treeMarkedPairs_seen {n M : ℕ} (s : Fin M → ℕ) :
    {r : ℕ} → (alg : RoundQueryAlg n r) → (seen : Finset (VertexPair n)) →
      (V_curr : Finset (Fin n)) → (offset : ℕ) → (G : SimpleGraph (Fin n)) →
      Disjoint (treeMarkedPairs s alg seen V_curr offset G) seen
  | 0, .done _, _, _, _, _ => by simp
  | _ + 1, .step queries next, seen, V_curr, offset, G => by
      rw [treeMarkedPairs_step]
      refine Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_left (Finset.filter_subset _ _) Finset.sdiff_disjoint,
          Disjoint.mono_right Finset.subset_union_left (disjoint_treeMarkedPairs_seen s
            (next fun i ↦ queryEdge G (queries.get i))
            (seen ∪ (queries.toFinset \ seen))
            (V_curr ∪ stepQueryVerts s queries offset) (offset + queries.length) G)⟩

theorem treeTiltWeight_eq_prod_treeMarkedPairs {n M : ℕ} (q : ℝ) (s : Fin M → ℕ) :
    {r : ℕ} → (alg : RoundQueryAlg n r) → (seen : Finset (VertexPair n)) →
      (V_curr : Finset (Fin n)) → (offset : ℕ) → (G : SimpleGraph (Fin n)) →
      treeTiltWeight q s alg seen V_curr offset G =
        ∏ e ∈ treeMarkedPairs s alg seen V_curr offset G,
          if queryEdge G e then 2 * q else 2 * (1 - q)
  | 0, .done _, _, _, _, _ => by simp
  | _ + 1, .step queries next, seen, V_curr, offset, G => by
      rw [treeTiltWeight_step, treeMarkedPairs_step, Finset.prod_union]
      · rw [treeTiltWeight_eq_prod_treeMarkedPairs]
      · exact Disjoint.mono_left
          ((Finset.filter_subset _ _).trans Finset.subset_union_right)
          (disjoint_treeMarkedPairs_seen s (next fun i ↦ queryEdge G (queries.get i))
            (seen ∪ (queries.toFinset \ seen))
            (V_curr ∪ stepQueryVerts s queries offset) (offset + queries.length) G).symm

theorem treeTiltWeight_nonneg {n M : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : Fin M → ℕ) {r : ℕ} (alg : RoundQueryAlg n r) (seen : Finset (VertexPair n))
    (V_curr : Finset (Fin n)) (offset : ℕ) (G : SimpleGraph (Fin n)) :
    0 ≤ treeTiltWeight q s alg seen V_curr offset G := by
  rw [treeTiltWeight_eq_prod_treeMarkedPairs]
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs <;> linarith

private noncomputable def simpleGraphEquivFun (n : ℕ) :
    SimpleGraph (Fin n) ≃ (VertexPair n → Bool) where
  toFun G e := queryEdge G e
  invFun f :=
    { Adj := fun u v ↦ if h : u ≠ v then f (mkVertexPair u v h) = true else False
      symm := ⟨fun u v h ↦ by
        by_cases huv : u = v
        · subst huv; simp at h
        · have hvu : v ≠ u := Ne.symm huv
          simpa [huv, hvu, mkVertexPair_symm v u hvu] using h⟩
      loopless := ⟨fun u h ↦ by simp at h⟩ }
  left_inv G := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl]
    · simp [huv, queryEdge_eq_true_iff]
  right_inv f := by
    funext ⟨s, hs⟩
    induction s using Sym2.ind with | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hs
    have hmk : mkVertexPair u v huv = ⟨s(u, v), hs⟩ := Subtype.ext (coe_mkVertexPair u v huv)
    cases hf : f ⟨s(u, v), hs⟩ <;> simp [huv, hmk, hf]

private theorem sum_treeTiltWeight_filter_eq {n M : ℕ} (q : ℝ) (s : Fin M → ℕ) :
    {r : ℕ} → (alg : RoundQueryAlg n r) → (seen : Finset (VertexPair n)) →
      (V_curr : Finset (Fin n)) → (offset : ℕ) → (σ : VertexPair n → Bool) →
      ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
          (fun G ↦ ∀ e ∈ seen, queryEdge G e = σ e),
        treeTiltWeight q s alg seen V_curr offset G = (2 : ℝ) ^ seenᶜ.card
  | 0, .done _, seen, _, _, σ => by
      classical
      simp only [treeTiltWeight_done, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hdom : (Finset.univ : Finset (↥(seenᶜ : Finset (VertexPair n)) → Bool)).card =
          2 ^ seenᶜ.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      have hcard : ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
            fun G ↦ ∀ e ∈ seen, queryEdge G e = σ e).card = 2 ^ seenᶜ.card := by
        rw [← hdom]
        refine Finset.card_bij (fun G _ e ↦ queryEdge G e.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun G₁ h₁ G₂ h₂ heq ↦ (simpleGraphEquivFun n).injective <| funext fun e ↦
            if he : e ∈ seen then ((Finset.mem_filter.mp h₁).2 e he).trans
              ((Finset.mem_filter.mp h₂).2 e he).symm
            else congrFun heq ⟨e, Finset.mem_compl.mpr he⟩) fun τ _ ↦ ?_
        let f : VertexPair n → Bool :=
          fun e ↦ if h : e ∈ seen then σ e else τ ⟨e, Finset.mem_compl.mpr h⟩
        have hq : ∀ x, queryEdge ((simpleGraphEquivFun n).symm f) x = f x :=
          fun x ↦ congrFun ((simpleGraphEquivFun n).right_inv f) x
        exact ⟨(simpleGraphEquivFun n).symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun e he ↦ by simp [hq e, f, he]⟩,
          funext fun e ↦ by simp [hq e.1, f, Finset.mem_compl.mp e.2]⟩
      exact_mod_cast hcard
  | _ + 1, .step queries next, seen, V_curr, offset, σ => by
      classical
      let fresh := queries.toFinset \ seen
      let V_next := V_curr ∪ stepQueryVerts s queries offset
      let marked := fresh.filter fun e ↦ pairVerts e ⊆ V_next
      let F : Finset (SimpleGraph (Fin n)) :=
        Finset.univ.filter fun G ↦ ∀ e ∈ seen, queryEdge G e = σ e
      let σ' : (↥fresh → Bool) → VertexPair n → Bool :=
        fun τ e ↦ if h : e ∈ fresh then τ ⟨e, h⟩ else σ e
      let F' : (↥fresh → Bool) → Finset (SimpleGraph (Fin n)) :=
        fun τ ↦ Finset.univ.filter fun G ↦ ∀ e ∈ seen ∪ fresh, queryEdge G e = σ' τ e
      have hfib : ∀ τ : ↥fresh → Bool,
          F.filter (fun G ↦ (fun e : ↥fresh ↦ queryEdge G e.1) = τ) = F' τ := by
        intro τ; ext G
        simp only [F, F', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        refine ⟨fun ⟨hs, ht⟩ e he ↦ ?_, fun ha ↦ ⟨fun e he ↦ ?_, funext fun e ↦ ?_⟩⟩
        · rcases he with he | he
          · have hnf : e ∉ fresh := fun h ↦ (Finset.mem_sdiff.mp h).2 he
            rw [hs e he]; simp [σ', hnf]
          · simp [σ', he, congrFun ht ⟨e, he⟩]
        · have hnf : e ∉ fresh := fun h ↦ (Finset.mem_sdiff.mp h).2 he
          simpa [σ', hnf] using ha e (.inl he)
        · simpa [σ', e.2] using ha e.1 (.inr e.2)
      rw [← Finset.sum_fiberwise (s := F) (g := fun G (e : ↥fresh) ↦ queryEdge G e.1)]
      have hsum_τ : ∑ τ : ↥fresh → Bool, ∑ G ∈ F.filter
            (fun G ↦ (fun e : ↥fresh ↦ queryEdge G e.1) = τ),
            treeTiltWeight q s (.step queries next) seen V_curr offset G =
          ∑ τ : ↥fresh → Bool, (∏ e ∈ marked, if σ' τ e then 2 * q else 2 * (1 - q)) *
            (2 : ℝ) ^ (seen ∪ fresh)ᶜ.card := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [hfib τ]
        have hterm : ∀ G ∈ F' τ,
            treeTiltWeight q s (.step queries next) seen V_curr offset G =
              (∏ e ∈ marked, if σ' τ e then 2 * q else 2 * (1 - q)) *
                treeTiltWeight q s (next fun i ↦ σ' τ (queries.get i))
                  (seen ∪ fresh) V_next (offset + queries.length) G := by
          intro G hG; have hG' := (Finset.mem_filter.mp hG).2; rw [treeTiltWeight_step]
          have hprod : (∏ e ∈ marked, if queryEdge G e then 2 * q else 2 * (1 - q)) =
              ∏ e ∈ marked, if σ' τ e then 2 * q else 2 * (1 - q) :=
            Finset.prod_congr rfl fun e he ↦ by
              rw [hG' e (Finset.mem_union_right _ (Finset.mem_filter.mp he).1)]
          have harg : (fun i : Fin queries.length ↦ queryEdge G (queries.get i)) =
              fun i ↦ σ' τ (queries.get i) := funext fun i ↦ hG' _ <| by
            rw [Finset.union_sdiff_self_eq_union]
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.get_mem _ _))
          change (∏ e ∈ marked, _) * _ = _; rw [hprod, harg]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        exact congrArg _ (sum_treeTiltWeight_filter_eq q s
          (next fun i ↦ σ' τ (queries.get i)) (seen ∪ fresh) V_next
          (offset + queries.length) (σ' τ))
      rw [hsum_τ, ← Finset.sum_mul]
      let g : ↥fresh → Bool → ℝ := fun e b ↦
        if e.1 ∈ marked then (if b then 2 * q else 2 * (1 - q)) else 1
      have hprod_eq : ∀ τ : ↥fresh → Bool,
          (∏ e ∈ marked, if σ' τ e then 2 * q else 2 * (1 - q)) = ∏ e : ↥fresh, g e (τ e) := by
        intro τ
        have h1 : (∏ e : ↥fresh, g e (τ e)) = ∏ e ∈ fresh,
            if e ∈ marked then (if σ' τ e then 2 * q else 2 * (1 - q)) else 1 := by
          rw [← Finset.prod_coe_sort fresh]
          exact Finset.prod_congr rfl fun e _ ↦ by simp [g, σ', e.2]
        rw [h1, Finset.prod_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      rw [Finset.sum_congr rfl fun τ _ ↦ hprod_eq τ, ← Fintype.prod_sum g]
      have hinner : ∀ e : ↥fresh, (∑ b : Bool, g e b) = 2 := fun e ↦ by
        rw [Fintype.sum_bool]; by_cases he : e.1 ∈ marked <;> simp [g, he] <;> ring
      simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hsub : fresh ⊆ seenᶜ := fun e he ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp he).2
      rw [← pow_add, show (seen ∪ fresh)ᶜ = seenᶜ \ fresh by ext e; simp, add_comm,
        Finset.card_sdiff_add_card_eq_card hsub]

/-- Exact finite-cube conservation identity for `treeTiltWeight` over `SimpleGraph (Fin n)`. -/
theorem sum_treeTiltWeight_eq_pow {n M : ℕ} (q : ℝ) (s : Fin M → ℕ)
    {r : ℕ} (alg : RoundQueryAlg n r) (V₀ : Finset (Fin n)) :
    ∑ G : SimpleGraph (Fin n), treeTiltWeight q s alg ∅ V₀ 0 G = (2 : ℝ) ^ (n.choose 2) := by
  have h := sum_treeTiltWeight_filter_eq q s alg ∅ V₀ 0 (fun _ ↦ false)
  have hF : (Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun G ↦ ∀ e ∈ (∅ : Finset (VertexPair n)), queryEdge G e = false) = Finset.univ := by
    ext G; simp
  have hc : (∅ : Finset (VertexPair n))ᶜ.card = n.choose 2 := by
    rw [Finset.compl_empty, Finset.card_univ, card_vertexPair]
  rwa [hF, hc] at h

/-! ### Characterization of Marked Edges on Uncovered Subgraphs -/

private noncomputable def traceFrom {n : ℕ} (d : ℕ) :
    {r : ℕ} → RoundQueryAlg n r → SimpleGraph (Fin n) → List (VertexPair n × ℕ)
  | 0, .done _, _ => []
  | _ + 1, .step queries next, G =>
      (queries.map fun e ↦ (e, d)) ++
        traceFrom (d + 1) (next fun i ↦ queryEdge G (queries.get i)) G

private theorem map_trace_eq_traceFrom {n : ℕ} (d : ℕ) :
    {r : ℕ} → (alg : RoundQueryAlg n r) → (G : SimpleGraph (Fin n)) →
      (alg.trace G).map (fun p ↦ (p.1, d + p.2.val)) = traceFrom d alg G
  | 0, .done _, _ => by simp [traceFrom]
  | _ + 1, .step queries next, G => by
      simp only [RoundQueryAlg.trace_step, List.map_append, List.map_map, Function.comp_def,
        Fin.val_zero, add_zero, Fin.val_succ, traceFrom]
      congr 1
      rw [← map_trace_eq_traceFrom (d + 1) (next fun i ↦ queryEdge G (queries.get i)) G]
      exact List.map_congr_left fun p _ ↦ by ext <;> [rfl; omega]

private theorem ge_of_mem_traceFrom {n : ℕ} :
    {r : ℕ} → (d : ℕ) → (alg : RoundQueryAlg n r) → (G : SimpleGraph (Fin n)) →
      ∀ p ∈ traceFrom d alg G, d ≤ p.2
  | 0, d, .done _, _, p, hp => by simp [traceFrom] at hp
  | _ + 1, d, .step queries next, G, p, hp => by
      simp only [traceFrom, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩ | hp
      · exact le_rfl
      · exact Nat.le_of_succ_le (ge_of_mem_traceFrom (d + 1) _ G p hp)

private theorem treeMarkedPairs_eq_of_prefix {n M : ℕ}
    (s : Fin M → ℕ) (V₀ : Finset (Fin n)) (G : SimpleGraph (Fin n))
    (fullTrace : List (VertexPair n × ℕ)) (e_m : Fin M → VertexPair n)
    (he_m : ∀ j, e_m j ∈ (fullTrace.map Prod.fst).toFinset ∧
      s j = (fullTrace.map Prod.fst).idxOf (e_m j))
    (lam : VertexPair n → ℕ)
    (hlam_def : ∀ e ∈ (fullTrace.map Prod.fst).toFinset,
      ∀ k, k = (fullTrace.map Prod.fst).idxOf e →
        ∃ hk : k < fullTrace.length, fullTrace[k].1 = e ∧ fullTrace[k].2 = lam e) :
    {r : ℕ} → (d : ℕ) → (alg : RoundQueryAlg n r) →
      (prefixTrace : List (VertexPair n × ℕ)) → (seen : Finset (VertexPair n)) →
      (V_curr : Finset (Fin n)) → (offset : ℕ) →
      fullTrace = prefixTrace ++ traceFrom d alg G → prefixTrace.length = offset →
      seen = (prefixTrace.map Prod.fst).toFinset → (∀ p ∈ prefixTrace, p.2 < d) →
      V_curr = V₀ ∪ (Finset.univ : Finset (Fin M)).biUnion
        (fun j ↦ if lam (e_m j) < d then pairVerts (e_m j) else ∅) →
      treeMarkedPairs s alg seen V_curr offset G =
        (fullTrace.map Prod.fst).toFinset.filter fun e ↦
          d ≤ lam e ∧ pairVerts e ⊆ V₀ ∪ (Finset.univ : Finset (Fin M)).biUnion
            (fun j ↦ if lam (e_m j) ≤ lam e then pairVerts (e_m j) else ∅)
  | 0, d, .done out, prefixTrace, _, _, _, hfull, _, _, hlt, _ => by
      rw [treeMarkedPairs_done]; symm; rw [Finset.filter_eq_empty_iff]
      intro e he ⟨_, _⟩
      rcases hlam_def e he ((fullTrace.map Prod.fst).idxOf e) rfl with ⟨hk, _, _⟩
      have hsome := congrArg (fun L ↦ L[(fullTrace.map Prod.fst).idxOf e]?) hfull
      rw [List.getElem?_eq_getElem hk, traceFrom, List.append_nil] at hsome
      rcases List.getElem?_eq_some_iff.mp hsome.symm with ⟨_, heq⟩
      have := hlt _ (heq ▸ List.getElem_mem _); omega
  | _ + 1, d, .step queries next, prefixTrace, seen, V_curr, offset,
      hfull, hlen, hseen, hlt, hV => by
      let tail := traceFrom (d + 1) (next fun i ↦ queryEdge G (queries.get i)) G
      have hfull_eq : fullTrace = prefixTrace ++ (queries.map (·, d)) ++ tail := by
        simpa [tail, traceFrom, List.append_assoc] using hfull
      have hlen1 : (prefixTrace ++ queries.map (·, d)).length = offset + queries.length := by
        simp [hlen]
      have hidx_trich : ∀ e ∈ (fullTrace.map Prod.fst).toFinset,
          let k := (fullTrace.map Prod.fst).idxOf e
          (k < offset → lam e < d) ∧
          (offset ≤ k ∧ k < offset + queries.length →
            lam e = d ∧ queries[k - offset]? = some e) ∧
          (offset + queries.length ≤ k → d < lam e) := by
        intro e he; dsimp only
        rcases hlam_def e he ((fullTrace.map Prod.fst).idxOf e) rfl with ⟨hk, h1, h2⟩
        set k := (fullTrace.map Prod.fst).idxOf e
        refine ⟨fun hk1 ↦ ?_, fun ⟨hk1, hk2⟩ ↦ ?_, fun hk1 ↦ ?_⟩
        · have hs := congrArg (fun L ↦ L[k]?) hfull
          rw [List.getElem?_eq_getElem hk, List.getElem?_append_left (hlen.symm ▸ hk1)] at hs
          rcases List.getElem?_eq_some_iff.mp hs.symm with ⟨_, heq⟩
          rw [← h2, ← heq]; exact hlt _ (List.getElem_mem _)
        · have hs := congrArg (fun L ↦ L[k]?) hfull_eq
          rw [List.getElem?_eq_getElem hk, List.getElem?_append_left (by omega),
            List.getElem?_append_right (by omega), hlen] at hs
          have hk_lt : k - offset < queries.length := by omega
          rw [List.getElem?_eq_getElem (by simpa using hk_lt), List.getElem_map] at hs
          have hpair := Option.some.inj hs.symm
          refine ⟨h2.symm.trans (congrArg Prod.snd hpair.symm), ?_⟩
          rw [List.getElem?_eq_getElem hk_lt, Option.some.injEq]
          exact (congrArg Prod.fst hpair).trans h1
        · have hs := congrArg (fun L ↦ L[k]?) hfull_eq
          rw [List.getElem?_eq_getElem hk, List.getElem?_append_right (by omega), hlen1] at hs
          rcases List.getElem?_eq_some_iff.mp hs.symm with ⟨_, heq⟩
          rw [← h2, ← heq]; exact ge_of_mem_traceFrom (d + 1) _ G _ (List.getElem_mem _)
      have hmaps : ∀ e, (fullTrace.map Prod.fst).idxOf e < offset ↔ e ∈ seen := fun e ↦ by
        rw [hseen, List.mem_toFinset, hfull, List.map_append, List.idxOf_append]
        split_ifs with hmem
        · exact ⟨fun _ ↦ hmem, fun _ ↦
            (List.idxOf_lt_length_iff.mpr hmem).trans_eq (by simp [hlen])⟩
        · rw [List.length_map, hlen]
          exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hmem⟩
      have hlam_eq_d : ∀ e : VertexPair n,
          (e ∈ (fullTrace.map Prod.fst).toFinset ∧ lam e = d) ↔ e ∈ queries.toFinset \ seen := by
        intro e; constructor
        · rintro ⟨he, hd⟩
          have htri := hidx_trich e he
          have hnotlt : ¬ (fullTrace.map Prod.fst).idxOf e < offset := fun h ↦ by
            have := htri.1 h; omega
          have hnotge : ¬ offset + queries.length ≤ (fullTrace.map Prod.fst).idxOf e := fun h ↦ by
            have := htri.2.2 h; omega
          rcases List.getElem?_eq_some_iff.mp (htri.2.1 ⟨by omega, by omega⟩).2 with ⟨hkq, hqeq⟩
          exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hqeq ▸ List.getElem_mem hkq),
            fun hs ↦ hnotlt ((hmaps _).mpr hs)⟩
        · intro he
          rcases Finset.mem_sdiff.mp he with ⟨hq, hns⟩
          have hqmem := List.mem_toFinset.mp hq
          have hf : fullTrace.map Prod.fst =
              prefixTrace.map Prod.fst ++ (queries ++ tail.map Prod.fst) := by
            rw [hfull_eq, List.map_append, List.map_append, List.map_map]
            simp [Function.comp_def]
          have hnotpre : e ∉ prefixTrace.map Prod.fst := by rwa [hseen, List.mem_toFinset] at hns
          have hefull : e ∈ (fullTrace.map Prod.fst).toFinset := by
            rw [List.mem_toFinset, hf]
            exact List.mem_append_right _ (List.mem_append_left _ hqmem)
          have hidx_eq : (fullTrace.map Prod.fst).idxOf e = queries.idxOf e + offset := by
            rw [hf, List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h hnotpre,
              List.idxOf_append, ite_eq_left_iff.mpr fun h ↦ absurd hqmem h,
              List.length_map, hlen]
          have hq_lt : queries.idxOf e < queries.length := List.idxOf_lt_length_iff.mpr hqmem
          exact ⟨hefull, ((hidx_trich e hefull).2.1 ⟨by omega, by omega⟩).1⟩
      have hV_next : V_curr ∪ stepQueryVerts s queries offset =
          V₀ ∪ (Finset.univ : Finset (Fin M)).biUnion
            (fun j ↦ if lam (e_m j) < d + 1 then pairVerts (e_m j) else ∅) := by
        rw [hV, Finset.union_assoc]; congr 1; ext v
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          mem_stepQueryVerts_iff]
        constructor
        · rintro (⟨j, hj⟩ | ⟨j, hband, hj⟩)
          · split_ifs at hj with h1
            · exact ⟨j, by simp [show lam (e_m j) < d + 1 by omega, hj]⟩
            · simp at hj
          · have htri := hidx_trich (e_m j) (he_m j).1
            rw [← (he_m j).2] at htri
            have ⟨_, hj2⟩ := htri.2.1 hband
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj2
            exact ⟨j, by simp [show lam (e_m j) < d + 1 by omega, hj2 ▸ hj]⟩
        · rintro ⟨j, hj⟩
          split_ifs at hj with h1
          · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hltj | heqj
            · exact .inl ⟨j, by simp [hltj, hj]⟩
            · have htri := hidx_trich (e_m j) (he_m j).1
              rw [← (he_m j).2] at htri
              have hnot1 : ¬ s j < offset := fun h ↦ by have := htri.1 h; omega
              have hnot2 : ¬ offset + queries.length ≤ s j := fun h ↦ by
                have := htri.2.2 h; omega
              have hband : offset ≤ s j ∧ s j < offset + queries.length := ⟨by omega, by omega⟩
              have hj2 := (htri.2.1 hband).2
              rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj2
              exact .inr ⟨j, hband, hj2.symm ▸ hj⟩
          · simp at hj
      rw [treeMarkedPairs_step, hV_next]
      let prefixTrace' := prefixTrace ++ queries.map (·, d)
      have hseen' : seen ∪ (queries.toFinset \ seen) = (prefixTrace'.map Prod.fst).toFinset := by
        rw [Finset.union_sdiff_self_eq_union, hseen]; ext e; simp [prefixTrace']
      have hlt' : ∀ p ∈ prefixTrace', p.2 < d + 1 := fun p hp ↦ by
        simp only [prefixTrace', List.mem_append, List.mem_map] at hp
        rcases hp with hp | ⟨_, _, rfl⟩
        · exact Nat.lt_succ_of_lt (hlt p hp)
        · exact Nat.lt_succ_self d
      rw [treeMarkedPairs_eq_of_prefix s V₀ G fullTrace e_m he_m lam hlam_def (d + 1)
        (next fun i ↦ queryEdge G (queries.get i)) prefixTrace'
        (seen ∪ (queries.toFinset \ seen)) _ (offset + queries.length) hfull_eq hlen1 hseen' hlt'
        rfl]
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨heq, hsub⟩ | ⟨he, hd1, hsub⟩)
        · obtain ⟨he, rfl⟩ := (hlam_eq_d e).mpr heq; exact ⟨he, le_rfl, by simpa using hsub⟩
        · exact ⟨he, Nat.le_of_succ_le hd1, hsub⟩
      · rintro ⟨he, hd, hsub⟩
        rcases eq_or_lt_of_le hd with rfl | hlt_d
        · exact .inl ⟨(hlam_eq_d e).mp ⟨he, rfl⟩, by simpa using hsub⟩
        · exact .inr ⟨he, hlt_d, hsub⟩

/-- When `alg` uncovers `T` on `G`, `s` records the first occurrence indices of the matching `μ`
(lifted via `eT`), and `V₀` is the complement `T \ μ.verts`, `treeMarkedPairs` equals the lifted
non-critical edges of `(lam_G, μ)`. -/
theorem treeMarkedPairs_eq_nonCritical {n r N M : ℕ} {alg : RoundQueryAlg n r}
    {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} (eT : Fin N ≃ ↥(T : Set (Fin n)))
    (hunc : alg.Uncovers G T) {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    (m : Fin M ≃ {e : VertexPair N | (e : Sym2 (Fin N)) ∈ μ.edgeSet})
    (s : Fin M → ℕ)
    (hs : ∀ j, s j = firstQueryIdx alg G (liftPair eT (m j).1))
    (V₀ : Finset (Fin n))
    (hV₀ : ∀ v : Fin n, v ∈ V₀ ↔ ∃ hv : v ∈ T, eT.symm ⟨v, hv⟩ ∉ μ.verts) :
    (treeMarkedPairs s alg ∅ V₀ 0 G : Set (VertexPair n)) =
      liftPair eT '' {e₀ : VertexPair N |
        ¬ IsCriticalEdge (fun x ↦ firstQueryRound alg G (liftPair eT x)) μ e₀} := by
  classical
  let fullTrace := traceFrom 0 alg G
  let lam_n : VertexPair n → ℕ := firstQueryRound alg G
  have hmap_tr : (alg.trace G).map (fun p ↦ (p.1, p.2.val)) = fullTrace := by
    simpa [fullTrace] using map_trace_eq_traceFrom 0 alg G
  have hmap_fst : fullTrace.map Prod.fst = (alg.trace G).map Prod.fst := by
    rw [← hmap_tr, List.map_map]; rfl
  have hfullPairs : ∀ e, e ∈ (fullTrace.map Prod.fst).toFinset ↔ e ∈ alg.queriedPairs G := by
    intro e; rw [RoundQueryAlg.mem_queriedPairs, List.mem_toFinset, hmap_fst, List.mem_map]
    exact ⟨fun ⟨p, hp, he⟩ ↦ ⟨p.2, he ▸ hp⟩, fun ⟨t, ht⟩ ↦ ⟨(e, t), ht, rfl⟩⟩
  have hunc_lift : ∀ e₀ : VertexPair N, liftPair eT e₀ ∈ (fullTrace.map Prod.fst).toFinset :=
    fun e₀ ↦ (hfullPairs _).mpr (liftPair_mem_queriedPairs eT hunc e₀)
  have hlam_def : ∀ e ∈ (fullTrace.map Prod.fst).toFinset,
      ∀ k, k = (fullTrace.map Prod.fst).idxOf e →
        ∃ hk : k < fullTrace.length, fullTrace[k].1 = e ∧ fullTrace[k].2 = lam_n e := by
    intro e he k hk; rw [hmap_fst] at hk
    have hk' : k < (alg.trace G).length := by
      rw [hk, ← firstQueryIdx_def, ← totalQueries_eq_trace_length]
      exact firstQueryIdx_lt_totalQueries alg G ((hfullPairs e).mp he)
    have hlen : fullTrace.length = (alg.trace G).length := by rw [← hmap_tr, List.length_map]
    have hfull_k : fullTrace[k]'(hlen.symm ▸ hk') =
        (((alg.trace G)[k]'hk').1, ((alg.trace G)[k]'hk').2.val) := by
      simp only [← hmap_tr, List.getElem_map]
    refine ⟨hlen.symm ▸ hk', ?_, ?_⟩
    · have hget := List.getElem_idxOf (by rw [List.length_map, ← hk]; exact hk')
      simp only [← hk, List.getElem_map] at hget; rw [hfull_k, hget]
    · rw [hfull_k]
      simp [lam_n, firstQueryRound_def, firstQueryIdx_def, ← hk, List.getElem?_eq_getElem hk']
  have htree := treeMarkedPairs_eq_of_prefix s V₀ G fullTrace (fun j ↦ liftPair eT (m j).1)
    (fun j ↦ ⟨hunc_lift (m j).1, by rw [hs j, firstQueryIdx_def, hmap_fst]⟩)
    lam_n hlam_def 0 alg [] ∅ V₀ 0 (by simp [fullTrace]) rfl (by simp) (by simp) (by simp)
  ext e
  rw [Finset.mem_coe, htree, Set.mem_image]
  simp only [Finset.mem_filter, Nat.zero_le, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hsub⟩
    have heT : pairVerts e ⊆ T := hsub.trans (Finset.union_subset (fun v hv ↦ ((hV₀ v).mp hv).1)
      fun v hv ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨j, hj⟩
        split_ifs at hj
        · exact pairVerts_liftPair_subset eT (m j).1 hj
        · simp at hj)
    rcases e with ⟨s₀, hs₀⟩
    induction s₀ using Sym2.ind with | _ a b =>
    have ha : a ∈ T := heT ((mem_pairVerts_iff ⟨s(a, b), hs₀⟩ a).mpr (Sym2.mem_mk_left _ _))
    have hb : b ∈ T := heT ((mem_pairVerts_iff ⟨s(a, b), hs₀⟩ b).mpr (Sym2.mem_mk_right _ _))
    let u := eT.symm ⟨a, ha⟩; let v := eT.symm ⟨b, hb⟩
    have huv : u ≠ v := fun heq ↦
      (Sym2.mk_isDiag_iff.not.mp hs₀) (congrArg Subtype.val (eT.symm.injective heq))
    let e₀ := mkVertexPair u v huv
    have he_eq : liftPair eT e₀ = ⟨s(a, b), hs₀⟩ :=
      Subtype.ext (by simp [e₀, coe_liftPair, coe_mkVertexPair, u, v])
    refine ⟨e₀, ?_, he_eq⟩
    rw [isCriticalEdge_iff]
    rintro ⟨m', hm', ⟨x, hxe₀, hxm'⟩, hlt⟩
    have hmem_v : (eT x : Fin n) ∈ pairVerts ⟨s(a, b), hs₀⟩ := by
      rw [← he_eq, mem_pairVerts_iff, mem_coe_liftPair_iff]; exact hxe₀
    rcases Finset.mem_union.mp (hsub hmem_v) with hv₀ | hv_bi
    · obtain ⟨hvxT, hvxn⟩ := (hV₀ (eT x)).mp hv₀
      rw [show eT.symm ⟨(eT x : Fin n), hvxT⟩ = x by simp] at hvxn
      exact hvxn (μ.mem_verts_of_mem_edge hm' hxm')
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hv_bi
      rcases hv_bi with ⟨j, hj⟩
      split_ifs at hj with hle
      · rw [mem_pairVerts_iff, mem_coe_liftPair_iff] at hj
        have hxv := μ.mem_verts_of_mem_edge hm' hxm'
        have hm_eq := (eq_matchedPairEdge_of_mem hμ hxv hm' hxm').trans
          (eq_matchedPairEdge_of_mem hμ hxv (m j).2 hj).symm
        rw [← hm_eq, ← he_eq] at hle; exact absurd hlt (not_lt_of_ge hle)
      · simp at hj
  · rintro ⟨e₀, hnc, rfl⟩
    refine ⟨hunc_lift e₀, fun v hv ↦ ?_⟩
    rw [mem_pairVerts_iff, coe_liftPair, Sym2.mem_map] at hv
    rcases hv with ⟨x, hxe₀, rfl⟩
    by_cases hxV : x ∈ μ.verts
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      let m' := matchedPairEdge hμ hxV
      have hle' : lam_n (liftPair eT m') ≤ lam_n (liftPair eT e₀) := by
        by_contra hgt; push Not at hgt
        exact hnc ((isCriticalEdge_iff _ _ _).mpr
          ⟨m', matchedPairEdge_mem_edgeSet hμ hxV, ⟨x, hxe₀, by simp [m']⟩, hgt⟩)
      refine ⟨m.symm ⟨m', matchedPairEdge_mem_edgeSet hμ hxV⟩, Finset.mem_univ _, ?_⟩
      rw [congrArg Subtype.val (m.apply_symm_apply _), ite_eq_left_iff.mpr fun h ↦ absurd hle' h,
        mem_pairVerts_iff, mem_coe_liftPair_iff]
      simp [m']
    · exact Finset.mem_union_left _ ((hV₀ (eT x)).mpr ⟨(eT x).2, by simpa using hxV⟩)

theorem ncard_nonCritical_eq_choose_two_sub {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) :
    {e : VertexPair N | ¬ IsCriticalEdge lam μ e}.ncard =
      N.choose 2 - {e : VertexPair N | IsCriticalEdge lam μ e}.ncard := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (VertexPair N)))
    (p := IsCriticalEdge lam μ)
  simp only [Finset.card_univ, card_vertexPair] at h1
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  have hA : ({e : VertexPair N | IsCriticalEdge lam μ e}.toFinset) =
      Finset.univ.filter (IsCriticalEdge lam μ) := by ext e; simp
  have hB : ({e : VertexPair N | ¬ IsCriticalEdge lam μ e}.toFinset) =
      Finset.univ.filter (fun e ↦ ¬ IsCriticalEdge lam μ e) := by ext e; simp
  rw [hA, hB]; omega

/-! ### Good-Tuple Event and Fixed-Tuple Tilted Markov Bounds -/

/-- Good-tuple event parameterized by a subgraph predicate `P G T`, step indices `s`, and
remaining vertices `w`. -/
def IsGoodTupleFor {n r : ℕ} (P : SimpleGraph (Fin n) → Finset (Fin n) → Prop)
    (N M C_max : ℕ) (alg : RoundQueryAlg n r) (s : Fin M → ℕ) (w : Fin (N - 2 * M) → Fin n)
    (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (T : Finset (Fin n)) (eT : Fin N ≃ ↥(T : Set (Fin n)))
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph)
    (m : Fin M ≃ {e : VertexPair N | (e : Sym2 (Fin N)) ∈ μ.edgeSet}),
    alg.Uncovers G T ∧ P G T ∧ μ.IsMatching ∧ μ.edgeSet.ncard = M ∧
      (∀ v : Fin n, v ∈ Finset.univ.image w ↔ ∃ hv : v ∈ T, eT.symm ⟨v, hv⟩ ∉ μ.verts) ∧
      (∀ j : Fin M, s j = firstQueryIdx alg G (liftPair eT (m j).1)) ∧
      {e : VertexPair N |
        IsCriticalEdge (fun x ↦ firstQueryRound alg G (liftPair eT x)) μ e}.ncard ≤ C_max

theorem isGoodTupleFor_iff {n r : ℕ} (P : SimpleGraph (Fin n) → Finset (Fin n) → Prop)
    (N M C_max : ℕ) (alg : RoundQueryAlg n r) (s : Fin M → ℕ) (w : Fin (N - 2 * M) → Fin n)
    (G : SimpleGraph (Fin n)) :
    IsGoodTupleFor P N M C_max alg s w G ↔
      ∃ (T : Finset (Fin n)) (eT : Fin N ≃ ↥(T : Set (Fin n)))
        (μ : (⊤ : SimpleGraph (Fin N)).Subgraph)
        (m : Fin M ≃ {e : VertexPair N | (e : Sym2 (Fin N)) ∈ μ.edgeSet}),
        alg.Uncovers G T ∧ P G T ∧ μ.IsMatching ∧ μ.edgeSet.ncard = M ∧
          (∀ v : Fin n, v ∈ Finset.univ.image w ↔ ∃ hv : v ∈ T, eT.symm ⟨v, hv⟩ ∉ μ.verts) ∧
          (∀ j : Fin M, s j = firstQueryIdx alg G (liftPair eT (m j).1)) ∧
          {e : VertexPair N | IsCriticalEdge
            (fun x ↦ firstQueryRound alg G (liftPair eT x)) μ e}.ncard ≤ C_max := by
  rfl

private theorem card_treeMarkedPairs_eq {n r N M : ℕ} {alg : RoundQueryAlg n r}
    {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} (eT : Fin N ≃ ↥(T : Set (Fin n)))
    (hunc : alg.Uncovers G T) {μ : (⊤ : SimpleGraph (Fin N)).Subgraph} (hμ : μ.IsMatching)
    (m : Fin M ≃ {e : VertexPair N | (e : Sym2 (Fin N)) ∈ μ.edgeSet}) (s : Fin M → ℕ)
    (hs : ∀ j, s j = firstQueryIdx alg G (liftPair eT (m j).1)) (V₀ : Finset (Fin n))
    (hV₀ : ∀ v : Fin n, v ∈ V₀ ↔ ∃ hv : v ∈ T, eT.symm ⟨v, hv⟩ ∉ μ.verts) :
    (treeMarkedPairs s alg ∅ V₀ 0 G).card =
      N.choose 2 - {e : VertexPair N |
        IsCriticalEdge (fun x ↦ firstQueryRound alg G (liftPair eT x)) μ e}.ncard := by
  rw [← Set.ncard_coe_finset, treeMarkedPairs_eq_nonCritical eT hunc hμ m s hs V₀ hV₀,
    Set.ncard_image_of_injective _ (liftPair_injective eT)]
  exact ncard_nonCritical_eq_choose_two_sub _ μ

/-- Clique-case fixed-tuple exponential-tilting bound (`q = 1`). -/
theorem erdosRenyiHalf_real_goodTuple_clique_le {n r N M C_max : ℕ}
    (alg : RoundQueryAlg n r) (s : Fin M → ℕ) (w : Fin (N - 2 * M) → Fin n) :
    (erdosRenyiHalf n).real
        {G : SimpleGraph (Fin n) |
          IsGoodTupleFor (fun G T ↦ G.IsClique (T : Set (Fin n))) N M C_max alg s w G} ≤
      (2 : ℝ) ^ (-(((N.choose 2 : ℝ) - (C_max : ℝ)))) := by
  let V₀ := Finset.univ.image w
  let Z : SimpleGraph (Fin n) → ℝ := fun G ↦ treeTiltWeight 1 s alg ∅ V₀ 0 G
  let c : ℝ := (2 : ℝ) ^ ((N.choose 2 : ℝ) - (C_max : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hZ : ∀ G, 0 ≤ Z G := treeTiltWeight_nonneg zero_le_one le_rfl s alg ∅ V₀ 0
  have hE : ∀ G ∈ {G | IsGoodTupleFor
      (fun G T ↦ G.IsClique (T : Set (Fin n))) N M C_max alg s w G}, c ≤ Z G := by
    rintro G ⟨T, eT, μ, m, hunc, hcl, hμ, _, hV₀, hs, hcrit⟩
    have hmarked := treeMarkedPairs_eq_nonCritical eT hunc hμ m s hs V₀ hV₀
    have hcard_nc := card_treeMarkedPairs_eq eT hunc hμ m s hs V₀ hV₀
    have hcl_edge : ∀ e ∈ treeMarkedPairs s alg ∅ V₀ 0 G, queryEdge G e = true := fun e he ↦ by
      have he' : e ∈ (treeMarkedPairs s alg ∅ V₀ 0 G : Set (VertexPair n)) := he
      rw [hmarked, Set.mem_image] at he'
      rcases he' with ⟨⟨s₀, hs₀⟩, _, rfl⟩
      induction s₀ using Sym2.ind with | _ u v =>
      rw [queryEdge_eq_true_iff, coe_liftPair, Sym2.map_mk]
      exact hcl (eT u).2 (eT v).2 fun h ↦
        (Sym2.mk_isDiag_iff.not.mp hs₀) (eT.injective (Subtype.ext h))
    have hZ_eq : Z G = (2 : ℝ) ^ (treeMarkedPairs s alg ∅ V₀ 0 G).card := by
      dsimp only [Z]
      rw [treeTiltWeight_eq_prod_treeMarkedPairs]
      trans ∏ _ ∈ treeMarkedPairs s alg ∅ V₀ 0 G, (2 : ℝ)
      · exact Finset.prod_congr rfl fun e he ↦ by rw [hcl_edge e he]; norm_num
      · rw [Finset.prod_const]
    have hcle : {e : VertexPair N |
        IsCriticalEdge (fun x ↦ firstQueryRound alg G (liftPair eT x)) μ e}.ncard ≤
        N.choose 2 := by
      rw [← card_vertexPair N, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    have hle_exp :
        (N.choose 2 : ℝ) - (C_max : ℝ) ≤ ((treeMarkedPairs s alg ∅ V₀ 0 G).card : ℝ) := by
      rw [hcard_nc, Nat.cast_sub hcle]; linarith [show (_ : ℝ) ≤ C_max from Nat.cast_le.mpr hcrit]
    rw [hZ_eq, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
  have hmarkov := erdosRenyiHalf_real_le_div hZ hc hE
  rwa [sum_treeTiltWeight_eq_pow 1 s alg V₀, div_self (by positivity), one_div,
    ← Real.rpow_neg (by norm_num)] at hmarkov

private theorem nonEdges_image_le_floor {n N : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} (eT : Fin N ≃ ↥(T : Set (Fin n))) {η : ℝ} (hN : 2 ≤ N)
    (hdens : η ≤ inducedEdgeDensity G T) :
    ((Finset.univ.image (liftPair eT)).filter fun e ↦ queryEdge G e = false).card ≤
      ⌊(1 - η) * (N.choose 2 : ℝ)⌋₊ := by
  classical
  let E_T := Finset.univ.image (liftPair eT)
  let E_true := E_T.filter fun e ↦ queryEdge G e = true
  let E_false := E_T.filter fun e ↦ queryEdge G e = false
  have hET_card : E_T.card = N.choose 2 := by
    rw [Finset.card_image_of_injective _ (liftPair_injective eT), Finset.card_univ,
      card_vertexPair]
  have hEtrue_card : E_true.card = (G.induce (T : Set (Fin n))).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; symm
    refine Set.ncard_congr (fun s hs ↦ (⟨Sym2.map Subtype.val s, by
        induction s using Sym2.ind with | _ a b => simpa using G.ne_of_adj hs⟩ : VertexPair n))
      (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      (fun e he ↦ ?_)
    · induction s using Sym2.ind with | _ a b =>
      have hadj : G.Adj a.1 b.1 := hs
      have huv : eT.symm a ≠ eT.symm b :=
        fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val (eT.symm.injective h))
      have heq : liftPair eT (mkVertexPair (eT.symm a) (eT.symm b) huv) =
          ⟨Sym2.map Subtype.val s(a, b), by simpa using G.ne_of_adj hadj⟩ :=
        Subtype.ext (by simp [coe_liftPair, coe_mkVertexPair])
      refine Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨?_, by rw [queryEdge_eq_true_iff]; exact hadj⟩)
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rcases Finset.mem_filter.mp he with ⟨heT, hq⟩
      rcases Finset.mem_image.mp heT with ⟨⟨s₀, _⟩, _, rfl⟩
      induction s₀ using Sym2.ind with | _ u v =>
      exact ⟨s(eT u, eT v), (queryEdge_eq_true_iff G _).mp hq, rfl⟩
  have hsplit : E_false.card + E_true.card = E_T.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp_all)]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; cases queryEdge G e <;> simp
  have hTcard : T.card = N := by simpa using (Fintype.card_congr eT).symm
  rw [inducedEdgeDensity_apply, hTcard,
    le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hN))] at hdens
  refine Nat.le_floor ?_
  rw [show E_false.card = N.choose 2 - (G.induce (T : Set (Fin n))).edgeSet.ncard by omega,
    Nat.cast_sub (by omega)]
  linarith

/-- Dense-case fixed-tuple exponential-tilting bound (`q = 1 - L / D_min ∈ (1 / 2, 1)`). -/
theorem erdosRenyiHalf_real_goodTuple_dense_le {n r N M C_max : ℕ} {η : ℝ}
    (alg : RoundQueryAlg n r) (s : Fin M → ℕ) (w : Fin (N - 2 * M) → Fin n) (hN : 2 ≤ N)
    (hL : 0 < ⌊(1 - η) * (N.choose 2 : ℝ)⌋₊)
    (hLD : 2 * ⌊(1 - η) * (N.choose 2 : ℝ)⌋₊ < N.choose 2 - C_max) :
    let L := ⌊(1 - η) * (N.choose 2 : ℝ)⌋₊
    let D_min := N.choose 2 - C_max
    let q := 1 - (L : ℝ) / (D_min : ℝ)
    (erdosRenyiHalf n).real
        {G : SimpleGraph (Fin n) |
          IsGoodTupleFor (fun G T ↦ η ≤ inducedEdgeDensity G T) N M C_max alg s w G} ≤
      (2 : ℝ) ^ (-((D_min : ℝ) * (1 - binEntropyTwo q))) := by
  intro L D_min q
  have hDpos : (0 : ℝ) < (D_min : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h2L : 2 * (L : ℝ) < (D_min : ℝ) := by exact_mod_cast hLD
  have hq_mem : q ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    ⟨by have : (L : ℝ) / (D_min : ℝ) < 1 / 2 := (div_lt_iff₀ hDpos).mpr (by linarith)
        dsimp only [q]; linarith,
     by have : 0 < (L : ℝ) / (D_min : ℝ) := div_pos hLpos hDpos; dsimp only [q]; linarith⟩
  have hq01 : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq_mem.1], hq_mem.2⟩
  let V₀ := Finset.univ.image w
  let Z : SimpleGraph (Fin n) → ℝ := fun G ↦ treeTiltWeight q s alg ∅ V₀ 0 G
  let c : ℝ := (2 : ℝ) ^ ((D_min : ℝ) * (1 - binEntropyTwo q))
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hZ : ∀ G, 0 ≤ Z G := treeTiltWeight_nonneg hq01.1.le hq01.2.le s alg ∅ V₀ 0
  have hc_eq : c = (2 * q) ^ D_min * ((1 - q) / q) ^ L := by
    have h1mq : (1 - q) * (D_min : ℝ) = (L : ℝ) := by dsimp only [q]; field_simp; ring
    have hmul := mul_div_rpow_tilt_eq_two_rpow_one_sub_binEntropyTwo hq01 (D_min : ℝ)
    rwa [h1mq, Real.rpow_natCast, Real.rpow_natCast, eq_comm] at hmul
  have hE : ∀ G ∈ {G | IsGoodTupleFor (fun G T ↦ η ≤ inducedEdgeDensity G T) N M C_max alg s w G},
      c ≤ Z G := by
    rintro G ⟨T, eT, μ, m, hunc, hdens, hμ, _, hV₀, hs, hcrit⟩
    have hmarked := treeMarkedPairs_eq_nonCritical eT hunc hμ m s hs V₀ hV₀
    let Mset := treeMarkedPairs s alg ∅ V₀ 0 G
    let Fset := Mset.filter fun e ↦ queryEdge G e = false
    let Tset := Mset.filter fun e ↦ queryEdge G e = true
    have hsplit : Fset.card + Tset.card = Mset.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp_all)]
      congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter]; cases queryEdge G e <;> simp
    have hD_ge : D_min ≤ Mset.card := by
      change N.choose 2 - C_max ≤ (treeMarkedPairs s alg ∅ V₀ 0 G).card
      rw [card_treeMarkedPairs_eq eT hunc hμ m s hs V₀ hV₀]; exact Nat.sub_le_sub_left hcrit _
    have hF_le : Fset.card ≤ L := by
      refine (Finset.card_le_card fun e he ↦ ?_).trans (nonEdges_image_le_floor eT hN hdens)
      rcases Finset.mem_filter.mp he with ⟨hm, hf⟩
      have hm' : e ∈ (Mset : Set (VertexPair n)) := hm
      rw [show (Mset : Set (VertexPair n)) = _ from hmarked, Set.mem_image] at hm'
      rcases hm' with ⟨e₀, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hf⟩
    have hZ_eq : Z G = (2 * q) ^ Mset.card * ((1 - q) / q) ^ Fset.card := by
      dsimp only [Z]; rw [treeTiltWeight_eq_prod_treeMarkedPairs]
      have hun : Mset = Tset ∪ Fset := by
        ext e; simp only [Tset, Fset, Finset.mem_union, Finset.mem_filter]
        cases queryEdge G e <;> simp
      have hpart : (∏ e ∈ Mset, if queryEdge G e then 2 * q else 2 * (1 - q)) =
          (2 * q) ^ Tset.card * (2 * (1 - q)) ^ Fset.card := by
        conv_lhs => rw [hun]
        rw [Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp_all)]
        congr 1 <;> rw [← Finset.prod_const] <;>
          exact Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]; rfl
      have hqpos : q ≠ 0 := by linarith [hq_mem.1]
      rw [hpart, show Tset.card = Mset.card - Fset.card by omega]
      calc (2 * q) ^ (Mset.card - Fset.card) * (2 * (1 - q)) ^ Fset.card
          = (2 * q) ^ (Mset.card - Fset.card) *
              ((2 * q) ^ Fset.card * ((1 - q) / q) ^ Fset.card) := by
            congr 1; rw [← mul_pow]; congr 1; field_simp
        _ = (2 * q) ^ Mset.card * ((1 - q) / q) ^ Fset.card := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : Fset.card ≤ Mset.card)]
    rw [hc_eq, hZ_eq]
    have hq_pos : 0 < q := by linarith [hq_mem.1]
    have hdiv_nn : 0 ≤ (1 - q) / q := div_nonneg (sub_nonneg.mpr hq_mem.2.le) hq_pos.le
    have hdiv_le : (1 - q) / q ≤ 1 := (div_le_one hq_pos).mpr (by linarith [hq_mem.1])
    exact mul_le_mul (pow_le_pow_right₀ (by linarith [hq_mem.1]) hD_ge)
      (pow_le_pow_of_le_one hdiv_nn hdiv_le hF_le) (pow_nonneg hdiv_nn _) (by positivity)
  have hmarkov := erdosRenyiHalf_real_le_div hZ hc hE
  rwa [sum_treeTiltWeight_eq_pow q s alg V₀, div_self (by positivity), one_div,
    ← Real.rpow_neg (by norm_num)] at hmarkov

end Papers.arxiv_2310_06826
