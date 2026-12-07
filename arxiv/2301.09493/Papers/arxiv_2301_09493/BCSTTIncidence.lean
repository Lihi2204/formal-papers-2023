module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Dallard, Vadim Lozin, Martin
   Milanič, Kenny Štorgel, Viktor Zamaraev, "Functionality of box intersection graphs",
   arXiv:2301.09493, https://arxiv.org/abs/2301.09493v2, DOI:
   https://doi.org/10.1007/s00025-023-02075-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.PointBoxIncidence
public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Functionality
public import Papers.arxiv_2301_09493.DegreeAndHypercube

/-!
# BCSTT Point–Box Incidence Graphs and Unbounded Functionality in $\mathbb{R}^d$ ($d \ge 3$)

Formalization of the second half of Section 4 of Clément Dallard, Vadim Lozin,
Martin Milanič, Kenny Štorgel, and Viktor Zamaraev, *Functionality of box intersection graphs*
(`arXiv:2301.09493v2`), constructing the Basit–Chernikov–Starchenko–Tao–Tran (BCSTT) point–box
incidence graphs $H^n_i$, establishing their recursion, counts, regularity, $K_{2,2}$-freeness,
and planar point–box realizations, and deducing unbounded functionality for
`pointBoxIncidenceClass` and `boxIntersectionClass d` ($d \ge 3$).

## Main declarations

- **BCSTT point–box incidence graphs ($H^n_i$)**:
  `Papers.arxiv_2301_09493.bcsttGraph`, `Papers.arxiv_2301_09493.bcsttGraph_def`,
  `Papers.arxiv_2301_09493.instDecidableRelBcsttGraphAdj`,
  `Papers.arxiv_2301_09493.isBipartiteWith_bcsttGraph`,
  `Papers.arxiv_2301_09493.isBipartite_bcsttGraph`,
  `Papers.arxiv_2301_09493.cliqueFree_three_bcsttGraph`,
  `Papers.arxiv_2301_09493.bcsttGraphOneIsoStar`,
  `Papers.arxiv_2301_09493.bcsttPointSuccEquiv`, `Papers.arxiv_2301_09493.bcsttLiftBox`,
  `Papers.arxiv_2301_09493.bcsttMatchingBox`, `Papers.arxiv_2301_09493.bcsttBoxSuccEquiv`,
  `Papers.arxiv_2301_09493.bcsttGraphStepCopyEmbedding`,
  `Papers.arxiv_2301_09493.bcsttGraph_adj_cons_matchingBox`,
  `Papers.arxiv_2301_09493.card_point_bcsttGraph_succ`,
  `Papers.arxiv_2301_09493.card_box_bcsttGraph_succ`,
  `Papers.arxiv_2301_09493.card_point_bcsttGraph`,
  `Papers.arxiv_2301_09493.card_box_bcsttGraph`,
  `Papers.arxiv_2301_09493.card_bcsttGraph_diag`,
  `Papers.arxiv_2301_09493.degree_bcsttGraph_inl`,
  `Papers.arxiv_2301_09493.degree_bcsttGraph_inr`,
  `Papers.arxiv_2301_09493.isRegularOfDegree_bcsttGraph_diag`,
  `Papers.arxiv_2301_09493.minDegree_bcsttGraph_diag`,
  `Papers.arxiv_2301_09493.maxDegree_bcsttGraph_diag`,
  `Papers.arxiv_2301_09493.isInducedSubgraphFree_completeBipartiteGraph_two_two_bcsttGraph`,
  `Papers.arxiv_2301_09493.isPointBoxIncidenceGraph_bcsttGraph`,
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_pointBoxIncidenceClass`.
- **Unbounded functionality in $\mathbb{R}^3$ and $\mathbb{R}^d$ ($d \ge 3$)**:
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_boxIntersectionClass_three`,
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_boxIntersectionClass_of_three_le`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (,
lines 284–320):
-  (Lemma 4.3, lines 284–311):
  `Papers.arxiv_2301_09493.bcsttGraph`, `Papers.arxiv_2301_09493.bcsttGraphOneIsoStar`,
  `Papers.arxiv_2301_09493.bcsttPointSuccEquiv`, `Papers.arxiv_2301_09493.bcsttLiftBox`,
  `Papers.arxiv_2301_09493.bcsttMatchingBox`, `Papers.arxiv_2301_09493.bcsttBoxSuccEquiv`,
  `Papers.arxiv_2301_09493.bcsttGraphStepCopyEmbedding`,
  `Papers.arxiv_2301_09493.bcsttGraph_adj_cons_matchingBox`,
  `Papers.arxiv_2301_09493.card_point_bcsttGraph_succ`,
  `Papers.arxiv_2301_09493.card_box_bcsttGraph_succ`,
  `Papers.arxiv_2301_09493.card_point_bcsttGraph`,
  `Papers.arxiv_2301_09493.card_box_bcsttGraph`,
  `Papers.arxiv_2301_09493.card_bcsttGraph_diag`,
  `Papers.arxiv_2301_09493.degree_bcsttGraph_inl`,
  `Papers.arxiv_2301_09493.degree_bcsttGraph_inr`,
  `Papers.arxiv_2301_09493.isRegularOfDegree_bcsttGraph_diag`,
  `Papers.arxiv_2301_09493.isInducedSubgraphFree_completeBipartiteGraph_two_two_bcsttGraph`,
  `Papers.arxiv_2301_09493.isPointBoxIncidenceGraph_bcsttGraph`,
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_pointBoxIncidenceClass`.
-  (Theorem 4.4 and remark for $d \ge 3$, lines 313–319):
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_boxIntersectionClass_three`,
  `Papers.arxiv_2301_09493.hasUnboundedFunctionality_boxIntersectionClass_of_three_le`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2301_09493

open SimpleGraph PaperLib.SimpleGraph PaperLib.EuclideanSpace

/-! ### 1. BCSTT Point–Box Incidence Graphs $H^n_i$ and Unbounded Functionality -/

section BcsttGraph

/-- The bipartite BCSTT incidence graph $H^n_i$ on point-vertices `Fin i → Fin n` and
axis-parallel grid-line box-vertices `Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n`, where a point
`p` and a line `⟨k, c⟩` parallel to coordinate axis `k` are adjacent if and only if `p` agrees
with `c` on every coordinate `j ≠ k`. -/
def bcsttGraph (n i : ℕ) :
    SimpleGraph ((Fin i → Fin n) ⊕ (Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n)) where
  Adj u v :=
    match u, v with
    | .inl p, .inr ⟨k, c⟩ => ∀ j : {j : Fin i // j ≠ k}, p j.1 = c j
    | .inr ⟨k, c⟩, .inl p => ∀ j : {j : Fin i // j ≠ k}, p j.1 = c j
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩
theorem bcsttGraph_def (n i : ℕ) :
    bcsttGraph n i =
      { Adj := fun u v ↦
          match u, v with
          | .inl p, .inr ⟨k, c⟩ => ∀ j : {j : Fin i // j ≠ k}, p j.1 = c j
          | .inr ⟨k, c⟩, .inl p => ∀ j : {j : Fin i // j ≠ k}, p j.1 = c j
          | _, _ => False
        symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
        loopless := ⟨fun u ↦ by cases u <;> exact id⟩ } := by rfl
@[simp] theorem bcsttGraph_adj_inl_inl {n i : ℕ} (p₁ p₂ : Fin i → Fin n) :
    ¬ (bcsttGraph n i).Adj (.inl p₁) (.inl p₂) := by exact id
@[simp] theorem bcsttGraph_adj_inr_inr {n i : ℕ}
    (b₁ b₂ : Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) :
    ¬ (bcsttGraph n i).Adj (.inr b₁) (.inr b₂) := by exact id
@[simp, grind =] theorem bcsttGraph_adj_inl_inr {n i : ℕ} (p : Fin i → Fin n)
    (b : Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) :
    (bcsttGraph n i).Adj (.inl p) (.inr b) ↔ ∀ j : {j : Fin i // j ≠ b.1}, p j.1 = b.2 j := by
  exact Iff.rfl
@[simp, grind =] theorem bcsttGraph_adj_inr_inl {n i : ℕ}
    (b : Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) (p : Fin i → Fin n) :
    (bcsttGraph n i).Adj (.inr b) (.inl p) ↔ ∀ j : {j : Fin i // j ≠ b.1}, p j.1 = b.2 j := by
  exact Iff.rfl

/-- Decidable adjacency instance on `bcsttGraph n i`. -/
instance instDecidableRelBcsttGraphAdj (n i : ℕ) : DecidableRel (bcsttGraph n i).Adj := fun u v ↦
  match u, v with
  | .inl p₁, .inl p₂ => isFalse (bcsttGraph_adj_inl_inl p₁ p₂)
  | .inl p, .inr b => decidable_of_iff _ (bcsttGraph_adj_inl_inr p b).symm
  | .inr b, .inl p => decidable_of_iff _ (bcsttGraph_adj_inr_inl b p).symm
  | .inr b₁, .inr b₂ => isFalse (bcsttGraph_adj_inr_inr b₁ b₂)

/-- Canonical bipartition of `bcsttGraph n i` into point-vertices `Set.range Sum.inl` and
box-vertices `Set.range Sum.inr`. -/
theorem isBipartiteWith_bcsttGraph (n i : ℕ) :
    (bcsttGraph n i).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.isCompl_range_inl_range_inr.disjoint
  mem_of_adj u v hadj := by
    cases u <;> cases v
    exacts [absurd hadj id, Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩,
      absurd hadj id]

/-- Every `bcsttGraph n i` is bipartite. -/
theorem isBipartite_bcsttGraph (n i : ℕ) : (bcsttGraph n i).IsBipartite :=
  (isBipartiteWith_bcsttGraph n i).isBipartite

/-- Every `bcsttGraph n i` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_bcsttGraph (n i : ℕ) : (bcsttGraph n i).CliqueFree 3 :=
  (isBipartite_bcsttGraph n i).cliqueFree (by decide)

/-- Base case $H^n_1 \simeq_g K_{n, 1}$: at `i = 1`, `bcsttGraph n 1` is isomorphic to the star
`completeBipartiteGraph (Fin n) (Fin 1)` with `n` point-leaves and one central box-vertex. -/
def bcsttGraphOneIsoStar (n : ℕ) :
    bcsttGraph n 1 ≃g completeBipartiteGraph (Fin n) (Fin 1) where
  toEquiv := Equiv.sumCongr (Equiv.funUnique (Fin 1) (Fin n))
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, fun j ↦ (j.2 (Subsingleton.elim j.1 0)).elim⟩
      left_inv := fun ⟨k, _⟩ ↦ by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        exact congrArg (Sigma.mk 0) (funext fun j ↦ (j.2 (Subsingleton.elim j.1 0)).elim)
      right_inv := fun u ↦ Subsingleton.elim 0 u }
  map_rel_iff' := by
    rintro (p₁ | ⟨k₁, c₁⟩) (p₂ | ⟨k₂, c₂⟩)
    · simp
    · exact iff_of_true (Or.inl ⟨rfl, rfl⟩) fun j ↦ (j.2 (Subsingleton.elim j.1 k₂)).elim
    · exact iff_of_true (Or.inr ⟨rfl, rfl⟩) fun j ↦ (j.2 (Subsingleton.elim j.1 k₁)).elim
    · simp
@[simp] theorem bcsttGraphOneIsoStar_apply_inl (n : ℕ) (p : Fin 1 → Fin n) :
    bcsttGraphOneIsoStar n (.inl p) = .inl (p 0) := by rfl
@[simp] theorem bcsttGraphOneIsoStar_apply_inr (n : ℕ)
    (b : Σ k : Fin 1, {j : Fin 1 // j ≠ k} → Fin n) :
    bcsttGraphOneIsoStar n (.inr b) = .inr 0 := by rfl
@[simp] theorem bcsttGraphOneIsoStar_symm_apply_inl (n : ℕ) (x : Fin n) :
    (bcsttGraphOneIsoStar n).symm (.inl x) = .inl (Function.const (Fin 1) x) := by rfl

/-- Recursive decomposition of the point-vertex set of $H^n_{i+1}$ into `n` copies of the
point-vertex set of $H^n_i$ via the leading coordinate (`Fin.consEquiv`). -/
def bcsttPointSuccEquiv (n i : ℕ) :
    (Fin (i + 1) → Fin n) ≃ Fin n × (Fin i → Fin n) :=
  (Fin.consEquiv (fun _ : Fin (i + 1) ↦ Fin n)).symm
@[simp] theorem bcsttPointSuccEquiv_apply (n i : ℕ) (p : Fin (i + 1) → Fin n) :
    bcsttPointSuccEquiv n i p = (p 0, Fin.tail p) := by rfl
@[simp] theorem bcsttPointSuccEquiv_symm_apply (n i : ℕ) (ap : Fin n × (Fin i → Fin n)) :
    (bcsttPointSuccEquiv n i).symm ap = Fin.cons ap.1 ap.2 := by rfl

/-- Lifts a box-vertex of $H^n_i$ into the `a`-th copy (`a : Fin n`) inside $H^n_{i+1}$. -/
def bcsttLiftBox {n i : ℕ} (a : Fin n)
    (b : Σ k' : Fin i, {r : Fin i // r ≠ k'} → Fin n) :
    Σ k : Fin (i + 1), {j : Fin (i + 1) // j ≠ k} → Fin n :=
  ⟨b.1.succ, fun ⟨j, hj⟩ ↦
    if h0 : j = 0 then a
    else b.2 ⟨j.pred h0, fun hr ↦ hj (by rw [← hr, Fin.succ_pred])⟩⟩
theorem bcsttLiftBox_def {n i : ℕ} (a : Fin n)
    (b : Σ k' : Fin i, {r : Fin i // r ≠ k'} → Fin n) :
    bcsttLiftBox a b =
      ⟨b.1.succ, fun ⟨j, hj⟩ ↦
        if h0 : j = 0 then a
        else b.2 ⟨j.pred h0, fun hr ↦ hj (by rw [← hr, Fin.succ_pred])⟩⟩ := by rfl

/-- The new box-vertex of $H^n_{i+1}$ associated with `q : Fin i → Fin n`, which connects the
corresponding point `Fin.cons a q` across all `n` copies `a : Fin n` of $H^n_i$. -/
def bcsttMatchingBox {n i : ℕ} (q : Fin i → Fin n) :
    Σ k : Fin (i + 1), {j : Fin (i + 1) // j ≠ k} → Fin n :=
  ⟨0, fun ⟨j, hj⟩ ↦ q (j.pred hj)⟩
theorem bcsttMatchingBox_def {n i : ℕ} (q : Fin i → Fin n) :
    bcsttMatchingBox q = ⟨0, fun ⟨j, hj⟩ ↦ q (j.pred hj)⟩ := by rfl

/-- Recursive decomposition of the box-vertex set of $H^n_{i+1}$ into `n` disjoint copies of the
box-vertex set of $H^n_i$ (`k = k'.succ`) together with `|P_i|` new matching box-vertices (`k = 0`).
-/
def bcsttBoxSuccEquiv (n i : ℕ) :
    (Σ k : Fin (i + 1), {j : Fin (i + 1) // j ≠ k} → Fin n) ≃
      Fin n × (Σ k' : Fin i, {r : Fin i // r ≠ k'} → Fin n) ⊕ (Fin i → Fin n) where
  toFun := fun ⟨k, c⟩ ↦
    Fin.cases
      (motive := fun k : Fin (i + 1) ↦
        ({j : Fin (i + 1) // j ≠ k} → Fin n) →
          Fin n × (Σ k' : Fin i, {r : Fin i // r ≠ k'} → Fin n) ⊕ (Fin i → Fin n))
      (fun c₀ ↦ Sum.inr fun r ↦ c₀ ⟨r.succ, Fin.succ_ne_zero r⟩)
      (fun k' cs ↦ Sum.inl (cs ⟨0, (Fin.succ_ne_zero k').symm⟩,
        ⟨k', fun ⟨r, hr⟩ ↦ cs ⟨r.succ, (Fin.succ_injective i).ne hr⟩⟩))
      k c
  invFun
    | .inl (a, b) => bcsttLiftBox a b
    | .inr q => bcsttMatchingBox q
  left_inv := fun ⟨k, c⟩ ↦ by
    revert c; refine Fin.cases ?_ ?_ k
    · intro c₀; dsimp only [Fin.cases_zero, bcsttMatchingBox]
      refine congrArg (Sigma.mk 0) (funext fun ⟨j, hj⟩ ↦ ?_)
      obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hj; simp [Fin.pred_succ]
    · intro k' cs; dsimp only [Fin.cases_succ, bcsttLiftBox]
      refine congrArg (Sigma.mk k'.succ) (funext fun ⟨j, hj⟩ ↦ ?_)
      by_cases h0 : j = 0
      · subst h0; simp
      · obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero h0; simp [Fin.succ_ne_zero, Fin.pred_succ]
  right_inv := by
    rintro (⟨a, ⟨k', c'⟩⟩ | q)
    · dsimp only [bcsttLiftBox, Fin.cases_succ]
      refine congrArg Sum.inl (Prod.ext (by simp) ?_)
      exact congrArg (Sigma.mk k') (funext fun ⟨r, hr⟩ ↦ by simp [Fin.succ_ne_zero, Fin.pred_succ])
    · dsimp only [bcsttMatchingBox, Fin.cases_zero]
      exact congrArg Sum.inr (funext fun r ↦ by simp [Fin.pred_succ])
@[simp] theorem bcsttBoxSuccEquiv_apply_zero (n i : ℕ)
    (c₀ : {j : Fin (i + 1) // j ≠ 0} → Fin n) :
    bcsttBoxSuccEquiv n i ⟨0, c₀⟩ = .inr fun r ↦ c₀ ⟨r.succ, Fin.succ_ne_zero r⟩ := by rfl
@[simp] theorem bcsttBoxSuccEquiv_apply_succ (n i : ℕ) (k' : Fin i)
    (cs : {j : Fin (i + 1) // j ≠ k'.succ} → Fin n) :
    bcsttBoxSuccEquiv n i ⟨k'.succ, cs⟩ =
      .inl (cs ⟨0, (Fin.succ_ne_zero k').symm⟩,
        ⟨k', fun ⟨r, hr⟩ ↦ cs ⟨r.succ, (Fin.succ_injective i).ne hr⟩⟩) := by rfl
@[simp] theorem bcsttBoxSuccEquiv_symm_apply_inl (n i : ℕ)
    (ab : Fin n × (Σ k' : Fin i, {r : Fin i // r ≠ k'} → Fin n)) :
    (bcsttBoxSuccEquiv n i).symm (.inl ab) = bcsttLiftBox ab.1 ab.2 := by rfl
@[simp] theorem bcsttBoxSuccEquiv_symm_apply_inr (n i : ℕ) (q : Fin i → Fin n) :
    (bcsttBoxSuccEquiv n i).symm (.inr q) = bcsttMatchingBox q := by rfl

private lemma bcsttGraph_adj_cons_liftBox {n i : ℕ} (a : Fin n) (p : Fin i → Fin n)
    (b : Σ k' : Fin i, {r : Fin i // r ≠ k'} → Fin n) :
    (bcsttGraph n (i + 1)).Adj (.inl (Fin.cons a p)) (.inr (bcsttLiftBox a b)) ↔
      (bcsttGraph n i).Adj (.inl p) (.inr b) := by
  rcases b with ⟨k', c'⟩
  rw [bcsttGraph_adj_inl_inr, bcsttGraph_adj_inl_inr]
  refine ⟨fun h ⟨r, hr⟩ ↦ ?_, fun h ⟨j, hj⟩ ↦ ?_⟩
  · simpa [bcsttLiftBox, Fin.succ_ne_zero, Fin.pred_succ] using
      h ⟨r.succ, (Fin.succ_injective _).ne hr⟩
  · by_cases h0 : j = 0
    · subst h0; simp [bcsttLiftBox]
    · obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero h0
      simpa [bcsttLiftBox, Fin.succ_ne_zero, Fin.pred_succ] using
        h ⟨r, fun hr ↦ hj (congrArg Fin.succ hr)⟩

private lemma bcsttGraphStepCopyEmbedding_inj (n i : ℕ) (a : Fin n) :
    Function.Injective
      (Sum.map (fun p : Fin i → Fin n ↦ (Fin.cons a p : Fin (i + 1) → Fin n))
        (bcsttLiftBox (i := i) a)) := by
  rintro (p₁ | ⟨k₁, c₁⟩) (p₂ | ⟨k₂, c₂⟩) h
  · simp only [Sum.map_inl, Sum.inl.injEq] at h
    exact congrArg Sum.inl (funext fun r ↦ by simpa using congrFun h r.succ)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · simp only [Sum.map_inr, Sum.inr.injEq, bcsttLiftBox] at h
    obtain rfl : k₁ = k₂ := Fin.succ_injective _ (congrArg Sigma.fst h)
    refine congrArg Sum.inr (congrArg (Sigma.mk k₁) (funext fun ⟨r, hr⟩ ↦ ?_))
    simpa [Fin.succ_ne_zero, Fin.pred_succ] using
      congrFun (eq_of_heq (Sigma.mk.inj_iff.mp h).2) ⟨r.succ, (Fin.succ_injective _).ne hr⟩

/-- Induced graph embedding of the `a`-th copy (`a : Fin n`) of $H^n_i$ into $H^n_{i+1}$. -/
def bcsttGraphStepCopyEmbedding (n i : ℕ) (a : Fin n) :
    bcsttGraph n i ↪g bcsttGraph n (i + 1) where
  toEmbedding :=
    { toFun := Sum.map (fun p : Fin i → Fin n ↦ Fin.cons a p) (bcsttLiftBox a)
      inj' := bcsttGraphStepCopyEmbedding_inj n i a }
  map_rel_iff' := by
    rintro (p₁ | b₁) (p₂ | b₂)
    · simp
    · exact bcsttGraph_adj_cons_liftBox a p₁ b₂
    · dsimp only [Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr]
      rw [adj_comm, bcsttGraph_adj_cons_liftBox, adj_comm]
    · simp
@[simp] theorem bcsttGraphStepCopyEmbedding_apply_inl (n i : ℕ) (a : Fin n) (p : Fin i → Fin n) :
    bcsttGraphStepCopyEmbedding n i a (.inl p) = .inl (Fin.cons a p) := by rfl
@[simp] theorem bcsttGraphStepCopyEmbedding_apply_inr (n i : ℕ) (a : Fin n)
    (b : Σ k' : Fin i, {r : Fin i // r ≠ k'} → Fin n) :
    bcsttGraphStepCopyEmbedding n i a (.inr b) = .inr (bcsttLiftBox a b) := by rfl

/-- Perfect-matching adjacency rule between each copy `a : Fin n` of $P_i$ and the `|P_i|` new
matching box-vertices in $H^n_{i+1}$. -/
@[grind =]
theorem bcsttGraph_adj_cons_matchingBox {n i : ℕ} (a : Fin n) (p q : Fin i → Fin n) :
    (bcsttGraph n (i + 1)).Adj (.inl (Fin.cons a p)) (.inr (bcsttMatchingBox q)) ↔ p = q := by
  rw [bcsttGraph_adj_inl_inr]
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ⟨j, hj⟩ ↦ ?_⟩
  · simpa [bcsttMatchingBox, Fin.pred_succ] using h ⟨r.succ, Fin.succ_ne_zero r⟩
  · subst h; obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hj; simp [bcsttMatchingBox, Fin.pred_succ]

/-- Step recurrence $p_{i+1} = n \cdot p_i$ for the number of point-vertices in $H^n_{i+1}$. -/
theorem card_point_bcsttGraph_succ (n i : ℕ) :
    Fintype.card (Fin (i + 1) → Fin n) = n * Fintype.card (Fin i → Fin n) := by
  rw [Fintype.card_congr (bcsttPointSuccEquiv n i), Fintype.card_prod, Fintype.card_fin]

/-- Step recurrence $b_{i+1} = n \cdot b_i + p_i$ for the number of box-vertices in $H^n_{i+1}$. -/
theorem card_box_bcsttGraph_succ (n i : ℕ) :
    Fintype.card (Σ k : Fin (i + 1), {j : Fin (i + 1) // j ≠ k} → Fin n) =
      n * Fintype.card (Σ k : Fin i, {r : Fin i // r ≠ k} → Fin n) +
        Fintype.card (Fin i → Fin n) := by
  rw [Fintype.card_congr (bcsttBoxSuccEquiv n i), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]

/-- Exact point-vertex count $p_i = n^i$ in `bcsttGraph n i`. -/
theorem card_point_bcsttGraph (n i : ℕ) : Fintype.card (Fin i → Fin n) = n ^ i := by simp

/-- Exact box-vertex count $b_i = i \cdot n^{i-1}$ in `bcsttGraph n i`. -/
theorem card_box_bcsttGraph (n i : ℕ) :
    Fintype.card (Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) = i * n ^ (i - 1) := by
  rw [Fintype.card_sigma]
  have hfiber : ∀ k : Fin i, Fintype.card ({j : Fin i // j ≠ k} → Fin n) = n ^ (i - 1) := fun k ↦ by
    have hsub : Fintype.card {j : Fin i // j ≠ k} = i - 1 := by
      rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_fun, Fintype.card_fin, hsub]
  simp [hfiber]

/-- For $n \ge 1$, the diagonal BCSTT graph $H^n_n$ (`bcsttGraph n n`) has exact vertex count
$2 n^n$. -/
theorem card_bcsttGraph_diag {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card ((Fin n → Fin n) ⊕ (Σ k : Fin n, {j : Fin n // j ≠ k} → Fin n)) = 2 * n ^ n := by
  rw [Fintype.card_sum, card_point_bcsttGraph, card_box_bcsttGraph]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]; ring

/-- Every point-vertex `Sum.inl p` in `bcsttGraph n i` has degree `i`. -/
@[simp] theorem degree_bcsttGraph_inl {n i : ℕ} (p : Fin i → Fin n) :
    (bcsttGraph n i).degree (.inl p) = i := by
  let f : Fin i → (Fin i → Fin n) ⊕ (Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) :=
    fun k ↦ .inr ⟨k, fun j ↦ p j.1⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ congrArg Sigma.fst (Sum.inr_injective h)
  have hnbhd : (bcsttGraph n i).neighborFinset (.inl p) = Finset.univ.image f := by
    ext v; rw [mem_neighborFinset, Finset.mem_image]
    rcases v with q | ⟨k, c⟩
    · simp [f]
    · simp only [bcsttGraph_adj_inl_inr, Finset.mem_univ, true_and, f, Sum.inr.injEq]
      refine ⟨fun h ↦ ⟨k, congrArg (Sigma.mk k) (funext fun j ↦ h j)⟩, ?_⟩
      rintro ⟨k', hk⟩; obtain rfl : k' = k := congrArg Sigma.fst hk
      exact fun j ↦ congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hk).2) j
  rw [← card_neighborFinset_eq_degree, hnbhd, Finset.card_image_of_injective _ hf_inj,
    Finset.card_univ, Fintype.card_fin]

/-- Every box-vertex `Sum.inr b` in `bcsttGraph n i` has degree `n`. -/
@[simp] theorem degree_bcsttGraph_inr {n i : ℕ} (b : Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) :
    (bcsttGraph n i).degree (.inr b) = n := by
  rcases b with ⟨k, c⟩
  let g : Fin n → (Fin i → Fin n) ⊕ (Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) :=
    fun x ↦ .inl fun r ↦ if hr : r = k then x else c ⟨r, hr⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ by
    simpa [g] using congrFun (Sum.inl_injective h) k
  have hnbhd : (bcsttGraph n i).neighborFinset (.inr ⟨k, c⟩) = Finset.univ.image g := by
    ext v; rw [mem_neighborFinset, Finset.mem_image]
    rcases v with p | b'
    · simp only [bcsttGraph_adj_inr_inl, Finset.mem_univ, true_and, g, Sum.inl.injEq]
      refine ⟨fun h ↦ ⟨p k, funext fun r ↦ ?_⟩, fun ⟨_, h⟩ j ↦ by subst h; simp [j.2]⟩
      by_cases hr : r = k
      · subst hr; simp
      · simp [hr, (h ⟨r, hr⟩).symm]
    · simp [g]
  rw [← card_neighborFinset_eq_degree, hnbhd, Finset.card_image_of_injective _ hg_inj,
    Finset.card_univ, Fintype.card_fin]

/-- The diagonal BCSTT graph $H^n_n$ (`bcsttGraph n n`) is regular of degree `n`. -/
theorem isRegularOfDegree_bcsttGraph_diag (n : ℕ) : (bcsttGraph n n).IsRegularOfDegree n := by
  rintro (p | b); exacts [degree_bcsttGraph_inl p, degree_bcsttGraph_inr b]

/-- The diagonal BCSTT graph $H^n_n$ (`bcsttGraph n n`) has minimum degree `n`. -/
@[simp] theorem minDegree_bcsttGraph_diag (n : ℕ) : (bcsttGraph n n).minDegree = n := by
  have : Nonempty ((Fin n → Fin n) ⊕ (Σ k : Fin n, {j : Fin n // j ≠ k} → Fin n)) := ⟨.inl id⟩
  exact (isRegularOfDegree_bcsttGraph_diag n).minDegree_eq

/-- The diagonal BCSTT graph $H^n_n$ (`bcsttGraph n n`) has maximum degree `n`. -/
@[simp] theorem maxDegree_bcsttGraph_diag (n : ℕ) : (bcsttGraph n n).maxDegree = n := by
  have : Nonempty ((Fin n → Fin n) ⊕ (Σ k : Fin n, {j : Fin n // j ≠ k} → Fin n)) := ⟨.inl id⟩
  exact (isRegularOfDegree_bcsttGraph_diag n).maxDegree_eq

private lemma eq_of_common_neighbor_bcsttGraph {n i : ℕ}
    {u v w₁ w₂ : (Fin i → Fin n) ⊕ (Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n)}
    (huv : u ≠ v) (hu₁ : (bcsttGraph n i).Adj u w₁) (hv₁ : (bcsttGraph n i).Adj v w₁)
    (hu₂ : (bcsttGraph n i).Adj u w₂) (hv₂ : (bcsttGraph n i).Adj v w₂) :
    w₁ = w₂ := by
  rcases u with p₁ | ⟨k₁, c₁⟩ <;> rcases v with p₂ | ⟨k₂, c₂⟩
  · obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (fun h ↦ huv (congrArg Sum.inl h))
    rcases w₁ with _ | ⟨l₁, d₁⟩
    · exact absurd hu₁ id
    · rcases w₂ with _ | ⟨l₂, d₂⟩
      · exact absurd hu₂ id
      · have hl₁ : l₁ = r₀ := by
          by_contra hne; exact hr₀ ((hu₁ ⟨r₀, Ne.symm hne⟩).trans (hv₁ ⟨r₀, Ne.symm hne⟩).symm)
        have hl₂ : l₂ = r₀ := by
          by_contra hne; exact hr₀ ((hu₂ ⟨r₀, Ne.symm hne⟩).trans (hv₂ ⟨r₀, Ne.symm hne⟩).symm)
        subst hl₁; subst hl₂
        exact congrArg Sum.inr (congrArg (Sigma.mk _) (funext fun j ↦ (hu₁ j).symm.trans (hu₂ j)))
  · rcases w₁ with _ | _ <;> [exact absurd hu₁ id; exact absurd hv₁ id]
  · rcases w₁ with _ | _ <;> [exact absurd hv₁ id; exact absurd hu₁ id]
  · rcases w₁ with q₁ | _
    · rcases w₂ with q₂ | _
      · by_cases hk : k₁ = k₂
        · subst hk
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp
            (fun h ↦ huv (congrArg Sum.inr (congrArg (Sigma.mk k₁) h)))
          exact absurd ((hu₁ j₀).symm.trans (hv₁ j₀)) hj₀
        · refine congrArg Sum.inl (funext fun r ↦ ?_)
          by_cases hr₁ : r = k₁
          · subst hr₁; exact (hv₁ ⟨r, hk⟩).trans (hv₂ ⟨r, hk⟩).symm
          · exact (hu₁ ⟨r, hr₁⟩).trans (hu₂ ⟨r, hr₁⟩).symm
      · exact absurd hu₂ id
    · exact absurd hu₁ id

/-- Every BCSTT graph $H^n_i$ (`bcsttGraph n i`) is induced-$K_{2,2}$-free ($C_4$-free). -/
theorem isInducedSubgraphFree_completeBipartiteGraph_two_two_bcsttGraph (n i : ℕ) :
    (bcsttGraph n i).IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  rw [isInducedSubgraphFree_iff]
  exact ⟨fun f ↦ f.injective.ne (by decide : (.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ .inr 1)
    (eq_of_common_neighbor_bcsttGraph
      (f.injective.ne (by decide : (.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ .inl 1))
      (f.map_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)) (f.map_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      (f.map_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)) (f.map_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)))⟩

private lemma geom_slice_bound {m B : ℕ} (hB : 1 ≤ B) {d : Fin m → ℕ} (hd : ∀ r, d r < B)
    (a : ℕ) : ∀ {b : ℕ}, a ≤ b →
      (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1 ∧ r.1 < b), d r * B ^ r.1) + B ^ a ≤
        B ^ b
  | 0, hab => by obtain rfl := Nat.eq_zero_of_le_zero hab; simp
  | b + 1, hab => by
    rcases hab.eq_or_lt with rfl | hlt
    · have hemp : Finset.univ.filter (fun r : Fin m ↦ b + 1 ≤ r.1 ∧ r.1 < b + 1) = ∅ := by
        ext r; simp
      rw [hemp, Finset.sum_empty, zero_add]
    · have ih := geom_slice_bound hB hd a (Nat.lt_succ_iff.mp hlt)
      by_cases hb : b < m
      · have hsplit : Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1 ∧ r.1 < b + 1) =
            insert ⟨b, hb⟩ (Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1 ∧ r.1 < b)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnotmem : (⟨b, hb⟩ : Fin m) ∉
            Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1 ∧ r.1 < b) := by simp
        have hdb : d ⟨b, hb⟩ * B ^ b ≤ (B - 1) * B ^ b :=
          Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hd ⟨b, hb⟩))
        rw [hsplit, Finset.sum_insert hnotmem]
        calc d ⟨b, hb⟩ * B ^ b +
              (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1 ∧ r.1 < b), d r * B ^ r.1) + B ^ a
            ≤ (B - 1) * B ^ b + B ^ b := by omega
          _ = ((B - 1) + 1) * B ^ b := by ring
          _ = B ^ (b + 1) := by rw [Nat.sub_add_cancel hB, pow_succ']
      · have hsame : Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1 ∧ r.1 < b + 1) =
            Finset.univ.filter (fun r : Fin m ↦ a ≤ r.1 ∧ r.1 < b) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := r.isLt; omega
        rw [hsame]; exact ih.trans (Nat.pow_le_pow_right hB (Nat.le_succ b))

private lemma base_high_digits_interval_iff {m B t : ℕ} (ht : t < m)
    {d₁ d₂ : Fin m → ℕ} (hd₁ : ∀ r, d₁ r < B) (hd₂ : ∀ r, d₂ r < B) :
    ((∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ t < r.1), d₂ r * B ^ r.1) ≤
        ∑ r : Fin m, d₁ r * B ^ r.1 ∧
      ∑ r : Fin m, d₁ r * B ^ r.1 ≤
        (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ t < r.1), d₂ r * B ^ r.1) +
          (B ^ (t + 1) - 1)) ↔
      ∀ r : Fin m, t < r.1 → d₁ r = d₂ r := by
  have hB : 1 ≤ B := by have := hd₁ ⟨t, ht⟩; omega
  have hBt_pos : 1 ≤ B ^ (t + 1) := Nat.one_le_pow _ _ hB
  let high₁ : ℕ := ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ t < r.1), d₁ r * B ^ r.1
  let low₁ : ℕ := ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ ¬ t < r.1), d₁ r * B ^ r.1
  have hsum₁ : ∑ r : Fin m, d₁ r * B ^ r.1 = high₁ + low₁ :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m ↦ t < r.1) _).symm
  have hlow₁_bound : low₁ + 1 ≤ B ^ (t + 1) := by
    have hfilt : Finset.univ.filter (fun r : Fin m ↦ ¬ t < r.1) =
        Finset.univ.filter (fun r : Fin m ↦ 0 ≤ r.1 ∧ r.1 < t + 1) := by ext r; simp
    simpa [low₁, hfilt] using geom_slice_bound hB hd₁ 0 (Nat.zero_le (t + 1))
  set low := ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ t < r.1), d₂ r * B ^ r.1
  refine ⟨fun ⟨hle_lo, hle_hi⟩ ↦ ?_, fun hall ↦ ?_⟩
  · by_contra! hdiff
    let D : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ t < r.1 ∧ d₁ r ≠ d₂ r)
    have hD_ne : D.Nonempty :=
      let ⟨r, htr, hne⟩ := hdiff; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, htr, hne⟩⟩
    let r₀ : Fin m := D.max' hD_ne
    obtain ⟨_, htr₀, hne_r₀⟩ := Finset.mem_filter.mp (Finset.max'_mem D hD_ne)
    have heq_above : ∀ r : Fin m, r₀.1 < r.1 → d₁ r = d₂ r := fun r hgt ↦ by
      by_contra hne
      have hle_max : r.1 ≤ r₀.1 := Fin.le_def.mp
        (Finset.le_max' D r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, htr₀.trans hgt, hne⟩))
      omega
    let above : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ r₀.1 < r.1)
    let mid : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ t < r.1 ∧ r.1 < r₀.1)
    have hpart : Finset.univ.filter (fun r : Fin m ↦ t < r.1) = insert r₀ (above ∪ mid) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, above, mid, Fin.ext_iff]; omega
    have hr₀_not : r₀ ∉ above ∪ mid := by simp [above, mid]
    have hdisj : Disjoint above mid := Finset.disjoint_left.mpr fun r ha hm ↦ by
      simp only [above, mid, Finset.mem_filter] at ha hm; omega
    have hhigh₁_eq : high₁ = d₁ r₀ * B ^ r₀.1 +
        (∑ r ∈ above, d₁ r * B ^ r.1) + (∑ r ∈ mid, d₁ r * B ^ r.1) := by
      dsimp only [high₁]
      rw [hpart, Finset.sum_insert hr₀_not, Finset.sum_union hdisj, Nat.add_assoc]
    have hlow_eq : low = d₂ r₀ * B ^ r₀.1 +
        (∑ r ∈ above, d₂ r * B ^ r.1) + (∑ r ∈ mid, d₂ r * B ^ r.1) := by
      dsimp only [low]; rw [hpart, Finset.sum_insert hr₀_not, Finset.sum_union hdisj, Nat.add_assoc]
    have habove_eq : (∑ r ∈ above, d₁ r * B ^ r.1) = ∑ r ∈ above, d₂ r * B ^ r.1 :=
      Finset.sum_congr rfl fun r hr ↦ by rw [heq_above r (Finset.mem_filter.mp hr).2]
    rcases lt_or_gt_of_ne hne_r₀ with hlt | hgt
    · have hbelow : (∑ r ∈ mid, d₁ r * B ^ r.1) + low₁ + 1 ≤ B ^ r₀.1 := by
        have hdisj_ml : Disjoint mid (Finset.univ.filter (fun r : Fin m ↦ ¬ t < r.1)) :=
          Finset.disjoint_left.mpr fun r hm hl ↦ by
            simp only [mid, Finset.mem_filter] at hm hl; omega
        have hunion : mid ∪ Finset.univ.filter (fun r : Fin m ↦ ¬ t < r.1) =
            Finset.univ.filter (fun r : Fin m ↦ 0 ≤ r.1 ∧ r.1 < r₀.1) := by
          ext r; simp only [mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        dsimp only [low₁]; rw [← Finset.sum_union hdisj_ml, hunion]
        exact geom_slice_bound hB hd₁ 0 (Nat.zero_le r₀.1)
      have hgap : d₁ r₀ * B ^ r₀.1 + B ^ r₀.1 ≤ d₂ r₀ * B ^ r₀.1 := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right (B ^ r₀.1) hlt
      rw [hsum₁, hhigh₁_eq, habove_eq, hlow_eq] at hle_lo; omega
    · have hmid₂ : (∑ r ∈ mid, d₂ r * B ^ r.1) + B ^ (t + 1) ≤ B ^ r₀.1 := by
        have hmid_eq : mid = Finset.univ.filter (fun r : Fin m ↦ t + 1 ≤ r.1 ∧ r.1 < r₀.1) := by
          ext r; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hmid_eq]; exact geom_slice_bound hB hd₂ (t + 1) htr₀
      have hgap : d₂ r₀ * B ^ r₀.1 + B ^ r₀.1 ≤ d₁ r₀ * B ^ r₀.1 := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right (B ^ r₀.1) hgt
      rw [hsum₁, hhigh₁_eq, habove_eq, hlow_eq] at hle_hi; omega
  · have hhigh_eq : high₁ = low :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hall r (Finset.mem_filter.mp hr).2]
    rw [hsum₁, hhigh_eq]; omega

private noncomputable def bcsttPointCoord (n i : ℕ) (p : Fin i → Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((∑ r : Fin i, (p r).1 * (n + 1) ^ r.1 : ℕ) : ℝ),
    ((∑ r : Fin i, (p r.rev).1 * (n + 1) ^ r.1 : ℕ) : ℝ)]

private def bcsttBoxDigit {n i : ℕ} (k : Fin i) (c : {j : Fin i // j ≠ k} → Fin n)
    (r : Fin i) : ℕ :=
  if hr : r = k then 0 else (c ⟨r, hr⟩).1

private noncomputable def bcsttBoxRepr (n i : ℕ)
    (b : Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) : AxisBox 2 :=
  let B : ℕ := n + 1
  let k : Fin i := b.1
  let c := b.2
  let xLow : ℕ := ∑ r ∈ Finset.univ.filter (fun r : Fin i ↦ k.1 < r.1),
    bcsttBoxDigit k c r * B ^ r.1
  let yLow : ℕ := ∑ r ∈ Finset.univ.filter (fun r : Fin i ↦ k.rev.1 < r.1),
    bcsttBoxDigit k c r.rev * B ^ r.1
  { lower := WithLp.toLp 2 ![(xLow : ℝ), (yLow : ℝ)]
    upper := WithLp.toLp 2 ![((xLow + (B ^ (k.1 + 1) - 1) : ℕ) : ℝ),
      ((yLow + (B ^ (k.rev.1 + 1) - 1) : ℕ) : ℝ)]
    lower_le_upper := fun s ↦ by
      fin_cases s <;> exact Nat.cast_le.mpr (Nat.le_add_right _ _) }

private lemma bcsttGraph_adj_inl_inr_iff_mem_toSet {n i : ℕ} (p : Fin i → Fin n)
    (b : Σ k : Fin i, {j : Fin i // j ≠ k} → Fin n) :
    (bcsttGraph n i).Adj (.inl p) (.inr b) ↔
      bcsttPointCoord n i p ∈ (bcsttBoxRepr n i b).toSet := by
  rcases b with ⟨k, c⟩
  rw [bcsttGraph_adj_inl_inr, AxisBox.mem_toSet, Fin.forall_fin_two]
  dsimp only [bcsttPointCoord, bcsttBoxRepr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_le]
  have hd_p : ∀ r : Fin i, (p r).1 < n + 1 := fun r ↦ (p r).isLt.trans (Nat.lt_succ_self n)
  have hd_p_rev : ∀ r : Fin i, (p r.rev).1 < n + 1 := fun r ↦ hd_p r.rev
  have hd_c : ∀ r : Fin i, bcsttBoxDigit k c r < n + 1 := fun r ↦ by
    dsimp only [bcsttBoxDigit]; split_ifs with hr
    · exact Nat.succ_pos n
    · exact (c ⟨r, hr⟩).isLt.trans (Nat.lt_succ_self n)
  have hd_c_rev : ∀ r : Fin i, bcsttBoxDigit k c r.rev < n + 1 := fun r ↦ hd_c r.rev
  rw [base_high_digits_interval_iff k.isLt hd_p hd_c,
    base_high_digits_interval_iff k.rev.isLt hd_p_rev hd_c_rev]
  refine ⟨fun hall ↦ ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩, fun ⟨hx, hy⟩ ⟨j, hj⟩ ↦ ?_⟩
  · have hrk : r ≠ k := ne_of_gt hr
    simpa [bcsttBoxDigit, hrk] using congrArg Fin.val (hall ⟨r, hrk⟩)
  · have hlt : r.rev < k := by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr (Fin.lt_def.mpr hr)
    have hrk : r.rev ≠ k := ne_of_lt hlt
    simpa [bcsttBoxDigit, hrk] using congrArg Fin.val (hall ⟨r.rev, hrk⟩)
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · have hval := hy j.rev (Fin.rev_lt_rev.mpr hlt)
      rw [Fin.rev_rev] at hval; simp only [bcsttBoxDigit, hj, ↓reduceDIte] at hval
      exact Fin.ext hval
    · exact absurd rfl hj
    · have hval := hx j hgt
      simp only [bcsttBoxDigit, hj, ↓reduceDIte] at hval
      exact Fin.ext hval

private lemma bcsttGraph_eq_pointBoxIncidenceGraph (n i : ℕ) :
    bcsttGraph n i = pointBoxIncidenceGraph (bcsttPointCoord n i) (bcsttBoxRepr n i) := by
  ext u v; rcases u with p | b <;> rcases v with p' | b'
  · simp
  · rw [bcsttGraph_adj_inl_inr_iff_mem_toSet, pointBoxIncidenceGraph_adj_inl_inr]
  · rw [adj_comm, bcsttGraph_adj_inl_inr_iff_mem_toSet, pointBoxIncidenceGraph_adj_inr_inl]
  · simp

/-- Every BCSTT graph $H^n_i$ (`bcsttGraph n i`) is a planar point–box incidence graph. -/
theorem isPointBoxIncidenceGraph_bcsttGraph (n i : ℕ) :
    IsPointBoxIncidenceGraph (bcsttGraph n i) := by
  rw [bcsttGraph_eq_pointBoxIncidenceGraph n i]
  exact isPointBoxIncidenceGraph_pointBoxIncidenceGraph (bcsttPointCoord n i) (bcsttBoxRepr n i)

/-- The class of planar point–box incidence graphs (`pointBoxIncidenceClass`) has unbounded
functionality. -/
theorem hasUnboundedFunctionality_pointBoxIncidenceClass :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedFunctionality pointBoxIncidenceClass := by
  let X₀ : GraphClass := fun ⦃_⦄ G ↦
    IsPointBoxIncidenceGraph G ∧ G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2))
  have hsub : X₀.Subset pointBoxIncidenceClass :=
    (SimpleGraph.GraphClass.subset_def _ _).mpr fun _ _ h ↦ h.1
  refine PaperLib.SimpleGraph.GraphClass.Subset.hasUnboundedFunctionality hsub ?_
  have hg_mono : StrictMono (fun m : ℕ ↦ 2 * (m + 1) ^ (m + 1)) := fun a b hab ↦ by
    have h1 := Nat.pow_lt_pow_left (Nat.add_lt_add_right hab 1) (Nat.succ_ne_zero a)
    have h2 := Nat.pow_le_pow_right (Nat.succ_pos b) (Nat.add_le_add_right hab.le 1)
    exact Nat.mul_lt_mul_of_pos_left (h1.trans_le h2) (by decide)
  refine hasUnboundedFunctionality_of_k2pFree_triangleFree_seq (p := 2) le_rfl
    (X := X₀) (hK2p := fun _ _ _ h ↦ h.2) (htri := fun _ _ _ h ↦ h.1.cliqueFree_three)
    (hg := hg_mono) (G := fun m ↦ bcsttGraph (m + 1) (m + 1))
    (hGX := fun m ↦ ⟨isPointBoxIncidenceGraph_bcsttGraph (m + 1) (m + 1),
      isInducedSubgraphFree_completeBipartiteGraph_two_two_bcsttGraph (m + 1) (m + 1)⟩)
    (hcard := fun m ↦ card_bcsttGraph_diag (Nat.succ_pos m))
    (ha := by simpa only [minDegree_bcsttGraph_diag] using Filter.tendsto_add_atTop_nat 1)
    (hb := ?_)
  simp only [maxDegree_bcsttGraph_diag]
  refine isLittleO_natCast_of_mul_le ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hsq : (m + 1) ^ 2 ≤ (m + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

end BcsttGraph

/-! ### 2. Unbounded Functionality of Box Intersection Graphs in $\mathbb{R}^d$ for $d \ge 3$ -/

section ThreeDimensionalBoxes

/-- The class of axis-parallel box intersection graphs in $\mathbb{R}^3$ (`boxIntersectionClass 3`)
has unbounded functionality. -/
theorem hasUnboundedFunctionality_boxIntersectionClass_three :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedFunctionality (boxIntersectionClass 3) := by
  rw [PaperLib.SimpleGraph.GraphClass.hasUnboundedFunctionality_def]
  intro k
  obtain ⟨V, hfin, G, hG, hk⟩ :=
    Eq.mp (PaperLib.SimpleGraph.GraphClass.hasUnboundedFunctionality_def pointBoxIncidenceClass)
      hasUnboundedFunctionality_pointBoxIncidenceClass k
  let _ : Fintype V := hfin
  have hG3 : IsBoxIntersectionGraph G 3 :=
    ((pointBoxIncidenceClass_apply G).mp hG).isBoxIntersectionGraph_three
  exact ⟨V, hfin, G, (boxIntersectionClass_apply 3 G).mpr hG3, hk⟩

/-- For every dimension `d ≥ 3`, the class of axis-parallel box intersection graphs in
$\mathbb{R}^d$ (`boxIntersectionClass d`) has unbounded functionality. -/
theorem hasUnboundedFunctionality_boxIntersectionClass_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedFunctionality (boxIntersectionClass d) := by
  have hsub : (boxIntersectionClass 3).Subset (boxIntersectionClass d) :=
    (SimpleGraph.GraphClass.subset_def _ _).mpr fun _ G hG ↦
      (boxIntersectionClass_apply d G).mpr (((boxIntersectionClass_apply 3 G).mp hG).mono_dim hd)
  exact PaperLib.SimpleGraph.GraphClass.Subset.hasUnboundedFunctionality hsub
    hasUnboundedFunctionality_boxIntersectionClass_three

end ThreeDimensionalBoxes

end Papers.arxiv_2301_09493
