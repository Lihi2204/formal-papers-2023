module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import PaperLib.Probability.GraphicalModel.FactorGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Partially Uni-Directional (PUD) and Synchronous Factor Graphs (`arXiv:2305.09954`)

Formalizes the multi-antenna PUD factor graph (Fig. 4 and Fig. 5), the single-antenna PUD subgraph
(Fig. 4), and the synchronous SBL factor graph (Section III-E, line 486) using
`ProbabilityTheory.FactorGraph`, from Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui
Song, and Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with Partially
Uni-Directional Message Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0).

## Main declarations

* `PudVarNode`, `PudFacNode`, `pudVarEquiv`, `pudFacEquiv`, `pudEdgeRel`, `pudFactorGraph`,
  `pudGraph`, `pudGraph_isBipartiteWith`, `pudGraph_bipartite`: multi-antenna PUD factor graph.
* `pudGraph_degree_fDelta`, `pudGraph_degree_h`, `pudGraph_degree_z`, `pudGraph_degree_fY`,
  `pudGraph_degree_lam`, `pudGraph_degree_gamma`, `pudGraph_degree_eps`, `pudGraph_degree_fLam`,
  `pudGraph_degree_fH`, `pudGraph_degree_fGamma`, `pudGraph_neighbors_z_sdiff_fDelta`: node
  degrees and cavity neighbor identity (`\eqref{Z_F}`).
* `pudForwardAllowed`, `not_pudForwardAllowed_fDelta_h_of_ne`, `pudGraph_concrete_witness`:
  forward message permission excluding dashed cross-user edges.
* `pudAntennaFactorGraph`, `pudAntennaFactorGraph_fDelta_channel_nbrs_card`,
  `pudAntennaFactorGraph_degree_h`: single-antenna PUD subgraph of Fig. 4.
* `syncFactorGraph`, `syncFactorGraph_card_fDelta`, `syncFactorGraph_card_z`,
  `syncFactorGraph_card_lam`: synchronous SBL factor graph of Section III-E (line 486).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

private lemma card_image_inj {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    (Finset.univ.image f).card = Fintype.card α := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ]

private lemma card_insert_image_inj {α β : Type*} [Fintype α] [DecidableEq β]
    {x : β} {f : α → β} (hx : ∀ a, f a ≠ x) (hf : Function.Injective f) :
    (insert x (Finset.univ.image f)).card = Fintype.card α + 1 := by
  rw [Finset.card_insert_of_notMem (by simp [hx]), card_image_inj hf]

private lemma leviGraph_degree_inl {V F : Type*} [Fintype V] [Fintype F]
    (G : ProbabilityTheory.FactorGraph V F) [DecidableRel G.leviGraph.Adj] (v : V) :
    G.leviGraph.degree (Sum.inl v) = (G.varNbrs v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : G.leviGraph.neighborFinset (Sum.inl v) =
      (G.varNbrs v).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp
  rw [h, Finset.card_map]

private lemma leviGraph_degree_inr {V F : Type*} [Fintype V] [Fintype F]
    (G : ProbabilityTheory.FactorGraph V F) [DecidableRel G.leviGraph.Adj] (a : F) :
    G.leviGraph.degree (Sum.inr a) = (G.factorNbrs a).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : G.leviGraph.neighborFinset (Sum.inr a) =
      (G.factorNbrs a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; cases x <;> simp
  rw [h, Finset.card_map]

/-! ### 1. Multi-Antenna PUD Factor Graph (Fig. 4 and Fig. 5) -/

/-- Variable nodes of the PUD factor graph for `K` users, `M` antennas, and `L_p` pilots. -/
inductive PudVarNode (K M L_p : ℕ) : Type
  | h (m : Fin M) (k : Fin K) | z (m : Fin M) (k : Fin K) (l : Fin L_p)
  | lam (k : Fin K) | gamma (k : Fin K) | eps
  deriving DecidableEq

/-- Factor nodes of the PUD factor graph for `K` users, `M` antennas, and `L_p` pilots. -/
inductive PudFacNode (K M L_p : ℕ) : Type
  | fLam | fY (m : Fin M) (k : Fin K) (l : Fin L_p) | fDelta (m : Fin M) (k : Fin K) (l : Fin L_p)
  | fH (m : Fin M) (k : Fin K) | fGamma (k : Fin K)
  deriving DecidableEq

/-- Equivalence decomposing `PudVarNode K M L_p` into elementary finite types. -/
def pudVarEquiv (K M L_p : ℕ) :
    PudVarNode K M L_p ≃ (Fin M × Fin K) ⊕ (Fin M × Fin K × Fin L_p) ⊕ Fin K ⊕ Fin K ⊕ Unit where
  toFun
    | .h m k => .inl (m, k) | .z m k l => .inr (.inl (m, k, l)) | .lam k => .inr (.inr (.inl k))
    | .gamma k => .inr (.inr (.inr (.inl k))) | .eps => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl (m, k) => .h m k | .inr (.inl (m, k, l)) => .z m k l | .inr (.inr (.inl k)) => .lam k
    | .inr (.inr (.inr (.inl k))) => .gamma k | .inr (.inr (.inr (.inr ()))) => .eps
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨m, k⟩ | ⟨m, k, l⟩ | k | k | ⟨⟩ <;> rfl

/-- Equivalence decomposing `PudFacNode K M L_p` into elementary finite types. -/
def pudFacEquiv (K M L_p : ℕ) :
    PudFacNode K M L_p ≃ Unit ⊕ (Fin M × Fin K × Fin L_p) ⊕ (Fin M × Fin K × Fin L_p) ⊕
      (Fin M × Fin K) ⊕ Fin K where
  toFun
    | .fLam => .inl () | .fY m k l => .inr (.inl (m, k, l))
    | .fDelta m k l => .inr (.inr (.inl (m, k, l)))
    | .fH m k => .inr (.inr (.inr (.inl (m, k)))) | .fGamma k => .inr (.inr (.inr (.inr k)))
  invFun
    | .inl () => .fLam | .inr (.inl (m, k, l)) => .fY m k l
    | .inr (.inr (.inl (m, k, l))) => .fDelta m k l
    | .inr (.inr (.inr (.inl (m, k)))) => .fH m k | .inr (.inr (.inr (.inr k))) => .fGamma k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨m, k, l⟩ | ⟨m, k, l⟩ | ⟨m, k⟩ | k <;> rfl

/-- Finite-type instance for `PudVarNode K M L_p` via `pudVarEquiv`. -/
instance instFintypePudVarNode (K M L_p : ℕ) : Fintype (PudVarNode K M L_p) :=
  Fintype.ofBijective (pudVarEquiv K M L_p).symm (pudVarEquiv K M L_p).symm.bijective

/-- Finite-type instance for `PudFacNode K M L_p` via `pudFacEquiv`. -/
instance instFintypePudFacNode (K M L_p : ℕ) : Fintype (PudFacNode K M L_p) :=
  Fintype.ofBijective (pudFacEquiv K M L_p).symm (pudFacEquiv K M L_p).symm.bijective

/-- Bipartite incidence relation between variable nodes and factor nodes in the PUD factor graph. -/
def pudEdgeRel {K M L_p : ℕ} : PudVarNode K M L_p → PudFacNode K M L_p → Prop
  | .h m _, .fDelta m' _ _ => m = m'
  | .h m k, .fH m' k' => m = m' ∧ k = k'
  | .z m k l, .fY m' k' l' | .z m k l, .fDelta m' k' l' => m = m' ∧ k = k' ∧ l = l'
  | .lam _, .fLam | .eps, .fGamma _ => True
  | .lam k, .fY _ k' _ | .gamma k, .fH _ k' | .gamma k, .fGamma k' => k = k'
  | _, _ => False

/-- Decidability instance for the bipartite incidence relation `pudEdgeRel`. -/
instance instDecidableRelPudEdgeRel (K M L_p : ℕ) :
    DecidableRel (@pudEdgeRel K M L_p) := fun v f ↦ by
  cases v <;> cases f <;> dsimp [pudEdgeRel] <;> exact inferInstance

/-- Canonical `ProbabilityTheory.FactorGraph` representation of the multi-antenna PUD factor
graph (Fig. 4 and Fig. 5 of `WCL.tex`). -/
def pudFactorGraph (K M L_p : ℕ) :
    ProbabilityTheory.FactorGraph (PudVarNode K M L_p) (PudFacNode K M L_p) where
  varNbrs
    | .h m k => insert (.fH m k) (Finset.univ.image fun p : Fin K × Fin L_p ↦ .fDelta m p.1 p.2)
    | .z m k l => {.fY m k l, .fDelta m k l}
    | .lam k => insert .fLam (Finset.univ.image fun p : Fin M × Fin L_p ↦ .fY p.1 k p.2)
    | .gamma k => insert (.fGamma k) (Finset.univ.image fun m : Fin M ↦ .fH m k)
    | .eps => Finset.univ.image fun k : Fin K ↦ .fGamma k
  factorNbrs
    | .fLam => Finset.univ.image fun k : Fin K ↦ .lam k
    | .fY m k l => {.lam k, .z m k l}
    | .fDelta m k l => insert (.z m k l) (Finset.univ.image fun k' : Fin K ↦ .h m k')
    | .fH m k => {.h m k, .gamma k}
    | .fGamma k => {.gamma k, .eps}
  mem_varNbrs_iff v f := by cases v <;> cases f <;> simp [eq_comm]

/-- Membership in `(pudFactorGraph K M L_p).varNbrs` reduces to `pudEdgeRel`. -/
theorem pudFactorGraph_varNbrs_mem {K M L_p : ℕ}
    (v : PudVarNode K M L_p) (f : PudFacNode K M L_p) :
    f ∈ (pudFactorGraph K M L_p).varNbrs v ↔ pudEdgeRel v f := by
  cases v <;> cases f <;> simp [pudFactorGraph, pudEdgeRel, eq_comm]

/-- Membership in `(pudFactorGraph K M L_p).factorNbrs` reduces to `pudEdgeRel`. -/
@[simp] theorem pudFactorGraph_factorNbrs_mem {K M L_p : ℕ}
    (v : PudVarNode K M L_p) (f : PudFacNode K M L_p) :
    v ∈ (pudFactorGraph K M L_p).factorNbrs f ↔ pudEdgeRel v f := by
  rw [← (pudFactorGraph K M L_p).mem_varNbrs_iff, pudFactorGraph_varNbrs_mem]

/-- Undirected bipartite Levi graph underlying the PUD factor graph on
`PudVarNode K M L_p ⊕ PudFacNode K M L_p`. -/
def pudGraph (K M L_p : ℕ) : SimpleGraph (PudVarNode K M L_p ⊕ PudFacNode K M L_p) :=
  (pudFactorGraph K M L_p).leviGraph

/-- Decidability instance for adjacency in `pudGraph K M L_p`. -/
instance instDecidableRelPudGraphAdj (K M L_p : ℕ) :
    DecidableRel (pudGraph K M L_p).Adj
  | .inl x, .inr y => inferInstanceAs (Decidable (x ∈ (pudFactorGraph K M L_p).factorNbrs y))
  | .inr y, .inl x => inferInstanceAs (Decidable (x ∈ (pudFactorGraph K M L_p).factorNbrs y))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Adjacency between a variable node and a factor node reduces to `pudEdgeRel`. -/
@[simp] theorem pudGraph_adj_inl_inr {K M L_p : ℕ}
    (v : PudVarNode K M L_p) (f : PudFacNode K M L_p) :
    (pudGraph K M L_p).Adj (Sum.inl v) (Sum.inr f) ↔ pudEdgeRel v f :=
  ((pudFactorGraph K M L_p).leviGraph_adj_inl_inr v f).trans (pudFactorGraph_factorNbrs_mem v f)
/-- Adjacency between a factor node and a variable node reduces to `pudEdgeRel`. -/
@[simp] theorem pudGraph_adj_inr_inl {K M L_p : ℕ}
    (f : PudFacNode K M L_p) (v : PudVarNode K M L_p) :
    (pudGraph K M L_p).Adj (Sum.inr f) (Sum.inl v) ↔ pudEdgeRel v f :=
  ((pudFactorGraph K M L_p).leviGraph_adj_inr_inl f v).trans (pudFactorGraph_factorNbrs_mem v f)
/-- No two variable nodes are adjacent in `pudGraph`. -/
@[simp] theorem pudGraph_adj_inl_inl {K M L_p : ℕ} (v v' : PudVarNode K M L_p) :
    ¬ (pudGraph K M L_p).Adj (Sum.inl v) (Sum.inl v') :=
  (pudFactorGraph K M L_p).not_leviGraph_adj_inl_inl v v'
/-- No two factor nodes are adjacent in `pudGraph`. -/
@[simp] theorem pudGraph_adj_inr_inr {K M L_p : ℕ} (f f' : PudFacNode K M L_p) :
    ¬ (pudGraph K M L_p).Adj (Sum.inr f) (Sum.inr f') :=
  (pudFactorGraph K M L_p).not_leviGraph_adj_inr_inr f f'

/-- Explicit bipartition of `pudGraph K M L_p` into variable nodes and factor nodes. -/
theorem pudGraph_isBipartiteWith (K M L_p : ℕ) :
    (pudGraph K M L_p).IsBipartiteWith {v | v.isLeft} {w | w.isRight} where
  disjoint := by simp [Set.disjoint_iff_forall_ne]
  mem_of_adj u v h := by rcases u with u | u <;> rcases v with v | v <;> simp_all

/-- `pudGraph K M L_p` is bipartite (`2`-colorable). -/
theorem pudGraph_bipartite (K M L_p : ℕ) : (pudGraph K M L_p).IsBipartite :=
  (pudFactorGraph K M L_p).leviGraph_isBipartite

/-- Every delta factor node `fDelta m k l` has degree `K + 1`. -/
theorem pudGraph_degree_fDelta {K M L_p : ℕ} (m : Fin M) (k : Fin K) (l : Fin L_p) :
    (pudGraph K M L_p).degree (.inr (.fDelta m k l)) = K + 1 :=
  (@leviGraph_degree_inr _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    ((card_insert_image_inj (by simp) fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- Every channel variable node `h m k` has degree `K * L_p + 1`. -/
theorem pudGraph_degree_h {K M L_p : ℕ} (m : Fin M) (k : Fin K) :
    (pudGraph K M L_p).degree (.inl (.h m k)) = K * L_p + 1 :=
  (@leviGraph_degree_inl _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    ((card_insert_image_inj (by simp) (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl)).trans (by simp))
/-- Every noiseless output variable node `z m k l` has degree `2`. -/
theorem pudGraph_degree_z {K M L_p : ℕ} (m : Fin M) (k : Fin K) (l : Fin L_p) :
    (pudGraph K M L_p).degree (.inl (.z m k l)) = 2 :=
  (@leviGraph_degree_inl _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    (by simp [pudFactorGraph])
/-- Every observation factor node `fY m k l` has degree `2`. -/
theorem pudGraph_degree_fY {K M L_p : ℕ} (m : Fin M) (k : Fin K) (l : Fin L_p) :
    (pudGraph K M L_p).degree (.inr (.fY m k l)) = 2 :=
  (@leviGraph_degree_inr _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    (by simp [pudFactorGraph])
/-- Every noise-precision variable node `lam k` has degree `M * L_p + 1`. -/
theorem pudGraph_degree_lam {K M L_p : ℕ} (k : Fin K) :
    (pudGraph K M L_p).degree (.inl (.lam k)) = M * L_p + 1 :=
  (@leviGraph_degree_inl _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    ((card_insert_image_inj (by simp) (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl)).trans (by simp))
/-- Every hyperparameter variable node `gamma k` has degree `M + 1`. -/
theorem pudGraph_degree_gamma {K M L_p : ℕ} (k : Fin K) :
    (pudGraph K M L_p).degree (.inl (.gamma k)) = M + 1 :=
  (@leviGraph_degree_inl _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    ((card_insert_image_inj (by simp) fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- The shared shape hyperparameter variable node `eps` has degree `K`. -/
theorem pudGraph_degree_eps (K M L_p : ℕ) :
    (pudGraph K M L_p).degree (.inl .eps) = K :=
  (@leviGraph_degree_inl _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    ((card_image_inj fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- The noise-precision prior factor node `fLam` has degree `K`. -/
theorem pudGraph_degree_fLam (K M L_p : ℕ) :
    (pudGraph K M L_p).degree (.inr .fLam) = K :=
  (@leviGraph_degree_inr _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    ((card_image_inj fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- Every channel prior factor node `fH m k` has degree `2`. -/
theorem pudGraph_degree_fH {K M L_p : ℕ} (m : Fin M) (k : Fin K) :
    (pudGraph K M L_p).degree (.inr (.fH m k)) = 2 :=
  (@leviGraph_degree_inr _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    (by simp [pudFactorGraph])
/-- Every Gamma hyperprior factor node `fGamma k` has degree `2`. -/
theorem pudGraph_degree_fGamma {K M L_p : ℕ} (k : Fin K) :
    (pudGraph K M L_p).degree (.inr (.fGamma k)) = 2 :=
  (@leviGraph_degree_inr _ _ _ _ _ (instDecidableRelPudGraphAdj K M L_p) _).trans
    (by simp [pudFactorGraph])

/-! ### 2. Cavity Identity and Partially Uni-Directional Forward Permission -/

/-- Cavity identity (`\eqref{Z_F}`, line 398 of `WCL.tex`): removing `.fDelta m k l` from the
factor neighbors of `.z m k l` leaves `{.fY m k l}`. -/
theorem pudGraph_neighbors_z_sdiff_fDelta {K M L_p : ℕ}
    (m : Fin M) (k : Fin K) (l : Fin L_p) :
    ((Finset.univ.filter fun f : PudFacNode K M L_p ↦
        (pudGraph K M L_p).Adj (.inl (.z m k l)) (.inr f)) \
      {PudFacNode.fDelta m k l}) = {PudFacNode.fY m k l} := by
  ext f; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, pudGraph_adj_inl_inr]
  cases f <;> simp [pudEdgeRel] <;> aesop

/-- Forward factor-to-variable message passing permission predicate: permits all factor-graph
edges except dashed cross-user edges from `fDelta m k l` to `h m k'` when `k' ≠ k`. -/
def pudForwardAllowed {K M L_p : ℕ} : PudFacNode K M L_p → PudVarNode K M L_p → Prop
  | .fDelta m k _, .h m' k' => m = m' ∧ k = k'
  | fn, vn => pudEdgeRel vn fn

/-- Decidability instance for `pudForwardAllowed`. -/
instance instDecidableRelPudForwardAllowed (K M L_p : ℕ) :
    DecidableRel (@pudForwardAllowed K M L_p) := fun fn vn ↦ by
  cases fn <;> cases vn <;> dsimp [pudForwardAllowed] <;> exact inferInstance

/-- Forward permission between `fDelta m k l` and `h m' k'` holds iff `m = m' ∧ k = k'`. -/
@[simp] theorem pudForwardAllowed_fDelta_h {K M L_p : ℕ}
    (m m' : Fin M) (k k' : Fin K) (l : Fin L_p) :
    pudForwardAllowed (PudFacNode.fDelta m k l) (PudVarNode.h m' k') ↔ m = m' ∧ k = k' := Iff.rfl

/-- Incidence between `h m k` and `fDelta m' k' l` holds iff `m = m'`. -/
@[simp] theorem pudEdgeRel_h_fDelta {K M L_p : ℕ}
    (m m' : Fin M) (k k' : Fin K) (l : Fin L_p) :
    pudEdgeRel (PudVarNode.h m k) (PudFacNode.fDelta m' k' l) ↔ m = m' := Iff.rfl

/-- Every forward-allowed factor-to-variable pair is an edge in the PUD factor graph. -/
theorem pudEdgeRel_of_pudForwardAllowed {K M L_p : ℕ}
    {fn : PudFacNode K M L_p} {vn : PudVarNode K M L_p}
    (h : pudForwardAllowed fn vn) : pudEdgeRel vn fn := by
  cases fn <;> cases vn <;> simp_all [pudForwardAllowed, pudEdgeRel]

/-- Dashed edges from `fDelta m k l` to `h m k'` (`k' ≠ k`) are present in `pudGraph`
but excluded from forward message updates. -/
theorem not_pudForwardAllowed_fDelta_h_of_ne {K M L_p : ℕ}
    (m : Fin M) {k k' : Fin K} (l : Fin L_p) (hne : k' ≠ k) :
    pudEdgeRel (PudVarNode.h m k') (PudFacNode.fDelta m k l) ∧
      ¬ pudForwardAllowed (PudFacNode.fDelta m k l) (PudVarNode.h m k') :=
  ⟨rfl, fun h ↦ hne h.2.symm⟩

/-- Non-degenerate concrete instantiation for `K = 3`, `M = 2`, and `L_p = 4`. -/
theorem pudGraph_concrete_witness :
    (pudGraph 3 2 4).degree (Sum.inr (PudFacNode.fDelta 0 0 0)) = 4 ∧
      (pudGraph 3 2 4).degree (Sum.inl (PudVarNode.h 0 0)) = 13 ∧
      pudEdgeRel (PudVarNode.h (K := 3) (M := 2) (L_p := 4) 0 1) (PudFacNode.fDelta 0 0 0) ∧
      ¬ pudForwardAllowed (PudFacNode.fDelta (K := 3) (M := 2) (L_p := 4) 0 0 0)
        (PudVarNode.h 0 1) :=
  ⟨by simpa using pudGraph_degree_fDelta (K := 3) (M := 2) (L_p := 4) 0 0 0,
   by simpa using pudGraph_degree_h (K := 3) (M := 2) (L_p := 4) 0 0, rfl, by decide⟩

/-! ### 3. Single-Antenna PUD Subgraph (Fig. 4) -/

/-- Variable nodes of the single-antenna PUD factor graph (Fig. 4). -/
inductive PudAntennaVarNode (K L_p : ℕ) : Type
  | h (k : Fin K) | z (k : Fin K) (l : Fin L_p) | lam (k : Fin K)
  deriving DecidableEq

/-- Factor nodes of the single-antenna PUD factor graph (Fig. 4). -/
inductive PudAntennaFacNode (K L_p : ℕ) : Type
  | fY (k : Fin K) (l : Fin L_p) | fDelta (k : Fin K) (l : Fin L_p)
  deriving DecidableEq

/-- Equivalence decomposing `PudAntennaVarNode K L_p` into elementary finite types. -/
def pudAntennaVarEquiv (K L_p : ℕ) :
    PudAntennaVarNode K L_p ≃ Fin K ⊕ (Fin K × Fin L_p) ⊕ Fin K where
  toFun | .h k => .inl k | .z k l => .inr (.inl (k, l)) | .lam k => .inr (.inr k)
  invFun | .inl k => .h k | .inr (.inl (k, l)) => .z k l | .inr (.inr k) => .lam k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with k | ⟨k, l⟩ | k <;> rfl
/-- Equivalence decomposing `PudAntennaFacNode K L_p` into elementary finite types. -/
def pudAntennaFacEquiv (K L_p : ℕ) :
    PudAntennaFacNode K L_p ≃ (Fin K × Fin L_p) ⊕ (Fin K × Fin L_p) where
  toFun | .fY k l => .inl (k, l) | .fDelta k l => .inr (k, l)
  invFun | .inl (k, l) => .fY k l | .inr (k, l) => .fDelta k l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨k, l⟩ | ⟨k, l⟩ <;> rfl
/-- Finite-type instance for `PudAntennaVarNode K L_p`. -/
instance instFintypePudAntennaVarNode (K L_p : ℕ) : Fintype (PudAntennaVarNode K L_p) :=
  Fintype.ofBijective (pudAntennaVarEquiv K L_p).symm (pudAntennaVarEquiv K L_p).symm.bijective
/-- Finite-type instance for `PudAntennaFacNode K L_p`. -/
instance instFintypePudAntennaFacNode (K L_p : ℕ) : Fintype (PudAntennaFacNode K L_p) :=
  Fintype.ofBijective (pudAntennaFacEquiv K L_p).symm (pudAntennaFacEquiv K L_p).symm.bijective

/-- Single-antenna PUD factor graph of Fig. 4. -/
def pudAntennaFactorGraph (K L_p : ℕ) :
    ProbabilityTheory.FactorGraph (PudAntennaVarNode K L_p) (PudAntennaFacNode K L_p) where
  varNbrs
    | .h _ => Finset.univ.image fun p : Fin K × Fin L_p ↦ .fDelta p.1 p.2
    | .z k l => {.fY k l, .fDelta k l}
    | .lam k => Finset.univ.image fun l : Fin L_p ↦ .fY k l
  factorNbrs
    | .fY k l => {.lam k, .z k l}
    | .fDelta k l => insert (.z k l) (Finset.univ.image fun k' : Fin K ↦ .h k')
  mem_varNbrs_iff v f := by cases v <;> cases f <;> simp [eq_comm]

/-- Decidability instance for adjacency in `(pudAntennaFactorGraph K L_p).leviGraph`. -/
instance instDecidableRelPudAntennaAdj (K L_p : ℕ) :
    DecidableRel (pudAntennaFactorGraph K L_p).leviGraph.Adj
  | .inl x, .inr y => inferInstanceAs (Decidable (x ∈ (pudAntennaFactorGraph K L_p).factorNbrs y))
  | .inr y, .inl x => inferInstanceAs (Decidable (x ∈ (pudAntennaFactorGraph K L_p).factorNbrs y))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- In `pudAntennaFactorGraph K L_p`, `fDelta k l` has total Levi degree `K + 1`. -/
theorem pudAntennaFactorGraph_degree_fDelta {K L_p : ℕ} (k : Fin K) (l : Fin L_p) :
    (pudAntennaFactorGraph K L_p).leviGraph.degree (.inr (.fDelta k l)) = K + 1 :=
  (leviGraph_degree_inr (pudAntennaFactorGraph K L_p) _).trans
    ((card_insert_image_inj (by simp) fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- In `pudAntennaFactorGraph K L_p`, `fDelta k l` has `K` channel neighbors (`degree K`). -/
theorem pudAntennaFactorGraph_fDelta_channel_nbrs_card {K L_p : ℕ}
    (k : Fin K) (l : Fin L_p) :
    (Finset.univ.filter fun k' : Fin K ↦
      (pudAntennaFactorGraph K L_p).leviGraph.Adj
        (.inr (.fDelta k l)) (.inl (.h k'))).card = K := by
  simp [pudAntennaFactorGraph]
/-- In `pudAntennaFactorGraph K L_p`, `h k` has Levi degree `K * L_p` (`degree KL_p` in Fig. 4). -/
theorem pudAntennaFactorGraph_degree_h {K L_p : ℕ} (k : Fin K) :
    (pudAntennaFactorGraph K L_p).leviGraph.degree (.inl (.h k)) = K * L_p :=
  (leviGraph_degree_inl (pudAntennaFactorGraph K L_p) _).trans
    ((card_image_inj (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl)).trans (by simp))
/-- In `pudAntennaFactorGraph K L_p`, `z k l` has Levi degree `2`. -/
theorem pudAntennaFactorGraph_degree_z {K L_p : ℕ} (k : Fin K) (l : Fin L_p) :
    (pudAntennaFactorGraph K L_p).leviGraph.degree (.inl (.z k l)) = 2 :=
  (leviGraph_degree_inl (pudAntennaFactorGraph K L_p) _).trans (by simp [pudAntennaFactorGraph])
/-- In `pudAntennaFactorGraph K L_p`, `fY k l` has Levi degree `2`. -/
theorem pudAntennaFactorGraph_degree_fY {K L_p : ℕ} (k : Fin K) (l : Fin L_p) :
    (pudAntennaFactorGraph K L_p).leviGraph.degree (.inr (.fY k l)) = 2 :=
  (leviGraph_degree_inr (pudAntennaFactorGraph K L_p) _).trans (by simp [pudAntennaFactorGraph])
/-- In `pudAntennaFactorGraph K L_p`, `lam k` has within-antenna Levi degree `L_p`. -/
theorem pudAntennaFactorGraph_degree_lam {K L_p : ℕ} (k : Fin K) :
    (pudAntennaFactorGraph K L_p).leviGraph.degree (.inl (.lam k)) = L_p :=
  (leviGraph_degree_inl (pudAntennaFactorGraph K L_p) _).trans
    ((card_image_inj fun _ _ h ↦ by cases h; rfl).trans (by simp))

/-! ### 4. Synchronous SBL Factor Graph (Section III-E, Line 486) -/

/-- Variable nodes of the synchronous SBL factor graph (Section III-E, line 486). -/
inductive SyncVarNode (K M L_p : ℕ) : Type
  | h (m : Fin M) (k : Fin K) | z (m : Fin M) (l : Fin L_p) | lam | gamma (k : Fin K) | eps
  deriving DecidableEq
/-- Factor nodes of the synchronous SBL factor graph (Section III-E, line 486). -/
inductive SyncFacNode (K M L_p : ℕ) : Type
  | fLam | fY (m : Fin M) (l : Fin L_p) | fDelta (m : Fin M) (l : Fin L_p)
  | fH (m : Fin M) (k : Fin K) | fGamma (k : Fin K)
  deriving DecidableEq

/-- Equivalence decomposing `SyncVarNode K M L_p` into elementary finite types. -/
def syncVarEquiv (K M L_p : ℕ) :
    SyncVarNode K M L_p ≃ (Fin M × Fin K) ⊕ (Fin M × Fin L_p) ⊕ Unit ⊕ Fin K ⊕ Unit where
  toFun
    | .h m k => .inl (m, k) | .z m l => .inr (.inl (m, l)) | .lam => .inr (.inr (.inl ()))
    | .gamma k => .inr (.inr (.inr (.inl k))) | .eps => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl (m, k) => .h m k | .inr (.inl (m, l)) => .z m l | .inr (.inr (.inl ())) => .lam
    | .inr (.inr (.inr (.inl k))) => .gamma k | .inr (.inr (.inr (.inr ()))) => .eps
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨m, k⟩ | ⟨m, l⟩ | ⟨⟩ | k | ⟨⟩ <;> rfl
/-- Equivalence decomposing `SyncFacNode K M L_p` into elementary finite types. -/
def syncFacEquiv (K M L_p : ℕ) :
    SyncFacNode K M L_p ≃
      Unit ⊕ (Fin M × Fin L_p) ⊕ (Fin M × Fin L_p) ⊕ (Fin M × Fin K) ⊕ Fin K where
  toFun
    | .fLam => .inl () | .fY m l => .inr (.inl (m, l)) | .fDelta m l => .inr (.inr (.inl (m, l)))
    | .fH m k => .inr (.inr (.inr (.inl (m, k)))) | .fGamma k => .inr (.inr (.inr (.inr k)))
  invFun
    | .inl () => .fLam | .inr (.inl (m, l)) => .fY m l | .inr (.inr (.inl (m, l))) => .fDelta m l
    | .inr (.inr (.inr (.inl (m, k)))) => .fH m k | .inr (.inr (.inr (.inr k))) => .fGamma k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨m, l⟩ | ⟨m, l⟩ | ⟨m, k⟩ | k <;> rfl
/-- Finite-type instance for `SyncVarNode K M L_p`. -/
instance instFintypeSyncVarNode (K M L_p : ℕ) : Fintype (SyncVarNode K M L_p) :=
  Fintype.ofBijective (syncVarEquiv K M L_p).symm (syncVarEquiv K M L_p).symm.bijective
/-- Finite-type instance for `SyncFacNode K M L_p`. -/
instance instFintypeSyncFacNode (K M L_p : ℕ) : Fintype (SyncFacNode K M L_p) :=
  Fintype.ofBijective (syncFacEquiv K M L_p).symm (syncFacEquiv K M L_p).symm.bijective

/-- Canonical `ProbabilityTheory.FactorGraph` for the synchronous grant-free random access
architecture (Section III-E, line 486 of `WCL.tex`). -/
def syncFactorGraph (K M L_p : ℕ) :
    ProbabilityTheory.FactorGraph (SyncVarNode K M L_p) (SyncFacNode K M L_p) where
  varNbrs
    | .h m k => insert (.fH m k) (Finset.univ.image fun l : Fin L_p ↦ .fDelta m l)
    | .z m l => {.fY m l, .fDelta m l}
    | .lam => insert .fLam (Finset.univ.image fun p : Fin M × Fin L_p ↦ .fY p.1 p.2)
    | .gamma k => insert (.fGamma k) (Finset.univ.image fun m : Fin M ↦ .fH m k)
    | .eps => Finset.univ.image fun k : Fin K ↦ .fGamma k
  factorNbrs
    | .fLam => {.lam}
    | .fY m l => {.lam, .z m l}
    | .fDelta m l => insert (.z m l) (Finset.univ.image fun k : Fin K ↦ .h m k)
    | .fH m k => {.h m k, .gamma k}
    | .fGamma k => {.gamma k, .eps}
  mem_varNbrs_iff v f := by cases v <;> cases f <;> simp [eq_comm]

/-- Decidability instance for adjacency in `(syncFactorGraph K M L_p).leviGraph`. -/
instance instDecidableRelSyncGraphAdj (K M L_p : ℕ) :
    DecidableRel (syncFactorGraph K M L_p).leviGraph.Adj
  | .inl x, .inr y => inferInstanceAs (Decidable (x ∈ (syncFactorGraph K M L_p).factorNbrs y))
  | .inr y, .inl x => inferInstanceAs (Decidable (x ∈ (syncFactorGraph K M L_p).factorNbrs y))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- The synchronous factor graph has `M * L_p` delta factor nodes `fDelta m l`. -/
theorem syncFactorGraph_card_fDelta (K M L_p : ℕ) :
    (Finset.univ.filter fun f : SyncFacNode K M L_p ↦ ∃ m l, f = .fDelta m l).card = M * L_p := by
  rw [show (Finset.univ.filter fun f : SyncFacNode K M L_p ↦ ∃ m l, f = .fDelta m l) =
      Finset.univ.image fun p : Fin M × Fin L_p ↦ SyncFacNode.fDelta p.1 p.2 by
    ext f; cases f <;> simp]
  exact (card_image_inj (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl)).trans (by simp)
/-- The synchronous factor graph has `M * L_p` noiseless output variable nodes `z m l`. -/
theorem syncFactorGraph_card_z (K M L_p : ℕ) :
    (Finset.univ.filter fun v : SyncVarNode K M L_p ↦ ∃ m l, v = .z m l).card = M * L_p := by
  rw [show (Finset.univ.filter fun v : SyncVarNode K M L_p ↦ ∃ m l, v = .z m l) =
      Finset.univ.image fun p : Fin M × Fin L_p ↦ SyncVarNode.z p.1 p.2 by
    ext v; cases v <;> simp]
  exact (card_image_inj (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl)).trans (by simp)
/-- The synchronous factor graph has `1` shared noise-precision variable node `lam`. -/
theorem syncFactorGraph_card_lam (K M L_p : ℕ) :
    (Finset.univ.filter fun v : SyncVarNode K M L_p ↦ v = .lam).card = 1 := by
  rw [show (Finset.univ.filter fun v : SyncVarNode K M L_p ↦ v = .lam) = {SyncVarNode.lam} by
    ext v; cases v <;> simp, Finset.card_singleton]
/-- Total number of variable nodes in `syncFactorGraph K M L_p`. -/
theorem syncFactorGraph_card_varNodes (K M L_p : ℕ) :
    Fintype.card (SyncVarNode K M L_p) = K * M + M * L_p + 1 + K + 1 := by
  rw [Fintype.card_congr (syncVarEquiv K M L_p)]; simp [Nat.mul_comm, Nat.add_assoc]
/-- Total number of factor nodes in `syncFactorGraph K M L_p`. -/
theorem syncFactorGraph_card_facNodes (K M L_p : ℕ) :
    Fintype.card (SyncFacNode K M L_p) = 1 + M * L_p + M * L_p + K * M + K := by
  rw [Fintype.card_congr (syncFacEquiv K M L_p)]; simp [Nat.mul_comm, Nat.add_assoc]

/-- In `syncFactorGraph K M L_p`, each delta factor node `fDelta m l` has degree `K + 1`. -/
theorem syncGraph_degree_fDelta {K M L_p : ℕ} (m : Fin M) (l : Fin L_p) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inr (.fDelta m l)) = K + 1 :=
  (leviGraph_degree_inr (syncFactorGraph K M L_p) _).trans
    ((card_insert_image_inj (by simp) fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- In `syncFactorGraph K M L_p`, each channel variable node `h m k` has degree `L_p + 1`. -/
theorem syncGraph_degree_h {K M L_p : ℕ} (m : Fin M) (k : Fin K) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inl (.h m k)) = L_p + 1 :=
  (leviGraph_degree_inl (syncFactorGraph K M L_p) _).trans
    ((card_insert_image_inj (by simp) fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- In `syncFactorGraph K M L_p`, each noiseless output variable node `z m l` has degree `2`. -/
theorem syncGraph_degree_z {K M L_p : ℕ} (m : Fin M) (l : Fin L_p) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inl (.z m l)) = 2 :=
  (leviGraph_degree_inl (syncFactorGraph K M L_p) _).trans (by simp [syncFactorGraph])
/-- In `syncFactorGraph K M L_p`, each observation factor node `fY m l` has degree `2`. -/
theorem syncGraph_degree_fY {K M L_p : ℕ} (m : Fin M) (l : Fin L_p) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inr (.fY m l)) = 2 :=
  (leviGraph_degree_inr (syncFactorGraph K M L_p) _).trans (by simp [syncFactorGraph])
/-- In `syncFactorGraph K M L_p`, the shared precision node `lam` has degree `M * L_p + 1`. -/
theorem syncGraph_degree_lam (K M L_p : ℕ) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inl .lam) = M * L_p + 1 :=
  (leviGraph_degree_inl (syncFactorGraph K M L_p) _).trans
    ((card_insert_image_inj (by simp) (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩; rfl)).trans (by simp))
/-- In `syncFactorGraph K M L_p`, each hyperparameter node `gamma k` has degree `M + 1`. -/
theorem syncGraph_degree_gamma {K M L_p : ℕ} (k : Fin K) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inl (.gamma k)) = M + 1 :=
  (leviGraph_degree_inl (syncFactorGraph K M L_p) _).trans
    ((card_insert_image_inj (by simp) fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- In `syncFactorGraph K M L_p`, the shared shape node `eps` has degree `K`. -/
theorem syncGraph_degree_eps (K M L_p : ℕ) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inl .eps) = K :=
  (leviGraph_degree_inl (syncFactorGraph K M L_p) _).trans
    ((card_image_inj fun _ _ h ↦ by cases h; rfl).trans (by simp))
/-- In `syncFactorGraph K M L_p`, the noise prior factor node `fLam` has degree `1`. -/
theorem syncGraph_degree_fLam (K M L_p : ℕ) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inr .fLam) = 1 :=
  (leviGraph_degree_inr (syncFactorGraph K M L_p) _).trans (by simp [syncFactorGraph])
/-- In `syncFactorGraph K M L_p`, each channel prior factor node `fH m k` has degree `2`. -/
theorem syncGraph_degree_fH {K M L_p : ℕ} (m : Fin M) (k : Fin K) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inr (.fH m k)) = 2 :=
  (leviGraph_degree_inr (syncFactorGraph K M L_p) _).trans (by simp [syncFactorGraph])
/-- In `syncFactorGraph K M L_p`, each Gamma hyperprior factor node `fGamma k` has degree `2`. -/
theorem syncGraph_degree_fGamma {K M L_p : ℕ} (k : Fin K) :
    (syncFactorGraph K M L_p).leviGraph.degree (.inr (.fGamma k)) = 2 :=
  (leviGraph_degree_inr (syncFactorGraph K M L_p) _).trans (by simp [syncFactorGraph])

end Papers.arxiv_2305_09954
