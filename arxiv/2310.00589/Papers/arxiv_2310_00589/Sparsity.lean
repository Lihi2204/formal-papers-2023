module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sanand Amita Dilip, Chirayu D. Athalye,
   "Structural Controllability of Bilinear Systems on $\mathbb{SE(n)}$", arXiv:2310.00589,
   https://arxiv.org/abs/2310.00589, DOI: https://doi.org/10.1007/s00498-026-00442-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00589.Controllability
public import PaperLib.Optimization.Combinatorial.SpanningTree

/-!
# Sparsity, Constrained Spanning Trees, and Weighted Cost Optimization on `SE(n)`

This module formalizes Problem 2, Theorem 4.1, non-uniform weighted cost optimization, and
Algorithm 1 for structural controllability on $\mathrm{SE}(n)$ ($1 \le n$).

## Main declarations

* `Papers.arxiv_2310_00589.IsSEConstrainedSpanningTree`,
  `Papers.arxiv_2310_00589.SEConstrainedSpanningTree`,
  `Papers.arxiv_2310_00589.extendRotationGraph`,
  `Papers.arxiv_2310_00589.seConstrainedSpanningTreeEquivProd`.
* `Papers.arxiv_2310_00589.IsOptimalStructControllablePattern`,
  `Papers.arxiv_2310_00589.le_card_of_isSEStructurallyControllable`,
  `Papers.arxiv_2310_00589.isOptimalStructControllablePattern_iff`,
  `Papers.arxiv_2310_00589.optimalStructControllableEquiv`.
* `Papers.arxiv_2310_00589.IsSECostMatrix`, `Papers.arxiv_2310_00589.seCostEdgeWeight`,
  `Papers.arxiv_2310_00589.patternCost`, `Papers.arxiv_2310_00589.graphEdgeCost`,
  `Papers.arxiv_2310_00589.rotationEdgeCost`,
  `Papers.arxiv_2310_00589.IsWeightedOptimalPattern`,
  `Papers.arxiv_2310_00589.isMinRotationSpanningTree_kruskalFinset`,
  `Papers.arxiv_2310_00589.IsAlgorithm1Output`,
  `Papers.arxiv_2310_00589.algorithm1_optimal`,
  `Papers.arxiv_2310_00589.se3Example_witness`.

## Source correspondence

Formalized from `struct_ctrl_bilinear1.tex` (`arXiv:2310.00589`):
* Section 2.3: `IsOptimalStructControllablePattern`.
* Section 4: `IsSEConstrainedSpanningTree`,
  `SEConstrainedSpanningTree`, `seConstrainedSpanningTreeEquivProd`,
  `isOptimalStructControllablePattern_iff`, `optimalStructControllableEquiv`.
* Section 4:
  `IsSECostMatrix`, `seCostEdgeWeight`, `patternCost`, `IsWeightedOptimalPattern`,
  `IsAlgorithm1Output`, `isMinRotationSpanningTree_kruskalFinset`, `algorithm1_optimal`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2310_00589
open Matrix LieAlgebra.SpecialEuclidean PaperLib.Matrix PaperLib.LieAlgebra.SpecialEuclidean

/-! ### Constrained spanning trees `T_{n+1}` -/
section ConstrainedSpanningTree
variable {n : ℕ}

/-- `G` on `Fin (n + 1)` is a constrained spanning tree if `G` and `G.comap Fin.castSucc` are
trees. -/
def IsSEConstrainedSpanningTree (G : SimpleGraph (Fin (n + 1))) : Prop :=
  G.IsTree ∧ (G.comap Fin.castSucc).IsTree
theorem isSEConstrainedSpanningTree_def (G : SimpleGraph (Fin (n + 1))) :
    IsSEConstrainedSpanningTree G ↔ G.IsTree ∧ (G.comap Fin.castSucc).IsTree := by rfl
@[simp, grind =] theorem isSEConstrainedSpanningTree_iff {G : SimpleGraph (Fin (n + 1))} :
    IsSEConstrainedSpanningTree G ↔ G.IsTree ∧ (G.comap Fin.castSucc).IsTree := by rfl
/-- Subtype of constrained spanning trees on `Fin (n + 1)`. -/
abbrev SEConstrainedSpanningTree (n : ℕ) : Type :=
  {G : SimpleGraph (Fin (n + 1)) // IsSEConstrainedSpanningTree G}

/-- Extend `H` on `Fin n` to `Fin (n + 1)` by adding `s(i₀.castSucc, Fin.last n)`. -/
def extendRotationGraph (H : SimpleGraph (Fin n)) (i₀ : Fin n) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (∃ a b : Fin n, H.Adj a b ∧ u = a.castSucc ∧ v = b.castSucc) ∨
    (u = i₀.castSucc ∧ v = Fin.last n) ∨ (u = Fin.last n ∧ v = i₀.castSucc)
  symm := ⟨by rintro _ _ (⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              exacts [Or.inl ⟨b, a, hab.symm, rfl, rfl⟩, Or.inr (Or.inr ⟨rfl, rfl⟩),
                Or.inr (Or.inl ⟨rfl, rfl⟩)]⟩
  loopless := ⟨by
    rintro _ (⟨_, _, hab, rfl, hba⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    exacts [hab.ne (Fin.castSucc_inj.mp hba), Fin.castSucc_ne_last i₀ (h1.symm.trans h2),
      Fin.castSucc_ne_last i₀ (h2.symm.trans h1)]⟩

@[simp, grind =] theorem extendRotationGraph_adj_castSucc_castSucc
    (H : SimpleGraph (Fin n)) (i₀ a b : Fin n) :
    (extendRotationGraph H i₀).Adj a.castSucc b.castSucc ↔ H.Adj a b := by
  refine ⟨?_, fun hab ↦ Or.inl ⟨a, b, hab, rfl, rfl⟩⟩
  rintro (⟨_, _, hcd, hac, hbd⟩ | ⟨_, hl⟩ | ⟨hl, _⟩)
  · cases Fin.castSucc_inj.mp hac; cases Fin.castSucc_inj.mp hbd; exact hcd
  exacts [(Fin.castSucc_ne_last b hl).elim, (Fin.castSucc_ne_last a hl).elim]
@[simp, grind =] theorem extendRotationGraph_adj_castSucc_last
    (H : SimpleGraph (Fin n)) (i₀ a : Fin n) :
    (extendRotationGraph H i₀).Adj a.castSucc (Fin.last n) ↔ a = i₀ := by
  refine ⟨?_, fun h ↦ h ▸ Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  rintro (⟨_, b, _, _, hl⟩ | ⟨ha, _⟩ | ⟨hl, _⟩)
  exacts [(Fin.castSucc_ne_last b hl.symm).elim, Fin.castSucc_inj.mp ha,
    (Fin.castSucc_ne_last a hl).elim]
@[simp, grind =] theorem extendRotationGraph_adj_last_castSucc
    (H : SimpleGraph (Fin n)) (i₀ a : Fin n) :
    (extendRotationGraph H i₀).Adj (Fin.last n) a.castSucc ↔ a = i₀ := by
  rw [SimpleGraph.adj_comm, extendRotationGraph_adj_castSucc_last]
/-- `Fin.last n` has no self-loop in `extendRotationGraph H i₀`. -/
theorem extendRotationGraph_adj_last_last (H : SimpleGraph (Fin n)) (i₀ : Fin n) :
    ¬ (extendRotationGraph H i₀).Adj (Fin.last n) (Fin.last n) :=
  (extendRotationGraph H i₀).loopless.irrefl (Fin.last n)
private lemma mk_last_notMem_image_castSucc (S : Set (Sym2 (Fin n))) (a : Fin (n + 1)) :
    s(a, Fin.last n) ∉ Sym2.map Fin.castSucc '' S := by
  rintro ⟨e, -, he⟩; induction e using Sym2.ind with | _ x y =>
  rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
@[simp] theorem edgeSet_extendRotationGraph (H : SimpleGraph (Fin n)) (i₀ : Fin n) :
    (extendRotationGraph H i₀).edgeSet =
      insert s(i₀.castSucc, Fin.last n) (Sym2.map Fin.castSucc '' H.edgeSet) := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) ?_
  · induction e using Sym2.ind with | _ u v =>
    rcases he with ⟨a, b, hab, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Set.mem_insert_of_mem _ ⟨s(a, b), hab, rfl⟩, Set.mem_insert _ _,
      Sym2.eq_swap ▸ Set.mem_insert _ _]
  · rintro _ (rfl | ⟨e, he, rfl⟩)
    · exact (extendRotationGraph_adj_castSucc_last H i₀ i₀).mpr rfl
    · induction e using Sym2.ind with | _ a b =>
      exact (extendRotationGraph_adj_castSucc_castSucc H i₀ a b).mpr he
/-- Edge-set definitional characterization of `extendRotationGraph`. -/
theorem extendRotationGraph_def (H : SimpleGraph (Fin n)) (i₀ : Fin n) :
    extendRotationGraph H i₀ = SimpleGraph.fromEdgeSet
      (insert s(i₀.castSucc, Fin.last n) (Sym2.map Fin.castSucc '' H.edgeSet)) := by
  rw [← edgeSet_extendRotationGraph, SimpleGraph.fromEdgeSet_edgeSet]
/-- Restricting `extendRotationGraph H i₀` to `Fin n` via `Fin.castSucc` recovers `H`. -/
@[simp] theorem comap_castSucc_extendRotationGraph (H : SimpleGraph (Fin n)) (i₀ : Fin n) :
    (extendRotationGraph H i₀).comap Fin.castSucc = H := by ext a b; simp
private lemma edgeFinset_extendRotationGraph (H : SimpleGraph (Fin n)) (i₀ : Fin n)
    [DecidableRel H.Adj] [DecidableRel (extendRotationGraph H i₀).Adj] :
    (extendRotationGraph H i₀).edgeFinset =
      insert s(i₀.castSucc, Fin.last n) (H.edgeFinset.image (Sym2.map Fin.castSucc)) :=
  Finset.coe_injective <| by push_cast; exact edgeSet_extendRotationGraph H i₀
/-- Extending a spanning tree `H` on `Fin n` by `s(i₀.castSucc, Fin.last n)` produces a
constrained spanning tree on `Fin (n + 1)`. -/
theorem isSEConstrainedSpanningTree_extendRotationGraph {H : SimpleGraph (Fin n)} (hH : H.IsTree)
    (i₀ : Fin n) : IsSEConstrainedSpanningTree (extendRotationGraph H i₀) := by
  classical
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨Fin.last n, fun u ↦ ?_⟩, ?_⟩,
    by simpa using hH⟩
  · cases u using Fin.lastCases with | last => exact .rfl | cast a =>
      exact (((hH.connected.preconnected a i₀).map ⟨Fin.castSucc, fun h ↦
          (extendRotationGraph_adj_castSucc_castSucc H i₀ _ _).mpr h⟩).trans
        ((extendRotationGraph_adj_castSucc_last H i₀ i₀).mpr rfl).reachable).symm
  · have hG : Nat.card (extendRotationGraph H i₀).edgeSet = H.edgeFinset.card + 1 := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, edgeFinset_extendRotationGraph,
        Finset.card_insert_of_notMem (by simpa using mk_last_notMem_image_castSucc _ _),
        Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective n))]
    have hcard := hH.card_edgeFinset
    simp only [hG, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard ⊢; omega
/-- Every constrained spanning tree on `Fin (n + 1)` has `n` entries in `graphPattern G`. -/
theorem card_graphPattern_of_isSEConstrainedSpanningTree {G : SimpleGraph (Fin (n + 1))}
    (hG : IsSEConstrainedSpanningTree G) : (graphPattern G).card = n := by
  classical
  have hcard : G.edgeFinset.card + 1 = n + 1 := by simpa using hG.1.card_edgeFinset
  rw [card_graphPattern_eq_card_edgeFinset]; omega
private lemma edgeSet_eq_union_castSucc_last (G : SimpleGraph (Fin (n + 1))) :
    G.edgeSet = (Sym2.map Fin.castSucc '' (G.comap Fin.castSucc).edgeSet) ∪
      ((fun i : Fin n ↦ s(i.castSucc, Fin.last n)) ''
        {i : Fin n | G.Adj i.castSucc (Fin.last n)}) := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) ?_
  · induction e using Sym2.ind with | _ u v =>
    cases u using Fin.lastCases <;> cases v using Fin.lastCases
    exacts [(G.loopless.irrefl _ he).elim, Or.inr ⟨_, he.symm, Sym2.eq_swap⟩,
      Or.inr ⟨_, he, rfl⟩, Or.inl ⟨s(_, _), he, rfl⟩]
  · rintro _ (⟨e, he, rfl⟩ | ⟨_, hi, rfl⟩)
    · exact Sym2.ind (fun _ _ h ↦ h) e he
    · exact hi
/-- In any constrained spanning tree `G` on `Fin (n + 1)`, there is a unique rotation vertex
`i : Fin n` adjacent to `Fin.last n`. -/
theorem existsUnique_adj_last_of_isSEConstrainedSpanningTree {G : SimpleGraph (Fin (n + 1))}
    (hG : IsSEConstrainedSpanningTree G) : ∃! i : Fin n, G.Adj i.castSucc (Fin.last n) := by
  classical
  let H := G.comap Fin.castSucc
  let S := Finset.univ.filter fun i : Fin n ↦ G.Adj i.castSucc (Fin.last n)
  have hfin : G.edgeFinset = (H.edgeFinset.image (Sym2.map Fin.castSucc)) ∪
      (S.image fun i ↦ s(i.castSucc, Fin.last n)) := Finset.coe_injective <| by
    push_cast
    rw [show (S : Set (Fin n)) = {i : Fin n | G.Adj i.castSucc (Fin.last n)} from by
      ext; simp [S]]
    exact edgeSet_eq_union_castSucc_last G
  have hdisj : Disjoint (H.edgeFinset.image (Sym2.map Fin.castSucc))
      (S.image fun i ↦ s(i.castSucc, Fin.last n)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨i, -, rfl⟩
    exact mk_last_notMem_image_castSucc H.edgeSet i.castSucc (by simpa [H] using h1)
  have hcardG : G.edgeFinset.card + 1 = n + 1 := by simpa using hG.1.card_edgeFinset
  have hcardH : H.edgeFinset.card + 1 = n := by simpa using hG.2.card_edgeFinset
  have hcard_eq : G.edgeFinset.card = H.edgeFinset.card + S.card := by
    rw [hfin, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective n)),
      Finset.card_image_of_injective _ fun a b h ↦ (Sym2.eq_iff.mp h).elim
        (fun ⟨ha, _⟩ ↦ Fin.castSucc_inj.mp ha)
        fun ⟨_, hb⟩ ↦ (Fin.castSucc_ne_last b hb.symm).elim]
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  exact ⟨i₀, (Finset.mem_filter.mp (hi₀ ▸ Finset.mem_singleton_self i₀ : i₀ ∈ S)).2,
    fun i hi ↦ Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
/-- A constrained spanning tree `G` equals `extendRotationGraph (G.comap Fin.castSucc) i₀` for
its unique neighbor `i₀` of `Fin.last n`. -/
theorem eq_extendRotationGraph_of_isSEConstrainedSpanningTree {G : SimpleGraph (Fin (n + 1))}
    (hG : IsSEConstrainedSpanningTree G) {i₀ : Fin n} (hi₀ : G.Adj i₀.castSucc (Fin.last n)) :
    G = extendRotationGraph (G.comap Fin.castSucc) i₀ := by
  have hiff : ∀ i : Fin n, G.Adj i.castSucc (Fin.last n) ↔ i = i₀ := fun i ↦
    ⟨fun hi ↦ (existsUnique_adj_last_of_isSEConstrainedSpanningTree hG).unique hi hi₀, (· ▸ hi₀)⟩
  ext u v; cases u using Fin.lastCases <;> cases v using Fin.lastCases <;>
    simp [SimpleGraph.adj_comm, hiff]
/-- Canonical bijection between `SEConstrainedSpanningTree n` and pairs `(H, i₀)`. -/
noncomputable def seConstrainedSpanningTreeEquivProd (n : ℕ) :
    SEConstrainedSpanningTree n ≃ {H : SimpleGraph (Fin n) // H.IsTree} × Fin n where
  toFun G := ⟨⟨G.1.comap Fin.castSucc, G.2.2⟩,
    (existsUnique_adj_last_of_isSEConstrainedSpanningTree G.2).exists.choose⟩
  invFun p :=
    ⟨extendRotationGraph p.1.1 p.2, isSEConstrainedSpanningTree_extendRotationGraph p.1.2 p.2⟩
  left_inv G := Subtype.ext <| (eq_extendRotationGraph_of_isSEConstrainedSpanningTree G.2
    (existsUnique_adj_last_of_isSEConstrainedSpanningTree G.2).exists.choose_spec).symm
  right_inv p := by
    rcases p with ⟨⟨H, hH⟩, i₀⟩
    refine Prod.ext (Subtype.ext (comap_castSucc_extendRotationGraph H i₀)) ?_
    exact (extendRotationGraph_adj_castSucc_last H i₀ _).mp
      (existsUnique_adj_last_of_isSEConstrainedSpanningTree
        (isSEConstrainedSpanningTree_extendRotationGraph hH i₀)).exists.choose_spec
@[simp] theorem seConstrainedSpanningTreeEquivProd_apply_fst_val
    (G : SEConstrainedSpanningTree n) :
    (seConstrainedSpanningTreeEquivProd n G).1.1 = G.1.comap Fin.castSucc := by rfl
@[simp] theorem seConstrainedSpanningTreeEquivProd_symm_apply_val
    (p : {H : SimpleGraph (Fin n) // H.IsTree} × Fin n) :
    ((seConstrainedSpanningTreeEquivProd n).symm p).1 = extendRotationGraph p.1.1 p.2 := by rfl
end ConstrainedSpanningTree

/-! ### Optimal sparsity characterization -/
section OptimalSparsity
variable {n : ℕ}
/-- A pattern `Λ : SEPattern n` is optimal if it is structurally controllable and minimizes
`Λ.card` among all structurally controllable patterns. -/
def IsOptimalStructControllablePattern (Λ : SEPattern n) : Prop :=
  IsSEStructurallyControllable Λ ∧
    ∀ Λ' : SEPattern n, IsSEStructurallyControllable Λ' → Λ.card ≤ Λ'.card
theorem isOptimalStructControllablePattern_def (Λ : SEPattern n) :
    IsOptimalStructControllablePattern Λ ↔ IsSEStructurallyControllable Λ ∧
      ∀ Λ' : SEPattern n, IsSEStructurallyControllable Λ' → Λ.card ≤ Λ'.card := by rfl
private lemma exists_adj_of_walk_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (huv : u ≠ v) : ∃ x : V, G.Adj u x := by
  cases w with | nil => exact (huv rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
/-- For `1 ≤ n`, every structurally controllable pattern `Λ` contains a constrained spanning tree
in `patternGraph Λ`. -/
theorem exists_seConstrainedSpanningTree_le_patternGraph (hn : 1 ≤ n) {Λ : SEPattern n}
    (hΛ : IsSEStructurallyControllable Λ) :
    ∃ G_T : SEConstrainedSpanningTree n, G_T.1 ≤ patternGraph Λ := by
  obtain ⟨hG, hR⟩ := (isSEStructurallyControllable_iff_connected hn Λ).mp hΛ
  obtain ⟨H, hHle, hH⟩ := hR.exists_isTree_le
  obtain ⟨w⟩ := hG.preconnected (Fin.last n) (⟨0, hn⟩ : Fin n).castSucc
  obtain ⟨x, hadj⟩ := exists_adj_of_walk_ne w (Fin.castSucc_ne_last ⟨0, hn⟩).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, (patternGraph Λ).Adj i₀.castSucc (Fin.last n) := by
    cases x using Fin.lastCases with
    | last => exact ((patternGraph Λ).loopless.irrefl _ hadj).elim
    | cast i₀ => exact ⟨i₀, hadj.symm⟩
  refine ⟨⟨extendRotationGraph H i₀, isSEConstrainedSpanningTree_extendRotationGraph hH i₀⟩, ?_⟩
  intro u v huv; cases u using Fin.lastCases <;> cases v using Fin.lastCases
  · exact ((extendRotationGraph H i₀).loopless.irrefl _ huv).elim
  · rw [extendRotationGraph_adj_last_castSucc] at huv; exact huv ▸ hi₀.symm
  · rw [extendRotationGraph_adj_castSucc_last] at huv; exact huv ▸ hi₀
  · rw [extendRotationGraph_adj_castSucc_castSucc] at huv
    exact patternRotationGraph_adj.mp (hHle huv)
/-- Any structurally controllable pattern on `SE(n)` (`1 ≤ n`) has at least `n` entries. -/
theorem le_card_of_isSEStructurallyControllable (hn : 1 ≤ n) {Λ : SEPattern n}
    (hΛ : IsSEStructurallyControllable Λ) : n ≤ Λ.card := by
  obtain ⟨G_T, hle⟩ := exists_seConstrainedSpanningTree_le_patternGraph hn hΛ
  have hle_card := Finset.card_le_card
    ((graphPattern_patternGraph Λ ▸ graphPattern_mono hle).trans (upperSEPattern_subset Λ))
  rwa [card_graphPattern_of_isSEConstrainedSpanningTree G_T.2] at hle_card
/-- Any pattern whose pattern graph is a constrained spanning tree is structurally controllable
when `1 ≤ n`. -/
theorem isSEStructurallyControllable_of_isSEConstrainedSpanningTree_patternGraph (hn : 1 ≤ n)
    {Λ : SEPattern n} (hT : IsSEConstrainedSpanningTree (patternGraph Λ)) :
    IsSEStructurallyControllable Λ :=
  (isSEStructurallyControllable_iff_connected hn Λ).mpr
    ⟨hT.1.connected, by rw [patternRotationGraph_def]; exact hT.2.connected⟩
/-- Optimal structurally controllable patterns are precisely upper-triangular patterns whose
pattern graph is a constrained spanning tree. -/
theorem isOptimalStructControllablePattern_iff (hn : 1 ≤ n) {Λ : SEPattern n} :
    IsOptimalStructControllablePattern Λ ↔
      IsUpperSEPattern Λ ∧ IsSEConstrainedSpanningTree (patternGraph Λ) := by
  refine ⟨fun ⟨hctrl, hmin⟩ ↦ ?_, fun ⟨hup, hT⟩ ↦
    ⟨isSEStructurallyControllable_of_isSEConstrainedSpanningTree_patternGraph hn hT,
      fun Λ' hΛ' ↦ by
        rw [← upperSEPattern_eq_self_iff.mpr hup, ← graphPattern_patternGraph Λ,
          card_graphPattern_of_isSEConstrainedSpanningTree hT]
        exact le_card_of_isSEStructurallyControllable hn hΛ'⟩⟩
  have hup : IsUpperSEPattern Λ := by
    by_contra hnot
    exact (not_le_of_gt (card_upperSEPattern_lt_of_not_isUpperSEPattern hnot))
      (hmin (upperSEPattern Λ) ((isSEStructurallyControllable_upperSEPattern Λ).mpr hctrl))
  obtain ⟨G_T, hle⟩ := exists_seConstrainedSpanningTree_le_patternGraph hn hctrl
  have hsub : graphPattern G_T.1 ⊆ Λ := by
    have h1 := graphPattern_mono hle
    rwa [graphPattern_patternGraph, upperSEPattern_eq_self_iff.mpr hup] at h1
  have hT_pat : IsSEConstrainedSpanningTree (patternGraph (graphPattern G_T.1)) := by
    rw [patternGraph_graphPattern]; exact G_T.2
  have heq := Finset.eq_of_subset_of_card_le hsub
    (hmin _ (isSEStructurallyControllable_of_isSEConstrainedSpanningTree_patternGraph hn hT_pat))
  exact ⟨hup, (by rw [← heq, patternGraph_graphPattern] : patternGraph Λ = G_T.1) ▸ G_T.2⟩
/-- Every optimal structurally controllable pattern on `SE(n)` (`1 ≤ n`) has cardinality `n`. -/
theorem card_eq_of_isOptimalStructControllablePattern (hn : 1 ≤ n) {Λ : SEPattern n}
    (hΛ : IsOptimalStructControllablePattern Λ) : Λ.card = n := by
  obtain ⟨hup, hT⟩ := (isOptimalStructControllablePattern_iff hn).mp hΛ
  rw [← upperSEPattern_eq_self_iff.mpr hup, ← graphPattern_patternGraph Λ,
    card_graphPattern_of_isSEConstrainedSpanningTree hT]
/-- Existence of an optimal structurally controllable pattern for `1 ≤ n`. -/
theorem exists_isOptimalStructControllablePattern (hn : 1 ≤ n) :
    ∃ Λ : SEPattern n, IsOptimalStructControllablePattern Λ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨H, -, hH⟩ := (SimpleGraph.connected_top (V := Fin n)).exists_isTree_le
  refine ⟨graphPattern (extendRotationGraph H ⟨0, hn⟩),
    (isOptimalStructControllablePattern_iff hn).mpr ⟨isUpperSEPattern_graphPattern _, ?_⟩⟩
  rw [patternGraph_graphPattern]; exact isSEConstrainedSpanningTree_extendRotationGraph hH ⟨0, hn⟩
/-- Bijection between `SEConstrainedSpanningTree n` and optimal structurally controllable patterns
for `1 ≤ n`. -/
noncomputable def optimalStructControllableEquiv (hn : 1 ≤ n) :
    SEConstrainedSpanningTree n ≃ {Λ : SEPattern n // IsOptimalStructControllablePattern Λ} where
  toFun G_T := ⟨graphPattern G_T.1, (isOptimalStructControllablePattern_iff hn).mpr
    ⟨isUpperSEPattern_graphPattern G_T.1, by rw [patternGraph_graphPattern]; exact G_T.2⟩⟩
  invFun Λ := ⟨patternGraph Λ.1, ((isOptimalStructControllablePattern_iff hn).mp Λ.2).2⟩
  left_inv G_T := Subtype.ext (patternGraph_graphPattern G_T.1)
  right_inv Λ := Subtype.ext <| by
    dsimp only; rw [graphPattern_patternGraph,
      upperSEPattern_eq_self_iff.mpr ((isOptimalStructControllablePattern_iff hn).mp Λ.2).1]
@[simp] theorem optimalStructControllableEquiv_apply_val (hn : 1 ≤ n)
    (G_T : SEConstrainedSpanningTree n) :
    (optimalStructControllableEquiv hn G_T).1 = graphPattern G_T.1 := by rfl
@[simp] theorem optimalStructControllableEquiv_symm_apply_val (hn : 1 ≤ n)
    (Λ : {Λ : SEPattern n // IsOptimalStructControllablePattern Λ}) :
    ((optimalStructControllableEquiv hn).symm Λ).1 = patternGraph Λ.1 := by rfl
end OptimalSparsity

/-! ### Non-uniform cost matrix, weighted sparsity problem, and Algorithm 1 -/
section WeightedSparsity
variable {n : ℕ}
/-- Admissible `SE(n)` cost matrix: positive strictly upper entries, zero diagonal and last row,
and symmetric top-left `n × n` rotation block. -/
def IsSECostMatrix (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  (∀ i j : Fin (n + 1), i < j → 0 < C i j) ∧ (∀ i : Fin (n + 1), C i i = 0) ∧
    (∀ j : Fin (n + 1), C (Fin.last n) j = 0) ∧
    (∀ i j : Fin n, i < j → C j.castSucc i.castSucc = C i.castSucc j.castSucc)
theorem isSECostMatrix_def (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsSECostMatrix C ↔ (∀ i j : Fin (n + 1), i < j → 0 < C i j) ∧
      (∀ i : Fin (n + 1), C i i = 0) ∧ (∀ j : Fin (n + 1), C (Fin.last n) j = 0) ∧
      (∀ i j : Fin n, i < j → C j.castSucc i.castSucc = C i.castSucc j.castSucc) := by rfl
@[simp, grind =] theorem isSECostMatrix_iff {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    IsSECostMatrix C ↔ (∀ i j : Fin (n + 1), i < j → 0 < C i j) ∧
      (∀ i : Fin (n + 1), C i i = 0) ∧ (∀ j : Fin (n + 1), C (Fin.last n) j = 0) ∧
      (∀ i j : Fin n, i < j → C j.castSucc i.castSucc = C i.castSucc j.castSucc) := by rfl
/-- Every entry of an `IsSECostMatrix` is nonnegative. -/
theorem IsSECostMatrix.nonneg {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : IsSECostMatrix C)
    (i j : Fin (n + 1)) : 0 ≤ C i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact le_of_lt (hC.1 i j hij)
  · rw [hC.2.1 i]
  · cases i using Fin.lastCases with
    | last => rw [hC.2.2.1 j]
    | cast a =>
      cases j using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last a.castSucc) hji).elim
      | cast b =>
        rw [Fin.castSucc_lt_castSucc_iff] at hji; rw [hC.2.2.2 b a hji]
        exact le_of_lt (hC.1 b.castSucc a.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hji))
/-- `uniformCostMatrix n` satisfies `IsSECostMatrix`. -/
theorem isSECostMatrix_uniformCostMatrix (n : ℕ) : IsSECostMatrix (uniformCostMatrix n) := by
  refine ⟨fun i j hij ↦ ?_, uniformCostMatrix_diag, uniformCostMatrix_last_row, fun i j hij ↦ ?_⟩
  · have hlast : i ≠ Fin.last n := fun h ↦ not_lt_of_ge (Fin.le_last j) (h ▸ hij)
    simp [ne_of_lt hij, hlast]
  · simp [ne_of_lt hij, (ne_of_lt hij).symm, Fin.castSucc_ne_last]
/-- Symmetrized edge weight `w(i, j) = C(i, j) + C(j, i)` on `K_{n+1}` (`0` on diagonal). -/
def seCostEdgeWeight (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Sym2 (Fin (n + 1)) → ℝ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else C i j + C j i, fun i j ↦ by
    by_cases h : i = j <;> simp [h, eq_comm, add_comm]⟩
theorem seCostEdgeWeight_def (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    seCostEdgeWeight C = Sym2.lift ⟨fun i j ↦ if i = j then 0 else C i j + C j i, fun i j ↦ by
      by_cases h : i = j <;> simp [h, eq_comm, add_comm]⟩ := by rfl
@[simp, grind =] theorem seCostEdgeWeight_diag
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    seCostEdgeWeight C s(i, i) = 0 := by
  change (if i = i then 0 else C i i + C i i) = 0; simp
@[simp] theorem seCostEdgeWeight_mk_of_ne (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {i j : Fin (n + 1)} (hij : i ≠ j) : seCostEdgeWeight C s(i, j) = C i j + C j i := by
  change (if i = j then 0 else C i j + C j i) = C i j + C j i; simp [hij]
theorem IsSECostMatrix.seCostEdgeWeight_mk {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : IsSECostMatrix C) (i j : Fin (n + 1)) :
    seCostEdgeWeight C s(i, j) = C i j + C j i := by by_cases hij : i = j <;> simp [hij, hC.2.1]
theorem IsSECostMatrix.seCostEdgeWeight_castSucc_of_lt {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : IsSECostMatrix C) {i j : Fin n} (hij : i < j) :
    seCostEdgeWeight C s(i.castSucc, j.castSucc) = 2 * C i.castSucc j.castSucc := by
  rw [hC.seCostEdgeWeight_mk, hC.2.2.2 i j hij, two_mul]
theorem IsSECostMatrix.seCostEdgeWeight_castSucc_last {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : IsSECostMatrix C) (i : Fin n) :
    seCostEdgeWeight C s(i.castSucc, Fin.last n) = C i.castSucc (Fin.last n) := by
  rw [hC.seCostEdgeWeight_mk, hC.2.2.1, add_zero]
theorem IsSECostMatrix.seCostEdgeWeight_nonneg {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : IsSECostMatrix C) (e : Sym2 (Fin (n + 1))) : 0 ≤ seCostEdgeWeight C e := by
  induction e using Sym2.ind with | _ u v =>
  rw [hC.seCostEdgeWeight_mk]; exact add_nonneg (hC.nonneg u v) (hC.nonneg v u)
/-- Weighted pattern cost `∑ p ∈ Λ, C p.1.castSucc p.2`. -/
def patternCost (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Λ : SEPattern n) : ℝ :=
  ∑ p ∈ Λ, C p.1.castSucc p.2
theorem patternCost_def (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Λ : SEPattern n) :
    patternCost C Λ = ∑ p ∈ Λ, C p.1.castSucc p.2 := by rfl
@[simp] theorem patternCost_empty (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    patternCost C ∅ = 0 := by rw [patternCost_def, Finset.sum_empty]
/-- Total edge weight of `G` on `Fin (n + 1)` under `seCostEdgeWeight C`. -/
noncomputable def graphEdgeCost (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : SimpleGraph (Fin (n + 1))) : ℝ := by
  let _ := Classical.decRel G.Adj; exact ∑ e ∈ G.edgeFinset, seCostEdgeWeight C e
theorem graphEdgeCost_eq_sum_edgeFinset (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : SimpleGraph (Fin (n + 1))) [Fintype G.edgeSet] :
    graphEdgeCost C G = ∑ e ∈ G.edgeFinset, seCostEdgeWeight C e := by
  classical
  dsimp only [graphEdgeCost]; congr 1; exact Finset.coe_injective (by simp)
/-- Total edge weight of a rotation subgraph `H` on `Fin n` under `seCostEdgeWeight C`. -/
noncomputable def rotationEdgeCost (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (H : SimpleGraph (Fin n)) : ℝ := by
  let _ := Classical.decRel H.Adj
  exact ∑ e ∈ H.edgeFinset, seCostEdgeWeight C (e.map Fin.castSucc)
theorem rotationEdgeCost_eq_sum_edgeFinset (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (H : SimpleGraph (Fin n)) [Fintype H.edgeSet] :
    rotationEdgeCost C H = ∑ e ∈ H.edgeFinset, seCostEdgeWeight C (e.map Fin.castSucc) := by
  classical
  dsimp only [rotationEdgeCost]; congr 1; exact Finset.coe_injective (by simp)
/-- Exact decomposition of `graphEdgeCost` on `extendRotationGraph H i₀`. -/
theorem graphEdgeCost_extendRotationGraph (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (H : SimpleGraph (Fin n)) (i₀ : Fin n) :
    graphEdgeCost C (extendRotationGraph H i₀) =
      rotationEdgeCost C H + seCostEdgeWeight C s(i₀.castSucc, Fin.last n) := by
  classical
  rw [graphEdgeCost_eq_sum_edgeFinset, rotationEdgeCost_eq_sum_edgeFinset,
    edgeFinset_extendRotationGraph, Finset.sum_insert
      (by simpa using mk_last_notMem_image_castSucc H.edgeSet i₀.castSucc),
    Finset.sum_image (fun a _ b _ hab ↦ Sym2.map.injective (Fin.castSucc_injective n) hab),
    add_comm]
/-- Exact decomposition of `patternCost` on `graphPattern (extendRotationGraph H i₀)`. -/
theorem IsSECostMatrix.patternCost_graphPattern_extendRotationGraph
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : IsSECostMatrix C)
    (H : SimpleGraph (Fin n)) (i₀ : Fin n) :
    patternCost C (graphPattern (extendRotationGraph H i₀)) =
      (1 / 2 : ℝ) * rotationEdgeCost C H + seCostEdgeWeight C s(i₀.castSucc, Fin.last n) := by
  classical
  rw [patternCost_def, rotationEdgeCost_eq_sum_edgeFinset]
  let R : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2 ∧ H.Adj p.1 p.2
  have hpat : graphPattern (extendRotationGraph H i₀) =
      insert (i₀, Fin.last n) (R.image fun p ↦ (p.1, p.2.castSucc)) := by
    ext ⟨a, v⟩; simp only [mem_graphPattern_iff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, R, Prod.mk.injEq]
    cases v using Fin.lastCases with
    | last => exact ⟨fun ⟨_, h⟩ ↦
        Or.inl ⟨(extendRotationGraph_adj_castSucc_last _ _ _).mp h, rfl⟩,
        fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨Fin.castSucc_lt_last _, h1 ▸
          (extendRotationGraph_adj_castSucc_last _ _ _).mpr rfl⟩)
          fun ⟨p, _, _, hl⟩ ↦ (Fin.castSucc_ne_last p.2 hl).elim⟩
    | cast b =>
      simp only [Fin.castSucc_lt_castSucc_iff, extendRotationGraph_adj_castSucc_castSucc,
        Fin.castSucc_inj]
      exact ⟨fun h ↦ Or.inr ⟨(a, b), h, rfl, rfl⟩, fun h ↦ h.elim
        (fun ⟨_, hl⟩ ↦ (Fin.castSucc_ne_last b hl).elim) fun ⟨p, hp, h1, h2⟩ ↦ h1 ▸ h2 ▸ hp⟩
  have hsum_R : ∑ p ∈ R, C p.1.castSucc p.2.castSucc =
      (1 / 2 : ℝ) * ∑ e ∈ H.edgeFinset, seCostEdgeWeight C (e.map Fin.castSucc) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2)
      (fun p hp q hq heq ↦ (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
        fun ⟨h1, h2⟩ ↦ (lt_asymm (h1 ▸ (Finset.mem_filter.mp hp).2.1)
          (h2 ▸ (Finset.mem_filter.mp hq).2.1)).elim)
      (fun e he ↦ Sym2.ind (fun a b h ↦ by
        have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp h
        rcases lt_or_gt_of_ne hadj.ne with hab | hba
        exacts [⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hadj⟩, rfl⟩,
          ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba, hadj.symm⟩,
            Sym2.eq_swap⟩]) e he)
      fun p hp ↦ by
        change C p.1.castSucc p.2.castSucc =
          (1 / 2 : ℝ) * seCostEdgeWeight C s(p.1.castSucc, p.2.castSucc)
        rw [hC.seCostEdgeWeight_castSucc_of_lt (Finset.mem_filter.mp hp).2.1]; ring
  rw [hpat, Finset.sum_insert (fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨p, -, hp⟩
      exact Fin.castSucc_ne_last p.2 (Prod.mk.injEq _ _ _ _ |>.mp hp).2),
    Finset.sum_image (fun _ _ _ _ h ↦ Prod.ext
      (Prod.mk.injEq _ _ _ _ |>.mp h).1 (Fin.castSucc_inj.mp (Prod.mk.injEq _ _ _ _ |>.mp h).2)),
    hsum_R, hC.seCostEdgeWeight_castSucc_last i₀, add_comm]
/-- Extracting `graphPattern G` from `G ≤ patternGraph Λ` does not increase `patternCost C`. -/
theorem IsSECostMatrix.patternCost_graphPattern_le_of_le
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : IsSECostMatrix C)
    {G : SimpleGraph (Fin (n + 1))} {Λ : SEPattern n} (hle : G ≤ patternGraph Λ) :
    patternCost C (graphPattern G) ≤ patternCost C Λ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    ((graphPattern_patternGraph Λ ▸ graphPattern_mono hle).trans (upperSEPattern_subset Λ))
    fun p _ _ ↦ hC.nonneg p.1.castSucc p.2
/-- `graphEdgeCost C` is monotone under subgraph inclusion for admissible cost matrices. -/
theorem IsSECostMatrix.graphEdgeCost_le_of_le
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : IsSECostMatrix C)
    {G₁ G₂ : SimpleGraph (Fin (n + 1))} (hle : G₁ ≤ G₂) :
    graphEdgeCost C G₁ ≤ graphEdgeCost C G₂ := by
  classical
  rw [graphEdgeCost_eq_sum_edgeFinset, graphEdgeCost_eq_sum_edgeFinset]
  exact Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hle)
    fun e _ _ ↦ hC.seCostEdgeWeight_nonneg e
/-- A pattern `Λ` is weighted-optimal for `C` if it is structurally controllable and minimizes
`patternCost C` among structurally controllable patterns. -/
def IsWeightedOptimalPattern (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Λ : SEPattern n) : Prop :=
  IsSEStructurallyControllable Λ ∧
    ∀ Λ' : SEPattern n, IsSEStructurallyControllable Λ' → patternCost C Λ ≤ patternCost C Λ'
theorem isWeightedOptimalPattern_def (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Λ : SEPattern n) :
    IsWeightedOptimalPattern C Λ ↔ IsSEStructurallyControllable Λ ∧
      ∀ Λ' : SEPattern n, IsSEStructurallyControllable Λ' →
        patternCost C Λ ≤ patternCost C Λ' := by rfl
/-- Every structurally controllable `Λ` contains a tree `G_T ≤ patternGraph Λ` of cost `≤` `Λ`. -/
theorem exists_seConstrainedSpanningTree_le_patternCost (hn : 1 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : IsSECostMatrix C)
    {Λ : SEPattern n} (hΛ : IsSEStructurallyControllable Λ) :
    ∃ G_T : SEConstrainedSpanningTree n,
      G_T.1 ≤ patternGraph Λ ∧ patternCost C (graphPattern G_T.1) ≤ patternCost C Λ := by
  obtain ⟨G_T, hle⟩ := exists_seConstrainedSpanningTree_le_patternGraph hn hΛ
  exact ⟨G_T, hle, hC.patternCost_graphPattern_le_of_le hle⟩
/-- Any minimizer `Λ` of `patternCost C` satisfies `IsSEConstrainedSpanningTree (patternGraph Λ)`,
has no strictly lower-triangular entries, and preserves `patternCost`. -/
theorem isSEConstrainedSpanningTree_patternGraph_of_isWeightedOptimal (hn : 1 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : IsSECostMatrix C)
    {Λ : SEPattern n} (hopt : IsWeightedOptimalPattern C Λ) :
    IsSEConstrainedSpanningTree (patternGraph Λ) ∧ (∀ p ∈ Λ, p.1.castSucc ≤ p.2) ∧
      patternCost C (graphPattern (patternGraph Λ)) = patternCost C Λ := by
  obtain ⟨hctrl, hmin⟩ := hopt
  obtain ⟨G_T, hle⟩ := exists_seConstrainedSpanningTree_le_patternGraph hn hctrl
  have hsub : graphPattern G_T.1 ⊆ Λ :=
    (graphPattern_patternGraph Λ ▸ graphPattern_mono hle).trans (upperSEPattern_subset Λ)
  have hT_pat : IsSEConstrainedSpanningTree (patternGraph (graphPattern G_T.1)) := by
    rw [patternGraph_graphPattern]; exact G_T.2
  have hcost_eq := le_antisymm (hC.patternCost_graphPattern_le_of_le hle)
    (hmin _ (isSEStructurallyControllable_of_isSEConstrainedSpanningTree_patternGraph hn hT_pat))
  have hzero : ∀ p ∈ Λ \ graphPattern G_T.1, C p.1.castSucc p.2 = 0 := fun p hp ↦ by
    have hsum_diff : patternCost C Λ = patternCost C (graphPattern G_T.1) +
        ∑ q ∈ Λ \ graphPattern G_T.1, C q.1.castSucc q.2 := by
      rw [patternCost_def, patternCost_def, ← Finset.sum_sdiff hsub, add_comm]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hC.nonneg q.1.castSucc q.2).mp
      (by linarith) p hp
  have hupper_eq : upperSEPattern Λ = graphPattern G_T.1 := Finset.Subset.antisymm
    (fun p hp ↦ by
      obtain ⟨hpΛ, hlt⟩ := mem_upperSEPattern_iff.mp hp; by_contra hnot
      exact (ne_of_gt (hC.1 p.1.castSucc p.2 hlt)) (hzero p (Finset.mem_sdiff.mpr ⟨hpΛ, hnot⟩)))
    (by have h1 := graphPattern_mono hle; rwa [graphPattern_patternGraph] at h1)
  have hG_eq : patternGraph Λ = G_T.1 := by
    rw [← patternGraph_upperSEPattern Λ, hupper_eq, patternGraph_graphPattern]
  refine ⟨hG_eq ▸ G_T.2, fun p hp ↦ ?_, by rw [graphPattern_patternGraph, hupper_eq, hcost_eq]⟩
  by_contra hnot; have hlt : p.2 < p.1.castSucc := lt_of_not_ge hnot
  cases hp2 : p.2 using Fin.lastCases with
  | last => exact absurd (hp2 ▸ hlt) (not_lt_of_ge (Fin.le_last p.1.castSucc))
  | cast b =>
    rw [hp2, Fin.castSucc_lt_castSucc_iff] at hlt
    have hz := hzero p (Finset.mem_sdiff.mpr
      ⟨hp, hupper_eq ▸ by simp [mem_upperSEPattern_iff, hp2, not_lt_of_gt hlt]⟩)
    rw [hp2, hC.2.2.2 b p.1 hlt] at hz
    exact (ne_of_gt (hC.1 b.castSucc p.1.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt))) hz
/-- If a weighted-optimal pattern `Λ` is off-diagonal, it is upper and cardinality-optimal. -/
theorem isUpperSEPattern_of_isWeightedOptimal_of_offDiag (hn : 1 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : IsSECostMatrix C)
    {Λ : SEPattern n} (hopt : IsWeightedOptimalPattern C Λ)
    (hoff : ∀ p ∈ Λ, p.1.castSucc ≠ p.2) :
    IsUpperSEPattern Λ ∧ IsSEConstrainedSpanningTree (patternGraph Λ) ∧
      IsOptimalStructControllablePattern Λ := by
  obtain ⟨hT, hle, -⟩ := isSEConstrainedSpanningTree_patternGraph_of_isWeightedOptimal hn hC hopt
  have hup :=
    isUpperSEPattern_iff_castSucc_lt.mpr fun p hp ↦ lt_of_le_of_ne (hle p hp) (hoff p hp)
  exact ⟨hup, hT, (isOptimalStructControllablePattern_iff hn).mpr ⟨hup, hT⟩⟩
/-- On `SE(1)`, diagonal pairs have cost `0`, so `{(0, 0), (0, 1)}` is weighted-optimal yet fails
`IsUpperSEPattern`. -/
theorem exists_diagonal_weightedOptimal_not_isUpperSEPattern :
    ∃ Λ : SEPattern 1,
      IsWeightedOptimalPattern (uniformCostMatrix 1) Λ ∧
        IsSEConstrainedSpanningTree (patternGraph Λ) ∧ ¬ IsUpperSEPattern Λ := by
  let Λ : SEPattern 1 := {(0, (0 : Fin 1).castSucc), (0, Fin.last 1)}
  have hG : patternGraph Λ = extendRotationGraph ⊥ 0 := by
    ext u v; cases u using Fin.lastCases <;> cases v using Fin.lastCases
    · simp
    · rename_i j; rw [Fin.eq_zero j, patternGraph_adj_last_castSucc,
        extendRotationGraph_adj_last_castSucc]; simp [Λ]
    · rename_i i; rw [Fin.eq_zero i, patternGraph_adj_castSucc_last,
        extendRotationGraph_adj_castSucc_last]; simp [Λ]
    · rename_i i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  have hT : IsSEConstrainedSpanningTree (patternGraph Λ) := hG ▸
    isSEConstrainedSpanningTree_extendRotationGraph
      ⟨⟨fun u v ↦ by rw [Fin.eq_zero u, Fin.eq_zero v]⟩,
        fun _ c hc ↦ by cases c with | nil => exact hc.not_nil .nil | cons h _ => exact h.elim⟩ 0
  have hne : ((0 : Fin 1), (0 : Fin 1).castSucc) ≠ ((0 : Fin 1), Fin.last 1) :=
    fun h ↦ Fin.castSucc_ne_last 0 (Prod.mk.injEq _ _ _ _ |>.mp h).2
  refine ⟨Λ, ⟨isSEStructurallyControllable_of_isSEConstrainedSpanningTree_patternGraph (by omega)
      hT, fun Λ' hΛ' ↦ ?_⟩, hT, fun hup ↦ lt_irrefl _
      (isUpperSEPattern_iff_castSucc_lt.mp hup (0, (0 : Fin 1).castSucc) (by simp [Λ]))⟩
  obtain ⟨G_T, -, hle⟩ := exists_seConstrainedSpanningTree_le_patternCost
    (by omega : 1 ≤ 1) (isSECostMatrix_uniformCostMatrix 1) hΛ'
  have hcost : patternCost (uniformCostMatrix 1) Λ = 1 := by
    dsimp only [Λ]; rw [patternCost_def, Finset.sum_pair hne]; simp
  have h1 : patternCost (uniformCostMatrix 1) (graphPattern G_T.1) = 1 := by
    rw [patternCost_def, sum_uniformCostMatrix_eq_card (isUpperSEPattern_graphPattern G_T.1),
      card_graphPattern_of_isSEConstrainedSpanningTree G_T.2]; norm_num
  linarith
/-- `H` is a minimum rotation spanning tree if it is a tree minimizing `rotationEdgeCost C`. -/
def IsMinRotationSpanningTree (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (H : SimpleGraph (Fin n)) : Prop :=
  H.IsTree ∧ ∀ H' : SimpleGraph (Fin n), H'.IsTree → rotationEdgeCost C H ≤ rotationEdgeCost C H'
theorem isMinRotationSpanningTree_def (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (H : SimpleGraph (Fin n)) : IsMinRotationSpanningTree C H ↔ H.IsTree ∧ ∀ H' :
      SimpleGraph (Fin n), H'.IsTree → rotationEdgeCost C H ≤ rotationEdgeCost C H' := by rfl
@[simp, grind =] theorem isMinRotationSpanningTree_iff
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {H : SimpleGraph (Fin n)} :
    IsMinRotationSpanningTree C H ↔ H.IsTree ∧ ∀ H' :
      SimpleGraph (Fin n), H'.IsTree → rotationEdgeCost C H ≤ rotationEdgeCost C H' := by rfl
/-- Algorithm 1 output: `G_T = extendRotationGraph H_T i₀` for min rotation tree `H_T` and min
broken-edge vertex `i₀`. -/
def IsAlgorithm1Output (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G_T : SimpleGraph (Fin (n + 1))) : Prop :=
  ∃ (H_T : SimpleGraph (Fin n)) (i₀ : Fin n), IsMinRotationSpanningTree C H_T ∧
    (∀ i : Fin n, seCostEdgeWeight C s(i₀.castSucc, Fin.last n) ≤
      seCostEdgeWeight C s(i.castSucc, Fin.last n)) ∧ G_T = extendRotationGraph H_T i₀
theorem isAlgorithm1Output_def (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G_T : SimpleGraph (Fin (n + 1))) : IsAlgorithm1Output C G_T ↔ ∃ (H_T : SimpleGraph (Fin n))
      (i₀ : Fin n), IsMinRotationSpanningTree C H_T ∧
      (∀ i : Fin n, seCostEdgeWeight C s(i₀.castSucc, Fin.last n) ≤
        seCostEdgeWeight C s(i.castSucc, Fin.last n)) ∧ G_T = extendRotationGraph H_T i₀ := by rfl
/-- For `1 ≤ n` and monotone `τ`, `kruskalFinset τ` yields a `IsMinRotationSpanningTree C`. -/
theorem isMinRotationSpanningTree_kruskalFinset {m : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (τ : Fin m ≃ ↥(⊤ : SimpleGraph (Fin n)).edgeFinset)
    (hτ : Monotone (fun i ↦ seCostEdgeWeight C ((τ i).1.map Fin.castSucc))) :
    IsMinRotationSpanningTree C (SimpleGraph.fromEdgeSet
      ((⊤ : SimpleGraph (Fin n)).kruskalFinset τ : Set (Sym2 (Fin n)))) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Kn : SimpleGraph (Fin n) := ⊤; let T_k := Kn.kruskalFinset τ
  obtain ⟨hspan, _, _, hopt⟩ :=
    (SimpleGraph.connected_top (V := Fin n)).kruskal_minimum_spanning_tree
      (c := fun e : Sym2 (Fin n) ↦ seCostEdgeWeight C (e.map Fin.castSucc)) hτ
  have hH_T_edge : (SimpleGraph.fromEdgeSet (T_k : Set (Sym2 (Fin n)))).edgeFinset = T_k :=
    Finset.coe_injective <| by
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr
        (Set.disjoint_left.mpr fun e he ↦ Kn.not_isDiag_of_mem_edgeSet (hspan.1 he))]
  refine ⟨hspan.2, fun H' hH' ↦ ?_⟩
  rw [rotationEdgeCost_eq_sum_edgeFinset, rotationEdgeCost_eq_sum_edgeFinset, hH_T_edge]
  exact hopt H'.edgeFinset ⟨SimpleGraph.coe_edgeFinset H' ▸ SimpleGraph.edgeSet_mono le_top,
    by simpa using hH'⟩
/-- Unconditional existence of an Algorithm 1 output for `1 ≤ n` and any cost matrix `C`. -/
theorem exists_isAlgorithm1Output (hn : 1 ≤ n) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∃ G_T : SimpleGraph (Fin (n + 1)), IsAlgorithm1Output C G_T := by
  let Kn : SimpleGraph (Fin n) := ⊤
  obtain ⟨τ, hτ⟩ := _root_.exists_equiv_monotone
    (fun e : ↥Kn.edgeFinset ↦ seCostEdgeWeight C (e.1.map Fin.castSucc))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n ↦ seCostEdgeWeight C s(i.castSucc, Fin.last n)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨_, _, i₀, isMinRotationSpanningTree_kruskalFinset hn C τ hτ,
    fun i ↦ hi₀ i (Finset.mem_univ i), rfl⟩
/-- **Global Optimality of Algorithm 1**: for `1 ≤ n` and `hC : IsSECostMatrix C`, any Algorithm 1
output `G_T` is a constrained tree globally minimizing `patternCost C` and `graphEdgeCost C`. -/
theorem algorithm1_optimal (hn : 1 ≤ n) {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : IsSECostMatrix C) {G_T : SimpleGraph (Fin (n + 1))} (hOut : IsAlgorithm1Output C G_T) :
    IsSEConstrainedSpanningTree G_T ∧ IsSEStructurallyControllable (graphPattern G_T) ∧
      (∀ Λ' : SEPattern n, IsSEStructurallyControllable Λ' →
        patternCost C (graphPattern G_T) ≤ patternCost C Λ') ∧
      (∀ Λ' : SEPattern n, IsSEStructurallyControllable Λ' →
        graphEdgeCost C G_T ≤ graphEdgeCost C (patternGraph Λ')) ∧
      (∀ G' : SEConstrainedSpanningTree n, graphEdgeCost C G_T ≤ graphEdgeCost C G'.1) := by
  obtain ⟨H_T, i₀, ⟨hHT, hHmin⟩, hi₀min, rfl⟩ := hOut
  have hconT := isSEConstrainedSpanningTree_extendRotationGraph hHT i₀
  have hT_pat : IsSEConstrainedSpanningTree
      (patternGraph (graphPattern (extendRotationGraph H_T i₀))) := by
    rw [patternGraph_graphPattern]; exact hconT
  have hopt_tree : ∀ G' : SEConstrainedSpanningTree n,
      patternCost C (graphPattern (extendRotationGraph H_T i₀)) ≤
          patternCost C (graphPattern G'.1) ∧
        graphEdgeCost C (extendRotationGraph H_T i₀) ≤ graphEdgeCost C G'.1 := fun G' ↦ by
    obtain ⟨j₀, hj₀⟩ := (existsUnique_adj_last_of_isSEConstrainedSpanningTree G'.2).exists
    have hH'_cost := hHmin (G'.1.comap Fin.castSucc) G'.2.2; have hj₀_cost := hi₀min j₀
    rw [eq_extendRotationGraph_of_isSEConstrainedSpanningTree G'.2 hj₀,
      hC.patternCost_graphPattern_extendRotationGraph,
      hC.patternCost_graphPattern_extendRotationGraph,
      graphEdgeCost_extendRotationGraph, graphEdgeCost_extendRotationGraph]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hconT,
    isSEStructurallyControllable_of_isSEConstrainedSpanningTree_patternGraph hn hT_pat,
    fun Λ' hΛ' ↦ (exists_seConstrainedSpanningTree_le_patternGraph hn hΛ').elim fun G' hle ↦
      (hopt_tree G').1.trans (hC.patternCost_graphPattern_le_of_le hle),
    fun Λ' hΛ' ↦ (exists_seConstrainedSpanningTree_le_patternGraph hn hΛ').elim fun G' hle ↦
      (hopt_tree G').2.trans (hC.graphEdgeCost_le_of_le hle), fun G' ↦ (hopt_tree G').2⟩
end WeightedSparsity

/-! ### Non-uniform cost witness on `SE(3)` -/
section WitnessSE3
/-- Concrete non-uniform admissible `SE(3)` cost matrix (`(1, 2, 4)` rotation, `(5, 3, 7)`). -/
def se3ExampleCostMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
  if i = j ∨ i = 3 then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 4
  else if i = 0 ∧ j = 3 then 5 else if i = 1 ∧ j = 3 then 3 else 7
/-- Constrained spanning tree on `Fin 4` produced by Algorithm 1 for `se3ExampleCostMatrix`. -/
def se3ExampleTree : SimpleGraph (Fin 4) := extendRotationGraph
  (SimpleGraph.fromEdgeSet (SimpleGraph.optSpanningTreeFinThree : Set (Sym2 (Fin 3)))) 1
/-- Verification that `se3ExampleCostMatrix` satisfies `IsSECostMatrix`. -/
theorem se3ExampleCostMatrix_isSECostMatrix : IsSECostMatrix se3ExampleCostMatrix := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [se3ExampleCostMatrix] at hij ⊢
  · fin_cases i <;> simp [se3ExampleCostMatrix]
  · fin_cases j <;> simp [se3ExampleCostMatrix]
  · fin_cases i <;> fin_cases j <;> simp [se3ExampleCostMatrix] at hij ⊢
private abbrev se3RotTree : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet (SimpleGraph.optSpanningTreeFinThree : Set (Sym2 (Fin 3)))
private lemma se3RotTree_edgeFinset :
    se3RotTree.edgeFinset = SimpleGraph.optSpanningTreeFinThree := Finset.coe_injective <| by
  rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr
    (Set.disjoint_left.mpr fun e he ↦ (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet
      (SimpleGraph.isSpanningTree_optSpanningTreeFinThree.1 he))]
private lemma se3RotTree_cost : rotationEdgeCost se3ExampleCostMatrix se3RotTree = 6 := by
  classical
  rw [rotationEdgeCost_eq_sum_edgeFinset, se3RotTree_edgeFinset,
    SimpleGraph.optSpanningTreeFinThree_def, Finset.sum_pair (by decide)]
  simp [seCostEdgeWeight, se3ExampleCostMatrix]; norm_num
private lemma se3_rot_edges_fin_three (e : Sym2 (Fin 3)) (he : ¬ e.IsDiag) :
    e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) := by
  induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> simp_all
private lemma se3ExampleTree_isAlgorithm1Output :
    IsAlgorithm1Output se3ExampleCostMatrix se3ExampleTree := by
  classical
  refine ⟨se3RotTree, 1, ⟨SimpleGraph.isSpanningTree_optSpanningTreeFinThree.2, fun H' hH' ↦ ?_⟩,
    fun i ↦ by fin_cases i <;> simp [seCostEdgeWeight, se3ExampleCostMatrix] <;> norm_num, rfl⟩
  rw [se3RotTree_cost, rotationEdgeCost_eq_sum_edgeFinset]
  by_cases h02 : s(0, 2) ∈ H'.edgeFinset
  · have h8 : seCostEdgeWeight se3ExampleCostMatrix (s(0, 2).map Fin.castSucc) = 8 := by
      simp [seCostEdgeWeight, se3ExampleCostMatrix]; norm_num
    linarith [Finset.single_le_sum (f := fun e : Sym2 (Fin 3) ↦
      seCostEdgeWeight se3ExampleCostMatrix (e.map Fin.castSucc))
      (fun e _ ↦ se3ExampleCostMatrix_isSECostMatrix.seCostEdgeWeight_nonneg _) h02]
  · have hsub : H'.edgeFinset ⊆ SimpleGraph.optSpanningTreeFinThree := fun e he ↦ by
      rcases Finset.mem_insert.mp (se3_rot_edges_fin_three e
          (H'.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))) with rfl | hmem'
      · exact SimpleGraph.mem_optSpanningTreeFinThree_iff.mpr (Or.inl rfl)
      · rcases Finset.mem_insert.mp hmem' with rfl | hmem''
        · exact SimpleGraph.mem_optSpanningTreeFinThree_iff.mpr (Or.inr rfl)
        · exact (h02 ((Finset.mem_singleton.mp hmem'') ▸ he)).elim
    have hcard_opt : (SimpleGraph.optSpanningTreeFinThree : Finset (Sym2 (Fin 3))).card = 2 := by
      rw [SimpleGraph.optSpanningTreeFinThree_def, Finset.card_pair (by decide)]
    rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq (by
        have h1 : H'.edgeFinset.card = 2 := by simpa using hH'.card_edgeFinset
        rw [h1, hcard_opt])),
      ← se3RotTree_edgeFinset, ← rotationEdgeCost_eq_sum_edgeFinset, se3RotTree_cost]
/-- Concrete `SE(3)` witness verifying `IsAlgorithm1Output`, optimality, and `9`/`6` costs. -/
theorem se3Example_witness :
    IsAlgorithm1Output se3ExampleCostMatrix se3ExampleTree ∧
      IsSEConstrainedSpanningTree se3ExampleTree ∧
      IsSEStructurallyControllable (graphPattern se3ExampleTree) ∧
      graphEdgeCost se3ExampleCostMatrix se3ExampleTree = 9 ∧
      patternCost se3ExampleCostMatrix (graphPattern se3ExampleTree) = 6 ∧
      (∀ Λ' : SEPattern 3, IsSEStructurallyControllable Λ' →
        6 ≤ patternCost se3ExampleCostMatrix Λ') := by
  have hOut := se3ExampleTree_isAlgorithm1Output
  obtain ⟨hconT, hctrlT, hmin_pat, -, -⟩ :=
    algorithm1_optimal (by decide : 1 ≤ 3) se3ExampleCostMatrix_isSECostMatrix hOut
  have hbr3 : seCostEdgeWeight se3ExampleCostMatrix s((1 : Fin 3).castSucc, Fin.last 3) = 3 := by
    simp [seCostEdgeWeight, se3ExampleCostMatrix]
  have hedge9 : graphEdgeCost se3ExampleCostMatrix se3ExampleTree = 9 := by
    rw [se3ExampleTree, graphEdgeCost_extendRotationGraph, se3RotTree_cost, hbr3]; norm_num
  have hpat6 : patternCost se3ExampleCostMatrix (graphPattern se3ExampleTree) = 6 := by
    rw [se3ExampleTree,
      se3ExampleCostMatrix_isSECostMatrix.patternCost_graphPattern_extendRotationGraph,
      se3RotTree_cost, hbr3]; norm_num
  exact ⟨hOut, hconT, hctrlT, hedge9, hpat6, fun Λ' hΛ' ↦ hpat6 ▸ hmin_pat Λ' hΛ'⟩
end WitnessSE3
end Papers.arxiv_2310_00589
