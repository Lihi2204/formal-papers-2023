module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjin Li, "A General Space of Belief
   Updates for Model Misspecification in Bayesian Networks", arXiv:2311.05248 (v1),
   https://arxiv.org/abs/2311.05248. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05248.Modules
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Decisions, Decision Sets, and Enumeration

This module formalizes Section 2.3 (`\label{decision_sets}`) and Section 3.1 (Algorithm 1
decision enumeration proposition, `main.tex:185-191`) of Tianjin Li, *A General Space of Belief
Updates for Model Misspecification in Bayesian Networks* (`arXiv:2311.05248v1`).

## Main declarations

- `Papers.«arxiv-2311.05248».paramModuleAt`,
  `Papers.«arxiv-2311.05248».paramModuleRank`,
  `Papers.«arxiv-2311.05248».paramModuleAt_eq_of_isTopologicalOrdering`
- `Papers.«arxiv-2311.05248».ParamDecision`, `Papers.«arxiv-2311.05248».DecisionSet`
  (Definition 4, `main.tex:164-173`)
- `Papers.«arxiv-2311.05248».card_decisionPartitions`,
  `Papers.«arxiv-2311.05248».card_decisionsWithPartition`,
  `Papers.«arxiv-2311.05248».card_paramDecision`
  (Algorithm 1 Proposition, `main.tex:185-191`)

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Section 2.3 notation (`main.tex:162`): `paramModuleAt`, `paramModuleRank`
  - Definition 4 (`main.tex:164-173`): `ParamDecision`, `DecisionSet`
  - Proposition (`main.tex:185-191`): `card_decisionPartitions`, `card_decisionsWithPartition`

## Formalization notes

Note that `main.tex:167` writes `V(D_\theta) = (v_1, \dots, v_{\lvert\mathcal{M}\rvert})`,
which from the surrounding text (`\mathcal{M}_\theta`, `1 \le x_\theta \le`, and
the enumeration proposition `2^{\lvert\mathcal{M}_\theta\rvert - 1}`) denotes
`\lvert\mathcal{M}_\theta\rvert`.
-/

public section

namespace Papers.arxiv_2311_05248

section ParamModuleOrdering

variable {V : Type*} [DecidableEq V]

/-- The set of topological positions `S.symm B` occupied by modules in `moduleSetOfParam D X P θ`.
-/
noncomputable def paramRankFinset (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (θ : V) :
    Finset (Fin (Fintype.card P.parts)) :=
  (moduleSetOfParam D X P θ).image S.symm

/-- Cardinality of `paramRankFinset` equals `(moduleSetOfParam D X P θ).card`. -/
@[simp] theorem card_paramRankFinset (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (θ : V) :
    (paramRankFinset D X P S θ).card = (moduleSetOfParam D X P θ).card := by
  dsimp only [paramRankFinset]
  exact Finset.card_image_of_injective _ S.symm.injective

/-- Membership characterization for `paramRankFinset`. -/
@[simp] theorem mem_paramRankFinset_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {θ : V} {k : Fin (Fintype.card P.parts)} :
    k ∈ paramRankFinset D X P S θ ↔ S k ∈ moduleSetOfParam D X P θ := by
  dsimp only [paramRankFinset]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩; simpa using hB
  · intro hS; exact ⟨S k, hS, S.symm_apply_apply k⟩

/-- Canonical enumeration `M_θ^{(1)}, ..., M_θ^{(|\mathcal{M}_\theta|)}` (0-indexed by `Fin`) of
the modules containing `θ` in topological order `S`. -/
noncomputable def paramModuleAt (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (θ : V) :
    Fin (moduleSetOfParam D X P θ).card → P.parts := fun i ↦
  S ((paramRankFinset D X P S θ).orderIsoOfFin (card_paramRankFinset D X P S θ) i).1

/-- `paramModuleAt` always lands in `moduleSetOfParam D X P θ`. -/
theorem paramModuleAt_mem (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (θ : V)
    (i : Fin (moduleSetOfParam D X P θ).card) :
    paramModuleAt D X P S θ i ∈ moduleSetOfParam D X P θ := by
  dsimp only [paramModuleAt]
  exact mem_paramRankFinset_iff.mp
    ((paramRankFinset D X P S θ).orderIsoOfFin (card_paramRankFinset D X P S θ) i).2

@[simp] theorem mem_moduleVertices_paramModuleAt (D : Digraph V) (X : Finset V)
    (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts) (θ : V)
    (i : Fin (moduleSetOfParam D X P θ).card) :
    θ ∈ moduleVertices D X (paramModuleAt D X P S θ i).1 :=
  mem_moduleSetOfParam_iff.mp (paramModuleAt_mem D X P S θ i)

/-- `paramModuleAt` is strictly order-preserving with respect to `S.symm`. -/
theorem paramModuleAt_strictMono (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (θ : V) :
    ∀ ⦃i j : Fin (moduleSetOfParam D X P θ).card⦄,
      i < j ↔ S.symm (paramModuleAt D X P S θ i) < S.symm (paramModuleAt D X P S θ j) := by
  intro i j
  dsimp only [paramModuleAt]
  simp only [Equiv.symm_apply_apply]
  let hiso := (paramRankFinset D X P S θ).orderIsoOfFin (card_paramRankFinset D X P S θ)
  exact ⟨fun h ↦ Subtype.coe_lt_coe.mpr (hiso.lt_iff_lt.mpr h),
    fun h ↦ hiso.lt_iff_lt.mp ((Subtype.coe_lt_coe (x := hiso i) (y := hiso j)).mp h)⟩

/-- `paramModuleAt` is injective. -/
theorem paramModuleAt_injective (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (θ : V) :
    Function.Injective (paramModuleAt D X P S θ) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := (paramModuleAt_strictMono D X P S θ).mp hlt
    rw [hij] at this
    exact absurd this (lt_irrefl _)
  · rfl
  · have := (paramModuleAt_strictMono D X P S θ).mp hgt
    rw [hij] at this
    exact absurd this (lt_irrefl _)

/-- `paramModuleAt` surjects onto `moduleSetOfParam D X P θ`. -/
theorem exists_paramModuleAt_eq {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {θ : V} {B : P.parts}
    (hB : B ∈ moduleSetOfParam D X P θ) :
    ∃ i : Fin (moduleSetOfParam D X P θ).card, paramModuleAt D X P S θ i = B := by
  have hk : S.symm B ∈ paramRankFinset D X P S θ := mem_paramRankFinset_iff.mpr (by simpa using hB)
  let iso := (paramRankFinset D X P S θ).orderIsoOfFin (card_paramRankFinset D X P S θ)
  refine ⟨iso.symm ⟨S.symm B, hk⟩, ?_⟩
  dsimp only [paramModuleAt]
  have h1 : (iso (iso.symm ⟨S.symm B, hk⟩)).1 = S.symm B := by simp [iso]
  rw [h1, Equiv.apply_symm_apply]

/-- Canonical rank `y_{B,θ}` of a module `B ∈ moduleSetOfParam D X P θ` in topological order `S`.
-/
noncomputable def paramModuleRank (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (θ : V) {B : P.parts}
    (hB : B ∈ moduleSetOfParam D X P θ) : Fin (moduleSetOfParam D X P θ).card :=
  (exists_paramModuleAt_eq (S := S) hB).choose

/-- Evaluating `paramModuleAt` at `paramModuleRank` recovers `B`. -/
@[simp] theorem paramModuleAt_paramModuleRank {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {θ : V} {B : P.parts}
    (hB : B ∈ moduleSetOfParam D X P θ) :
    paramModuleAt D X P S θ (paramModuleRank D X P S θ hB) = B :=
  (exists_paramModuleAt_eq (S := S) hB).choose_spec

/-- Applying `paramModuleRank` to `paramModuleAt` recovers `i`. -/
@[simp] theorem paramModuleRank_paramModuleAt {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {θ : V}
    (i : Fin (moduleSetOfParam D X P θ).card)
    (hi : paramModuleAt D X P S θ i ∈ moduleSetOfParam D X P θ :=
      paramModuleAt_mem D X P S θ i) :
    paramModuleRank D X P S θ hi = i :=
  paramModuleAt_injective D X P S θ (paramModuleAt_paramModuleRank hi)

private lemma equiv_fin_eq_id_of_strictMono {n : ℕ} (σ : Fin n ≃ Fin n)
    (hσ : ∀ i j : Fin n, i < j → σ i < σ j) (i : Fin n) : σ i = i := by
  have hle : ∀ (τ : Fin n ≃ Fin n), (∀ a b : Fin n, a < b → τ a < τ b) →
      ∀ k (hk : k < n), k ≤ (τ ⟨k, hk⟩ : ℕ) := by
    intro τ hτ k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hlt : τ ⟨k, hk'⟩ < τ ⟨k + 1, hk⟩ :=
        hτ ⟨k, hk'⟩ ⟨k + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)
  have hsymm_mono : ∀ a b : Fin n, a < b → σ.symm a < σ.symm b := by
    intro a b hab
    by_contra hnot
    rw [not_lt] at hnot
    rcases lt_or_eq_of_le hnot with hlt | heq
    · have h1 := hσ _ _ hlt
      simp only [Equiv.apply_symm_apply] at h1
      exact absurd h1 (not_lt_of_gt hab)
    · have h1 := σ.symm.injective heq
      subst h1
      exact lt_irrefl _ hab
  have h1 : (i : ℕ) ≤ (σ i : ℕ) := hle σ hσ i.1 i.2
  have h2 : (σ i : ℕ) ≤ (σ.symm (σ i) : ℕ) := hle σ.symm hsymm_mono (σ i).1 (σ i).2
  rw [σ.symm_apply_apply] at h2
  exact Fin.ext (le_antisymm h2 h1)

/-- **Topological-order invariance of module ranking for `θ`**: any two distinct modules
containing `θ` intersect at `θ`, so their relative order in `G_M` is fixed across all
topological orderings `S` and `S'` of `G_M`. Hence `paramModuleAt S θ = paramModuleAt S' θ`. -/
theorem paramModuleAt_eq_of_isTopologicalOrdering {D : Digraph V} {X : Finset V}
    {P : Finpartition X} {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S S' : Fin (Fintype.card P.parts) ≃ P.parts}
    (hS : G_M.IsTopologicalOrdering S) (hS' : G_M.IsTopologicalOrdering S') (θ : V) :
    paramModuleAt D X P S θ = paramModuleAt D X P S' θ := by
  let n := (moduleSetOfParam D X P θ).card
  rcases (isDirectedModuleGraph_iff D X P).mp hGM with ⟨horient, hacyc⟩
  have hrel : ∀ {A B : P.parts},
      A ∈ moduleSetOfParam D X P θ → B ∈ moduleSetOfParam D X P θ →
      (S.symm A < S.symm B ↔ S'.symm A < S'.symm B) := by
    intro A B hA hB
    by_cases hAB : A = B
    · subst hAB; simp
    · have hadjH : (undirectedModuleGraph D X P).Adj A B := by
        rw [undirectedModuleGraph_adj]
        exact ⟨hAB, Set.not_disjoint_iff.mpr
          ⟨θ, mem_moduleSetOfParam_iff.mp hA, mem_moduleSetOfParam_iff.mp hB⟩⟩
      rcases horient.adj_or_adj_of_adj hadjH with hdir | hdir
      · have h1 := (hacyc.isTopologicalOrdering_iff_adj_imp_lt.mp hS) hdir
        have h2 := (hacyc.isTopologicalOrdering_iff_adj_imp_lt.mp hS') hdir
        exact iff_of_true h1 h2
      · have h1 := (hacyc.isTopologicalOrdering_iff_adj_imp_lt.mp hS) hdir
        have h2 := (hacyc.isTopologicalOrdering_iff_adj_imp_lt.mp hS') hdir
        exact iff_of_false (lt_asymm h1) (lt_asymm h2)
  let f := paramModuleAt D X P S θ
  let g := paramModuleAt D X P S' θ
  have hinj_f := paramModuleAt_injective D X P S θ
  have hinj_g := paramModuleAt_injective D X P S' θ
  have hmem : ∀ i : Fin n, ∃ j : Fin n, g j = f i :=
    fun i ↦ exists_paramModuleAt_eq (paramModuleAt_mem D X P S θ i)
  have hmem' : ∀ j : Fin n, ∃ i : Fin n, f i = g j :=
    fun j ↦ exists_paramModuleAt_eq (paramModuleAt_mem D X P S' θ j)
  let e : Fin n ≃ Fin n :=
    { toFun := fun i ↦ (hmem i).choose
      invFun := fun j ↦ (hmem' j).choose
      left_inv := fun i ↦ hinj_f (by
        have h1 : g (hmem i).choose = f i := (hmem i).choose_spec
        have h2 : f (hmem' (hmem i).choose).choose = g (hmem i).choose :=
          (hmem' (hmem i).choose).choose_spec
        exact h2.trans h1)
      right_inv := fun j ↦ hinj_g (by
        have h1 : f (hmem' j).choose = g j := (hmem' j).choose_spec
        have h2 : g (hmem (hmem' j).choose).choose = f (hmem' j).choose :=
          (hmem (hmem' j).choose).choose_spec
        exact h2.trans h1) }
  have hmono : ∀ i j : Fin n, i < j → e i < e j := by
    intro i j hij
    have hi_lt : S.symm (f i) < S.symm (f j) := (paramModuleAt_strictMono D X P S θ).mp hij
    have hi_lt' : S'.symm (f i) < S'.symm (f j) :=
      (hrel (paramModuleAt_mem D X P S θ i) (paramModuleAt_mem D X P S θ j)).mp hi_lt
    have he_eq : ∀ k, g (e k) = f k := fun k ↦ (hmem k).choose_spec
    rw [← he_eq i, ← he_eq j] at hi_lt'
    exact (paramModuleAt_strictMono D X P S' θ).mpr hi_lt'
  funext i
  have hfe := (hmem i).choose_spec
  change g (e i) = f i at hfe
  rw [equiv_fin_eq_id_of_strictMono e hmono i] at hfe
  exact hfe.symm

end ParamModuleOrdering

section DecisionDefinitions

/-- **Parameter decision** `(D_\theta, x_\theta)` (Definition 4, `main.tex:164-173`):
for a parameter occurring in `m` modules (`[NeZero m]`), a bipartite simple graph `graph` on
`Fin m` with vertex bipartition `(updateVerts, condVerts)` and distinguished index `keepIdx`
such that `0 ∈ updateVerts`, `keepIdx ∈ updateVerts`, and every vertex `i ∈ condVerts` has a
unique neighbor in `graph` which precedes `i` in `Fin m`. -/
structure ParamDecision (m : ℕ) [NeZero m] where
  /-- Bipartite graph `D_θ` on `Fin m`. -/
  graph : SimpleGraph (Fin m)
  /-- Vertices in `T_θ` (update positions). -/
  updateVerts : Finset (Fin m)
  /-- Vertices in `C_θ` (conditioning positions). -/
  condVerts : Finset (Fin m)
  /-- Index `x_θ` (0-based) of the module keeping the main parameter `θ`. -/
  keepIdx : Fin m
  /-- `{T_θ, C_θ}` is a bipartition of `D_θ`. -/
  isBipartiteWith : graph.IsBipartiteWith (updateVerts : Set (Fin m)) (condVerts : Set (Fin m))
  /-- `T_θ` and `C_θ` are disjoint. -/
  disjoint_verts : Disjoint updateVerts condVerts
  /-- `T_θ` and `C_θ` cover all vertices `Fin m`. -/
  union_eq_univ : updateVerts ∪ condVerts = Finset.univ
  /-- The first module `v₁` (`0`) lies in `T_θ`. -/
  zero_mem : (0 : Fin m) ∈ updateVerts
  /-- The kept module `v_{x_θ}` lies in `T_θ`. -/
  keepIdx_mem : keepIdx ∈ updateVerts
  /-- Every vertex in `C_θ` has precisely one neighbor in `D_θ`. -/
  unique_neighbor : ∀ i ∈ condVerts, ∃! j : Fin m, graph.Adj i j
  /-- The unique neighbor of any vertex `v_i ∈ C_θ` has strictly smaller index `j < i`. -/
  neighbor_lt : ∀ i ∈ condVerts, ∀ j : Fin m, graph.Adj i j → j < i

/-- In any `ParamDecision m`, `condVerts` equals `updateVertsᶜ`. -/
@[simp] theorem ParamDecision.condVerts_eq_compl {m : ℕ} [NeZero m] (d : ParamDecision m) :
    d.condVerts = d.updateVertsᶜ := by
  ext i
  rw [Finset.mem_compl]
  constructor
  · intro hiC hiT
    exact Finset.disjoint_left.mp d.disjoint_verts hiT hiC
  · intro hnot
    have hmem : i ∈ d.updateVerts ∪ d.condVerts := by rw [d.union_eq_univ]; exact Finset.mem_univ i
    exact (Finset.mem_union.mp hmem).resolve_left hnot

/-- Extensionality for `ParamDecision m` via `graph`, `updateVerts`, and `keepIdx`. -/
@[ext] theorem ParamDecision.ext {m : ℕ} [NeZero m] {d₁ d₂ : ParamDecision m}
    (hg : d₁.graph = d₂.graph) (hT : d₁.updateVerts = d₂.updateVerts)
    (hx : d₁.keepIdx = d₂.keepIdx) : d₁ = d₂ := by
  have hC : d₁.condVerts = d₂.condVerts := by simp [ParamDecision.condVerts_eq_compl, hT]
  cases d₁; cases d₂
  simp only [mk.injEq]
  exact ⟨hg, hT, hC, hx⟩

/-- For any vertex `i ∈ d.condVerts`, its unique neighbor in `d.graph` belongs to
`d.updateVerts` and has strictly smaller index. -/
noncomputable def ParamDecision.condSource {m : ℕ} [NeZero m] (d : ParamDecision m)
    {i : Fin m} (hi : i ∈ d.condVerts) : {j : d.updateVerts // j.1 < i} :=
  let j := (d.unique_neighbor i hi).choose
  have hadj : d.graph.Adj i j := ((d.unique_neighbor i hi).choose_spec).1
  have hjT : j ∈ d.updateVerts :=
    ((d.isBipartiteWith.mem_of_adj hadj).resolve_left fun h ↦
      Finset.disjoint_left.mp d.disjoint_verts h.1 hi).2
  have hjlt : j < i := d.neighbor_lt i hi j hadj
  ⟨⟨j, hjT⟩, hjlt⟩

@[simp] theorem ParamDecision.adj_condSource {m : ℕ} [NeZero m] (d : ParamDecision m)
    {i : Fin m} (hi : i ∈ d.condVerts) :
    d.graph.Adj i (d.condSource hi).1.1 :=
  ((d.unique_neighbor i hi).choose_spec).1

theorem ParamDecision.eq_condSource_of_adj {m : ℕ} [NeZero m] (d : ParamDecision m)
    {i j : Fin m} (hi : i ∈ d.condVerts) (hadj : d.graph.Adj i j) :
    j = (d.condSource hi).1.1 :=
  ((d.unique_neighbor i hi).choose_spec).2 j hadj

/-- Every vertex `i ∈ d.condVerts` satisfies `i ≠ 0`. -/
theorem ParamDecision.ne_zero_of_mem_condVerts {m : ℕ} [NeZero m] (d : ParamDecision m)
    {i : Fin m} (hi : i ∈ d.condVerts) : i ≠ 0 := by
  rintro rfl
  rw [d.condVerts_eq_compl, Finset.mem_compl] at hi
  exact hi d.zero_mem

/-- For `m = 1` (parameters appearing in a single module `\doubleunderline{\Theta}`), there is a
unique valid `ParamDecision 1`. -/
instance instUniqueParamDecisionOne : Unique (ParamDecision 1) where
  default :=
    { graph := ⊥
      updateVerts := Finset.univ
      condVerts := ∅
      keepIdx := 0
      isBipartiteWith := ⟨by simp, fun _ _ h ↦ False.elim h⟩
      disjoint_verts := Finset.disjoint_empty_right _
      union_eq_univ := by simp
      zero_mem := Finset.mem_univ _
      keepIdx_mem := Finset.mem_univ _
      unique_neighbor := fun i hi ↦ by simp at hi
      neighbor_lt := fun i hi ↦ by simp at hi }
  uniq d := by
    apply ParamDecision.ext
    · ext a b
      fin_cases a; fin_cases b
      simp
    · ext a
      fin_cases a
      simpa using d.zero_mem
    · exact Subsingleton.elim _ _

/-- **Decision set** `\mathcal{D}` (Definition 4, `main.tex:171`): an assignment of a valid
`ParamDecision` to every non-isolated hidden parameter `θ ∈ Θ \ Θ_S`. -/
abbrev DecisionSet {V : Type*} [DecidableEq V] (D : Digraph V) (X : Finset V) (P : Finpartition X) :
    Type _ :=
  ∀ (θ : V), θ ∉ X → ∀ [NeZero (moduleSetOfParam D X P θ).card],
    ParamDecision (moduleSetOfParam D X P θ).card

end DecisionDefinitions

section Enumeration

private def partitionContainsZeroEquiv (m : ℕ) [NeZero m] :
    {T : Finset (Fin m) // (0 : Fin m) ∈ T} ≃ Finset {i : Fin m // i ≠ 0} where
  toFun T := (Finset.univ.filter fun i : {i : Fin m // i ≠ 0} ↦ i.1 ∈ T.1)
  invFun S := ⟨insert 0 (S.map ⟨Subtype.val, Subtype.val_injective⟩), Finset.mem_insert_self _ _⟩
  left_inv T := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, Subtype.exists]
    constructor
    · rintro (rfl | ⟨a, _, haT, rfl⟩)
      · exact T.2
      · exact haT
    · intro hiT
      by_cases h0 : i = 0
      · exact Or.inl h0
      · exact Or.inr ⟨i, h0, hiT, rfl⟩
  right_inv S := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, Subtype.exists]
    constructor
    · rintro (h0 | ⟨a, ha, haS, heq⟩)
      · exact absurd h0 hi
      · subst heq; exact haS
    · intro hiS
      exact Or.inr ⟨i, hi, hiS, rfl⟩

/-- **Algorithm 1 Proposition, Part 1** (`main.tex:185-186`): for a parameter occurring in `m ≥ 1`
modules, the number of valid partitions `{T_θ, C_θ}` (with `v₁ ∈ T_θ`) is `2 ^ (m - 1)`. -/
theorem card_decisionPartitions (m : ℕ) [NeZero m] :
    Fintype.card {T : Finset (Fin m) // (0 : Fin m) ∈ T} = 2 ^ (m - 1) := by
  rw [Fintype.card_congr (partitionContainsZeroEquiv m), Fintype.card_finset]
  have hcard : Fintype.card {i : Fin m // i ≠ 0} = m - 1 := by
    have hcomp := Fintype.card_subtype_compl (fun i : Fin m ↦ i = 0)
    have heq : Fintype.card {i : Fin m // i = 0} = 1 := by simp
    change Fintype.card {i : Fin m // i ≠ 0} =
      Fintype.card (Fin m) - Fintype.card {i : Fin m // i = 0} at hcomp
    rw [hcomp, heq, Fintype.card_fin]
  rw [hcard]

/-- Type of valid parameter decisions having a prescribed update set `T`. -/
abbrev DecisionsWithPartition (m : ℕ) [NeZero m] (T : Finset (Fin m)) : Type :=
  {d : ParamDecision m // d.updateVerts = T}

private def mkDecisionOfChoice {m : ℕ} [NeZero m] {T : Finset (Fin m)} (h0 : (0 : Fin m) ∈ T)
    (xf : ↥T × (∀ i : ↥Tᶜ, {j : ↥T // j.1 < i.1})) : ParamDecision m :=
  let G : SimpleGraph (Fin m) :=
    { Adj := fun a b ↦
        (∃ ha : a ∈ Tᶜ, (xf.2 ⟨a, ha⟩).1.1 = b) ∨
          (∃ hb : b ∈ Tᶜ, (xf.2 ⟨b, hb⟩).1.1 = a)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨ha, heq⟩ | ⟨ha, heq⟩
        · have hmemT : a ∈ T := heq ▸ (xf.2 ⟨a, ha⟩).1.2
          exact Finset.mem_compl.mp ha hmemT
        · have hmemT : a ∈ T := heq ▸ (xf.2 ⟨a, ha⟩).1.2
          exact Finset.mem_compl.mp ha hmemT⟩ }
  { graph := G
    updateVerts := T
    condVerts := Tᶜ
    keepIdx := xf.1.1
    isBipartiteWith :=
      { disjoint := by rw [Finset.coe_compl]; exact disjoint_compl_right
        mem_of_adj := fun {a b} hab ↦ by
          rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
          · exact Or.inr ⟨ha, (xf.2 ⟨a, ha⟩).1.2⟩
          · exact Or.inl ⟨(xf.2 ⟨b, hb⟩).1.2, hb⟩ }
    disjoint_verts := disjoint_compl_right
    union_eq_univ := Finset.union_compl _
    zero_mem := h0
    keepIdx_mem := xf.1.2
    unique_neighbor := fun i hi ↦ by
      refine ⟨(xf.2 ⟨i, hi⟩).1.1, Or.inl ⟨hi, rfl⟩, fun j hj ↦ ?_⟩
      rcases hj with ⟨_, rfl⟩ | ⟨hjC, hji⟩
      · rfl
      · exact absurd (hji ▸ (xf.2 ⟨j, hjC⟩).1.2) (Finset.mem_compl.mp hi)
    neighbor_lt := fun i hi j hj ↦ by
      rcases hj with ⟨_, rfl⟩ | ⟨hjC, hji⟩
      · exact (xf.2 ⟨i, hi⟩).2
      · exact absurd (hji ▸ (xf.2 ⟨j, hjC⟩).1.2) (Finset.mem_compl.mp hi) }

/-- Equivalence between `DecisionsWithPartition m T` and choices of `keepIdx ∈ T` together with a
predecessor in `T` for every `i ∈ Tᶜ`. -/
noncomputable def decisionsWithPartitionEquiv {m : ℕ} [NeZero m]
    {T : Finset (Fin m)} (h0 : (0 : Fin m) ∈ T) :
    DecisionsWithPartition m T ≃ ↥T × (∀ i : ↥Tᶜ, {j : ↥T // j.1 < i.1}) where
  toFun d :=
    (⟨d.1.keepIdx, Finset.mem_of_subset (subset_of_eq d.2) d.1.keepIdx_mem⟩,
      fun i ↦
        have hiC : i.1 ∈ d.1.condVerts := by
          rw [d.1.condVerts_eq_compl, d.2]; exact i.2
        let src := d.1.condSource hiC
        ⟨⟨src.1.1, Finset.mem_of_subset (subset_of_eq d.2) src.1.2⟩, src.2⟩)
  invFun xf := ⟨mkDecisionOfChoice h0 xf, rfl⟩
  left_inv d := by
    apply Subtype.ext
    apply ParamDecision.ext
    · ext a b
      have hC_eq : d.1.condVerts = Tᶜ := by rw [d.1.condVerts_eq_compl, d.2]
      constructor
      · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
        · exact d.1.adj_condSource (Finset.mem_of_subset (subset_of_eq hC_eq.symm) ha)
        · exact (d.1.adj_condSource (Finset.mem_of_subset (subset_of_eq hC_eq.symm) hb)).symm
      · intro hadj
        rcases d.1.isBipartiteWith.mem_of_adj hadj with ⟨haT, hbC⟩ | ⟨haC, hbT⟩
        · right
          have hbC' : b ∈ Tᶜ := Finset.mem_of_subset (subset_of_eq hC_eq) hbC
          refine ⟨hbC', ?_⟩
          exact (d.1.eq_condSource_of_adj hbC hadj.symm).symm
        · left
          have haC' : a ∈ Tᶜ := Finset.mem_of_subset (subset_of_eq hC_eq) haC
          refine ⟨haC', ?_⟩
          exact (d.1.eq_condSource_of_adj haC hadj).symm
    · exact d.2.symm
    · rfl
  right_inv xf := by
    apply Prod.ext
    · rfl
    · funext i
      apply Subtype.ext
      apply Subtype.ext
      exact ((mkDecisionOfChoice h0 xf).eq_condSource_of_adj i.2 (Or.inl ⟨i.2, rfl⟩)).symm

/-- Equivalence decomposing `ParamDecision m` by its update set `updateVerts`. -/
noncomputable def paramDecisionPartitionEquiv (m : ℕ) [NeZero m] :
    ParamDecision m ≃ Σ T : {T : Finset (Fin m) // (0 : Fin m) ∈ T},
      DecisionsWithPartition m T.1 where
  toFun d := ⟨⟨d.updateVerts, d.zero_mem⟩, ⟨d, rfl⟩⟩
  invFun s := s.2.1
  left_inv _ := rfl
  right_inv s := by
    rcases s with ⟨⟨T, hT⟩, ⟨d, hd⟩⟩
    dsimp only
    have hEq : (⟨d.updateVerts, d.zero_mem⟩ : {T : Finset (Fin m) // (0 : Fin m) ∈ T}) =
        ⟨T, hT⟩ := Subtype.ext hd
    refine Sigma.ext hEq ?_
    dsimp only at hd
    subst hd
    rfl

/-- `Fintype` instance on `ParamDecision m` via partitioning on `updateVerts`. -/
noncomputable instance instFintypeParamDecision (m : ℕ) [NeZero m] :
    Fintype (ParamDecision m) := by
  classical
  let e : ParamDecision m ≃ Σ T : {T : Finset (Fin m) // (0 : Fin m) ∈ T},
      ↥T.1 × (∀ i : ↥T.1ᶜ, {j : ↥T.1 // j.1 < i.1}) :=
    (paramDecisionPartitionEquiv m).trans (Equiv.sigmaCongrRight fun T ↦
      decisionsWithPartitionEquiv T.2)
  exact Fintype.ofEquiv _ e.symm

/-- **Algorithm 1 Proposition, Part 2** (`main.tex:187-191`): for any fixed partition `{T_θ, C_θ}`
(with `v₁ ∈ T_θ`), the number of valid decisions `(D_θ, x_θ)` is
`|T_θ| * ∏ v_i ∈ C_θ, |{v_j ∈ T_θ | j < i}|`. -/
theorem card_decisionsWithPartition {m : ℕ} [NeZero m] {T : Finset (Fin m)}
    [Fintype (DecisionsWithPartition m T)] (h0 : (0 : Fin m) ∈ T) :
    Fintype.card (DecisionsWithPartition m T) =
      T.card * ∏ i ∈ Tᶜ, (T.filter (· < i)).card := by
  classical
  rw [Fintype.card_congr (decisionsWithPartitionEquiv h0), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_pi]
  congr 1
  have hterm : ∀ i : ↥Tᶜ, Fintype.card {j : ↥T // j.1 < i.1} = (T.filter (· < i.1)).card := by
    intro i
    let e : {j : ↥T // j.1 < i.1} ≃ ↥(T.filter (· < i.1)) :=
      { toFun := fun j ↦ ⟨j.1.1, Finset.mem_filter.mpr ⟨j.1.2, j.2⟩⟩
        invFun := fun j ↦ ⟨⟨j.1, (Finset.mem_filter.mp j.2).1⟩, (Finset.mem_filter.mp j.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  simp_rw [hterm]
  exact Finset.prod_coe_sort Tᶜ (fun i ↦ (T.filter (· < i)).card)

/-- Total number of valid parameter decisions for a parameter in `m ≥ 1` modules, summed over
all partitions `{T_θ, C_θ}` with `v₁ ∈ T_θ`. -/
theorem card_paramDecision (m : ℕ) [NeZero m] :
    Fintype.card (ParamDecision m) =
      ∑ T : {T : Finset (Fin m) // (0 : Fin m) ∈ T},
        T.1.card * ∏ i ∈ T.1ᶜ, (T.1.filter (· < i)).card := by
  classical
  rw [Fintype.card_congr (paramDecisionPartitionEquiv m), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun T _ ↦ card_decisionsWithPartition T.2

/-- Every shared parameter `θ ∈ \underline{\Theta}` belongs to at least one module
(indeed at least two). -/
instance instNeZeroCardModuleSetOfSharedParam {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} {P : Finpartition X} (θ : sharedParams D X P) :
    NeZero (moduleSetOfParam D X P θ.1).card :=
  ⟨by have h2 := (mem_sharedParams_iff.mp θ.2).2; omega⟩

/-- Restricting a `DecisionSet` to shared parameters (`\underline{\Theta}`, appearing in at least
two modules) yields an equivalence, since singleton-module parameters (`m = 1`) have a unique
decision and isolated parameters (`m = 0`) are excluded. -/
noncomputable def decisionSetEquivShared {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (P : Finpartition X) :
    DecisionSet D X P ≃
      ∀ θ : sharedParams D X P, ParamDecision (moduleSetOfParam D X P θ.1).card where
  toFun 𝒟 θ := 𝒟 θ.1 (mem_sharedParams_iff.mp θ.2).1
  invFun f θ hθX _ :=
    if h2 : 2 ≤ (moduleSetOfParam D X P θ).card then
      f ⟨θ, mem_sharedParams_iff.mpr ⟨hθX, h2⟩⟩
    else
      { graph := ⊥
        updateVerts := Finset.univ
        condVerts := ∅
        keepIdx := 0
        isBipartiteWith := ⟨by simp, fun _ _ h ↦ False.elim h⟩
        disjoint_verts := Finset.disjoint_empty_right _
        union_eq_univ := by simp
        zero_mem := Finset.mem_univ _
        keepIdx_mem := Finset.mem_univ _
        unique_neighbor := fun i hi ↦ by simp at hi
        neighbor_lt := fun i hi ↦ by simp at hi }
  left_inv 𝒟 := by
    funext θ hθX hne
    by_cases h2 : 2 ≤ (moduleSetOfParam D X P θ).card
    · simp only [dite_eq_left h2]
    · simp only [dite_eq_right h2]
      have h1 : (moduleSetOfParam D X P θ).card = 1 := by
        have hnz := NeZero.ne (moduleSetOfParam D X P θ).card
        omega
      have hsub : ∀ a b : Fin (moduleSetOfParam D X P θ).card, a = b := fun a b ↦
        Fin.ext (by have := a.isLt; have := b.isLt; omega)
      apply ParamDecision.ext
      · ext a b
        have heq : a = b := hsub a b
        subst heq
        simp
      · ext a
        have heq : a = 0 := hsub a 0
        subst heq
        simpa using (𝒟 θ hθX).zero_mem
      · exact hsub _ _
  right_inv f := by
    funext θ
    have h2 : 2 ≤ (moduleSetOfParam D X P θ.1).card := (mem_sharedParams_iff.mp θ.2).2
    simp only [dite_eq_left h2]

/-- `Fintype` instance on `DecisionSet D X P` for finite `V`. -/
noncomputable instance instFintypeDecisionSet {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (P : Finpartition X) :
    Fintype (DecisionSet D X P) := by
  classical
  exact Fintype.ofEquiv _ (decisionSetEquivShared D X P).symm

/-- Total number of valid decision sets equals the product of decision counts over all shared
parameters `θ ∈ \underline{\Theta}` (`main.tex:185-193`). -/
theorem card_decisionSet {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) (P : Finpartition X) :
    Fintype.card (DecisionSet D X P) =
      ∏ θ : sharedParams D X P, Fintype.card (ParamDecision (moduleSetOfParam D X P θ.1).card) := by
  classical
  rw [Fintype.card_congr (decisionSetEquivShared D X P), Fintype.card_pi]

end Enumeration

end Papers.arxiv_2311_05248
