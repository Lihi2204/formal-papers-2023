module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvador Pineda, Juan Miguel Morales,
   Álvaro Porras, Concepción Domínguez, "Tight Big-Ms for Optimal Transmission Switching",
   arXiv:2306.02784, https://arxiv.org/abs/2306.02784v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

/-!
# DC Optimal Transmission Switching Carriers and Operators

This module defines the canonical data structures, feasible regions, big-M operators, and
non-switchable shortest-path distance used in Pineda, Morales, Porras, and Domínguez
(`arXiv:2306.02784v2`, Section II), building on `DirectedMultigraph` and
`Optimization.{IsBinary, BigMUpper, BigMLower}`.

## Main declarations

- `DirectionalCap`, `PowerGrid`, `PowerGrid.toDirectedMultigraph`, `SwitchingDispatch`,
  `TighteningVariant`.
- `genCost`, `IsBinarySwitch`, `IsRelaxedSwitch`, `SatisfiesCoreConstraints`, `minlpFeasibleSet`,
  `SatisfiesBigM`, `relaxedSet`, `mipFeasibleSet`, `switchOffSet`, `switchOnSet`, `costSet`.
- `IsValidBigMOn`, `IsValidBigM`.
- `nonSwitchableGraph`, `DirectedLineWalk`, `walkCost`, `shortestPathDist`, `spBounds`, `optBigM`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2306.02784v2`, Section II):
- `\label{eq:OTS_NP}` (1a)–(1i): `PowerGrid`, `SwitchingDispatch`, `genCost`, `minlpFeasibleSet`.
- `\label{eq:linear}` (2a)–(2b) & `\label{eq:ots_mip}` (3a)–(3b): `SatisfiesBigM`, `relaxedSet`,
  `mipFeasibleSet`, `IsValidBigM`.
- `\label{eq:max}` (4a)–(4b): `switchOffSet`, `optBigM`.
- `\label{eq: big M Fattahi}` (5a)–(5b): `nonSwitchableGraph`, `DirectedLineWalk`, `walkCost`,
  `shortestPathDist`, `spBounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02784

open scoped BigOperators

section Carriers

/-- Forward and backward directional bounds (`M_{nm}, M_{mn}` or `F_{nm}, F_{mn}`) on edges `E`. -/
@[ext]
structure DirectionalCap (E : Type*) where
  /-- Forward bound from `src e` to `dst e`. -/
  fwd : E → ℝ
  /-- Backward bound from `dst e` to `src e`. -/
  bwd : E → ℝ

/-- Symmetric directional bounds formed from a single undirected magnitude `u : E → ℝ`. -/
def DirectionalCap.symm {E : Type*} (u : E → ℝ) : DirectionalCap E where
  fwd := u
  bwd := u

@[simp]
lemma DirectionalCap.symm_fwd {E : Type*} (u : E → ℝ) (e : E) :
    (DirectionalCap.symm u).fwd e = u e := by
  simp only [DirectionalCap.symm]

@[simp]
lemma DirectionalCap.symm_bwd {E : Type*} (u : E → ℝ) (e : E) :
    (DirectionalCap.symm u).bwd e = u e := by
  simp only [DirectionalCap.symm]

instance {E : Type*} : Zero (DirectionalCap E) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ 0⟩

@[simp]
lemma DirectionalCap.zero_fwd {E : Type*} (e : E) : (0 : DirectionalCap E).fwd e = 0 := by
  change (⟨fun _ ↦ (0 : ℝ), fun _ ↦ 0⟩ : DirectionalCap E).fwd e = 0
  rfl

@[simp]
lemma DirectionalCap.zero_bwd {E : Type*} (e : E) : (0 : DirectionalCap E).bwd e = 0 := by
  change (⟨fun _ ↦ (0 : ℝ), fun _ ↦ 0⟩ : DirectionalCap E).bwd e = 0
  rfl

instance {E : Type*} : LE (DirectionalCap E) where
  le a b := (∀ e, a.fwd e ≤ b.fwd e) ∧ (∀ e, a.bwd e ≤ b.bwd e)

lemma DirectionalCap.le_def {E : Type*} (a b : DirectionalCap E) :
    (a ≤ b) = ((∀ e, a.fwd e ≤ b.fwd e) ∧ (∀ e, a.bwd e ≤ b.bwd e)) := by
  rfl

lemma DirectionalCap.le_iff {E : Type*} {a b : DirectionalCap E} :
    a ≤ b ↔ (∀ e, a.fwd e ≤ b.fwd e) ∧ (∀ e, a.bwd e ≤ b.bwd e) := by
  rfl

instance {E : Type*} : PartialOrder (DirectionalCap E) where
  le_refl a := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  le_trans a b c hab hbc :=
    ⟨fun e ↦ le_trans (hab.1 e) (hbc.1 e), fun e ↦ le_trans (hab.2 e) (hbc.2 e)⟩
  le_antisymm a b hab hba := by
    ext e
    · exact le_antisymm (hab.1 e) (hba.1 e)
    · exact le_antisymm (hab.2 e) (hba.2 e)

/-- A DC transmission network with nodes `V`, transmission lines `E`, switchable subset
`switchable`, generator limits and marginal costs, nodal loads, susceptances, line capacities,
and reference slack node. -/
structure PowerGrid (V E : Type*) [Fintype V] [Fintype E] where
  /-- Sending node `n` of directed line index `(n, m)`. -/
  src : E → V
  /-- Receiving node `m` of directed line index `(n, m)`. -/
  dst : E → V
  /-- Subset `ℒ_S ⊆ ℒ` of transmission lines equipped with on/off switches. -/
  switchable : Finset E
  /-- Minimum generator active power output `p̲_n` at each node. -/
  pMin : V → ℝ
  /-- Maximum generator active power output `p̄_n` at each node. -/
  pMax : V → ℝ
  /-- Marginal generation cost `c_n` at each node. -/
  cost : V → ℝ
  /-- Nodal power demand `d_n` at each node. -/
  load : V → ℝ
  /-- Line susceptance `b_{nm} > 0`. -/
  susceptance : E → ℝ
  /-- Baseline directional thermal flow capacities `F_{nm}, F_{mn}`. -/
  cap : DirectionalCap E
  /-- Reference slack node (`θ_1 = 0`). -/
  slack : V
  /-- Every transmission line connects two distinct nodes. -/
  src_ne_dst : ∀ e, src e ≠ dst e
  /-- Every transmission line has strictly positive susceptance. -/
  susceptance_pos : ∀ e, 0 < susceptance e
  /-- Generator lower limits do not exceed upper limits. -/
  pMin_le_pMax : ∀ n, pMin n ≤ pMax n
  /-- Baseline line capacities are nonnegative. -/
  cap_nonneg : (0 : DirectionalCap E) ≤ cap

/-- Underlying directed multigraph of a power grid on buses `V` and transmission lines `E`. -/
def PowerGrid.toDirectedMultigraph {V E : Type*} [Fintype V] [Fintype E]
    (G : PowerGrid V E) : DirectedMultigraph V E where
  src := G.src
  tgt := G.dst

@[simp]
lemma PowerGrid.toDirectedMultigraph_src {V E : Type*} [Fintype V] [Fintype E]
    (G : PowerGrid V E) : G.toDirectedMultigraph.src = G.src := by
  simp only [PowerGrid.toDirectedMultigraph]

@[simp]
lemma PowerGrid.toDirectedMultigraph_tgt {V E : Type*} [Fintype V] [Fintype E]
    (G : PowerGrid V E) : G.toDirectedMultigraph.tgt = G.dst := by
  simp only [PowerGrid.toDirectedMultigraph]

/-- A primal variable assignment `(p, θ, f, x)` for the DC-OTS problem and its relaxations. -/
@[ext]
structure SwitchingDispatch (V E : Type*) where
  /-- Nodal generator active power dispatch `p_n`. -/
  p : V → ℝ
  /-- Nodal voltage phase angles `θ_n`. -/
  theta : V → ℝ
  /-- Directed transmission line power flows `f_{nm}`. -/
  f : E → ℝ
  /-- Line switching variables `x_{nm}` (`{0, 1}` in MINLP/MILP, `[0, 1]` in LP relaxations). -/
  x : E → ℝ

/-- Coordinate projection embedding `SwitchingDispatch V E` into product Euclidean space. -/
def SwitchingDispatch.toProd {V E : Type*} (pt : SwitchingDispatch V E) :
    (V → ℝ) × (V → ℝ) × (E → ℝ) × (E → ℝ) :=
  (pt.p, pt.theta, pt.f, pt.x)

lemma SwitchingDispatch.toProd_def {V E : Type*} (pt : SwitchingDispatch V E) :
    pt.toProd = (pt.p, pt.theta, pt.f, pt.x) := by
  simp only [SwitchingDispatch.toProd]

lemma SwitchingDispatch.toProd_injective {V E : Type*} :
    Function.Injective (SwitchingDispatch.toProd (V := V) (E := E)) := by
  intro a b h
  ext n <;> simp only [SwitchingDispatch.toProd, Prod.mk.injEq] at h
  · exact congrFun h.1 n
  · exact congrFun h.2.1 n
  · exact congrFun h.2.2.1 n
  · exact congrFun h.2.2.2 n

instance {V E : Type*} : TopologicalSpace (SwitchingDispatch V E) :=
  TopologicalSpace.induced SwitchingDispatch.toProd inferInstance

lemma SwitchingDispatch.isInducing_toProd {V E : Type*} :
    Topology.IsInducing (SwitchingDispatch.toProd (V := V) (E := E)) :=
  ⟨rfl⟩

lemma SwitchingDispatch.isClosedEmbedding_toProd {V E : Type*} :
    Topology.IsClosedEmbedding (SwitchingDispatch.toProd (V := V) (E := E)) where
  toIsInducing := SwitchingDispatch.isInducing_toProd
  injective := SwitchingDispatch.toProd_injective
  isClosed_range := by
    have hrange : Set.range (SwitchingDispatch.toProd (V := V) (E := E)) = Set.univ := by
      ext ⟨p, theta, f, x⟩
      exact ⟨fun _ ↦ trivial,
        fun _ ↦ ⟨⟨p, theta, f, x⟩, by simp [SwitchingDispatch.toProd]⟩⟩
    rw [hrange]
    exact isClosed_univ

lemma SwitchingDispatch.continuous_p {V E : Type*} (n : V) :
    Continuous (fun pt : SwitchingDispatch V E ↦ pt.p n) := by
  change Continuous (fun pt : SwitchingDispatch V E ↦ pt.toProd.1 n)
  exact (continuous_apply n).comp
    (continuous_fst.comp SwitchingDispatch.isInducing_toProd.continuous)

lemma SwitchingDispatch.continuous_theta {V E : Type*} (n : V) :
    Continuous (fun pt : SwitchingDispatch V E ↦ pt.theta n) := by
  change Continuous (fun pt : SwitchingDispatch V E ↦ pt.toProd.2.1 n)
  exact (continuous_apply n).comp
    (continuous_fst.comp (continuous_snd.comp SwitchingDispatch.isInducing_toProd.continuous))

lemma SwitchingDispatch.continuous_f {V E : Type*} (e : E) :
    Continuous (fun pt : SwitchingDispatch V E ↦ pt.f e) := by
  change Continuous (fun pt : SwitchingDispatch V E ↦ pt.toProd.2.2.1 e)
  exact (continuous_apply e).comp
    (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp SwitchingDispatch.isInducing_toProd.continuous)))

lemma SwitchingDispatch.continuous_x {V E : Type*} (e : E) :
    Continuous (fun pt : SwitchingDispatch V E ↦ pt.x e) := by
  change Continuous (fun pt : SwitchingDispatch V E ↦ pt.toProd.2.2.2 e)
  exact (continuous_apply e).comp
    (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp SwitchingDispatch.isInducing_toProd.continuous)))

/-- The four variations of Algorithm 1 compared in Section III-C:
- `spOC`: Shortest-Path approach with Original line Capacities (`SP-OC`).
- `spRC`: Shortest-Path approach with Reduced line Capacities (`SP-RC`).
- `btOC`: Bound Tightening approach with Original line Capacities (`BT-OC`).
- `btRC`: Bound Tightening approach with Reduced line Capacities (`BT-RC`). -/
inductive TighteningVariant : Type
  | spOC
  | spRC
  | btOC
  | btRC
  deriving DecidableEq, Repr

end Carriers

section FeasibleSets

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Total electricity generation cost `∑_n c_n p_n` in (1a) / (3a). -/
def genCost (G : PowerGrid V E) (pt : SwitchingDispatch V E) : ℝ :=
  ∑ n : V, G.cost n * pt.p n

lemma genCost_def (G : PowerGrid V E) (pt : SwitchingDispatch V E) :
    genCost G pt = ∑ n : V, G.cost n * pt.p n := by
  simp only [genCost]

lemma continuous_genCost (G : PowerGrid V E) : Continuous (genCost G) := by
  have h : genCost G = fun pt ↦ ∑ n : V, G.cost n * pt.p n := funext (genCost_def G)
  rw [h]
  exact continuous_finsetSum Finset.univ fun n _ ↦
    continuous_const.mul (SwitchingDispatch.continuous_p n)

/-- Integrality condition `x_{nm} ∈ {0, 1}` for switchable lines and `x_{nm} = 1` otherwise. -/
def IsBinarySwitch (G : PowerGrid V E) (x : E → ℝ) : Prop :=
  (∀ e ∈ G.switchable, Optimization.IsBinary (x e)) ∧ ∀ e ∉ G.switchable, x e = 1

lemma isBinarySwitch_def (G : PowerGrid V E) (x : E → ℝ) :
    IsBinarySwitch G x =
      ((∀ e ∈ G.switchable, x e = 0 ∨ x e = 1) ∧ ∀ e ∉ G.switchable, x e = 1) := by
  simp only [IsBinarySwitch, Optimization.isBinary_def]

/-- Continuous relaxation `0 ≤ x_{nm} ≤ 1` for switchable lines and `x_{nm} = 1` otherwise. -/
def IsRelaxedSwitch (G : PowerGrid V E) (x : E → ℝ) : Prop :=
  (∀ e ∈ G.switchable, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ e ∉ G.switchable, x e = 1

lemma isRelaxedSwitch_def (G : PowerGrid V E) (x : E → ℝ) :
    IsRelaxedSwitch G x =
      ((∀ e ∈ G.switchable, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ e ∉ G.switchable, x e = 1) := by
  simp only [IsRelaxedSwitch]

lemma isRelaxedSwitch_iff_isUnitIntervalVec (G : PowerGrid V E) (x : E → ℝ) :
    IsRelaxedSwitch G x ↔ Optimization.IsUnitIntervalVec x ∧ ∀ e ∉ G.switchable, x e = 1 := by
  refine ⟨fun ⟨hsw, hnon⟩ ↦ ⟨fun e ↦ ?_, hnon⟩, fun ⟨hu, hnon⟩ ↦ ⟨fun e _ ↦ hu e, hnon⟩⟩
  by_cases he : e ∈ G.switchable
  · exact hsw e he
  · simp [hnon e he]

lemma IsBinarySwitch.toIsRelaxedSwitch {G : PowerGrid V E} {x : E → ℝ}
    (hx : IsBinarySwitch G x) : IsRelaxedSwitch G x := by
  rw [isBinarySwitch_def] at hx
  rw [isRelaxedSwitch_def]
  refine ⟨fun e he ↦ ?_, hx.2⟩
  rcases hx.1 e he with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Common linear network constraints (1c)–(1h) shared by MINLP, MILP, and LP relaxations:
non-switchable DC flow laws, nodal power balance, generator limits, directional thermal flow
limits, and slack voltage angle `θ_slack = 0`. -/
def SatisfiesCoreConstraints [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (pt : SwitchingDispatch V E) : Prop :=
  (∀ e ∉ G.switchable, pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e))) ∧
  (∀ n : V, (∑ e ∈ G.toDirectedMultigraph.outEdges n, pt.f e) -
      (∑ e ∈ G.toDirectedMultigraph.inEdges n, pt.f e) = pt.p n - G.load n) ∧
  (∀ n : V, G.pMin n ≤ pt.p n ∧ pt.p n ≤ G.pMax n) ∧
  (∀ e ∈ G.switchable, -pt.x e * F.bwd e ≤ pt.f e ∧ pt.f e ≤ pt.x e * F.fwd e) ∧
  (∀ e ∉ G.switchable, -F.bwd e ≤ pt.f e ∧ pt.f e ≤ F.fwd e) ∧
  pt.theta G.slack = 0

lemma satisfiesCoreConstraints_def [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (pt : SwitchingDispatch V E) :
    SatisfiesCoreConstraints G F pt =
      ((∀ e ∉ G.switchable,
          pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e))) ∧
        (∀ n : V, (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = n), pt.f e) -
            (∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = n), pt.f e) = pt.p n - G.load n) ∧
        (∀ n : V, G.pMin n ≤ pt.p n ∧ pt.p n ≤ G.pMax n) ∧
        (∀ e ∈ G.switchable, -pt.x e * F.bwd e ≤ pt.f e ∧ pt.f e ≤ pt.x e * F.fwd e) ∧
        (∀ e ∉ G.switchable, -F.bwd e ≤ pt.f e ∧ pt.f e ≤ F.fwd e) ∧
        pt.theta G.slack = 0) := by
  simp only [SatisfiesCoreConstraints, DirectedMultigraph.outEdges_def,
    DirectedMultigraph.inEdges_def, PowerGrid.toDirectedMultigraph_src,
    PowerGrid.toDirectedMultigraph_tgt]

/-- Nonconvex MINLP DC-OTS feasible set defined by constraints (1b)–(1i). -/
def minlpFeasibleSet [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E) :
    Set (SwitchingDispatch V E) :=
  {pt | SatisfiesCoreConstraints G F pt ∧
    (∀ e ∈ G.switchable,
      pt.f e = pt.x e * G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e))) ∧
    IsBinarySwitch G pt.x}

lemma mem_minlpFeasibleSet_iff [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E)
    (pt : SwitchingDispatch V E) :
    pt ∈ minlpFeasibleSet G F ↔
      SatisfiesCoreConstraints G F pt ∧
      (∀ e ∈ G.switchable,
        pt.f e = pt.x e * G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e))) ∧
      IsBinarySwitch G pt.x := by
  simp only [minlpFeasibleSet, Set.mem_ofPred_eq]

/-- Big-M linear disjunctive constraints (2a)–(2b) on switchable lines, expressed via
`Optimization.BigMUpper` and `Optimization.BigMLower`. -/
def SatisfiesBigM (G : PowerGrid V E) (M : DirectionalCap E)
    (pt : SwitchingDispatch V E) : Prop :=
  ∀ e ∈ G.switchable,
    Optimization.BigMUpper
      (G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e))) (pt.f e) (M.fwd e) (pt.x e) ∧
    Optimization.BigMLower
      (G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e))) (pt.f e) (M.bwd e) (pt.x e)

lemma satisfiesBigM_def (G : PowerGrid V E) (M : DirectionalCap E)
    (pt : SwitchingDispatch V E) :
    SatisfiesBigM G M pt =
      (∀ e ∈ G.switchable,
        G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) -
            M.fwd e * (1 - pt.x e) ≤ pt.f e ∧
          pt.f e ≤
            G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) +
              M.bwd e * (1 - pt.x e)) := by
  simp only [SatisfiesBigM, Optimization.bigMUpper_def, Optimization.bigMLower_def]

/-- Continuous LP relaxation feasible region `ℛ(F, M)` with `0 ≤ x_{nm} ≤ 1`. -/
def relaxedSet [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E) :
    Set (SwitchingDispatch V E) :=
  {pt | SatisfiesCoreConstraints G F pt ∧ SatisfiesBigM G M pt ∧ IsRelaxedSwitch G pt.x}

lemma mem_relaxedSet_iff [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E)
    (pt : SwitchingDispatch V E) :
    pt ∈ relaxedSet G F M ↔
      SatisfiesCoreConstraints G F pt ∧ SatisfiesBigM G M pt ∧ IsRelaxedSwitch G pt.x := by
  simp only [relaxedSet, Set.mem_ofPred_eq]

lemma relaxedSet_eq_inter [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E) :
    relaxedSet G F M =
      {pt | SatisfiesCoreConstraints G F pt} ∩
        ({pt | SatisfiesBigM G M pt} ∩ {pt | IsRelaxedSwitch G pt.x}) := by
  ext pt
  simp only [mem_relaxedSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- Mixed-integer linear DC-OTS feasible set defined by (3b): `ℛ(F, M)` with binary `x`. -/
def mipFeasibleSet [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E) :
    Set (SwitchingDispatch V E) :=
  {pt | pt ∈ relaxedSet G F M ∧ IsBinarySwitch G pt.x}

lemma mem_mipFeasibleSet_iff [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E)
    (pt : SwitchingDispatch V E) :
    pt ∈ mipFeasibleSet G F M ↔ pt ∈ relaxedSet G F M ∧ IsBinarySwitch G pt.x := by
  simp only [mipFeasibleSet, Set.mem_ofPred_eq]

lemma mipFeasibleSet_eq_inter [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E) :
    mipFeasibleSet G F M = relaxedSet G F M ∩ {pt | IsBinarySwitch G pt.x} := by
  ext pt
  simp only [mem_mipFeasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- Hyperplane `𝒳_{nm} := {pt | x_{nm} = 0}` fixing switchable line `e` open. -/
def switchOffSet (_G : PowerGrid V E) (e : E) : Set (SwitchingDispatch V E) :=
  {pt | pt.x e = 0}

lemma switchOffSet_eq (G : PowerGrid V E) (e : E) :
    switchOffSet G e = {pt | pt.x e = 0} := by
  ext pt
  simp only [switchOffSet, Set.mem_ofPred_eq]

@[simp]
lemma mem_switchOffSet_iff (G : PowerGrid V E) (e : E) (pt : SwitchingDispatch V E) :
    pt ∈ switchOffSet G e ↔ pt.x e = 0 := by
  simp only [switchOffSet, Set.mem_ofPred_eq]

/-- Hyperplane `𝒳¹_{nm}` fixing `x_{nm} = 1` when `e ∈ ℒ_S`, and `Set.univ` otherwise. -/
def switchOnSet (G : PowerGrid V E) (e : E) : Set (SwitchingDispatch V E) :=
  {pt | e ∈ G.switchable → pt.x e = 1}

@[simp]
lemma mem_switchOnSet_iff (G : PowerGrid V E) (e : E) (pt : SwitchingDispatch V E) :
    pt ∈ switchOnSet G e ↔ (e ∈ G.switchable → pt.x e = 1) := by
  simp only [switchOnSet, Set.mem_ofPred_eq]

/-- Cost sublevel set `𝒞(C̄) := {pt | ∑_n c_n p_n ≤ C̄}`. -/
def costSet (G : PowerGrid V E) (cBar : ℝ) : Set (SwitchingDispatch V E) :=
  {pt | genCost G pt ≤ cBar}

@[simp]
lemma mem_costSet_iff (G : PowerGrid V E) (cBar : ℝ) (pt : SwitchingDispatch V E) :
    pt ∈ costSet G cBar ↔ genCost G pt ≤ cBar := by
  simp only [costSet, Set.mem_ofPred_eq]

/-- Validity condition for big-M constants `M` on a set `S` of primal points: whenever
`pt ∈ S` has switchable line `e` disconnected (`pt.x e = 0`), `M.fwd e` bounds
`b_e (θ_n - θ_m)` and `M.bwd e` bounds `b_e (θ_m - θ_n)`. -/
def IsValidBigMOn (G : PowerGrid V E) (S : Set (SwitchingDispatch V E))
    (M : DirectionalCap E) : Prop :=
  ∀ pt ∈ S, ∀ e ∈ G.switchable, pt.x e = 0 →
    G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) ≤ M.fwd e ∧
    G.susceptance e * (pt.theta (G.dst e) - pt.theta (G.src e)) ≤ M.bwd e

lemma isValidBigMOn_def (G : PowerGrid V E) (S : Set (SwitchingDispatch V E))
    (M : DirectionalCap E) :
    IsValidBigMOn G S M =
      (∀ pt ∈ S, ∀ e ∈ G.switchable, pt.x e = 0 →
        G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) ≤ M.fwd e ∧
        G.susceptance e * (pt.theta (G.dst e) - pt.theta (G.src e)) ≤ M.bwd e) := by
  simp only [IsValidBigMOn]

/-- Big-M validity on the full MINLP DC-OTS feasible set `minlpFeasibleSet G F`. -/
def IsValidBigM [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E) : Prop :=
  IsValidBigMOn G (minlpFeasibleSet G F) M

lemma isValidBigM_def [DecidableEq V] (G : PowerGrid V E) (F M : DirectionalCap E) :
    IsValidBigM G F M = IsValidBigMOn G (minlpFeasibleSet G F) M := by
  simp only [IsValidBigM]

end FeasibleSets

section GraphAndBounds

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Undirected simple graph of non-switchable transmission lines `e ∉ G.switchable`. -/
def PowerGrid.nonSwitchableGraph (G : PowerGrid V E) : SimpleGraph V where
  Adj u v := ∃ e : E, e ∉ G.switchable ∧
    ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))
  symm :=
    { symm := fun _ _ ⟨e, he, h⟩ ↦ by
        rcases h with h | h
        · exact ⟨e, he, Or.inr h⟩
        · exact ⟨e, he, Or.inl h⟩ }
  loopless :=
    { irrefl := fun _ ⟨e, _, h⟩ ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact G.src_ne_dst e (h1.trans h2.symm)
        · exact G.src_ne_dst e (h1.trans h2.symm) }

lemma nonSwitchableGraph_adj (G : PowerGrid V E) (u v : V) :
    G.nonSwitchableGraph.Adj u v ↔ ∃ e : E, e ∉ G.switchable ∧
      ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) := by
  simp only [PowerGrid.nonSwitchableGraph]

/-- Directed walk along non-switchable lines `e ∉ G.switchable`, recording traversal direction
so asymmetric line capacities `F_{ij}, F_{ji}` can be weighted in Eq. (5). -/
inductive DirectedLineWalk (G : PowerGrid V E) : V → V → Type _
  | nil (u : V) : DirectedLineWalk G u u
  | consFwd {u v w : V} (e : E) (he : e ∉ G.switchable) (hsrc : G.src e = u)
      (hdst : G.dst e = v) (tail : DirectedLineWalk G v w) : DirectedLineWalk G u w
  | consBwd {u v w : V} (e : E) (he : e ∉ G.switchable) (hdst : G.dst e = u)
      (hsrc : G.src e = v) (tail : DirectedLineWalk G v w) : DirectedLineWalk G u w

/-- Cost `∑ F_{ij} / b_{ij}` of a directed walk on the non-switchable subgraph in Eq. (5). -/
noncomputable def walkCost (G : PowerGrid V E) (F : DirectionalCap E) :
    ∀ {u v : V}, DirectedLineWalk G u v → ℝ
  | _, _, .nil _ => 0
  | _, _, .consFwd e _ _ _ tail => F.fwd e / G.susceptance e + walkCost G F tail
  | _, _, .consBwd e _ _ _ tail => F.bwd e / G.susceptance e + walkCost G F tail

@[simp]
lemma walkCost_nil (G : PowerGrid V E) (F : DirectionalCap E) (u : V) :
    walkCost G F (.nil u) = 0 := by
  simp only [walkCost]

@[simp]
lemma walkCost_consFwd (G : PowerGrid V E) (F : DirectionalCap E) {u v w : V}
    (e : E) (he : e ∉ G.switchable) (hs : G.src e = u) (hd : G.dst e = v)
    (tail : DirectedLineWalk G v w) :
    walkCost G F (.consFwd e he hs hd tail) =
      F.fwd e / G.susceptance e + walkCost G F tail := by
  simp only [walkCost]

@[simp]
lemma walkCost_consBwd (G : PowerGrid V E) (F : DirectionalCap E) {u v w : V}
    (e : E) (he : e ∉ G.switchable) (hd : G.dst e = u) (hs : G.src e = v)
    (tail : DirectedLineWalk G v w) :
    walkCost G F (.consBwd e he hd hs tail) =
      F.bwd e / G.susceptance e + walkCost G F tail := by
  simp only [walkCost]

/-- Concatenation of two directed walks on the non-switchable subgraph. -/
def DirectedLineWalk.append {G : PowerGrid V E} :
    ∀ {u v w : V}, DirectedLineWalk G u v → DirectedLineWalk G v w → DirectedLineWalk G u w
  | _, _, _, .nil _, w₂ => w₂
  | _, _, _, .consFwd e he hs hd tail, w₂ => .consFwd e he hs hd (tail.append w₂)
  | _, _, _, .consBwd e he hd hs tail, w₂ => .consBwd e he hd hs (tail.append w₂)

@[simp]
lemma DirectedLineWalk.append_nil {G : PowerGrid V E} {u w : V} (w₂ : DirectedLineWalk G u w) :
    (DirectedLineWalk.nil u).append w₂ = w₂ := by
  simp only [DirectedLineWalk.append]

@[simp]
lemma DirectedLineWalk.append_consFwd {G : PowerGrid V E} {u v t w : V}
    (e : E) (he : e ∉ G.switchable) (hs : G.src e = u) (hd : G.dst e = v)
    (tail : DirectedLineWalk G v t) (w₂ : DirectedLineWalk G t w) :
    (DirectedLineWalk.consFwd e he hs hd tail).append w₂ =
      .consFwd e he hs hd (tail.append w₂) := by
  simp only [DirectedLineWalk.append]

@[simp]
lemma DirectedLineWalk.append_consBwd {G : PowerGrid V E} {u v t w : V}
    (e : E) (he : e ∉ G.switchable) (hd : G.dst e = u) (hs : G.src e = v)
    (tail : DirectedLineWalk G v t) (w₂ : DirectedLineWalk G t w) :
    (DirectedLineWalk.consBwd e he hd hs tail).append w₂ =
      .consBwd e he hd hs (tail.append w₂) := by
  simp only [DirectedLineWalk.append]

/-- Reversal of a directed walk on the non-switchable subgraph, swapping forward and backward
edge orientations. -/
def DirectedLineWalk.reverse {G : PowerGrid V E} :
    ∀ {u v : V}, DirectedLineWalk G u v → DirectedLineWalk G v u
  | _, _, .nil u => .nil u
  | _, _, .consFwd e he hs hd tail =>
      tail.reverse.append (.consBwd e he hd hs (.nil _))
  | _, _, .consBwd e he hd hs tail =>
      tail.reverse.append (.consFwd e he hs hd (.nil _))

@[simp]
lemma DirectedLineWalk.reverse_nil {G : PowerGrid V E} (u : V) :
    (DirectedLineWalk.nil (G := G) u).reverse = .nil u := by
  simp only [DirectedLineWalk.reverse]

@[simp]
lemma DirectedLineWalk.reverse_consFwd {G : PowerGrid V E} {u v w : V}
    (e : E) (he : e ∉ G.switchable) (hs : G.src e = u) (hd : G.dst e = v)
    (tail : DirectedLineWalk G v w) :
    (DirectedLineWalk.consFwd e he hs hd tail).reverse =
      tail.reverse.append (.consBwd e he hd hs (.nil _)) := by
  simp only [DirectedLineWalk.reverse]

@[simp]
lemma DirectedLineWalk.reverse_consBwd {G : PowerGrid V E} {u v w : V}
    (e : E) (he : e ∉ G.switchable) (hd : G.dst e = u) (hs : G.src e = v)
    (tail : DirectedLineWalk G v w) :
    (DirectedLineWalk.consBwd e he hd hs tail).reverse =
      tail.reverse.append (.consFwd e he hs hd (.nil _)) := by
  simp only [DirectedLineWalk.reverse]

/-- Shortest-path distance from node `u` to node `v` on the directed non-switchable subgraph
with edge weights `F_{ij} / b_{ij}` and `F_{ji} / b_{ij}`. -/
noncomputable def shortestPathDist (G : PowerGrid V E) (F : DirectionalCap E) (u v : V) : ℝ :=
  sInf (Set.range (walkCost G F (u := u) (v := v)))

lemma shortestPathDist_def (G : PowerGrid V E) (F : DirectionalCap E) (u v : V) :
    shortestPathDist G F u v = sInf (Set.range (walkCost G F (u := u) (v := v))) := by
  simp only [shortestPathDist]

/-- Fattahi et al. (2019) shortest-path big-M operator `𝒮𝒫(F)` in Eqs. (5a)–(5b). -/
noncomputable def spBounds (G : PowerGrid V E) (F : DirectionalCap E) : DirectionalCap E where
  fwd e := G.susceptance e * shortestPathDist G F (G.src e) (G.dst e)
  bwd e := G.susceptance e * shortestPathDist G F (G.dst e) (G.src e)

@[simp]
lemma spBounds_fwd (G : PowerGrid V E) (F : DirectionalCap E) (e : E) :
    (spBounds G F).fwd e = G.susceptance e * shortestPathDist G F (G.src e) (G.dst e) := by
  simp only [spBounds]

@[simp]
lemma spBounds_bwd (G : PowerGrid V E) (F : DirectionalCap E) (e : E) :
    (spBounds G F).bwd e = G.susceptance e * shortestPathDist G F (G.dst e) (G.src e) := by
  simp only [spBounds]

/-- Optimal big-M values `M^{OPT}_{nm}, M^{OPT}_{mn}` in Eqs. (4a)–(4b). -/
noncomputable def optBigM [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E) :
    DirectionalCap E where
  fwd e := G.susceptance e *
    sSup ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
      (minlpFeasibleSet G F ∩ switchOffSet G e))
  bwd e := G.susceptance e *
    sSup ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
      (minlpFeasibleSet G F ∩ switchOffSet G e))

@[simp]
lemma optBigM_fwd [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E) (e : E) :
    (optBigM G F).fwd e = G.susceptance e *
      sSup ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
        (minlpFeasibleSet G F ∩ switchOffSet G e)) := by
  simp only [optBigM]

@[simp]
lemma optBigM_bwd [DecidableEq V] (G : PowerGrid V E) (F : DirectionalCap E) (e : E) :
    (optBigM G F).bwd e = G.susceptance e *
      sSup ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
        (minlpFeasibleSet G F ∩ switchOffSet G e)) := by
  simp only [optBigM]

end GraphAndBounds

end Papers.arxiv_2306_02784
