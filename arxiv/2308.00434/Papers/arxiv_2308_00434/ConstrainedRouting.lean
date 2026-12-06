module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Papers.arxiv_2308_00434.Defs

/-!
# Constrained Routing Games and Congestion Game Equivalence

This module formalizes directed walks and paths on `DirectedMultigraph`, constrained routing games,
and congestion game equivalences (`GameEquiv`, `IsEquivalentGame`) from Section 5 of Roberto
Cominetti, Valerio Dose, and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic Congestion
Games"* (`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.IsDirectedWalk`,
  `Papers.arxiv_2308_00434.IsDirectedPath`,
  `Papers.arxiv_2308_00434.walkVertices`: directed walks, simple directed paths, and visited
  vertex sequences on `DirectedMultigraph`.
- `Papers.arxiv_2308_00434.ConstrainedRoutingGame`,
  `Papers.arxiv_2308_00434.ConstrainedRoutingGame.toCongestionGame`,
  `Papers.arxiv_2308_00434.ConstrainedRoutingGame.IsCommonOD`: constrained routing games and
  their induced congestion games.
- `Papers.arxiv_2308_00434.GameEquiv`,
  `Papers.arxiv_2308_00434.IsEquivalentGame`,
  `Papers.arxiv_2308_00434.GameEquiv.symm`,
  `Papers.arxiv_2308_00434.GameEquiv.eqCost_eq`,
  `Papers.arxiv_2308_00434.GameEquiv.not_hasMES_of_load_drop`: game equivalences, preservation of
  Wardrop equilibria and equilibrium costs, and non-MES transfer along load drops.

## Source correspondence

- Section 5 (Definition 18, `MonoFlows20240107.tex:1446–1469`): constrained routing games
  and congestion game equivalence.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-! ### Directed Walks, Paths, and Vertex Sequences -/

section Walks

variable {V E : Type*}

/-- Inductive predicate `IsDirectedWalk G u w p` stating that `p : List E` is a directed walk in
`G : DirectedMultigraph V E` from vertex `u` to vertex `w`. -/
inductive IsDirectedWalk (G : DirectedMultigraph V E) : V → V → List E → Prop
  | nil (v : V) : IsDirectedWalk G v v []
  | cons {u v w : V} (e : E) (p : List E) :
      G.src e = u → G.tgt e = v → IsDirectedWalk G v w p → IsDirectedWalk G u w (e :: p)

/-- The ordered sequence of vertices visited by an edge list `p` starting at vertex `s`. -/
def walkVertices (G : DirectedMultigraph V E) (s : V) (p : List E) : List V := s :: p.map G.tgt

theorem walkVertices_def (G : DirectedMultigraph V E) (s : V) (p : List E) :
    walkVertices G s p = s :: p.map G.tgt := by rfl
@[simp] theorem walkVertices_nil (G : DirectedMultigraph V E) (s : V) :
    walkVertices G s [] = [s] := by rfl
@[simp] theorem walkVertices_cons (G : DirectedMultigraph V E) (s : V) (e : E) (p : List E) :
    walkVertices G s (e :: p) = s :: walkVertices G (G.tgt e) p := by rfl
theorem walkVertices_append (G : DirectedMultigraph V E) (s : V) (p₁ p₂ : List E) :
    walkVertices G s (p₁ ++ p₂) = walkVertices G s p₁ ++ p₂.map G.tgt := by simp [walkVertices]
@[simp] theorem length_walkVertices (G : DirectedMultigraph V E) (s : V) (p : List E) :
    (walkVertices G s p).length = p.length + 1 := by simp [walkVertices]
@[simp] theorem head_walkVertices (G : DirectedMultigraph V E) (s : V) (p : List E)
    (hk : 0 < (walkVertices G s p).length := by simp) : (walkVertices G s p)[0]'hk = s := by
  simp [walkVertices]
theorem getElem_walkVertices_succ (G : DirectedMultigraph V E) (s : V) (e : E)
    (p : List E) (k : ℕ) (hk : k + 1 < (walkVertices G s (e :: p)).length) :
    (walkVertices G s (e :: p))[k + 1]'hk =
      (walkVertices G (G.tgt e) p)[k]'(by simp at hk ⊢; omega) := by simp [walkVertices]

/-- A simple directed path from `s` to `t` in `G` is a directed walk without repeated vertices. -/
def IsDirectedPath (G : DirectedMultigraph V E) (s t : V) (p : List E) : Prop :=
  IsDirectedWalk G s t p ∧ (walkVertices G s p).Nodup

theorem isDirectedPath_def (G : DirectedMultigraph V E) (s t : V) (p : List E) :
    IsDirectedPath G s t p ↔ IsDirectedWalk G s t p ∧ (walkVertices G s p).Nodup := Iff.rfl

theorem IsDirectedPath.walk {G : DirectedMultigraph V E} {s t : V} {p : List E}
    (hp : IsDirectedPath G s t p) : IsDirectedWalk G s t p :=
  ((isDirectedPath_def G s t p).mp hp).1

theorem IsDirectedPath.nodup_edges {G : DirectedMultigraph V E} {s t : V} {p : List E}
    (hp : IsDirectedPath G s t p) : p.Nodup := by
  have hnd := hp.2
  rw [walkVertices_def, List.nodup_cons] at hnd
  exact List.Nodup.of_map G.tgt hnd.2

theorem IsDirectedWalk.append {G : DirectedMultigraph V E} {u v w : V} {p₁ p₂ : List E}
    (h₁ : IsDirectedWalk G u v p₁) (h₂ : IsDirectedWalk G v w p₂) :
    IsDirectedWalk G u w (p₁ ++ p₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons e p hsrc hdst _ ih => exact IsDirectedWalk.cons e (p ++ p₂) hsrc hdst (ih h₂)

theorem isDirectedWalk_singleton_iff (G : DirectedMultigraph V E) (u w : V) (e : E) :
    IsDirectedWalk G u w [e] ↔ G.src e = u ∧ G.tgt e = w :=
  ⟨fun h ↦ by cases h with | cons _ _ hsrc hdst hnil => cases hnil; exact ⟨hsrc, hdst⟩,
   fun ⟨hsrc, hdst⟩ ↦ IsDirectedWalk.cons e [] hsrc hdst (IsDirectedWalk.nil w)⟩

theorem IsDirectedWalk.map {V' E' : Type*} {G : DirectedMultigraph V E}
    {G' : DirectedMultigraph V' E'} (fV : V → V') (fE : E → E') {u w : V} {p : List E}
    (hsrc : ∀ e ∈ p, G'.src (fE e) = fV (G.src e))
    (hdst : ∀ e ∈ p, G'.tgt (fE e) = fV (G.tgt e))
    (hw : IsDirectedWalk G u w p) : IsDirectedWalk G' (fV u) (fV w) (p.map fE) := by
  induction hw with
  | nil v => exact IsDirectedWalk.nil (fV v)
  | cons e p hs hd _ ih =>
    exact IsDirectedWalk.cons (fE e) (p.map fE)
      (by rw [hsrc e List.mem_cons_self, hs]) (by rw [hdst e List.mem_cons_self, hd])
      (ih (fun e' he' ↦ hsrc e' (List.mem_cons_of_mem e he'))
        (fun e' he' ↦ hdst e' (List.mem_cons_of_mem e he')))

end Walks

/-! ### Constrained Routing Games -/

/-- A constrained routing game `(G, c, P)` on a directed multigraph `G = (V, E)`. -/
structure ConstrainedRoutingGame (V E H : Type*) [DecidableEq E] where
  /-- Underlying directed multigraph `G = (V, E)`. -/
  graph : DirectedMultigraph V E
  /-- Edge cost function `c_e : ℝ → ℝ` for each edge `e ∈ E`. -/
  cost : E → ℝ → ℝ
  /-- Each edge cost function is continuous on `[0, ∞)`. -/
  cost_continuousOn : ∀ e, ContinuousOn (cost e) (Set.Ici 0)
  /-- Each edge cost function is nondecreasing on `[0, ∞)`. -/
  cost_monotoneOn : ∀ e, MonotoneOn (cost e) (Set.Ici 0)
  /-- Each edge cost function is nonnegative on `[0, ∞)`. -/
  cost_nonneg : ∀ e ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ cost e x
  /-- Origin vertex `O^h ∈ V` of commodity `h ∈ H`. -/
  origin : H → V
  /-- Destination vertex `D^h ∈ V` of commodity `h ∈ H`. -/
  destination : H → V
  /-- Finite set of feasible routes `P^h` for commodity `h ∈ H`. -/
  routes : H → Finset (List E)
  /-- Each commodity has at least one feasible route. -/
  routes_nonempty : ∀ h, (routes h).Nonempty
  /-- Every feasible route is a simple directed path from `origin h` to `destination h`. -/
  routes_isDirectedPath :
    ∀ h, ∀ p ∈ routes h, IsDirectedPath graph (origin h) (destination h) p
  /-- Every feasible route uses at least one edge. -/
  routes_ne_nil : ∀ h, ∀ p ∈ routes h, p ≠ []
  /-- Distinct routes of the same commodity determine distinct edge sets. -/
  routes_toFinset_injOn : ∀ h, Set.InjOn List.toFinset (routes h : Set (List E))

namespace ConstrainedRoutingGame

variable {V E H : Type*} [DecidableEq E]

/-- The nonatomic congestion game structure induced by a constrained routing game `R`. -/
def toCongestionGame (R : ConstrainedRoutingGame V E H) : CongestionGame E H where
  cost := R.cost
  cost_continuousOn := R.cost_continuousOn
  cost_monotoneOn := R.cost_monotoneOn
  cost_nonneg := R.cost_nonneg
  strategies h := (R.routes h).image List.toFinset
  strategies_nonempty h := (R.routes_nonempty h).image List.toFinset
  strategy_nonempty h s hs := by
    rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p (R.routes_ne_nil h p hp)
    exact ⟨e, List.mem_toFinset.mpr he⟩

@[simp] theorem toCongestionGame_cost (R : ConstrainedRoutingGame V E H) :
    R.toCongestionGame.cost = R.cost := by rfl

@[simp] theorem toCongestionGame_strategies (R : ConstrainedRoutingGame V E H) (h : H) :
    R.toCongestionGame.strategies h = (R.routes h).image List.toFinset := by rfl

/-- A constrained routing game is a common-OD game with origin `O` and destination `D` if every
commodity `h ∈ H` has `origin h = O` and `destination h = D`. -/
def IsCommonOD (R : ConstrainedRoutingGame V E H) (O D : V) : Prop :=
  ∀ h, R.origin h = O ∧ R.destination h = D

theorem isCommonOD_def (R : ConstrainedRoutingGame V E H) (O D : V) :
    R.IsCommonOD O D ↔ ∀ h, R.origin h = O ∧ R.destination h = D := by rfl

theorem IsCommonOD.origin_eq {R : ConstrainedRoutingGame V E H} {O D : V}
    (hOD : R.IsCommonOD O D) (h : H) : R.origin h = O := (hOD h).1

theorem IsCommonOD.destination_eq {R : ConstrainedRoutingGame V E H} {O D : V}
    (hOD : R.IsCommonOD O D) (h : H) : R.destination h = D := (hOD h).2

end ConstrainedRoutingGame

/-! ### Equivalence of Congestion Games -/

/-- Auxiliary flow transfer evaluated at a source commodity `h₁ : H₁` and target strategy
`s₂ : Finset R₂`. -/
noncomputable def transferFlowAt {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂)
    (eS : (h : H₁) → {s // s ∈ G₁.strategies h} ≃ {s' // s' ∈ G₂.strategies (eH h)})
    (f : H₁ → Finset R₁ → ℝ) (h₁ : H₁) (s₂ : Finset R₂) : ℝ :=
  if hs₂ : s₂ ∈ G₂.strategies (eH h₁) then f h₁ ((eS h₁).symm ⟨s₂, hs₂⟩).1 else 0

/-- Canonical transfer of a flow profile `f : H₁ → Finset R₁ → ℝ` along `eH` and `eS`. -/
noncomputable def transferFlow {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂)
    (eS : (h : H₁) → {s // s ∈ G₁.strategies h} ≃ {s' // s' ∈ G₂.strategies (eH h)})
    (f : H₁ → Finset R₁ → ℝ) (h₂ : H₂) (s₂ : Finset R₂) : ℝ :=
  transferFlowAt eH eS f (eH.symm h₂) s₂

@[simp] theorem transferFlowAt_apply {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂)
    (eS : (h : H₁) → {s // s ∈ G₁.strategies h} ≃ {s' // s' ∈ G₂.strategies (eH h)})
    (f : H₁ → Finset R₁ → ℝ) (h : H₁) (s : {s // s ∈ G₁.strategies h}) :
    transferFlowAt eH eS f h (eS h s).1 = f h s.1 := by
  have hs₂ : (eS h s).1 ∈ G₂.strategies (eH h) := (eS h s).2; simp [transferFlowAt, hs₂]

@[simp] theorem transferFlow_apply {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂)
    (eS : (h : H₁) → {s // s ∈ G₁.strategies h} ≃ {s' // s' ∈ G₂.strategies (eH h)})
    (f : H₁ → Finset R₁ → ℝ) (h : H₁) (s : {s // s ∈ G₁.strategies h}) :
    transferFlow eH eS f (eH h) (eS h s).1 = f h s.1 := by simp [transferFlow]

private theorem sum_transferFlowAt {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂)
    (eS : (h : H₁) → {s // s ∈ G₁.strategies h} ≃ {s' // s' ∈ G₂.strategies (eH h)})
    (f : H₁ → Finset R₁ → ℝ) (h₁ : H₁) :
    ∑ s₂ ∈ G₂.strategies (eH h₁), transferFlowAt eH eS f h₁ s₂ =
      ∑ s₁ ∈ G₁.strategies h₁, f h₁ s₁ := by
  rw [← Finset.sum_attach (G₂.strategies (eH h₁)), ← Finset.sum_attach (G₁.strategies h₁)]
  exact Fintype.sum_equiv (eS h₁).symm _ _ fun s₂ ↦ by simp [transferFlowAt, s₂.2]

theorem isFeasibleFlow_transferFlow {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} (eH : H₁ ≃ H₂)
    (eS : (h : H₁) → {s // s ∈ G₁.strategies h} ≃ {s' // s' ∈ G₂.strategies (eH h)})
    {μ : H₁ → ℝ} {f : H₁ → Finset R₁ → ℝ} (hf : G₁.IsFeasibleFlow μ f) :
    G₂.IsFeasibleFlow (μ ∘ eH.symm) (transferFlow eH eS f) := by
  rw [G₂.isFeasibleFlow_def]
  refine ⟨fun h₂ s₂ ↦ ?_, fun h₂ s₂ hs₂ ↦ ?_, fun h₂ ↦ ?_⟩
  · dsimp [transferFlow, transferFlowAt]; split_ifs
    · exact hf.nonneg _ _
    · exact le_rfl
  · have hnot : s₂ ∉ G₂.strategies (eH (eH.symm h₂)) := by
      simpa [eH.apply_symm_apply] using hs₂
    simp only [transferFlow, transferFlowAt, hnot, ↓reduceDIte]
  · dsimp [transferFlow]
    have hstr : G₂.strategies h₂ = G₂.strategies (eH (eH.symm h₂)) := by rw [eH.apply_symm_apply]
    rw [hstr, sum_transferFlowAt, hf.sum_eq]

private theorem transferFlow_eq_of_forall {R₁ H₁ R₂ H₂ : Type*} [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} {eH : H₁ ≃ H₂}
    {eS : (h : H₁) → {s // s ∈ G₁.strategies h} ≃ {s' // s' ∈ G₂.strategies (eH h)}}
    {f : H₁ → Finset R₁ → ℝ} {g : H₂ → Finset R₂ → ℝ}
    (h0 : ∀ h₂ s₂, s₂ ∉ G₂.strategies h₂ → g h₂ s₂ = 0)
    (hval : ∀ (h₁ : H₁) (s₁ : {s // s ∈ G₁.strategies h₁}),
      g (eH h₁) (eS h₁ s₁).1 = f h₁ s₁.1) :
    transferFlow eH eS f = g := by
  ext h₂ s₂; obtain ⟨h₁, rfl⟩ := eH.surjective h₂
  by_cases hs₂ : s₂ ∈ G₂.strategies (eH h₁)
  · obtain ⟨s₁, hs₁⟩ := (eS h₁).surjective ⟨s₂, hs₂⟩
    have hs₁_val : (eS h₁ s₁).1 = s₂ := congrArg Subtype.val hs₁
    rw [← hs₁_val, transferFlow_apply, hval h₁ s₁]
  · have htf0 : transferFlow eH eS f (eH h₁) s₂ = 0 := by
      simp only [transferFlow, Equiv.symm_apply_apply, transferFlowAt, hs₂, ↓reduceDIte]
    rw [htf0, h0 (eH h₁) s₂ hs₂]

/-- An equivalence between two congestion games `G₁` and `G₂`. -/
structure GameEquiv {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) where
  /-- One-to-one correspondence between commodities. -/
  commodityEquiv : H₁ ≃ H₂
  /-- One-to-one correspondence between feasible strategies of each commodity. -/
  strategyEquiv :
    (h : H₁) → {s // s ∈ G₁.strategies h} ≃ {s' // s' ∈ G₂.strategies (commodityEquiv h)}
  /-- Strategy costs coincide under transferred feasible flows. -/
  strategyCost_transferFlow :
    ∀ {μ : H₁ → ℝ} {f : H₁ → Finset R₁ → ℝ}, G₁.IsFeasibleFlow μ f →
      ∀ (h : H₁) (s : {s // s ∈ G₁.strategies h}),
        G₂.strategyCost (transferFlow commodityEquiv strategyEquiv f) (strategyEquiv h s).1 =
          G₁.strategyCost f s.1

/-- Two congestion games `G₁` and `G₂` are equivalent if there exists a `GameEquiv G₁ G₂`. -/
def IsEquivalentGame {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) : Prop :=
  Nonempty (GameEquiv G₁ G₂)

theorem isEquivalentGame_def {R₁ H₁ R₂ H₂ : Type*} [Fintype H₁] [Fintype H₂]
    [DecidableEq R₁] [DecidableEq R₂]
    (G₁ : CongestionGame R₁ H₁) (G₂ : CongestionGame R₂ H₂) :
    IsEquivalentGame G₁ G₂ ↔ Nonempty (GameEquiv G₁ G₂) :=
  Iff.rfl

namespace GameEquiv

variable {R₁ H₁ R₂ H₂ R₃ H₃ : Type*} [Fintype H₁] [Fintype H₂] [Fintype H₃]
  [DecidableEq R₁] [DecidableEq R₂] [DecidableEq R₃]
  {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} {G₃ : CongestionGame R₃ H₃}

/-- The flow transfer map induced by a game equivalence `e : GameEquiv G₁ G₂`. -/
noncomputable def mapFlow (e : GameEquiv G₁ G₂) (f : H₁ → Finset R₁ → ℝ) : H₂ → Finset R₂ → ℝ :=
  transferFlow e.commodityEquiv e.strategyEquiv f

@[simp] theorem mapFlow_apply (e : GameEquiv G₁ G₂) (f : H₁ → Finset R₁ → ℝ)
    (h : H₁) (s : {s // s ∈ G₁.strategies h}) :
    e.mapFlow f (e.commodityEquiv h) (e.strategyEquiv h s).1 = f h s.1 :=
  transferFlow_apply e.commodityEquiv e.strategyEquiv f h s

theorem isFeasibleFlow_mapFlow (e : GameEquiv G₁ G₂)
    {μ : H₁ → ℝ} {f : H₁ → Finset R₁ → ℝ} (hf : G₁.IsFeasibleFlow μ f) :
    G₂.IsFeasibleFlow (μ ∘ e.commodityEquiv.symm) (e.mapFlow f) :=
  isFeasibleFlow_transferFlow e.commodityEquiv e.strategyEquiv hf

theorem strategyCost_mapFlow (e : GameEquiv G₁ G₂)
    {μ : H₁ → ℝ} {f : H₁ → Finset R₁ → ℝ} (hf : G₁.IsFeasibleFlow μ f)
    (h : H₁) (s : {s // s ∈ G₁.strategies h}) :
    G₂.strategyCost (e.mapFlow f) (e.strategyEquiv h s).1 = G₁.strategyCost f s.1 :=
  e.strategyCost_transferFlow hf h s

/-- Reflexivity of `GameEquiv`. -/
def refl (G₁ : CongestionGame R₁ H₁) : GameEquiv G₁ G₁ where
  commodityEquiv := Equiv.refl H₁
  strategyEquiv _ := Equiv.refl _
  strategyCost_transferFlow {_ f} _ _ s := by
    let eS : (h : H₁) → {s // s ∈ G₁.strategies h} ≃
        {s' // s' ∈ G₁.strategies (Equiv.refl H₁ h)} := fun _ ↦ Equiv.refl _
    have hload : G₁.flowLoad (transferFlow (G₁ := G₁) (G₂ := G₁) (Equiv.refl H₁) eS f) =
        G₁.flowLoad f := by
      ext r; rw [G₁.flowLoad_def, G₁.flowLoad_def]
      refine Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun s' hs' ↦ ?_
      have htf : transferFlow (G₁ := G₁) (G₂ := G₁) (Equiv.refl H₁) eS f h' s' = f h' s' :=
        transferFlow_apply (G₁ := G₁) (G₂ := G₁) (Equiv.refl H₁) eS f h' ⟨s', hs'⟩
      rw [htf]
    change G₁.strategyCost (transferFlow (G₁ := G₁) (G₂ := G₁) (Equiv.refl H₁) eS f) s.1 =
      G₁.strategyCost f s.1
    simp [G₁.strategyCost_def, hload]

/-- Transitivity of `GameEquiv`. -/
def trans (e₁₂ : GameEquiv G₁ G₂) (e₂₃ : GameEquiv G₂ G₃) : GameEquiv G₁ G₃ where
  commodityEquiv := e₁₂.commodityEquiv.trans e₂₃.commodityEquiv
  strategyEquiv h := (e₁₂.strategyEquiv h).trans (e₂₃.strategyEquiv (e₁₂.commodityEquiv h))
  strategyCost_transferFlow {μ f} hf h s := by
    have hflow :
        transferFlow (e₁₂.commodityEquiv.trans e₂₃.commodityEquiv)
          (fun h' ↦ (e₁₂.strategyEquiv h').trans (e₂₃.strategyEquiv (e₁₂.commodityEquiv h'))) f =
          e₂₃.mapFlow (e₁₂.mapFlow f) := by
      refine transferFlow_eq_of_forall (fun h₃ s₃ hs₃ ↦ ?_) (fun h₁ s₁ ↦ ?_)
      · have hs₃' : s₃ ∉ G₃.strategies (e₂₃.commodityEquiv (e₂₃.commodityEquiv.symm h₃)) := by
          simpa [e₂₃.commodityEquiv.apply_symm_apply] using hs₃
        simp only [mapFlow, transferFlow, transferFlowAt, hs₃', ↓reduceDIte]
      · change e₂₃.mapFlow (e₁₂.mapFlow f) (e₂₃.commodityEquiv (e₁₂.commodityEquiv h₁))
            (e₂₃.strategyEquiv (e₁₂.commodityEquiv h₁) (e₁₂.strategyEquiv h₁ s₁)).1 = f h₁ s₁.1
        rw [e₂₃.mapFlow_apply, e₁₂.mapFlow_apply]
    rw [hflow]
    change G₃.strategyCost (e₂₃.mapFlow (e₁₂.mapFlow f))
        (e₂₃.strategyEquiv (e₁₂.commodityEquiv h) (e₁₂.strategyEquiv h s)).1 =
      G₁.strategyCost f s.1
    rw [e₂₃.strategyCost_mapFlow (e₁₂.isFeasibleFlow_mapFlow hf), e₁₂.strategyCost_mapFlow hf]

/-- For a feasible flow `f` on `G₁`, `e.mapFlow f` is a Wardrop equilibrium on `G₂` if and only if
`f` is a Wardrop equilibrium on `G₁`. -/
theorem isWardropEquilibrium_mapFlow_iff (e : GameEquiv G₁ G₂)
    {μ : H₁ → ℝ} {f : H₁ → Finset R₁ → ℝ} (hf : G₁.IsFeasibleFlow μ f) :
    G₂.IsWardropEquilibrium (μ ∘ e.commodityEquiv.symm) (e.mapFlow f) ↔
      G₁.IsWardropEquilibrium μ f := by
  have hf₂ := e.isFeasibleFlow_mapFlow hf
  constructor
  · intro hW₂; rw [G₁.isWardropEquilibrium_def]
    refine ⟨hf, fun h s hs hpos s' hs' ↦ ?_⟩
    have hpos₂ : 0 < e.mapFlow f (e.commodityEquiv h) (e.strategyEquiv h ⟨s, hs⟩).1 := by
      simpa using hpos
    have hle := hW₂.strategyCost_le (e.strategyEquiv h ⟨s, hs⟩).2 hpos₂
      (e.strategyEquiv h ⟨s', hs'⟩).2
    rwa [e.strategyCost_mapFlow hf h ⟨s, hs⟩, e.strategyCost_mapFlow hf h ⟨s', hs'⟩] at hle
  · intro hW₁; rw [G₂.isWardropEquilibrium_def]
    refine ⟨hf₂, fun h₂ s₂ hs₂ hpos₂ s₂' hs₂' ↦ ?_⟩
    obtain ⟨h₁, rfl⟩ := e.commodityEquiv.surjective h₂
    obtain ⟨s₁, hs₁⟩ := (e.strategyEquiv h₁).surjective ⟨s₂, hs₂⟩
    obtain ⟨s₁', hs₁'⟩ := (e.strategyEquiv h₁).surjective ⟨s₂', hs₂'⟩
    have hs₁_eq : (e.strategyEquiv h₁ s₁).1 = s₂ := congrArg Subtype.val hs₁
    have hs₁'_eq : (e.strategyEquiv h₁ s₁').1 = s₂' := congrArg Subtype.val hs₁'
    have hpos₁ : 0 < f h₁ s₁.1 := by rw [← hs₁_eq, e.mapFlow_apply] at hpos₂; exact hpos₂
    have hle := hW₁.strategyCost_le s₁.2 hpos₁ s₁'.2
    rw [← hs₁_eq, ← hs₁'_eq, e.strategyCost_mapFlow hf h₁ s₁, e.strategyCost_mapFlow hf h₁ s₁']
    exact hle

private def symmStratEquiv (e : GameEquiv G₁ G₂) (h₂ : H₂) :
    {s // s ∈ G₂.strategies h₂} ≃ {s' // s' ∈ G₁.strategies (e.commodityEquiv.symm h₂)} where
  toFun s₂ := (e.strategyEquiv (e.commodityEquiv.symm h₂)).symm
    ⟨s₂.1, by simp [e.commodityEquiv.apply_symm_apply, s₂.2]⟩
  invFun s₁ := ⟨(e.strategyEquiv (e.commodityEquiv.symm h₂) s₁).1, by
    have hs := (e.strategyEquiv (e.commodityEquiv.symm h₂) s₁).2
    simpa [e.commodityEquiv.apply_symm_apply] using hs⟩
  left_inv := fun s₂ ↦ Subtype.ext (by
    have h := (e.strategyEquiv (e.commodityEquiv.symm h₂)).apply_symm_apply
      ⟨s₂.1, by simp [e.commodityEquiv.apply_symm_apply, s₂.2]⟩
    exact congrArg (fun x ↦ x.1) h)
  right_inv := fun s₁ ↦ by
    apply Subtype.ext
    have h := (e.strategyEquiv (e.commodityEquiv.symm h₂)).symm_apply_apply s₁
    exact congrArg Subtype.val h

private theorem symmStratEquiv_val (e : GameEquiv G₁ G₂) (h₂ : H₂)
    (s₂ : {s // s ∈ G₂.strategies h₂}) :
    (e.strategyEquiv (e.commodityEquiv.symm h₂) (symmStratEquiv e h₂ s₂)).1 = s₂.1 := by
  have h := (e.strategyEquiv (e.commodityEquiv.symm h₂)).apply_symm_apply
    ⟨s₂.1, by simp [e.commodityEquiv.apply_symm_apply, s₂.2]⟩
  exact congrArg Subtype.val h

private theorem symmStratEquiv_symm_val (e : GameEquiv G₁ G₂) (h₁ : H₁)
    (s₁ : {s // s ∈ G₁.strategies h₁}) :
    (symmStratEquiv e (e.commodityEquiv h₁) ⟨(e.strategyEquiv h₁ s₁).1,
      (e.strategyEquiv h₁ s₁).2⟩).1 = s₁.1 := by
  have hinj : ∀ {a b : H₁} (_ : a = b) (u : {s // s ∈ G₁.strategies a})
      (v : {s // s ∈ G₁.strategies b}),
      (e.strategyEquiv a u).1 = (e.strategyEquiv b v).1 → u.1 = v.1 := by
    rintro a _ rfl u v h
    exact congrArg Subtype.val ((e.strategyEquiv a).injective (Subtype.ext h))
  exact hinj (e.commodityEquiv.symm_apply_apply h₁) _ s₁
    (symmStratEquiv_val e (e.commodityEquiv h₁)
      ⟨(e.strategyEquiv h₁ s₁).1, (e.strategyEquiv h₁ s₁).2⟩)

/-- Symmetry of `GameEquiv`. -/
noncomputable def symm (e : GameEquiv G₁ G₂) : GameEquiv G₂ G₁ where
  commodityEquiv := e.commodityEquiv.symm
  strategyEquiv := symmStratEquiv e
  strategyCost_transferFlow {μ₂ f₂} hf₂ h₂ s₂ := by
    let f₁ : H₁ → Finset R₁ → ℝ := transferFlow e.commodityEquiv.symm (symmStratEquiv e) f₂
    have hf₁ : G₁.IsFeasibleFlow (μ₂ ∘ e.commodityEquiv) f₁ :=
      isFeasibleFlow_transferFlow e.commodityEquiv.symm (symmStratEquiv e) hf₂
    have hmap : e.mapFlow f₁ = f₂ := by
      refine transferFlow_eq_of_forall (fun h s hs ↦ hf₂.eq_zero_of_not_mem hs) fun h₁ s₁ ↦ ?_
      have hs₂ := (e.strategyEquiv h₁ s₁).2
      have htf := transferFlow_apply e.commodityEquiv.symm (symmStratEquiv e) f₂
        (e.commodityEquiv h₁) ⟨(e.strategyEquiv h₁ s₁).1, hs₂⟩
      change f₁ (e.commodityEquiv.symm (e.commodityEquiv h₁))
          (symmStratEquiv e (e.commodityEquiv h₁) ⟨(e.strategyEquiv h₁ s₁).1, hs₂⟩).1 =
        f₂ (e.commodityEquiv h₁) (e.strategyEquiv h₁ s₁).1 at htf
      rw [symmStratEquiv_symm_val] at htf
      have hcom : e.commodityEquiv.symm (e.commodityEquiv h₁) = h₁ :=
        e.commodityEquiv.symm_apply_apply h₁
      have harg : f₁ (e.commodityEquiv.symm (e.commodityEquiv h₁)) s₁.1 = f₁ h₁ s₁.1 :=
        congrArg (fun h' ↦ f₁ h' s₁.1) hcom
      rw [← harg]
      exact htf.symm
    have hsc := e.strategyCost_mapFlow hf₁ (e.commodityEquiv.symm h₂) (symmStratEquiv e h₂ s₂)
    rw [hmap, symmStratEquiv_val] at hsc
    exact hsc.symm

/-- A game equivalence preserves equilibrium commodity costs for all nonnegative demands. -/
theorem eqCost_eq [Finite R₁] [Finite R₂] (e : GameEquiv G₁ G₂)
    {μ : H₁ → ℝ} (hμ : IsDemand μ) (h : H₁) :
    G₂.eqCost (μ ∘ e.commodityEquiv.symm) (e.commodityEquiv h) = G₁.eqCost μ h := by
  obtain ⟨f, hf⟩ := G₁.exists_isWardropEquilibrium hμ
  have hf₂ : G₂.IsWardropEquilibrium (μ ∘ e.commodityEquiv.symm) (e.mapFlow f) :=
    (e.isWardropEquilibrium_mapFlow_iff hf.isFeasibleFlow).mpr hf
  rw [G₁.eqCost_eq_inf_strategyCost hf h, G₂.eqCost_eq_inf_strategyCost hf₂ (e.commodityEquiv h)]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro s hs
    rw [← e.strategyCost_mapFlow hf.isFeasibleFlow h ⟨s, hs⟩]
    exact Finset.inf'_le _ (e.strategyEquiv h ⟨s, hs⟩).2
  · rw [Finset.le_inf'_iff]; intro s₂ hs₂
    obtain ⟨s₁, hs₁⟩ := (e.strategyEquiv h).surjective ⟨s₂, hs₂⟩
    have hs₁_eq : (e.strategyEquiv h s₁).1 = s₂ := congrArg Subtype.val hs₁
    rw [← hs₁_eq, e.strategyCost_mapFlow hf.isFeasibleFlow h s₁]
    exact Finset.inf'_le _ s₁.2

/-- Pulling a flow profile back along `e.symm` preserves resource loads on matched resources. -/
theorem flowLoad_symm_mapFlow (e : GameEquiv G₁ G₂) {r₁ : R₁} {r₂ : R₂}
    (hmem : ∀ (h : H₁) (s : {s // s ∈ G₁.strategies h}),
      r₁ ∈ s.1 ↔ r₂ ∈ (e.strategyEquiv h s).1)
    (f₂ : H₂ → Finset R₂ → ℝ) :
    G₁.flowLoad (e.symm.mapFlow f₂) r₁ = G₂.flowLoad f₂ r₂ := by
  rw [G₁.flowLoad_def, G₂.flowLoad_def]
  rw [← Fintype.sum_equiv e.commodityEquiv
    (fun h₁ ↦ ∑ s₂ ∈ G₂.strategies (e.commodityEquiv h₁),
      if r₂ ∈ s₂ then f₂ (e.commodityEquiv h₁) s₂ else 0)
    (fun h₂ ↦ ∑ s₂ ∈ G₂.strategies h₂, if r₂ ∈ s₂ then f₂ h₂ s₂ else 0)
    (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
  rw [← Finset.sum_attach (G₁.strategies h₁),
    ← Finset.sum_attach (G₂.strategies (e.commodityEquiv h₁))]
  refine Fintype.sum_equiv (e.strategyEquiv h₁) _ _ fun s₁ ↦ ?_
  have hs₂ := (e.strategyEquiv h₁ s₁).2
  have ha := e.symm.mapFlow_apply f₂ (e.commodityEquiv h₁) ⟨(e.strategyEquiv h₁ s₁).1, hs₂⟩
  have htf : e.symm.mapFlow f₂ h₁ s₁.1 = f₂ (e.commodityEquiv h₁) (e.strategyEquiv h₁ s₁).1 := by
    have hval : (symmStratEquiv e (e.commodityEquiv h₁)
        ⟨(e.strategyEquiv h₁ s₁).1, hs₂⟩).1 = s₁.1 := symmStratEquiv_symm_val e h₁ s₁
    change e.symm.mapFlow f₂ (e.commodityEquiv.symm (e.commodityEquiv h₁))
        (symmStratEquiv e (e.commodityEquiv h₁) ⟨(e.strategyEquiv h₁ s₁).1, hs₂⟩).1 =
      f₂ (e.commodityEquiv h₁) (e.strategyEquiv h₁ s₁).1 at ha
    rw [hval] at ha
    have harg : e.symm.mapFlow f₂ (e.commodityEquiv.symm (e.commodityEquiv h₁)) s₁.1 =
        e.symm.mapFlow f₂ h₁ s₁.1 :=
      congrArg (fun h' ↦ e.symm.mapFlow f₂ h' s₁.1) (e.commodityEquiv.symm_apply_apply h₁)
    rw [← harg]
    exact ha
  rw [htf]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ((hmem h₁ s₁).mp h1))
  · exact False.elim (h1 ((hmem h₁ s₁).mpr h2))
  · rfl

/-- If `r₁ ↔ r₂` across strategies and every equilibrium load on `G₁` drops on `r₁` between
`μ₁ ≤ μ₂`, then `G₂` admits no monotonic equilibrium selection. -/
theorem not_hasMES_of_load_drop (e : GameEquiv G₁ G₂) {r₁ : R₁} {r₂ : R₂}
    (hmem : ∀ (h : H₁) (s : {s // s ∈ G₁.strategies h}),
      r₁ ∈ s.1 ↔ r₂ ∈ (e.strategyEquiv h s).1)
    {μ₁ μ₂ : H₁ → ℝ} (hμ₁ : IsDemand μ₁) (hμ₂ : IsDemand μ₂) (hle : μ₁ ≤ μ₂)
    {c₁ c₂ : ℝ} (hlt : c₂ < c₁)
    (hc₁ : ∀ x, G₁.IsEquilibriumLoad μ₁ x → x r₁ = c₁)
    (hc₂ : ∀ x, G₁.IsEquilibriumLoad μ₂ x → x r₁ = c₂) : ¬ G₂.HasMES := by
  intro hMES
  rcases (G₂.hasMES_def).mp hMES with ⟨y₂, hy₂⟩
  let ν₁ : H₂ → ℝ := μ₁ ∘ e.commodityEquiv.symm
  let ν₂ : H₂ → ℝ := μ₂ ∘ e.commodityEquiv.symm
  have hν₁ : IsDemand ν₁ := (isDemand_def _).mpr fun _ ↦ hμ₁.nonneg _
  have hν₂ : IsDemand ν₂ := (isDemand_def _).mpr fun _ ↦ hμ₂.nonneg _
  rcases (G₂.isEquilibriumLoad_def ν₁ (y₂ ν₁)).mp (hy₂.isEquilibriumLoad hν₁) with
    ⟨f₁', hf₁', hfl₁'⟩
  rcases (G₂.isEquilibriumLoad_def ν₂ (y₂ ν₂)).mp (hy₂.isEquilibriumLoad hν₂) with
    ⟨f₂', hf₂', hfl₂'⟩
  have hf₁ : G₁.IsWardropEquilibrium μ₁ (e.symm.mapFlow f₁') := by
    have hc : ν₁ ∘ e.symm.commodityEquiv.symm = μ₁ := by ext h₁; simp [ν₁, GameEquiv.symm]
    rw [← hc]; exact (e.symm.isWardropEquilibrium_mapFlow_iff hf₁'.isFeasibleFlow).mpr hf₁'
  have hf₂ : G₁.IsWardropEquilibrium μ₂ (e.symm.mapFlow f₂') := by
    have hc : ν₂ ∘ e.symm.commodityEquiv.symm = μ₂ := by ext h₁; simp [ν₂, GameEquiv.symm]
    rw [← hc]; exact (e.symm.isWardropEquilibrium_mapFlow_iff hf₂'.isFeasibleFlow).mpr hf₂'
  have hy₁_eq : y₂ ν₁ r₂ = c₁ := by
    rw [← hfl₁', ← e.flowLoad_symm_mapFlow hmem f₁']
    exact hc₁ _ ((G₁.isEquilibriumLoad_def _ _).mpr ⟨_, hf₁, rfl⟩)
  have hy₂_eq : y₂ ν₂ r₂ = c₂ := by
    rw [← hfl₂', ← e.flowLoad_symm_mapFlow hmem f₂']
    exact hc₂ _ ((G₁.isEquilibriumLoad_def _ _).mpr ⟨_, hf₂, rfl⟩)
  have hmono := hy₂.monotone hν₁ hν₂ (fun _ ↦ hle _) r₂
  linarith

end GameEquiv

theorem IsEquivalentGame.refl {R₁ H₁ : Type*} [Fintype H₁] [DecidableEq R₁]
    (G₁ : CongestionGame R₁ H₁) : IsEquivalentGame G₁ G₁ := ⟨GameEquiv.refl G₁⟩

theorem IsEquivalentGame.symm {R₁ H₁ R₂ H₂ : Type*}
    [Fintype H₁] [Fintype H₂] [DecidableEq R₁] [DecidableEq R₂]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂}
    (h₁₂ : IsEquivalentGame G₁ G₂) : IsEquivalentGame G₂ G₁ :=
  let ⟨e₁₂⟩ := h₁₂; ⟨e₁₂.symm⟩

theorem IsEquivalentGame.trans {R₁ H₁ R₂ H₂ R₃ H₃ : Type*}
    [Fintype H₁] [Fintype H₂] [Fintype H₃]
    [DecidableEq R₁] [DecidableEq R₂] [DecidableEq R₃]
    {G₁ : CongestionGame R₁ H₁} {G₂ : CongestionGame R₂ H₂} {G₃ : CongestionGame R₃ H₃}
    (h₁₂ : IsEquivalentGame G₁ G₂) (h₂₃ : IsEquivalentGame G₂ G₃) :
    IsEquivalentGame G₁ G₃ :=
  let ⟨e₁₂⟩ := h₁₂; let ⟨e₂₃⟩ := h₂₃; ⟨e₁₂.trans e₂₃⟩

attribute [nolint defsWithUnderscore] walkVertices IsDirectedPath
  ConstrainedRoutingGame.graph ConstrainedRoutingGame.cost ConstrainedRoutingGame.origin
  ConstrainedRoutingGame.destination ConstrainedRoutingGame.routes
  ConstrainedRoutingGame.toCongestionGame ConstrainedRoutingGame.IsCommonOD
  transferFlowAt transferFlow GameEquiv.commodityEquiv GameEquiv.strategyEquiv
  IsEquivalentGame GameEquiv.mapFlow GameEquiv.refl GameEquiv.trans GameEquiv.symm

end Papers.arxiv_2308_00434
