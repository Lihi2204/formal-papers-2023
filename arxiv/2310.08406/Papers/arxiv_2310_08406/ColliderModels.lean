module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.CausalGraphs

/-!
# Collider Structural Causal Models and Mechanism Invariance

This module formalizes Structural Causal Models on the three-node collider graph `vStructureGraph`
($X \to Z \leftarrow Y$ with binary $X, Z$ and discrete $Y : \mathrm{Fin}(N + 1)$), counterfactual
consistency, exogeneity, marginalization constraints, Dawid stratified bounds, and cross-dataset
mechanism invariance under shift $\delta_X$ for `arXiv:2310.08406v1`.

## Main declarations

- `colliderCarrier`, `colliderVal`, `ColliderSCM`
- `ColliderSCM.Z_eq_realizedOutcome`, `ColliderSCM.Z_joint_eq_Z`
- `ColliderSCM.indepFun_X_Y_Z_cf`, `ColliderSCM.indepFun_X_Y`, `ColliderSCM.indepFun_XY_Z_joint`
- `ColliderSCM.standing_bounds`, `ColliderSCM.pT_eq_sum`, `ColliderSCM.pE_eq_weighted`,
  `ColliderSCM.dawid_bounds`
- `IsMergedCollider`, `isCompatibleCond_of_isMergedCollider`,
  `compatibility_identity_of_isMergedCollider`

## Source correspondence

- `sections/borrowing-information.tex`: Figure 3(b)--3(d) (`v_structure`, `v1`, `v2`),
  marginalization and invariance equations in Sections 4.1--4.2.
- `sections/probabilities-of-causation.tex`: Equation (2) (`eq:pns-dawid-bounds-main`).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Relation Set
open scoped ENNReal

namespace Papers.arxiv_2310_08406

public section

section ColliderModel

/-- Type family on `vStructureGraph` (`Fin 3`): `0 ↦ Bool` ($X$), `1 ↦ Bool` ($Z$),
`2 ↦ Fin (N + 1)` ($Y$). -/
abbrev colliderCarrier (N : ℕ) (v : Fin 3) : Type :=
  Nat.casesOn v.val Bool (fun m ↦ Nat.casesOn m Bool (fun _ ↦ Fin (N + 1)))

/-- Discrete `MeasurableSpace` instance on `colliderCarrier N v`. -/
scoped instance instMeasurableSpaceColliderCarrier (N : ℕ) (v : Fin 3) :
    MeasurableSpace (colliderCarrier N v) := ⊤

/-- Assignment function on `Fin 3` mapping `0 ↦ x`, `1 ↦ false`, `2 ↦ y`. -/
@[expose] def colliderVal {N : ℕ} (x : Bool) (y : Fin (N + 1)) : ∀ v : Fin 3, colliderCarrier N v
  | 0 => x
  | 1 => false
  | 2 => y

/-- Evaluation of `colliderVal` at vertex `0` ($X$). -/
@[simp] lemma colliderVal_zero {N : ℕ} (x : Bool) (y : Fin (N + 1)) :
    colliderVal x y 0 = x := rfl

/-- Evaluation of `colliderVal` at vertex `2` ($Y$). -/
@[simp] lemma colliderVal_two {N : ℕ} (x : Bool) (y : Fin (N + 1)) :
    colliderVal x y 2 = y := rfl

/-- A Structural Causal Model realizing the collider graph `vStructureGraph`
($X \to Z \leftarrow Y$) with binary treatment $X$, binary outcome $Z$, discrete
$Y : \mathrm{Fin}(N + 1)$, mutually independent exogenous variables, and positivity
$0 < P(X = 1) < 1$, $P(Y = y) > 0$. -/
structure ColliderSCM (N : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (𝒰 : Fin 3 → Type*) [∀ v, MeasurableSpace (𝒰 v)] where
  /-- Underlying SCM over `colliderCarrier N`. -/
  M : StructuralSCM (colliderCarrier N) 𝒰
  /-- The causal graph is `vStructureGraph` ($X \to Z \leftarrow Y$). -/
  graph_eq : M.graph = vStructureGraph
  /-- Ambient probability measure. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  prob : IsProbabilityMeasure P
  /-- Exogenous random variables. -/
  U : ∀ v, Ω → 𝒰 v
  /-- Measurability of exogenous random variables. -/
  U_meas : ∀ v, Measurable (U v)
  /-- Mutual independence of exogenous variables. -/
  U_indep : iIndepFun U P
  /-- Measurability of structural mechanisms. -/
  mech_meas : ∀ v : Fin 3, Measurable
    (fun p : (∀ w : M.graph.inNeighborSet v, colliderCarrier N w.1) × 𝒰 v ↦ M.mech v p.1 p.2)
  /-- Positivity of $P(X = b)$ for $b \in \mathrm{Bool}$. -/
  posX : ∀ b : Bool, P {ω | M.eval (fun v ↦ U v ω) 0 = b} ≠ 0
  /-- Positivity of $P(Y = y)$ for $y : \mathrm{Fin}(N + 1)$. -/
  posY : ∀ y : Fin (N + 1), P {ω | M.eval (fun v ↦ U v ω) 2 = y} ≠ 0

namespace ColliderSCM

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {𝒰 : Fin 3 → Type*}
  [∀ v, MeasurableSpace (𝒰 v)]

private lemma nonempty_Ω (S : ColliderSCM N Ω 𝒰) : Nonempty Ω := by
  have := S.prob
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : S.P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
  exact one_ne_zero ((measure_univ (μ := S.P)).symm.trans h0)

private noncomputable def u₀ (S : ColliderSCM N Ω 𝒰) : ∀ v, 𝒰 v :=
  fun v ↦ S.U v S.nonempty_Ω.some

/-- Realized treatment variable $X$ (`0`). -/
noncomputable def X (S : ColliderSCM N Ω 𝒰) (ω : Ω) : Bool :=
  S.M.eval (fun v ↦ S.U v ω) 0

/-- Realized outcome variable $Z$ (`1`). -/
noncomputable def Z (S : ColliderSCM N Ω 𝒰) (ω : Ω) : Bool :=
  S.M.eval (fun v ↦ S.U v ω) 1

/-- Realized discrete covariate/second treatment $Y$ (`2`). -/
noncomputable def Y (S : ColliderSCM N Ω 𝒰) (ω : Ω) : Fin (N + 1) :=
  S.M.eval (fun v ↦ S.U v ω) 2

/-- Counterfactual outcome $Z_x := Z_{X := x}$ under `doVertex 0 x`. -/
noncomputable def Z_cf (S : ColliderSCM N Ω 𝒰) (x : Bool) (ω : Ω) : Bool :=
  S.M.doVertexResponse 0 x (fun v ↦ S.U v ω) 1

/-- Jointly intervened counterfactual outcome $Z_{x, y} := Z_{X := x, Y := y}$. -/
noncomputable def Z_joint (S : ColliderSCM N Ω 𝒰)
    (x : Bool) (y : Fin (N + 1)) (ω : Ω) : Bool :=
  S.M.potentialResponse ({0, 2} : Set (Fin 3)) (fun w ↦ colliderVal x y w.1) (fun v ↦ S.U v ω) 1

/-- Marginal probability $p_x = P(X = 1)$. -/
noncomputable def pX (S : ColliderSCM N Ω 𝒰) : ℝ :=
  S.P.real {ω | S.X ω = true}

/-- Marginal probabilities $p_{y_i} = P(Y = i)$. -/
noncomputable def pY (S : ColliderSCM N Ω 𝒰) (i : Fin (N + 1)) : ℝ :=
  S.P.real {ω | S.Y ω = i}

/-- Observational outcome conditional probabilities $P(Z = 1 \mid X = b)$. -/
noncomputable def pT (S : ColliderSCM N Ω 𝒰) (b : Bool) : ℝ :=
  (S.P[|{ω | S.X ω = b}]).real {ω | S.Z ω = true}

/-- Marginal conditional probabilities $P(Z = 1 \mid Y = i)$. -/
noncomputable def pE (S : ColliderSCM N Ω 𝒰) (i : Fin (N + 1)) : ℝ :=
  (S.P[|{ω | S.Y ω = i}]).real {ω | S.Z ω = true}

/-- Joint conditional probabilities $P(Z = 1 \mid X = b, Y = i)$. -/
noncomputable def zCond (S : ColliderSCM N Ω 𝒰)
    (b : Bool) (i : Fin (N + 1)) : ℝ :=
  (S.P[|{ω | S.X ω = b ∧ S.Y ω = i}]).real {ω | S.Z ω = true}

/-- Probability of Necessity and Sufficiency $\mathrm{PNS} = P(Z_1 = 1, Z_0 = 0)$. -/
noncomputable def pns (S : ColliderSCM N Ω 𝒰) : ℝ :=
  ProbabilityTheory.probNecessitySufficiency S.P S.Z_cf

/-- Definitional unfolding of `ColliderSCM.X`. -/
lemma X_def (S : ColliderSCM N Ω 𝒰) (ω : Ω) : S.X ω = S.M.eval (fun v ↦ S.U v ω) 0 := by rfl

/-- Definitional unfolding of `ColliderSCM.Z`. -/
lemma Z_def (S : ColliderSCM N Ω 𝒰) (ω : Ω) : S.Z ω = S.M.eval (fun v ↦ S.U v ω) 1 := by rfl

/-- Definitional unfolding of `ColliderSCM.Y`. -/
lemma Y_def (S : ColliderSCM N Ω 𝒰) (ω : Ω) : S.Y ω = S.M.eval (fun v ↦ S.U v ω) 2 := by rfl

/-- Definitional unfolding of `ColliderSCM.Z_cf`. -/
lemma Z_cf_def (S : ColliderSCM N Ω 𝒰) (x : Bool) (ω : Ω) :
    S.Z_cf x ω = S.M.doVertexResponse 0 x (fun v ↦ S.U v ω) 1 := by rfl

/-- Definitional unfolding of `ColliderSCM.Z_joint`. -/
lemma Z_joint_def (S : ColliderSCM N Ω 𝒰) (x : Bool) (y : Fin (N + 1)) (ω : Ω) :
    S.Z_joint x y ω = S.M.potentialResponse ({0, 2} : Set (Fin 3))
      (fun w ↦ colliderVal x y w.1) (fun v ↦ S.U v ω) 1 := by rfl

/-- Definitional unfolding of `ColliderSCM.pX`. -/
lemma pX_def (S : ColliderSCM N Ω 𝒰) : S.pX = S.P.real {ω | S.X ω = true} := by rfl

/-- Definitional unfolding of `ColliderSCM.pY`. -/
lemma pY_def (S : ColliderSCM N Ω 𝒰) (i : Fin (N + 1)) :
    S.pY i = S.P.real {ω | S.Y ω = i} := by rfl

/-- Definitional unfolding of `ColliderSCM.pT`. -/
lemma pT_def (S : ColliderSCM N Ω 𝒰) (b : Bool) :
    S.pT b = (S.P[|{ω | S.X ω = b}]).real {ω | S.Z ω = true} := by rfl

/-- Definitional unfolding of `ColliderSCM.pE`. -/
lemma pE_def (S : ColliderSCM N Ω 𝒰) (i : Fin (N + 1)) :
    S.pE i = (S.P[|{ω | S.Y ω = i}]).real {ω | S.Z ω = true} := by rfl

/-- Definitional unfolding of `ColliderSCM.zCond`. -/
lemma zCond_def (S : ColliderSCM N Ω 𝒰) (b : Bool) (i : Fin (N + 1)) :
    S.zCond b i = (S.P[|{ω | S.X ω = b ∧ S.Y ω = i}]).real {ω | S.Z ω = true} := by rfl

/-- Definitional unfolding of `ColliderSCM.pns`. -/
lemma pns_def (S : ColliderSCM N Ω 𝒰) :
    S.pns = ProbabilityTheory.probNecessitySufficiency S.P S.Z_cf := by rfl

/-- Treatment vertex `0` is a source in `S.M.graph`. -/
lemma isSource_zero (S : ColliderSCM N Ω 𝒰) : S.M.graph.IsSource 0 := by
  rw [S.graph_eq]; exact isSource_vStructureGraph.1

/-- Auxiliary treatment/covariate vertex `2` is a source in `S.M.graph`. -/
lemma isSource_two (S : ColliderSCM N Ω 𝒰) : S.M.graph.IsSource 2 := by
  rw [S.graph_eq]; exact isSource_vStructureGraph.2.1

/-- Measurability of the endogenous evaluation `S.M.eval` at any vertex `v`. -/
lemma measurable_eval (S : ColliderSCM N Ω 𝒰) (v : Fin 3) :
    Measurable (fun ω ↦ S.M.eval (fun w ↦ S.U w ω) v) := by
  have hwf : WellFounded S.M.graph.Adj := by
    have hirr : Std.Irrefl (TransGen S.M.graph.Adj) := ⟨S.M.acyclic.not_transGen_self⟩
    have htr : IsTrans (Fin 3) (TransGen S.M.graph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl _)
  induction v using hwf.induction with
  | h v ih =>
    have hfun : (fun ω ↦ S.M.eval (fun w ↦ S.U w ω) v) =
        fun ω ↦ S.M.mech v (fun w ↦ S.M.eval (fun t ↦ S.U t ω) w.1) (S.U v ω) := by
      funext ω; exact S.M.eval_eq _ v
    rw [hfun]
    exact (S.mech_meas v).comp ((measurable_pi_iff.mpr fun w ↦ ih w.1 w.2).prodMk (S.U_meas v))

/-- Measurability of `S.X`. -/
lemma measurable_X (S : ColliderSCM N Ω 𝒰) : Measurable S.X := S.measurable_eval 0

/-- Measurability of `S.Z`. -/
lemma measurable_Z (S : ColliderSCM N Ω 𝒰) : Measurable S.Z := S.measurable_eval 1

/-- Measurability of `S.Y`. -/
lemma measurable_Y (S : ColliderSCM N Ω 𝒰) : Measurable S.Y := S.measurable_eval 2

/-- Measurability of the single-node intervention `doVertexResponse 0 x` at vertex `v`. -/
lemma measurable_doVertex (S : ColliderSCM N Ω 𝒰) (x : Bool) (v : Fin 3) :
    Measurable (fun ω ↦ S.M.doVertexResponse 0 x (fun w ↦ S.U w ω) v) := by
  have hwf : WellFounded (S.M.doVertex 0 x).graph.Adj := by
    have hirr : Std.Irrefl (TransGen (S.M.doVertex 0 x).graph.Adj) :=
      ⟨(S.M.doVertex 0 x).acyclic.not_transGen_self⟩
    have htr : IsTrans (Fin 3) (TransGen (S.M.doVertex 0 x).graph.Adj) :=
      ⟨fun _ _ _ ↦ TransGen.trans⟩
    exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl _)
  induction v using hwf.induction with
  | h v ih =>
    by_cases hv : v = 0
    · subst hv
      have hconst : (fun ω ↦ S.M.doVertexResponse 0 x (fun w ↦ S.U w ω) 0) = fun _ ↦ x := by
        funext ω; exact S.M.doVertexResponse_self 0 x _
      rw [hconst]; exact measurable_const
    · have hv' : v ∉ ({0} : Set (Fin 3)) := by simpa using hv
      have hfun : (fun ω ↦ S.M.doVertexResponse 0 x (fun w ↦ S.U w ω) v) =
          fun ω ↦ S.M.mech v
            (fun w ↦ S.M.doVertexResponse 0 x (fun t ↦ S.U t ω) w.1) (S.U v ω) := by
        funext ω
        rw [StructuralSCM.doVertexResponse_apply, StructuralSCM.eval_eq]
        exact dite_eq_right (c := v ∈ ({0} : Set (Fin 3))) (h := Classical.propDecidable _)
          (hnc := hv')
      rw [hfun]
      have hsub : ∀ w : S.M.graph.inNeighborSet v, (S.M.doVertex 0 x).graph.Adj w.1 v := by
        rintro ⟨w, hw⟩
        rw [StructuralSCM.doVertex_graph, Digraph.deleteInEdges_adj]
        exact ⟨hv', Digraph.mem_inNeighborSet_iff.mp hw⟩
      exact (S.mech_meas v).comp
        ((measurable_pi_iff.mpr fun w ↦ ih w.1 (hsub w)).prodMk (S.U_meas v))

/-- Measurability of counterfactual outcome `S.Z_cf x`. -/
lemma measurable_Z_cf (S : ColliderSCM N Ω 𝒰) (x : Bool) : Measurable (S.Z_cf x) :=
  S.measurable_doVertex x 1

/-- Consistency: $Z = Z_X$ identically on `Ω`. -/
theorem Z_eq_realizedOutcome (S : ColliderSCM N Ω 𝒰) :
    S.Z = realizedOutcome S.X S.Z_cf := by
  funext ω
  exact S.M.eval_eq_realizedOutcome 0 (Equiv.refl Bool) (fun v ↦ S.U v ω) 1

/-- Counterfactual consistency for $(X, Y)$: on $\{X = x \wedge Y = y\}$, $Z_{x, y} = Z$. -/
theorem Z_joint_eq_Z (S : ColliderSCM N Ω 𝒰) {ω : Ω} {x : Bool} {y : Fin (N + 1)}
    (hx : S.X ω = x) (hy : S.Y ω = y) : S.Z_joint x y ω = S.Z ω := by
  rw [Z_joint_def, Z_def]
  refine S.M.potentialResponse_eq_eval_of_eq ({0, 2} : Set (Fin 3))
    (fun w ↦ colliderVal x y w.1) (fun v ↦ S.U v ω) ?_ 1
  rintro ⟨v, hv⟩
  rcases hv with rfl | h2
  · exact hx
  · obtain rfl : v = 2 := Set.mem_singleton_iff.mp h2
    exact hy

/-- Exogeneity of $X$ against $(Y, Z_b)$ derived from
`StructuralSCM.indepFun_source_doVertexResponse`. -/
theorem indepFun_X_Y_Z_cf (S : ColliderSCM N Ω 𝒰) (b : Bool) :
    IndepFun S.X (fun ω ↦ (S.Y ω, S.Z_cf b ω)) S.P := by
  have hind := S.M.indepFun_source_doVertexResponse (0 : Fin 3) S.isSource_zero
    (fun i : Unit ⊕ Bool ↦ match i with | .inl () => false | .inr c => c)
    (fun i : Unit ⊕ Bool ↦ match i with | .inl () => (2 : Fin 3) | .inr _ => (1 : Fin 3))
    S.P S.U S.U_meas S.U_indep S.mech_meas S.u₀
  have hnot : (0 : Fin 3) ∉ S.M.graph.ancestorSet ({2} : Set (Fin 3)) := by
    intro hm
    rcases S.M.graph.mem_ancestorSet_iff.mp hm with ⟨t, ht, h0t⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    cases h0t with
    | tail _ hadj => exact S.isSource_two _ hadj
  have hYeq : (fun ω ↦ S.M.doVertexResponse 0 false (fun v ↦ S.U v ω) 2) = S.Y := by
    funext ω
    exact S.M.doVertexResponse_eq_eval_of_notMem_ancestorSet 0 false _ hnot
  let φ : (∀ i : Unit ⊕ Bool, colliderCarrier N
      (match i with | .inl () => (2 : Fin 3) | .inr _ => (1 : Fin 3))) →
      Fin (N + 1) × Bool :=
    fun f ↦ (f (.inl ()), f (.inr b))
  have hφ : Measurable φ :=
    (measurable_pi_apply (Sum.inl ())).prodMk (measurable_pi_apply (Sum.inr b))
  have hcomp := hind.comp measurable_id hφ
  have hR : (φ ∘ fun ω i ↦ S.M.doVertexResponse 0
      (match i with | .inl () => false | .inr c => c) (fun w ↦ S.U w ω)
      (match i with | .inl () => 2 | .inr _ => 1)) =
      fun ω ↦ (S.Y ω, S.Z_cf b ω) := by
    funext ω
    exact Prod.ext (congrFun hYeq ω) rfl
  rw [hR] at hcomp
  exact hcomp

/-- Marginal independence $X \perp Y$. -/
theorem indepFun_X_Y (S : ColliderSCM N Ω 𝒰) : IndepFun S.X S.Y S.P :=
  (S.indepFun_X_Y_Z_cf false).comp measurable_id measurable_fst

/-- Joint exogeneity $(X, Y) \perp Z_{x, y}$ from `indepFun_ancestral_potentialResponse`. -/
theorem indepFun_XY_Z_joint (S : ColliderSCM N Ω 𝒰) :
    IndepFun (fun ω ↦ (S.X ω, S.Y ω))
      (fun ω (p : Bool × Fin (N + 1)) ↦ S.Z_joint p.1 p.2 ω) S.P := by
  have hanc : S.M.graph.IsAncestralSet ({0, 2} : Set (Fin 3)) := by
    rw [Digraph.isAncestralSet_iff]
    rintro u v huv hv
    rw [S.graph_eq] at huv
    simp only [vStructureGraph_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hv
  let vals : Bool × Fin (N + 1) → ∀ w : ({0, 2} : Set (Fin 3)), colliderCarrier N w.1 :=
    fun p w ↦ colliderVal p.1 p.2 w.1
  have hind := S.M.indepFun_ancestral_potentialResponse ({0, 2} : Set (Fin 3)) hanc vals
    S.P S.U S.U_meas S.U_indep S.mech_meas S.u₀
  let φ : (∀ a : ({0, 2} : Set (Fin 3)), colliderCarrier N a.1) → Bool × Fin (N + 1) :=
    fun f ↦ (f ⟨0, Or.inl rfl⟩, f ⟨2, Or.inr rfl⟩)
  let ψ : (Bool × Fin (N + 1) → ∀ v : Fin 3, colliderCarrier N v) →
      (Bool × Fin (N + 1) → Bool) :=
    fun g p ↦ g p 1
  have hφ : Measurable φ :=
    (measurable_pi_apply (⟨0, Or.inl rfl⟩ : ({0, 2} : Set (Fin 3)))).prodMk
      (measurable_pi_apply (⟨2, Or.inr rfl⟩ : ({0, 2} : Set (Fin 3))))
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply (1 : Fin 3)).comp (measurable_pi_apply p)
  exact hind.comp hφ hψ

/-- Positivity of the joint event $P(X = b, Y = y) > 0$. -/
lemma pos_inter_X_Y (S : ColliderSCM N Ω 𝒰) (b : Bool) (y : Fin (N + 1)) :
    S.P {ω | S.X ω = b ∧ S.Y ω = y} ≠ 0 := by
  have heq : {ω | S.X ω = b ∧ S.Y ω = y} = S.X ⁻¹' {b} ∩ S.Y ⁻¹' {y} := rfl
  rw [heq, S.indepFun_X_Y.measure_inter_preimage_eq_mul {b} {y} (measurableSet_singleton b)
    (measurableSet_singleton y)]
  exact mul_ne_zero (S.posX b) (S.posY y)

/-- Conditional identification $P(Z = 1 \mid X = b, Y = y) = P(Z_{b, y} = 1)$. -/
lemma zCond_eq_Z_joint (S : ColliderSCM N Ω 𝒰) (b : Bool) (y : Fin (N + 1)) :
    S.zCond b y = S.P.real {ω | S.Z_joint b y ω = true} := by
  have := S.prob
  rw [zCond_def]
  have heq_set : {ω | S.X ω = b ∧ S.Y ω = y} ∩ {ω | S.Z ω = true} =
      {ω | S.X ω = b ∧ S.Y ω = y} ∩ {ω | S.Z_joint b y ω = true} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    rintro ⟨hx, hy⟩
    rw [S.Z_joint_eq_Z hx hy]
  have hsXY : MeasurableSet {ω | S.X ω = b ∧ S.Y ω = y} :=
    (S.measurable_X (measurableSet_singleton b)).inter (S.measurable_Y (measurableSet_singleton y))
  rw [cond_real_apply_eq_div hsXY, heq_set, ← cond_real_apply_eq_div hsXY]
  exact cond_real_eq_of_indepFun_prod S.measurable_X S.measurable_Y b y (S.pos_inter_X_Y b y)
    (S.indepFun_XY_Z_joint.comp measurable_id (measurable_pi_apply (b, y))) true

/-- Standing positivity inequalities $0 < p_x < 1$, $0 < p_{y_i}$, $\sum p_{y_i} = 1$, and
$z(b, i) \in [0, 1]$. -/
theorem standing_bounds (S : ColliderSCM N Ω 𝒰) :
    (0 < S.pX ∧ S.pX < 1) ∧ (∀ i, 0 < S.pY i) ∧ (∑ i : Fin (N + 1), S.pY i = 1) ∧
      (∀ b i, 0 ≤ S.zCond b i ∧ S.zCond b i ≤ 1) := by
  have := S.prob
  have hpX0 : 0 < S.pX := by
    rw [pX_def, Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (S.posX true), measure_lt_top S.P _⟩
  have hpX0' : 0 < S.P.real {ω | S.X ω = false} := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (S.posX false), measure_lt_top S.P _⟩
  have hsumX : S.P.real {ω | S.X ω = false} = 1 - S.pX :=
    prob_real_false_eq_one_sub S.P S.measurable_X
  have hpX1 : S.pX < 1 := by linarith
  have hpY0 : ∀ i, 0 < S.pY i := fun i ↦ by
    rw [pY_def, Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (S.posY i), measure_lt_top S.P _⟩
  have hsumY : ∑ i : Fin (N + 1), S.pY i = 1 := by
    have hpre : ∀ T : Finset (Fin (N + 1)),
        S.P (S.Y ⁻¹' (T : Set (Fin (N + 1)))) = ∑ i ∈ T, S.P {ω | S.Y ω = i} := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        have hYs : MeasurableSet {ω | S.Y ω = i} := S.measurable_Y (measurableSet_singleton i)
        have hsp := measure_inter_add_sdiff (μ := S.P)
          (S.Y ⁻¹' insert i (T : Set (Fin (N + 1)))) hYs
        have hinter : (S.Y ⁻¹' insert i (T : Set (Fin (N + 1)))) ∩ {ω | S.Y ω = i} =
            {ω | S.Y ω = i} := by
          ext ω; simp only [mem_inter_iff, mem_preimage, mem_insert_iff, mem_ofPred_eq]; tauto
        have hdiff : (S.Y ⁻¹' insert i (T : Set (Fin (N + 1)))) \ {ω | S.Y ω = i} =
            S.Y ⁻¹' (T : Set (Fin (N + 1))) := by
          ext ω
          simp only [mem_sdiff, mem_preimage, mem_insert_iff, mem_ofPred_eq]
          constructor
          · rintro ⟨hyT, hne⟩
            rcases hyT with rfl | hm
            · exact (hne rfl).elim
            · exact hm
          · rintro hm; exact ⟨Or.inr hm, fun heq ↦ hi (heq ▸ hm)⟩
        rw [hinter, hdiff] at hsp
        rw [Finset.coe_insert, ← hsp, ih, Finset.sum_insert hi]
    have hu := hpre Finset.univ
    simp only [Finset.coe_univ, Set.preimage_univ, measure_univ] at hu
    have hreal : S.P.real Set.univ = ∑ i : Fin (N + 1), S.pY i := by
      rw [Measure.real, measure_univ, hu, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      rfl
    have hU1 : S.P.real Set.univ = 1 := by simp [Measure.real]
    rw [← hreal, hU1]
  have hz : ∀ b i, 0 ≤ S.zCond b i ∧ S.zCond b i ≤ 1 := fun b i ↦ by
    have : IsProbabilityMeasure (S.P[|{ω | S.X ω = b ∧ S.Y ω = i}]) :=
      cond_isProbabilityMeasure (S.pos_inter_X_Y b i)
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  exact ⟨⟨hpX0, hpX1⟩, hpY0, hsumY, hz⟩

/-- Complement identity $P(Z = 0 \mid X = 0) = 1 - P(Z = 1 \mid X = 0)$. -/
lemma pT_false_compl (S : ColliderSCM N Ω 𝒰) :
    (S.P[|{ω | S.X ω = false}]).real {ω | S.Z ω = false} = 1 - S.pT false := by
  have := S.prob
  have : IsProbabilityMeasure (S.P[|{ω | S.X ω = false}]) :=
    cond_isProbabilityMeasure (S.posX false)
  rw [pT_def]
  exact prob_real_false_eq_one_sub _ S.measurable_Z

/-- Target marginalization equation:
$p^T_{1b} = \sum_{i = 0}^N p_{y_i} P(Z = 1 \mid X = b, Y = i)$. -/
theorem pT_eq_sum (S : ColliderSCM N Ω 𝒰) (b : Bool) :
    S.pT b = ∑ i : Fin (N + 1), S.pY i * S.zCond b i := by
  have := S.prob
  exact cond_fiber_sum_eq S.measurable_X S.measurable_Y S.indepFun_X_Y b (S.posX b)

/-- External marginalization equation:
$p^E_{1i} = p_x P(Z = 1 \mid X = 1, Y = i) + (1 - p_x) P(Z = 1 \mid X = 0, Y = i)$. -/
theorem pE_eq_weighted (S : ColliderSCM N Ω 𝒰) (i : Fin (N + 1)) :
    S.pE i = S.pX * S.zCond true i + (1 - S.pX) * S.zCond false i := by
  have := S.prob
  have : IsProbabilityMeasure (S.P[|{ω | S.Y ω = i}]) := cond_isProbabilityMeasure (S.posY i)
  have hpart := cond_real_bin_partition (S.P[|{ω | S.Y ω = i}]) S.measurable_X {ω | S.Z ω = true}
  have hY : MeasurableSet {ω | S.Y ω = i} := S.measurable_Y (measurableSet_singleton i)
  have hYi : S.P {ω | S.Y ω = i} ≠ 0 := S.posY i
  have hXind (b : Bool) :
      (S.P[|{ω | S.Y ω = i}]).real {ω | S.X ω = b} = S.P.real {ω | S.X ω = b} := by
    rw [cond_real_apply_eq_div hY]
    have hmul := measureReal_inter_eq_mul_of_indepFun S.indepFun_X_Y (measurableSet_singleton b)
      (measurableSet_singleton i)
    have hxpre : S.X ⁻¹' {b} = {ω | S.X ω = b} := rfl
    have hypre : S.Y ⁻¹' {i} = {ω | S.Y ω = i} := rfl
    rw [hxpre, hypre] at hmul
    rw [Set.inter_comm {ω | S.Y ω = i}, hmul,
      mul_div_cancel_right₀ _ ((measureReal_ne_zero_iff).mpr hYi)]
  have hXfalse : S.P.real {ω | S.X ω = false} = 1 - S.pX := by
    rw [pX_def]
    exact prob_real_false_eq_one_sub S.P S.measurable_X
  have hcc (b : Bool) :
      (S.P[|{ω | S.Y ω = i}])[|{ω | S.X ω = b}] = S.P[|{ω | S.X ω = b ∧ S.Y ω = i}] := by
    have hsX : MeasurableSet {ω | S.X ω = b} := S.measurable_X (measurableSet_singleton b)
    rw [cond_cond_eq_cond_inter hY hsX]
    congr 1; ext ω; simp only [mem_inter_iff, mem_ofPred_eq, and_comm]
  rw [pE_def, hpart, hXind true, hXind false, hXfalse, hcc true, hcc false]
  rfl

/-- Stratified Dawid--Musio--Murtas bounds on `S.pns`. -/
theorem dawid_bounds (S : ColliderSCM N Ω 𝒰) :
    deltaOfCond N S.pY S.zCond ≤ S.pns ∧
      S.pns ≤ S.pT true - gammaOfCond N S.pY S.zCond := by
  have := S.prob
  have hdb := dawid_bounds_of_exog S.measurable_X (S.measurable_Z_cf false) S.measurable_Y
    (S.posX false) (S.posX true) (S.indepFun_X_Y_Z_cf false) (S.indepFun_X_Y_Z_cf true)
  rw [← S.Z_eq_realizedOutcome] at hdb
  have hfalse (i : Fin (N + 1)) :
      (S.P[|{ω | S.X ω = false ∧ S.Y ω = i}]).real {ω | S.Z ω = false} =
        1 - S.zCond false i := by
    have : IsProbabilityMeasure (S.P[|{ω | S.X ω = false ∧ S.Y ω = i}]) :=
      cond_isProbabilityMeasure (S.pos_inter_X_Y false i)
    rw [zCond_def]
    exact prob_real_false_eq_one_sub _ S.measurable_Z
  simpa only [deltaOfCond_def, gammaOfCond_def, pY_def, pT_def, zCond_def, pns_def,
    dawidLowerBound_def, dawidUpperDefect_def, hfalse] using hdb

end ColliderSCM

section MergedCollider

variable {N : ℕ} {ΩT ΩE : Type*} [MeasurableSpace ΩT] [MeasurableSpace ΩE]
  {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]

/-- Compatibility and causal mechanism invariance between a target `ColliderSCM` `T` and an
external `ColliderSCM` `E` with treatment-assignment shift `δX`: matching $Y$-marginals
$P^E(Y = i) = P^T(Y = i)$, shifted treatment probability $P^E(X = 1) = P^T(X = 1) + \delta_X$,
and invariant interventional outcome distribution $P^E(Z_{x, y} = 1) = P^T(Z_{x, y} = 1)$. -/
def IsMergedCollider (T : ColliderSCM N ΩT 𝒰T) (E : ColliderSCM N ΩE 𝒰E) (δX : ℝ) : Prop :=
  (∀ i, E.pY i = T.pY i) ∧
    E.pX = T.pX + δX ∧
    (∀ b i, E.P.real {ω | E.Z_joint b i ω = true} = T.P.real {ω | T.Z_joint b i ω = true})

/-- Definitional characterization of `IsMergedCollider`. -/
lemma isMergedCollider_iff (T : ColliderSCM N ΩT 𝒰T) (E : ColliderSCM N ΩE 𝒰E) (δX : ℝ) :
    IsMergedCollider T E δX ↔
      (∀ i, E.pY i = T.pY i) ∧
        E.pX = T.pX + δX ∧
        (∀ b i, E.P.real {ω | E.Z_joint b i ω = true} =
          T.P.real {ω | T.Z_joint b i ω = true}) :=
  .rfl

/-- Causal mechanism invariance identifies external and target conditionals
$P^E(Z = 1 \mid X = b, Y = i) = P^T(Z = 1 \mid X = b, Y = i)$. -/
theorem E_zCond_eq_T_zCond {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ}
    (h : IsMergedCollider T E δX) (b : Bool) (i : Fin (N + 1)) :
    E.zCond b i = T.zCond b i := by
  rw [E.zCond_eq_Z_joint, T.zCond_eq_Z_joint, h.2.2 b i]

/-- Target conditional probabilities `T.zCond` satisfy `IsCompatibleCond` with
$q_x = p_x + \delta_X$, target marginals `T.pT`, and external marginals `E.pE`. -/
theorem isCompatibleCond_of_isMergedCollider {T : ColliderSCM N ΩT 𝒰T}
    {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ} (h : IsMergedCollider T E δX) :
    IsCompatibleCond N (T.pX + δX) T.pY (T.pT false) (T.pT true) E.pE T.zCond := by
  rw [isCompatibleCond_iff]
  refine ⟨T.standing_bounds.2.2.2, (T.pT_eq_sum false).symm,
    (T.pT_eq_sum true).symm, fun i ↦ ?_⟩
  rw [← h.2.1, E.pE_eq_weighted i, E_zCond_eq_T_zCond h true i,
    E_zCond_eq_T_zCond h false i]

/-- Compatibility identity for merged collider SCMs:
$p^T_{11}(p_x + \delta_X) + p^T_{10}(1 - p_x - \delta_X) = \sum_{i = 0}^N p_{y_i} p^E_{1i}$. -/
theorem compatibility_identity_of_isMergedCollider {T : ColliderSCM N ΩT 𝒰T}
    {E : ColliderSCM N ΩE 𝒰E} {δX : ℝ} (h : IsMergedCollider T E δX) :
    T.pT true * (T.pX + δX) + T.pT false * (1 - T.pX - δX) =
      ∑ i : Fin (N + 1), T.pY i * E.pE i := by
  have hc := compatibility_identity (isCompatibleCond_of_isMergedCollider h)
  linarith

end MergedCollider

end ColliderModel

end

end Papers.arxiv_2310_08406
