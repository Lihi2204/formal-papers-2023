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
# Trident Structural Causal Models and Stratified Mechanism Invariance

This module formalizes Structural Causal Models on the unconfounded trident graph
`tridentGraph` ($X, Y, C \to Z$, Figures 3(a) and 4(a)) and the confounded trident graph
`confoundedTridentGraph` ($C \to X$ and $X, Y, C \to Z$, Figure 4(b)), together with counterfactual
consistency, exogeneity, Dawid bounds over $(Y, C)$, marginalization equations, and cross-dataset
invariance `IsMergedTrident` with stratum-wise shifts $\delta^C_X$ for `arXiv:2310.08406v1`.

## Main declarations

- `tridentCarrier`, `tridentVal`, `TridentSCM`, `ConfoundedTridentSCM`
- `TridentSCM.Z_eq_realizedOutcome`, `TridentSCM.indepFun_X_YC_Z_cf`,
  `TridentSCM.indepFun_XYC_Z_joint`, `TridentSCM.dawid_bounds_YC`,
  `TridentSCM.pTC_eq_sum`, `TridentSCM.pE_eq_weighted`
- `ConfoundedTridentSCM.indepFun_XC_Y`, `ConfoundedTridentSCM.pE_eq_weighted`
- `IsMergedTrident`, `E_zCond_eq_T_zCond_trident`,
  `isCompatibleCond_of_isMergedTrident`, `compatibility_identity_of_isMergedTrident`

## Source correspondence

- `sections/borrowing-information.tex`: Figure 3(a) (`tr1`), invariant interventional marginals.
- `sections/merging-observational-experimental.tex`: Figures 4(a)--4(b)
  (`simple_trident`, `confounded_trident`), Theorem 4 (`thm:covariate-instrument-bounds`),
  and stratified constraints for Theorem 6 (`thm:experimental-observational-bounds`).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Relation Set
open scoped ENNReal

namespace Papers.arxiv_2310_08406

public section

section Carriers

/-- Type family on `tridentGraph` and `confoundedTridentGraph` (`Fin 4`):
`0 ↦ Bool` ($X$), `1 ↦ Bool` ($Z$), `2 ↦ Fin (N + 1)` ($Y$), `3 ↦ Fin (M_dim + 1)` ($C$). -/
abbrev tridentCarrier (N M_dim : ℕ) (v : Fin 4) : Type :=
  Nat.casesOn v.val Bool
    (fun m ↦ Nat.casesOn m Bool
      (fun k ↦ Nat.casesOn k (Fin (N + 1)) (fun _ ↦ Fin (M_dim + 1))))

/-- Discrete `MeasurableSpace` instance on `tridentCarrier N M_dim v`. -/
scoped instance instMeasurableSpaceTridentCarrier (N M_dim : ℕ) (v : Fin 4) :
    MeasurableSpace (tridentCarrier N M_dim v) := ⊤

/-- Assignment function on `Fin 4` mapping `0 ↦ x`, `1 ↦ false`, `2 ↦ y`, `3 ↦ c`. -/
@[expose] def tridentVal {N M_dim : ℕ} (x : Bool) (y : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    ∀ v : Fin 4, tridentCarrier N M_dim v
  | 0 => x
  | 1 => false
  | 2 => y
  | 3 => c

/-- Evaluation of `tridentVal` at vertex `0` ($X$). -/
@[simp] lemma tridentVal_zero {N M_dim : ℕ} (x : Bool) (y : Fin (N + 1))
    (c : Fin (M_dim + 1)) : tridentVal x y c 0 = x := rfl

/-- Evaluation of `tridentVal` at vertex `2` ($Y$). -/
@[simp] lemma tridentVal_two {N M_dim : ℕ} (x : Bool) (y : Fin (N + 1))
    (c : Fin (M_dim + 1)) : tridentVal x y c 2 = y := rfl

/-- Evaluation of `tridentVal` at vertex `3` ($C$). -/
@[simp] lemma tridentVal_three {N M_dim : ℕ} (x : Bool) (y : Fin (N + 1))
    (c : Fin (M_dim + 1)) : tridentVal x y c 3 = c := rfl

end Carriers

section UnconfoundedTrident

/-- A Structural Causal Model realizing `tridentGraph` ($X, Y, C \to Z$) with binary treatment
$X$, binary outcome $Z$, discrete $Y : \mathrm{Fin}(N + 1)$, discrete $C : \mathrm{Fin}(M + 1)$,
mutually independent exogenous variables, and full positivity on $(X, Y, C)$. -/
structure TridentSCM (N M_dim : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (𝒰 : Fin 4 → Type*) [∀ v, MeasurableSpace (𝒰 v)] where
  /-- Underlying SCM over `tridentCarrier N M_dim`. -/
  M : StructuralSCM (tridentCarrier N M_dim) 𝒰
  /-- The causal graph is `tridentGraph`. -/
  graph_eq : M.graph = tridentGraph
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
  mech_meas : ∀ v : Fin 4, Measurable
    (fun p : (∀ w : M.graph.inNeighborSet v, tridentCarrier N M_dim w.1) × 𝒰 v ↦
      M.mech v p.1 p.2)
  /-- Positivity of $P(X = b)$ for $b \in \mathrm{Bool}$. -/
  posX : ∀ b : Bool, P {ω | M.eval (fun v ↦ U v ω) 0 = b} ≠ 0
  /-- Positivity of $P(Y = y)$ for $y : \mathrm{Fin}(N + 1)$. -/
  posY : ∀ y : Fin (N + 1), P {ω | M.eval (fun v ↦ U v ω) 2 = y} ≠ 0
  /-- Positivity of $P(C = c)$ for $c : \mathrm{Fin}(M + 1)$. -/
  posC : ∀ c : Fin (M_dim + 1), P {ω | M.eval (fun v ↦ U v ω) 3 = c} ≠ 0

namespace TridentSCM

variable {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω] {𝒰 : Fin 4 → Type*}
  [∀ v, MeasurableSpace (𝒰 v)]

private lemma nonempty_Ω (S : TridentSCM N M_dim Ω 𝒰) : Nonempty Ω := by
  have := S.prob
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : S.P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
  exact one_ne_zero ((measure_univ (μ := S.P)).symm.trans h0)

private noncomputable def u₀ (S : TridentSCM N M_dim Ω 𝒰) : ∀ v, 𝒰 v :=
  fun v ↦ S.U v S.nonempty_Ω.some

/-- Realized treatment variable $X$ (`0`). -/
noncomputable def X (S : TridentSCM N M_dim Ω 𝒰) (ω : Ω) : Bool :=
  S.M.eval (fun v ↦ S.U v ω) 0

/-- Realized outcome variable $Z$ (`1`). -/
noncomputable def Z (S : TridentSCM N M_dim Ω 𝒰) (ω : Ω) : Bool :=
  S.M.eval (fun v ↦ S.U v ω) 1

/-- Realized auxiliary variable $Y$ (`2`). -/
noncomputable def Y (S : TridentSCM N M_dim Ω 𝒰) (ω : Ω) : Fin (N + 1) :=
  S.M.eval (fun v ↦ S.U v ω) 2

/-- Realized observed covariate $C$ (`3`). -/
noncomputable def C (S : TridentSCM N M_dim Ω 𝒰) (ω : Ω) : Fin (M_dim + 1) :=
  S.M.eval (fun v ↦ S.U v ω) 3

/-- Counterfactual outcome $Z_x := Z_{X := x}$ under `doVertex 0 x`. -/
noncomputable def Z_cf (S : TridentSCM N M_dim Ω 𝒰) (x : Bool) (ω : Ω) : Bool :=
  S.M.doVertexResponse 0 x (fun v ↦ S.U v ω) 1

/-- Jointly intervened counterfactual outcome $Z_{x, y, c} := Z_{X := x, Y := y, C := c}$. -/
noncomputable def Z_joint (S : TridentSCM N M_dim Ω 𝒰)
    (x : Bool) (y : Fin (N + 1)) (c : Fin (M_dim + 1)) (ω : Ω) : Bool :=
  S.M.potentialResponse ({0, 2, 3} : Set (Fin 4))
    (fun w ↦ tridentVal x y c w.1) (fun v ↦ S.U v ω) 1

/-- Marginal probability $p_x = P(X = 1)$. -/
noncomputable def pX (S : TridentSCM N M_dim Ω 𝒰) : ℝ :=
  S.P.real {ω | S.X ω = true}

/-- Marginal probability $p_{y_i} = P(Y = i)$. -/
noncomputable def pY (S : TridentSCM N M_dim Ω 𝒰) (i : Fin (N + 1)) : ℝ :=
  S.P.real {ω | S.Y ω = i}

/-- Marginal probability $P(C = c)$. -/
noncomputable def pC (S : TridentSCM N M_dim Ω 𝒰) (c : Fin (M_dim + 1)) : ℝ :=
  S.P.real {ω | S.C ω = c}

/-- Observational outcome probability $P(Z = 1 \mid X = b)$. -/
noncomputable def pT (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) : ℝ :=
  (S.P[|{ω | S.X ω = b}]).real {ω | S.Z ω = true}

/-- Stratified outcome probability $p^T_{1bc} = P(Z = 1 \mid X = b, C = c)$. -/
noncomputable def pTC (S : TridentSCM N M_dim Ω 𝒰)
    (b : Bool) (c : Fin (M_dim + 1)) : ℝ :=
  (S.P[|{ω | S.X ω = b ∧ S.C ω = c}]).real {ω | S.Z ω = true}

/-- Marginal conditional probability $P(Z = 1 \mid Y = i, C = c)$. -/
noncomputable def pE (S : TridentSCM N M_dim Ω 𝒰)
    (i : Fin (N + 1)) (c : Fin (M_dim + 1)) : ℝ :=
  (S.P[|{ω | S.Y ω = i ∧ S.C ω = c}]).real {ω | S.Z ω = true}

/-- Joint conditional probability $P(Z = 1 \mid X = b, Y = i, C = c)$. -/
noncomputable def zCond (S : TridentSCM N M_dim Ω 𝒰)
    (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) : ℝ :=
  (S.P[|{ω | S.X ω = b ∧ S.Y ω = i ∧ S.C ω = c}]).real {ω | S.Z ω = true}

/-- Probability of Necessity and Sufficiency $\mathrm{PNS} = P(Z_1 = 1, Z_0 = 0)$. -/
noncomputable def pns (S : TridentSCM N M_dim Ω 𝒰) : ℝ :=
  ProbabilityTheory.probNecessitySufficiency S.P S.Z_cf

/-- Definitional unfolding of `TridentSCM.X`. -/
lemma X_def (S : TridentSCM N M_dim Ω 𝒰) (ω : Ω) : S.X ω = S.M.eval (fun v ↦ S.U v ω) 0 := by rfl

/-- Definitional unfolding of `TridentSCM.Z`. -/
lemma Z_def (S : TridentSCM N M_dim Ω 𝒰) (ω : Ω) : S.Z ω = S.M.eval (fun v ↦ S.U v ω) 1 := by rfl

/-- Definitional unfolding of `TridentSCM.Y`. -/
lemma Y_def (S : TridentSCM N M_dim Ω 𝒰) (ω : Ω) : S.Y ω = S.M.eval (fun v ↦ S.U v ω) 2 := by rfl

/-- Definitional unfolding of `TridentSCM.C`. -/
lemma C_def (S : TridentSCM N M_dim Ω 𝒰) (ω : Ω) : S.C ω = S.M.eval (fun v ↦ S.U v ω) 3 := by rfl

/-- Definitional unfolding of `TridentSCM.Z_cf`. -/
lemma Z_cf_def (S : TridentSCM N M_dim Ω 𝒰) (x : Bool) (ω : Ω) :
    S.Z_cf x ω = S.M.doVertexResponse 0 x (fun v ↦ S.U v ω) 1 := by rfl

/-- Definitional unfolding of `TridentSCM.Z_joint`. -/
lemma Z_joint_def (S : TridentSCM N M_dim Ω 𝒰)
    (x : Bool) (y : Fin (N + 1)) (c : Fin (M_dim + 1)) (ω : Ω) :
    S.Z_joint x y c ω = S.M.potentialResponse ({0, 2, 3} : Set (Fin 4))
      (fun w ↦ tridentVal x y c w.1) (fun v ↦ S.U v ω) 1 := by rfl

/-- Definitional unfolding of `TridentSCM.pX`. -/
lemma pX_def (S : TridentSCM N M_dim Ω 𝒰) : S.pX = S.P.real {ω | S.X ω = true} := by rfl

/-- Definitional unfolding of `TridentSCM.pY`. -/
lemma pY_def (S : TridentSCM N M_dim Ω 𝒰) (i : Fin (N + 1)) :
    S.pY i = S.P.real {ω | S.Y ω = i} := by rfl

/-- Definitional unfolding of `TridentSCM.pC`. -/
lemma pC_def (S : TridentSCM N M_dim Ω 𝒰) (c : Fin (M_dim + 1)) :
    S.pC c = S.P.real {ω | S.C ω = c} := by rfl

/-- Definitional unfolding of `TridentSCM.pT`. -/
lemma pT_def (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) :
    S.pT b = (S.P[|{ω | S.X ω = b}]).real {ω | S.Z ω = true} := by rfl

/-- Definitional unfolding of `TridentSCM.pTC`. -/
lemma pTC_def (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) (c : Fin (M_dim + 1)) :
    S.pTC b c = (S.P[|{ω | S.X ω = b ∧ S.C ω = c}]).real {ω | S.Z ω = true} := by rfl

/-- Definitional unfolding of `TridentSCM.pE`. -/
lemma pE_def (S : TridentSCM N M_dim Ω 𝒰) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    S.pE i c = (S.P[|{ω | S.Y ω = i ∧ S.C ω = c}]).real {ω | S.Z ω = true} := by rfl

/-- Definitional unfolding of `TridentSCM.zCond`. -/
lemma zCond_def (S : TridentSCM N M_dim Ω 𝒰)
    (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    S.zCond b i c =
      (S.P[|{ω | S.X ω = b ∧ S.Y ω = i ∧ S.C ω = c}]).real {ω | S.Z ω = true} := by rfl

/-- Definitional unfolding of `TridentSCM.pns`. -/
lemma pns_def (S : TridentSCM N M_dim Ω 𝒰) :
    S.pns = ProbabilityTheory.probNecessitySufficiency S.P S.Z_cf := by rfl

/-- Treatment vertex `0` ($X$) is a source in `S.M.graph`. -/
lemma isSource_zero (S : TridentSCM N M_dim Ω 𝒰) : S.M.graph.IsSource 0 := by
  rw [S.graph_eq]; exact isSource_tridentGraph.1

/-- Auxiliary treatment vertex `2` ($Y$) is a source in `S.M.graph`. -/
lemma isSource_two (S : TridentSCM N M_dim Ω 𝒰) : S.M.graph.IsSource 2 := by
  rw [S.graph_eq]; exact isSource_tridentGraph.2.1

/-- Covariate vertex `3` ($C$) is a source in `S.M.graph`. -/
lemma isSource_three (S : TridentSCM N M_dim Ω 𝒰) : S.M.graph.IsSource 3 := by
  rw [S.graph_eq]; exact isSource_tridentGraph.2.2.1

/-- Measurability of `S.M.eval` at any vertex `v`. -/
lemma measurable_eval (S : TridentSCM N M_dim Ω 𝒰) (v : Fin 4) :
    Measurable (fun ω ↦ S.M.eval (fun w ↦ S.U w ω) v) := by
  have hwf : WellFounded S.M.graph.Adj := by
    have hirr : Std.Irrefl (TransGen S.M.graph.Adj) := ⟨S.M.acyclic.not_transGen_self⟩
    have htr : IsTrans (Fin 4) (TransGen S.M.graph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl _)
  induction v using hwf.induction with
  | h v ih =>
    have hfun : (fun ω ↦ S.M.eval (fun w ↦ S.U w ω) v) =
        fun ω ↦ S.M.mech v (fun w ↦ S.M.eval (fun t ↦ S.U t ω) w.1) (S.U v ω) := by
      funext ω; exact S.M.eval_eq _ v
    rw [hfun]
    exact (S.mech_meas v).comp ((measurable_pi_iff.mpr fun w ↦ ih w.1 w.2).prodMk (S.U_meas v))

/-- Measurability of `S.X`. -/
lemma measurable_X (S : TridentSCM N M_dim Ω 𝒰) : Measurable S.X := S.measurable_eval 0

/-- Measurability of `S.Z`. -/
lemma measurable_Z (S : TridentSCM N M_dim Ω 𝒰) : Measurable S.Z := S.measurable_eval 1

/-- Measurability of `S.Y`. -/
lemma measurable_Y (S : TridentSCM N M_dim Ω 𝒰) : Measurable S.Y := S.measurable_eval 2

/-- Measurability of `S.C`. -/
lemma measurable_C (S : TridentSCM N M_dim Ω 𝒰) : Measurable S.C := S.measurable_eval 3

/-- Measurability of `doVertexResponse 0 x` at vertex `v`. -/
lemma measurable_doVertex (S : TridentSCM N M_dim Ω 𝒰) (x : Bool) (v : Fin 4) :
    Measurable (fun ω ↦ S.M.doVertexResponse 0 x (fun w ↦ S.U w ω) v) := by
  have hwf : WellFounded (S.M.doVertex 0 x).graph.Adj := by
    have hirr : Std.Irrefl (TransGen (S.M.doVertex 0 x).graph.Adj) :=
      ⟨(S.M.doVertex 0 x).acyclic.not_transGen_self⟩
    have htr : IsTrans (Fin 4) (TransGen (S.M.doVertex 0 x).graph.Adj) :=
      ⟨fun _ _ _ ↦ TransGen.trans⟩
    exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl _)
  induction v using hwf.induction with
  | h v ih =>
    by_cases hv : v = 0
    · subst hv
      have hconst : (fun ω ↦ S.M.doVertexResponse 0 x (fun w ↦ S.U w ω) 0) = fun _ ↦ x := by
        funext ω; exact S.M.doVertexResponse_self 0 x _
      rw [hconst]; exact measurable_const
    · have hv' : v ∉ ({0} : Set (Fin 4)) := by simpa using hv
      have hfun : (fun ω ↦ S.M.doVertexResponse 0 x (fun w ↦ S.U w ω) v) =
          fun ω ↦ S.M.mech v
            (fun w ↦ S.M.doVertexResponse 0 x (fun t ↦ S.U t ω) w.1) (S.U v ω) := by
        funext ω
        rw [StructuralSCM.doVertexResponse_apply, StructuralSCM.eval_eq]
        exact dite_eq_right (c := v ∈ ({0} : Set (Fin 4))) (h := Classical.propDecidable _)
          (hnc := hv')
      rw [hfun]
      have hsub : ∀ w : S.M.graph.inNeighborSet v, (S.M.doVertex 0 x).graph.Adj w.1 v := by
        rintro ⟨w, hw⟩
        rw [StructuralSCM.doVertex_graph, Digraph.deleteInEdges_adj]
        exact ⟨hv', Digraph.mem_inNeighborSet_iff.mp hw⟩
      exact (S.mech_meas v).comp
        ((measurable_pi_iff.mpr fun w ↦ ih w.1 (hsub w)).prodMk (S.U_meas v))

/-- Measurability of counterfactual outcome `S.Z_cf x`. -/
lemma measurable_Z_cf (S : TridentSCM N M_dim Ω 𝒰) (x : Bool) : Measurable (S.Z_cf x) :=
  S.measurable_doVertex x 1

/-- Consistency: $Z = Z_X$ identically on `Ω`. -/
theorem Z_eq_realizedOutcome (S : TridentSCM N M_dim Ω 𝒰) :
    S.Z = realizedOutcome S.X S.Z_cf := by
  funext ω
  exact S.M.eval_eq_realizedOutcome 0 (Equiv.refl Bool) (fun v ↦ S.U v ω) 1

/-- Counterfactual consistency for $(X, Y, C)$: on $\{X = x \wedge Y = y \wedge C = c\}$,
$Z_{x, y, c} = Z$. -/
theorem Z_joint_eq_Z (S : TridentSCM N M_dim Ω 𝒰) {ω : Ω}
    {x : Bool} {y : Fin (N + 1)} {c : Fin (M_dim + 1)}
    (hx : S.X ω = x) (hy : S.Y ω = y) (hc : S.C ω = c) :
    S.Z_joint x y c ω = S.Z ω := by
  rw [Z_joint_def, Z_def]
  refine S.M.potentialResponse_eq_eval_of_eq ({0, 2, 3} : Set (Fin 4))
    (fun w ↦ tridentVal x y c w.1) (fun v ↦ S.U v ω) ?_ 1
  rintro ⟨v, hv⟩
  rcases hv with rfl | rfl | h3
  · exact hx
  · exact hy
  · obtain rfl : v = 3 := Set.mem_singleton_iff.mp h3
    exact hc

/-- Exogeneity of $X$ against $((Y, C), Z_b)$ in `TridentSCM`. -/
theorem indepFun_X_YC_Z_cf (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) :
    IndepFun S.X (fun ω ↦ ((S.Y ω, S.C ω), S.Z_cf b ω)) S.P := by
  have hind := S.M.indepFun_source_doVertexResponse (0 : Fin 4) S.isSource_zero
    (fun i : Unit ⊕ Unit ⊕ Bool ↦ match i with
      | .inl () => false
      | .inr (.inl ()) => false
      | .inr (.inr c) => c)
    (fun i : Unit ⊕ Unit ⊕ Bool ↦ match i with
      | .inl () => (2 : Fin 4)
      | .inr (.inl ()) => (3 : Fin 4)
      | .inr (.inr _) => (1 : Fin 4))
    S.P S.U S.U_meas S.U_indep S.mech_meas S.u₀
  have hnot2 : (0 : Fin 4) ∉ S.M.graph.ancestorSet ({2} : Set (Fin 4)) := by
    intro hm
    rcases S.M.graph.mem_ancestorSet_iff.mp hm with ⟨t, ht, h0t⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    cases h0t with | tail _ hadj => exact S.isSource_two _ hadj
  have hnot3 : (0 : Fin 4) ∉ S.M.graph.ancestorSet ({3} : Set (Fin 4)) := by
    intro hm
    rcases S.M.graph.mem_ancestorSet_iff.mp hm with ⟨t, ht, h0t⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    cases h0t with | tail _ hadj => exact S.isSource_three _ hadj
  have hYeq : (fun ω ↦ S.M.doVertexResponse 0 false (fun v ↦ S.U v ω) 2) = S.Y := by
    funext ω; exact S.M.doVertexResponse_eq_eval_of_notMem_ancestorSet 0 false _ hnot2
  have hCeq : (fun ω ↦ S.M.doVertexResponse 0 false (fun v ↦ S.U v ω) 3) = S.C := by
    funext ω; exact S.M.doVertexResponse_eq_eval_of_notMem_ancestorSet 0 false _ hnot3
  let idx : Unit ⊕ Unit ⊕ Bool → Fin 4
    | .inl () => 2
    | .inr (.inl ()) => 3
    | .inr (.inr _) => 1
  let φ : (∀ i : Unit ⊕ Unit ⊕ Bool, tridentCarrier N M_dim (idx i)) →
      (Fin (N + 1) × Fin (M_dim + 1)) × Bool :=
    fun f ↦ ((f (.inl ()), f (.inr (.inl ()))), f (.inr (.inr b)))
  have hφ : Measurable φ :=
    ((measurable_pi_apply (Sum.inl ())).prodMk
      (measurable_pi_apply (Sum.inr (Sum.inl ())))).prodMk
      (measurable_pi_apply (Sum.inr (Sum.inr b)))
  have hcomp := hind.comp measurable_id hφ
  have hR : (φ ∘ fun ω i ↦ S.M.doVertexResponse 0
      (match i with | .inl () => false | .inr (.inl ()) => false | .inr (.inr c) => c)
      (fun w ↦ S.U w ω) (idx i)) =
      fun ω ↦ ((S.Y ω, S.C ω), S.Z_cf b ω) := by
    funext ω; exact Prod.ext (Prod.ext (congrFun hYeq ω) (congrFun hCeq ω)) rfl
  rw [hR] at hcomp
  exact hcomp

/-- Independence $X \perp (Y, C)$. -/
theorem indepFun_X_YC (S : TridentSCM N M_dim Ω 𝒰) :
    IndepFun S.X (fun ω ↦ (S.Y ω, S.C ω)) S.P :=
  (S.indepFun_X_YC_Z_cf false).comp measurable_id measurable_fst

/-- Independence $Y \perp C$ from source exogenous independence in `TridentSCM`. -/
theorem indepFun_Y_C (S : TridentSCM N M_dim Ω 𝒰) : IndepFun S.Y S.C S.P := by
  have hind := S.U_indep.indepFun (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide)
  have hY : S.Y =
      (fun u ↦ S.M.mech 2 (fun w ↦ False.elim (S.isSource_two w.1 w.2)) u) ∘ S.U 2 := by
    funext ω; exact S.M.eval_source (fun v ↦ S.U v ω) S.isSource_two
  have hC : S.C =
      (fun u ↦ S.M.mech 3 (fun w ↦ False.elim (S.isSource_three w.1 w.2)) u) ∘ S.U 3 := by
    funext ω; exact S.M.eval_source (fun v ↦ S.U v ω) S.isSource_three
  have hmY : Measurable
      (fun u : 𝒰 2 ↦ S.M.mech 2 (fun w ↦ False.elim (S.isSource_two w.1 w.2)) u) :=
    (S.mech_meas 2).comp
      ((measurable_pi_iff.mpr fun w ↦ False.elim (S.isSource_two w.1 w.2)).prodMk measurable_id)
  have hmC : Measurable
      (fun u : 𝒰 3 ↦ S.M.mech 3 (fun w ↦ False.elim (S.isSource_three w.1 w.2)) u) :=
    (S.mech_meas 3).comp
      ((measurable_pi_iff.mpr fun w ↦ False.elim (S.isSource_three w.1 w.2)).prodMk
        measurable_id)
  rw [hY, hC]
  exact hind.comp hmY hmC

/-- Joint exogeneity $(X, Y, C) \perp Z_{x, y, c}$ in `TridentSCM`. -/
theorem indepFun_XYC_Z_joint (S : TridentSCM N M_dim Ω 𝒰) :
    IndepFun (fun ω ↦ ((S.X ω, S.Y ω), S.C ω))
      (fun ω (p : Bool × Fin (N + 1) × Fin (M_dim + 1)) ↦ S.Z_joint p.1 p.2.1 p.2.2 ω) S.P := by
  have hanc : S.M.graph.IsAncestralSet ({0, 2, 3} : Set (Fin 4)) := by
    rw [Digraph.isAncestralSet_iff]
    rintro u v huv hv
    rw [S.graph_eq] at huv
    simp only [tridentGraph_adj] at huv
    rcases huv with ⟨_ | _ | _, rfl⟩ <;> simp at hv
  let vals : Bool × Fin (N + 1) × Fin (M_dim + 1) →
      ∀ w : ({0, 2, 3} : Set (Fin 4)), tridentCarrier N M_dim w.1 :=
    fun p w ↦ tridentVal p.1 p.2.1 p.2.2 w.1
  have hind := S.M.indepFun_ancestral_potentialResponse ({0, 2, 3} : Set (Fin 4)) hanc vals
    S.P S.U S.U_meas S.U_indep S.mech_meas S.u₀
  let φ : (∀ a : ({0, 2, 3} : Set (Fin 4)), tridentCarrier N M_dim a.1) →
      (Bool × Fin (N + 1)) × Fin (M_dim + 1) :=
    fun f ↦ ((f ⟨0, Or.inl rfl⟩, f ⟨2, Or.inr (Or.inl rfl)⟩), f ⟨3, Or.inr (Or.inr rfl)⟩)
  let ψ : (Bool × Fin (N + 1) × Fin (M_dim + 1) → ∀ v : Fin 4, tridentCarrier N M_dim v) →
      (Bool × Fin (N + 1) × Fin (M_dim + 1) → Bool) :=
    fun g p ↦ g p 1
  have hφ : Measurable φ :=
    ((measurable_pi_apply (⟨0, Or.inl rfl⟩ : ({0, 2, 3} : Set (Fin 4)))).prodMk
      (measurable_pi_apply (⟨2, Or.inr (Or.inl rfl)⟩ : ({0, 2, 3} : Set (Fin 4))))).prodMk
      (measurable_pi_apply (⟨3, Or.inr (Or.inr rfl)⟩ : ({0, 2, 3} : Set (Fin 4))))
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply (1 : Fin 4)).comp (measurable_pi_apply p)
  exact hind.comp hφ hψ

/-- Factorized probability $P(Y = y \wedge C = c) = P(Y = y) P(C = c) \ne 0$. -/
lemma pos_inter_Y_C (S : TridentSCM N M_dim Ω 𝒰) (y : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    S.P {ω | S.Y ω = y ∧ S.C ω = c} ≠ 0 := by
  have heq : {ω | S.Y ω = y ∧ S.C ω = c} = S.Y ⁻¹' {y} ∩ S.C ⁻¹' {c} := rfl
  rw [heq, S.indepFun_Y_C.measure_inter_preimage_eq_mul {y} {c} (measurableSet_singleton y)
    (measurableSet_singleton c)]
  exact mul_ne_zero (S.posY y) (S.posC c)

/-- Factorized probability $P(X = b \wedge C = c) \ne 0$. -/
lemma pos_inter_X_C (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) (c : Fin (M_dim + 1)) :
    S.P {ω | S.X ω = b ∧ S.C ω = c} ≠ 0 := by
  have hindXC : IndepFun S.X S.C S.P := S.indepFun_X_YC.comp measurable_id measurable_snd
  have heq : {ω | S.X ω = b ∧ S.C ω = c} = S.X ⁻¹' {b} ∩ S.C ⁻¹' {c} := rfl
  rw [heq, hindXC.measure_inter_preimage_eq_mul {b} {c} (measurableSet_singleton b)
    (measurableSet_singleton c)]
  exact mul_ne_zero (S.posX b) (S.posC c)

/-- Factorized probability $P(X = b \wedge (Y = y \wedge C = c)) \ne 0$. -/
lemma pos_inter_X_Y_C (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) (y : Fin (N + 1))
    (c : Fin (M_dim + 1)) :
    S.P {ω | S.X ω = b ∧ S.Y ω = y ∧ S.C ω = c} ≠ 0 := by
  have heq : {ω | S.X ω = b ∧ S.Y ω = y ∧ S.C ω = c} =
      S.X ⁻¹' {b} ∩ (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' {(y, c)} := by
    ext ω; simp [Prod.ext_iff]
  rw [heq, S.indepFun_X_YC.measure_inter_preimage_eq_mul {b} {(y, c)} (measurableSet_singleton b)
    (measurableSet_singleton (y, c))]
  refine mul_ne_zero (S.posX b) ?_
  have hpre : (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' {(y, c)} = {ω | S.Y ω = y ∧ S.C ω = c} := by
    ext ω; simp [Prod.ext_iff]
  rw [hpre]
  exact S.pos_inter_Y_C y c

/-- Conditional identification $P(Z = 1 \mid X = b, Y = y, C = c) = P(Z_{b, y, c} = 1)$. -/
lemma zCond_eq_Z_joint (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) (y : Fin (N + 1))
    (c : Fin (M_dim + 1)) :
    S.zCond b y c = S.P.real {ω | S.Z_joint b y c ω = true} := by
  have := S.prob
  rw [zCond_def]
  have heq_set : {ω | S.X ω = b ∧ S.Y ω = y ∧ S.C ω = c} ∩ {ω | S.Z ω = true} =
      {ω | S.X ω = b ∧ S.Y ω = y ∧ S.C ω = c} ∩ {ω | S.Z_joint b y c ω = true} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    rintro ⟨hx, hy, hc⟩
    rw [S.Z_joint_eq_Z hx hy hc]
  have heq_pre : {ω | S.X ω = b ∧ S.Y ω = y ∧ S.C ω = c} =
      {ω | (S.X ω, S.Y ω) = (b, y) ∧ S.C ω = c} := by
    ext ω; simp [Prod.ext_iff, and_assoc]
  have hsXYC : MeasurableSet {ω | (S.X ω, S.Y ω) = (b, y) ∧ S.C ω = c} :=
    ((S.measurable_X.prodMk S.measurable_Y) (measurableSet_singleton (b, y))).inter
      (S.measurable_C (measurableSet_singleton c))
  rw [heq_pre]
  have heq_set' : {ω | (S.X ω, S.Y ω) = (b, y) ∧ S.C ω = c} ∩ {ω | S.Z ω = true} =
      {ω | (S.X ω, S.Y ω) = (b, y) ∧ S.C ω = c} ∩ {ω | S.Z_joint b y c ω = true} := by
    simpa [heq_pre] using heq_set
  have hpos' : S.P {ω | (S.X ω, S.Y ω) = (b, y) ∧ S.C ω = c} ≠ 0 := by
    rw [← heq_pre]; exact S.pos_inter_X_Y_C b y c
  rw [cond_real_apply_eq_div hsXYC, heq_set', ← cond_real_apply_eq_div hsXYC]
  exact cond_real_eq_of_indepFun_prod (S.measurable_X.prodMk S.measurable_Y) S.measurable_C
    (b, y) c hpos' (S.indepFun_XYC_Z_joint.comp measurable_id (measurable_pi_apply (b, y, c))) true

private lemma sum_real_prob_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : Ω → α} (hW : Measurable W) :
    (∑ a : α, P.real {ω | W ω = a}) = 1 := by
  have hpre : ∀ T : Finset α, P (W ⁻¹' (T : Set α)) = ∑ a ∈ T, P {ω | W ω = a} := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have hAs : MeasurableSet {ω | W ω = a} := hW (measurableSet_singleton a)
      have hsp := measure_inter_add_sdiff (μ := P) (W ⁻¹' insert a (T : Set α)) hAs
      have hinter : (W ⁻¹' insert a (T : Set α)) ∩ {ω | W ω = a} = {ω | W ω = a} := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_insert_iff, mem_ofPred_eq]; tauto
      have hdiff : (W ⁻¹' insert a (T : Set α)) \ {ω | W ω = a} = W ⁻¹' (T : Set α) := by
        ext ω
        simp only [mem_sdiff, mem_preimage, mem_insert_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨haT, hne⟩
          rcases haT with rfl | hm
          · exact (hne rfl).elim
          · exact hm
        · rintro hm; exact ⟨Or.inr hm, fun heq ↦ ha (heq ▸ hm)⟩
      rw [hinter, hdiff] at hsp
      rw [Finset.coe_insert, ← hsp, ih, Finset.sum_insert ha]
  have hu := hpre Finset.univ
  simp only [Finset.coe_univ, Set.preimage_univ, measure_univ] at hu
  have hreal : P.real Set.univ = ∑ a : α, P.real {ω | W ω = a} := by
    rw [Measure.real, measure_univ, hu, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  have hU1 : P.real Set.univ = 1 := by simp [Measure.real]
  rw [← hreal, hU1]

/-- Standing positivity inequalities $0 < p_x < 1$, $0 < p_{y_i}$, $\sum p_{y_i} = 1$,
$0 < p_{c}$, $\sum p_{c} = 1$, and $z(b, i, c) \in [0, 1]$. -/
theorem standing_bounds (S : TridentSCM N M_dim Ω 𝒰) :
    (0 < S.pX ∧ S.pX < 1) ∧ (∀ i, 0 < S.pY i) ∧ (∑ i : Fin (N + 1), S.pY i = 1) ∧
      (∀ c, 0 < S.pC c) ∧ (∑ c : Fin (M_dim + 1), S.pC c = 1) ∧
      (∀ b i c, 0 ≤ S.zCond b i c ∧ S.zCond b i c ≤ 1) := by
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
  have hpC0 : ∀ c, 0 < S.pC c := fun c ↦ by
    rw [pC_def, Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (S.posC c), measure_lt_top S.P _⟩
  have hz : ∀ b i c, 0 ≤ S.zCond b i c ∧ S.zCond b i c ≤ 1 := fun b i c ↦ by
    have : IsProbabilityMeasure (S.P[|{ω | S.X ω = b ∧ S.Y ω = i ∧ S.C ω = c}]) :=
      cond_isProbabilityMeasure (S.pos_inter_X_Y_C b i c)
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  exact ⟨⟨hpX0, hpX1⟩, hpY0, sum_real_prob_eq_one S.P S.measurable_Y,
    hpC0, sum_real_prob_eq_one S.P S.measurable_C, hz⟩

/-- Stratified marginalization within each $C$-stratum:
$p^T_{1bc} = \sum_{i = 0}^N p_{y_i} P(Z = 1 \mid X = b, Y = i, C = c)$. -/
theorem pTC_eq_sum (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) (c : Fin (M_dim + 1)) :
    S.pTC b c = ∑ i : Fin (N + 1), S.pY i * S.zCond b i c := by
  have := S.prob
  have hCs : MeasurableSet {ω | S.C ω = c} := S.measurable_C (measurableSet_singleton c)
  have hCpos : S.P {ω | S.C ω = c} ≠ 0 := S.posC c
  have : IsProbabilityMeasure (S.P[|{ω | S.C ω = c}]) := cond_isProbabilityMeasure hCpos
  have hindXY_c : IndepFun S.X S.Y (S.P[|{ω | S.C ω = c}]) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hindX_YC := S.indepFun_X_YC
    have heqL : {ω | S.C ω = c} ∩ (S.X ⁻¹' s ∩ S.Y ⁻¹' t) =
        S.X ⁻¹' s ∩ (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' (t ×ˢ {c}) := by
      ext ω; simp [mem_prod]; tauto
    have heqR : {ω | S.C ω = c} ∩ S.Y ⁻¹' t =
        (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' (t ×ˢ {c}) := by
      ext ω; simp [mem_prod]; tauto
    have heqX : {ω | S.C ω = c} ∩ S.X ⁻¹' s =
        S.X ⁻¹' s ∩ (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' (Set.univ ×ˢ {c}) := by
      ext ω; simp [mem_prod]; tauto
    rw [cond_apply hCs, cond_apply hCs, cond_apply hCs, heqL, heqX, heqR,
      hindX_YC.measure_inter_preimage_eq_mul s (t ×ˢ {c}) hs (ht.prod (measurableSet_singleton c)),
      hindX_YC.measure_inter_preimage_eq_mul s (Set.univ ×ˢ {c}) hs
        (MeasurableSet.univ.prod (measurableSet_singleton c))]
    have hY_C : (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' (t ×ˢ {c}) = S.Y ⁻¹' t ∩ S.C ⁻¹' {c} := rfl
    have hU_C : (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' (Set.univ ×ˢ {c}) = S.C ⁻¹' {c} := by
      ext ω; simp
    rw [hY_C, hU_C, S.indepFun_Y_C.measure_inter_preimage_eq_mul t {c} ht
      (measurableSet_singleton c)]
    have hCpre : S.C ⁻¹' {c} = {ω | S.C ω = c} := rfl
    have hinv : (S.P {ω | S.C ω = c})⁻¹ * S.P {ω | S.C ω = c} = 1 :=
      ENNReal.inv_mul_cancel hCpos (measure_ne_top _ _)
    rw [hCpre]
    calc (S.P {ω | S.C ω = c})⁻¹ *
            (S.P (S.X ⁻¹' s) * (S.P (S.Y ⁻¹' t) * S.P {ω | S.C ω = c}))
        = ((S.P {ω | S.C ω = c})⁻¹ * S.P {ω | S.C ω = c}) *
            (S.P (S.X ⁻¹' s) * S.P (S.Y ⁻¹' t)) := by ring
      _ = S.P (S.X ⁻¹' s) * S.P (S.Y ⁻¹' t) := by rw [hinv, one_mul]
      _ = (S.P {ω | S.C ω = c})⁻¹ * (S.P (S.X ⁻¹' s) * S.P {ω | S.C ω = c}) *
            ((S.P {ω | S.C ω = c})⁻¹ * (S.P (S.Y ⁻¹' t) * S.P {ω | S.C ω = c})) := by
          calc S.P (S.X ⁻¹' s) * S.P (S.Y ⁻¹' t)
            _ = (((S.P {ω | S.C ω = c})⁻¹ * S.P {ω | S.C ω = c}) * S.P (S.X ⁻¹' s)) *
                  (((S.P {ω | S.C ω = c})⁻¹ * S.P {ω | S.C ω = c}) * S.P (S.Y ⁻¹' t)) := by
                    rw [hinv, one_mul, one_mul]
            _ = _ := by ring
  have hXc : (S.P[|{ω | S.C ω = c}]) {ω | S.X ω = b} ≠ 0 := by
    rw [cond_apply hCs, mul_ne_zero_iff]
    refine ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _), ?_⟩
    have heq : {ω | S.C ω = c} ∩ {ω | S.X ω = b} = {ω | S.X ω = b ∧ S.C ω = c} := by
      ext ω; simp [and_comm]
    rw [heq]; exact S.pos_inter_X_C b c
  have hsum := cond_fiber_sum_eq (Z := S.Z) S.measurable_X S.measurable_Y hindXY_c b hXc
  have hLcc : (S.P[|{ω | S.C ω = c}])[|{ω | S.X ω = b}] = S.P[|{ω | S.X ω = b ∧ S.C ω = c}] := by
    have hsX : MeasurableSet {ω | S.X ω = b} := S.measurable_X (measurableSet_singleton b)
    rw [cond_cond_eq_cond_inter hCs hsX]
    congr 1; ext ω; simp [and_comm]
  have hYmarg (i : Fin (N + 1)) :
      (S.P[|{ω | S.C ω = c}]).real {ω | S.Y ω = i} = S.pY i := by
    rw [cond_real_apply_eq_div hCs]
    have hmul := measureReal_inter_eq_mul_of_indepFun S.indepFun_Y_C
      (measurableSet_singleton i) (measurableSet_singleton c)
    have heq : {ω | S.C ω = c} ∩ {ω | S.Y ω = i} = S.Y ⁻¹' {i} ∩ S.C ⁻¹' {c} := by
      ext ω; simp [and_comm]
    have hypre : S.Y ⁻¹' {i} = {ω | S.Y ω = i} := rfl
    have hcpre : S.C ⁻¹' {c} = {ω | S.C ω = c} := rfl
    rw [heq, hmul, hypre, hcpre, ← pY_def, ← pC_def]
    exact mul_div_cancel_right₀ _ (by rw [pC_def]; exact (measureReal_ne_zero_iff).mpr hCpos)
  have hRcc (i : Fin (N + 1)) :
      (S.P[|{ω | S.C ω = c}])[|{ω | S.X ω = b ∧ S.Y ω = i}] =
        S.P[|{ω | S.X ω = b ∧ S.Y ω = i ∧ S.C ω = c}] := by
    have hsXY : MeasurableSet {ω | S.X ω = b ∧ S.Y ω = i} :=
      (S.measurable_X (measurableSet_singleton b)).inter
        (S.measurable_Y (measurableSet_singleton i))
    rw [cond_cond_eq_cond_inter hCs hsXY]
    congr 1; ext ω; simp [and_comm, and_left_comm]
  rw [pTC_def, ← hLcc, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hYmarg i, hRcc i, ← zCond_def]

/-- External marginalization within each $C$-stratum:
$p^E_{1ic} = p_x P(Z = 1 \mid X = 1, Y = i, C = c) + (1 - p_x) P(Z = 1 \mid X = 0, Y = i, C = c)$.
-/
theorem pE_eq_weighted (S : TridentSCM N M_dim Ω 𝒰) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    S.pE i c = S.pX * S.zCond true i c + (1 - S.pX) * S.zCond false i c := by
  have := S.prob
  have hsYC : MeasurableSet {ω | S.Y ω = i ∧ S.C ω = c} :=
    (S.measurable_Y (measurableSet_singleton i)).inter (S.measurable_C (measurableSet_singleton c))
  have hYCpos : S.P {ω | S.Y ω = i ∧ S.C ω = c} ≠ 0 := S.pos_inter_Y_C i c
  have : IsProbabilityMeasure (S.P[|{ω | S.Y ω = i ∧ S.C ω = c}]) :=
    cond_isProbabilityMeasure hYCpos
  have hpart := cond_real_bin_partition (S.P[|{ω | S.Y ω = i ∧ S.C ω = c}])
    S.measurable_X {ω | S.Z ω = true}
  have hXind (b : Bool) :
      (S.P[|{ω | S.Y ω = i ∧ S.C ω = c}]).real {ω | S.X ω = b} = S.P.real {ω | S.X ω = b} := by
    rw [cond_real_apply_eq_div hsYC]
    have hmul := measureReal_inter_eq_mul_of_indepFun S.indepFun_X_YC
      (measurableSet_singleton b) (measurableSet_singleton (i, c))
    have heq : {ω | S.Y ω = i ∧ S.C ω = c} ∩ {ω | S.X ω = b} =
        S.X ⁻¹' {b} ∩ (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' {(i, c)} := by
      ext ω; simp [Prod.ext_iff, and_comm]
    have hYCpre : (fun ω ↦ (S.Y ω, S.C ω)) ⁻¹' {(i, c)} = {ω | S.Y ω = i ∧ S.C ω = c} := by
      ext ω; simp [Prod.ext_iff]
    rw [heq, hmul, hYCpre, mul_div_cancel_right₀ _ ((measureReal_ne_zero_iff).mpr hYCpos)]
    rfl
  have hXfalse : S.P.real {ω | S.X ω = false} = 1 - S.pX := by
    rw [pX_def]; exact prob_real_false_eq_one_sub S.P S.measurable_X
  have hcc (b : Bool) :
      (S.P[|{ω | S.Y ω = i ∧ S.C ω = c}])[|{ω | S.X ω = b}] =
        S.P[|{ω | S.X ω = b ∧ S.Y ω = i ∧ S.C ω = c}] := by
    have hsX : MeasurableSet {ω | S.X ω = b} := S.measurable_X (measurableSet_singleton b)
    rw [cond_cond_eq_cond_inter hsYC hsX]
    congr 1; ext ω; simp [and_comm, and_left_comm]
  rw [pE_def, hpart, hXind true, hXind false, hXfalse, hcc true, hcc false]
  rfl

/-- Unstratified marginalization across $C$: $p^T_{1b} = \sum_c P(C = c) p^T_{1bc}$. -/
theorem pT_eq_sum_C (S : TridentSCM N M_dim Ω 𝒰) (b : Bool) :
    S.pT b = ∑ c : Fin (M_dim + 1), S.pC c * S.pTC b c := by
  have := S.prob
  have hindXC : IndepFun S.X S.C S.P := S.indepFun_X_YC.comp measurable_id measurable_snd
  simpa only [pT_def, pC_def, pTC_def] using
    cond_fiber_sum_eq S.measurable_X S.measurable_C hindXC b (S.posX b)

/-- **Theorem 4 (`thm:covariate-instrument-bounds`, `eq:trident-bounds-main`)**:
Given $P(Z, X, Y, C)$ from `TridentSCM`, $\sum_c P(C = c) \Delta_c \le \mathrm{PNS} \le
p^T_{11} - \sum_c P(C = c) \Gamma_c$. -/
theorem dawid_bounds_YC (S : TridentSCM N M_dim Ω 𝒰) :
    (∑ c : Fin (M_dim + 1), S.pC c * deltaOfCond N S.pY (fun b i ↦ S.zCond b i c)) ≤ S.pns ∧
      S.pns ≤ S.pT true -
        ∑ c : Fin (M_dim + 1), S.pC c * gammaOfCond N S.pY (fun b i ↦ S.zCond b i c) := by
  have := S.prob
  have hdb := dawid_bounds_of_exog S.measurable_X (S.measurable_Z_cf false)
    (S.measurable_Y.prodMk S.measurable_C)
    (S.posX false) (S.posX true) (S.indepFun_X_YC_Z_cf false) (S.indepFun_X_YC_Z_cf true)
  rw [← S.Z_eq_realizedOutcome] at hdb
  have hYC_prob (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
      S.P.real {ω | (S.Y ω, S.C ω) = (i, c)} = S.pY i * S.pC c := by
    have heq : {ω | (S.Y ω, S.C ω) = (i, c)} = S.Y ⁻¹' {i} ∩ S.C ⁻¹' {c} := by
      ext ω; simp [Prod.ext_iff]
    rw [heq, measureReal_inter_eq_mul_of_indepFun S.indepFun_Y_C (measurableSet_singleton i)
      (measurableSet_singleton c)]
    rfl
  have hcond_eq (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
      S.P[|{ω | S.X ω = b ∧ (S.Y ω, S.C ω) = (i, c)}] =
        S.P[|{ω | S.X ω = b ∧ S.Y ω = i ∧ S.C ω = c}] := by
    congr 1; ext ω; simp [Prod.ext_iff]
  have hfalse (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
      (S.P[|{ω | S.X ω = false ∧ S.Y ω = i ∧ S.C ω = c}]).real {ω | S.Z ω = false} =
        1 - S.zCond false i c := by
    have : IsProbabilityMeasure (S.P[|{ω | S.X ω = false ∧ S.Y ω = i ∧ S.C ω = c}]) :=
      cond_isProbabilityMeasure (S.pos_inter_X_Y_C false i c)
    rw [zCond_def]; exact prob_real_false_eq_one_sub _ S.measurable_Z
  have hΔ : dawidLowerBound S.P S.X S.Z (fun ω ↦ (S.Y ω, S.C ω)) =
      ∑ c : Fin (M_dim + 1), S.pC c * deltaOfCond N S.pY (fun b i ↦ S.zCond b i c) := by
    rw [dawidLowerBound_def, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [deltaOfCond_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hYC_prob i c, hcond_eq true i c, hcond_eq false i c, ← zCond_def, ← zCond_def]
    ring
  have hΓ : dawidUpperDefect S.P S.X S.Z (fun ω ↦ (S.Y ω, S.C ω)) =
      ∑ c : Fin (M_dim + 1), S.pC c * gammaOfCond N S.pY (fun b i ↦ S.zCond b i c) := by
    rw [dawidUpperDefect_def, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [gammaOfCond_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hYC_prob i c, hcond_eq true i c, hcond_eq false i c, hfalse i c, ← zCond_def]
    ring
  rw [hΔ, hΓ, ← pT_def, ← pns_def] at hdb
  exact hdb

end TridentSCM

end UnconfoundedTrident

section ConfoundedTrident

/-- A Structural Causal Model realizing `confoundedTridentGraph` ($C \to X$ and $X, Y, C \to Z$)
with binary $X, Z$, discrete $Y, C$, mutually independent exogenous variables, and positivity on
$(X, C)$ and $Y$. -/
structure ConfoundedTridentSCM (N M_dim : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (𝒰 : Fin 4 → Type*) [∀ v, MeasurableSpace (𝒰 v)] where
  /-- Underlying SCM over `tridentCarrier N M_dim`. -/
  M : StructuralSCM (tridentCarrier N M_dim) 𝒰
  /-- The causal graph is `confoundedTridentGraph`. -/
  graph_eq : M.graph = confoundedTridentGraph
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
  mech_meas : ∀ v : Fin 4, Measurable
    (fun p : (∀ w : M.graph.inNeighborSet v, tridentCarrier N M_dim w.1) × 𝒰 v ↦
      M.mech v p.1 p.2)
  /-- Positivity of $P(X = b, C = c)$ for $b \in \mathrm{Bool}$, $c : \mathrm{Fin}(M + 1)$. -/
  posXC : ∀ (b : Bool) (c : Fin (M_dim + 1)),
    P {ω | M.eval (fun v ↦ U v ω) 0 = b ∧ M.eval (fun v ↦ U v ω) 3 = c} ≠ 0
  /-- Positivity of $P(Y = y)$ for $y : \mathrm{Fin}(N + 1)$. -/
  posY : ∀ y : Fin (N + 1), P {ω | M.eval (fun v ↦ U v ω) 2 = y} ≠ 0

namespace ConfoundedTridentSCM

variable {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω] {𝒰 : Fin 4 → Type*}
  [∀ v, MeasurableSpace (𝒰 v)]

private lemma nonempty_Ω (E : ConfoundedTridentSCM N M_dim Ω 𝒰) : Nonempty Ω := by
  have := E.prob
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : E.P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
  exact one_ne_zero ((measure_univ (μ := E.P)).symm.trans h0)

private noncomputable def u₀ (E : ConfoundedTridentSCM N M_dim Ω 𝒰) : ∀ v, 𝒰 v :=
  fun v ↦ E.U v E.nonempty_Ω.some

/-- Realized treatment variable $X$ (`0`). -/
noncomputable def X (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (ω : Ω) : Bool :=
  E.M.eval (fun v ↦ E.U v ω) 0

/-- Realized outcome variable $Z$ (`1`). -/
noncomputable def Z (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (ω : Ω) : Bool :=
  E.M.eval (fun v ↦ E.U v ω) 1

/-- Realized auxiliary variable $Y$ (`2`). -/
noncomputable def Y (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (ω : Ω) : Fin (N + 1) :=
  E.M.eval (fun v ↦ E.U v ω) 2

/-- Realized observed confounder $C$ (`3`). -/
noncomputable def C (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (ω : Ω) : Fin (M_dim + 1) :=
  E.M.eval (fun v ↦ E.U v ω) 3

/-- Jointly intervened counterfactual outcome $Z_{x, y, c} := Z_{X := x, Y := y, C := c}$. -/
noncomputable def Z_joint (E : ConfoundedTridentSCM N M_dim Ω 𝒰)
    (x : Bool) (y : Fin (N + 1)) (c : Fin (M_dim + 1)) (ω : Ω) : Bool :=
  E.M.potentialResponse ({0, 2, 3} : Set (Fin 4))
    (fun w ↦ tridentVal x y c w.1) (fun v ↦ E.U v ω) 1

/-- Conditional treatment probability $P^E(X = 1 \mid C = c)$. -/
noncomputable def pX_cond (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (c : Fin (M_dim + 1)) : ℝ :=
  (E.P[|{ω | E.C ω = c}]).real {ω | E.X ω = true}

/-- Marginal probability $P^E(Y = i)$. -/
noncomputable def pY (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (i : Fin (N + 1)) : ℝ :=
  E.P.real {ω | E.Y ω = i}

/-- Marginal probability $P^E(C = c)$. -/
noncomputable def pC (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (c : Fin (M_dim + 1)) : ℝ :=
  E.P.real {ω | E.C ω = c}

/-- External outcome conditional probability $p^E_{1ic} = P^E(Z = 1 \mid Y = i, C = c)$. -/
noncomputable def pE (E : ConfoundedTridentSCM N M_dim Ω 𝒰)
    (i : Fin (N + 1)) (c : Fin (M_dim + 1)) : ℝ :=
  (E.P[|{ω | E.Y ω = i ∧ E.C ω = c}]).real {ω | E.Z ω = true}

/-- Joint conditional probability $P^E(Z = 1 \mid X = b, Y = i, C = c)$. -/
noncomputable def zCond (E : ConfoundedTridentSCM N M_dim Ω 𝒰)
    (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) : ℝ :=
  (E.P[|{ω | E.X ω = b ∧ E.Y ω = i ∧ E.C ω = c}]).real {ω | E.Z ω = true}

/-- Definitional unfolding of `ConfoundedTridentSCM.pX_cond`. -/
lemma pX_cond_def (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (c : Fin (M_dim + 1)) :
    E.pX_cond c = (E.P[|{ω | E.C ω = c}]).real {ω | E.X ω = true} := by rfl

/-- Definitional unfolding of `ConfoundedTridentSCM.pY`. -/
lemma pY_def (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (i : Fin (N + 1)) :
    E.pY i = E.P.real {ω | E.Y ω = i} := by rfl

/-- Definitional unfolding of `ConfoundedTridentSCM.pC`. -/
lemma pC_def (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (c : Fin (M_dim + 1)) :
    E.pC c = E.P.real {ω | E.C ω = c} := by rfl

/-- Definitional unfolding of `ConfoundedTridentSCM.pE`. -/
lemma pE_def (E : ConfoundedTridentSCM N M_dim Ω 𝒰)
    (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    E.pE i c = (E.P[|{ω | E.Y ω = i ∧ E.C ω = c}]).real {ω | E.Z ω = true} := by rfl

/-- Definitional unfolding of `ConfoundedTridentSCM.zCond`. -/
lemma zCond_def (E : ConfoundedTridentSCM N M_dim Ω 𝒰)
    (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    E.zCond b i c =
      (E.P[|{ω | E.X ω = b ∧ E.Y ω = i ∧ E.C ω = c}]).real {ω | E.Z ω = true} := by rfl

/-- Measurability of `E.M.eval` at any vertex `v`. -/
lemma measurable_eval (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (v : Fin 4) :
    Measurable (fun ω ↦ E.M.eval (fun w ↦ E.U w ω) v) := by
  have hwf : WellFounded E.M.graph.Adj := by
    have hirr : Std.Irrefl (TransGen E.M.graph.Adj) := ⟨E.M.acyclic.not_transGen_self⟩
    have htr : IsTrans (Fin 4) (TransGen E.M.graph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl _)
  induction v using hwf.induction with
  | h v ih =>
    have hfun : (fun ω ↦ E.M.eval (fun w ↦ E.U w ω) v) =
        fun ω ↦ E.M.mech v (fun w ↦ E.M.eval (fun t ↦ E.U t ω) w.1) (E.U v ω) := by
      funext ω; exact E.M.eval_eq _ v
    rw [hfun]
    exact (E.mech_meas v).comp ((measurable_pi_iff.mpr fun w ↦ ih w.1 w.2).prodMk (E.U_meas v))

/-- Measurability of `E.X`. -/
lemma measurable_X (E : ConfoundedTridentSCM N M_dim Ω 𝒰) : Measurable E.X := E.measurable_eval 0

/-- Measurability of `E.Z`. -/
lemma measurable_Z (E : ConfoundedTridentSCM N M_dim Ω 𝒰) : Measurable E.Z := E.measurable_eval 1

/-- Measurability of `E.Y`. -/
lemma measurable_Y (E : ConfoundedTridentSCM N M_dim Ω 𝒰) : Measurable E.Y := E.measurable_eval 2

/-- Measurability of `E.C`. -/
lemma measurable_C (E : ConfoundedTridentSCM N M_dim Ω 𝒰) : Measurable E.C := E.measurable_eval 3

/-- Positivity of `P(C = c)`. -/
lemma posC (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (c : Fin (M_dim + 1)) :
    E.P {ω | E.C ω = c} ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (E.posXC true c)) (measure_mono fun _ h ↦ h.2))

/-- Counterfactual consistency for $(X, Y, C)$ in `ConfoundedTridentSCM`. -/
theorem Z_joint_eq_Z (E : ConfoundedTridentSCM N M_dim Ω 𝒰) {ω : Ω}
    {x : Bool} {y : Fin (N + 1)} {c : Fin (M_dim + 1)}
    (hx : E.X ω = x) (hy : E.Y ω = y) (hc : E.C ω = c) :
    E.Z_joint x y c ω = E.Z ω := by
  rw [Z_joint, Z]
  refine E.M.potentialResponse_eq_eval_of_eq ({0, 2, 3} : Set (Fin 4))
    (fun w ↦ tridentVal x y c w.1) (fun v ↦ E.U v ω) ?_ 1
  rintro ⟨v, hv⟩
  rcases hv with rfl | rfl | h3
  · exact hx
  · exact hy
  · obtain rfl : v = 3 := Set.mem_singleton_iff.mp h3
    exact hc

/-- Joint exogeneity $(X, Y, C) \perp Z_{x, y, c}$ in `ConfoundedTridentSCM`. -/
theorem indepFun_XYC_Z_joint (E : ConfoundedTridentSCM N M_dim Ω 𝒰) :
    IndepFun (fun ω ↦ ((E.X ω, E.Y ω), E.C ω))
      (fun ω (p : Bool × Fin (N + 1) × Fin (M_dim + 1)) ↦ E.Z_joint p.1 p.2.1 p.2.2 ω) E.P := by
  have hanc : E.M.graph.IsAncestralSet ({0, 2, 3} : Set (Fin 4)) := by
    rw [Digraph.isAncestralSet_iff]
    rintro u v huv hv
    rw [E.graph_eq] at huv
    simp only [confoundedTridentGraph_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨_ | _ | _, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · simp at hv
    · simp at hv
    · simp at hv
  let vals : Bool × Fin (N + 1) × Fin (M_dim + 1) →
      ∀ w : ({0, 2, 3} : Set (Fin 4)), tridentCarrier N M_dim w.1 :=
    fun p w ↦ tridentVal p.1 p.2.1 p.2.2 w.1
  have hind := E.M.indepFun_ancestral_potentialResponse ({0, 2, 3} : Set (Fin 4)) hanc vals
    E.P E.U E.U_meas E.U_indep E.mech_meas E.u₀
  let φ : (∀ a : ({0, 2, 3} : Set (Fin 4)), tridentCarrier N M_dim a.1) →
      (Bool × Fin (N + 1)) × Fin (M_dim + 1) :=
    fun f ↦ ((f ⟨0, Or.inl rfl⟩, f ⟨2, Or.inr (Or.inl rfl)⟩), f ⟨3, Or.inr (Or.inr rfl)⟩)
  let ψ : (Bool × Fin (N + 1) × Fin (M_dim + 1) → ∀ v : Fin 4, tridentCarrier N M_dim v) →
      (Bool × Fin (N + 1) × Fin (M_dim + 1) → Bool) :=
    fun g p ↦ g p 1
  have hφ : Measurable φ :=
    ((measurable_pi_apply (⟨0, Or.inl rfl⟩ : ({0, 2, 3} : Set (Fin 4)))).prodMk
      (measurable_pi_apply (⟨2, Or.inr (Or.inl rfl)⟩ : ({0, 2, 3} : Set (Fin 4))))).prodMk
      (measurable_pi_apply (⟨3, Or.inr (Or.inr rfl)⟩ : ({0, 2, 3} : Set (Fin 4))))
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply (1 : Fin 4)).comp (measurable_pi_apply p)
  exact hind.comp hφ hψ

private noncomputable def extendBlock (S : Set (Fin 4)) (E : ConfoundedTridentSCM N M_dim Ω 𝒰)
    (uS : ∀ w : S, 𝒰 w.1) (v : Fin 4) : 𝒰 v :=
  by classical exact dite (v ∈ S) (fun hv ↦ uS ⟨v, hv⟩) (fun _ ↦ E.u₀ v)

private lemma measurable_extendBlock (S : Set (Fin 4))
    (E : ConfoundedTridentSCM N M_dim Ω 𝒰) :
    Measurable (fun (uS : ∀ w : S, 𝒰 w.1) (v : Fin 4) ↦ extendBlock S E uS v) := by
  refine measurable_pi_iff.mpr fun v ↦ ?_
  classical
  by_cases hv : v ∈ S
  · have hfun : (fun (uS : ∀ w : S, 𝒰 w.1) ↦ extendBlock S E uS v) =
        fun uS ↦ uS ⟨v, hv⟩ := by
      funext uS; exact dite_eq_left (c := v ∈ S) (h := Classical.propDecidable _) hv
    rw [hfun]; exact measurable_pi_apply (⟨v, hv⟩ : S)
  · have hfun : (fun (uS : ∀ w : S, 𝒰 w.1) ↦ extendBlock S E uS v) =
        fun _ ↦ E.u₀ v := by
      funext uS; exact dite_eq_right (c := v ∈ S) (h := Classical.propDecidable _) hv
    rw [hfun]; exact measurable_const

private lemma measurable_eval_pi (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (v : Fin 4) :
    Measurable (fun u : (∀ w, 𝒰 w) ↦ E.M.eval u v) := by
  have hwf : WellFounded E.M.graph.Adj := by
    have hirr : Std.Irrefl (TransGen E.M.graph.Adj) := ⟨E.M.acyclic.not_transGen_self⟩
    have htr : IsTrans (Fin 4) (TransGen E.M.graph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl _)
  induction v using hwf.induction with
  | h v ih =>
    have hfun : (fun u : (∀ w, 𝒰 w) ↦ E.M.eval u v) =
        fun u ↦ E.M.mech v (fun w ↦ E.M.eval u w.1) (u v) := by
      funext u; exact E.M.eval_eq _ v
    rw [hfun]
    exact (E.mech_meas v).comp
      ((measurable_pi_iff.mpr fun w ↦ ih w.1 w.2).prodMk (measurable_pi_apply v))

/-- Independence $(X, C) \perp Y$ in `ConfoundedTridentSCM`. -/
theorem indepFun_XC_Y (E : ConfoundedTridentSCM N M_dim Ω 𝒰) :
    IndepFun (fun ω ↦ (E.X ω, E.C ω)) E.Y E.P := by
  have hdisj : Disjoint ({0, 3} : Set (Fin 4)) ({2} : Set (Fin 4)) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    rw [Set.mem_singleton_iff] at hv2; subst hv2
    rcases hv1 with h | h <;> simp at h
  have hind := E.U_indep.indepFun_set ({0, 3} : Set (Fin 4)) ({2} : Set (Fin 4)) hdisj E.U_meas
  let φ : (∀ w : ({0, 3} : Set (Fin 4)), 𝒰 w.1) → Bool × Fin (M_dim + 1) :=
    fun u03 ↦ (E.M.eval (extendBlock {0, 3} E u03) 0, E.M.eval (extendBlock {0, 3} E u03) 3)
  let ψ : (∀ w : ({2} : Set (Fin 4)), 𝒰 w.1) → Fin (N + 1) :=
    fun u2 ↦ E.M.eval (extendBlock {2} E u2) 2
  have hφ : Measurable φ :=
    ((measurable_eval_pi E 0).comp (measurable_extendBlock {0, 3} E)).prodMk
      ((measurable_eval_pi E 3).comp (measurable_extendBlock {0, 3} E))
  have hψ : Measurable ψ := (measurable_eval_pi E 2).comp (measurable_extendBlock {2} E)
  have hcomp := hind.comp hφ hψ
  have hL : (φ ∘ fun ω (w : ({0, 3} : Set (Fin 4))) ↦ E.U w.1 ω) =
      fun ω ↦ (E.X ω, E.C ω) := by
    funext ω
    refine Prod.ext ?_ ?_
    · refine E.M.eval_eq_of_eqOn_ancestorSet (v := 0) fun w hw ↦ ?_
      have hw03 : w ∈ ({0, 3} : Set (Fin 4)) := by
        rcases E.M.graph.mem_ancestorSet_iff.mp hw with ⟨t, ht, hwt⟩
        rw [Set.mem_singleton_iff] at ht; subst ht
        cases hwt with
        | refl => exact Or.inl rfl
        | @tail b c hbc h =>
          rw [E.graph_eq, confoundedTridentGraph_adj] at h
          rcases h with ⟨h3, h0⟩ | ⟨_, h1⟩
          · obtain rfl : b = 3 := h3
            cases hbc with
            | refl => exact Or.inr rfl
            | @tail d e hde h' =>
              rw [E.graph_eq, confoundedTridentGraph_adj] at h'
              rcases h' with ⟨_, h0'⟩ | ⟨_, h0'⟩ <;> simp at h0'
          · simp at h1
      dsimp only [extendBlock]
      exact dite_eq_left (c := w ∈ ({0, 3} : Set (Fin 4))) (h := Classical.propDecidable _) hw03
    · refine E.M.eval_eq_of_eqOn_ancestorSet (v := 3) fun w hw ↦ ?_
      have hw3 : w ∈ ({0, 3} : Set (Fin 4)) := by
        rcases E.M.graph.mem_ancestorSet_iff.mp hw with ⟨t, ht, hwt⟩
        rw [Set.mem_singleton_iff] at ht; subst ht
        cases hwt with
        | refl => exact Or.inr rfl
        | @tail b c hbc h =>
          rw [E.graph_eq, confoundedTridentGraph_adj] at h
          rcases h with ⟨_, h0'⟩ | ⟨_, h0'⟩ <;> simp at h0'
      dsimp only [extendBlock]
      exact dite_eq_left (c := w ∈ ({0, 3} : Set (Fin 4))) (h := Classical.propDecidable _) hw3
  have hR : (ψ ∘ fun ω (w : ({2} : Set (Fin 4))) ↦ E.U w.1 ω) = E.Y := by
    funext ω
    refine E.M.eval_eq_of_eqOn_ancestorSet (v := 2) fun w hw ↦ ?_
    have hw2 : w ∈ ({2} : Set (Fin 4)) := by
      rcases E.M.graph.mem_ancestorSet_iff.mp hw with ⟨t, ht, hwt⟩
      rw [Set.mem_singleton_iff] at ht; subst ht
      cases hwt with
      | refl => rfl
      | @tail b c hbc h =>
        rw [E.graph_eq, confoundedTridentGraph_adj] at h
        rcases h with ⟨_, h0'⟩ | ⟨_, h0'⟩ <;> simp at h0'
    dsimp only [extendBlock]
    exact dite_eq_left (c := w ∈ ({2} : Set (Fin 4))) (h := Classical.propDecidable _) hw2
  rw [hL, hR] at hcomp
  exact hcomp

/-- Factorized probability $P^E(Y = y \wedge C = c) \ne 0$. -/
lemma pos_inter_Y_C (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (y : Fin (N + 1))
    (c : Fin (M_dim + 1)) :
    E.P {ω | E.Y ω = y ∧ E.C ω = c} ≠ 0 := by
  have hpos : E.P {ω | E.X ω = true ∧ E.Y ω = y ∧ E.C ω = c} ≠ 0 := by
    have heq : {ω | E.X ω = true ∧ E.Y ω = y ∧ E.C ω = c} =
        (fun ω ↦ (E.X ω, E.C ω)) ⁻¹' {(true, c)} ∩ E.Y ⁻¹' {y} := by
      ext ω; simp [Prod.ext_iff]; tauto
    rw [heq, E.indepFun_XC_Y.measure_inter_preimage_eq_mul {(true, c)} {y}
      (measurableSet_singleton (true, c)) (measurableSet_singleton y)]
    have hpre : (fun ω ↦ (E.X ω, E.C ω)) ⁻¹' {(true, c)} = {ω | E.X ω = true ∧ E.C ω = c} := by
      ext ω; simp [Prod.ext_iff]
    rw [hpre]
    exact mul_ne_zero (E.posXC true c) (E.posY y)
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono fun _ h ↦ h.2))

/-- Factorized probability $P^E(X = b \wedge Y = y \wedge C = c) \ne 0$. -/
lemma pos_inter_X_Y_C (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (b : Bool) (y : Fin (N + 1))
    (c : Fin (M_dim + 1)) :
    E.P {ω | E.X ω = b ∧ E.Y ω = y ∧ E.C ω = c} ≠ 0 := by
  have heq : {ω | E.X ω = b ∧ E.Y ω = y ∧ E.C ω = c} =
      (fun ω ↦ (E.X ω, E.C ω)) ⁻¹' {(b, c)} ∩ E.Y ⁻¹' {y} := by
    ext ω; simp [Prod.ext_iff]; tauto
  rw [heq, E.indepFun_XC_Y.measure_inter_preimage_eq_mul {(b, c)} {y}
    (measurableSet_singleton (b, c)) (measurableSet_singleton y)]
  have hpre : (fun ω ↦ (E.X ω, E.C ω)) ⁻¹' {(b, c)} = {ω | E.X ω = b ∧ E.C ω = c} := by
    ext ω; simp [Prod.ext_iff]
  rw [hpre]
  exact mul_ne_zero (E.posXC b c) (E.posY y)

/-- Conditional identification $P^E(Z = 1 \mid X = b, Y = y, C = c) = P^E(Z_{b, y, c} = 1)$. -/
lemma zCond_eq_Z_joint (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (b : Bool) (y : Fin (N + 1))
    (c : Fin (M_dim + 1)) :
    E.zCond b y c = E.P.real {ω | E.Z_joint b y c ω = true} := by
  have := E.prob
  rw [zCond_def]
  have heq_set : {ω | E.X ω = b ∧ E.Y ω = y ∧ E.C ω = c} ∩ {ω | E.Z ω = true} =
      {ω | E.X ω = b ∧ E.Y ω = y ∧ E.C ω = c} ∩ {ω | E.Z_joint b y c ω = true} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    rintro ⟨hx, hy, hc⟩
    rw [E.Z_joint_eq_Z hx hy hc]
  have heq_pre : {ω | E.X ω = b ∧ E.Y ω = y ∧ E.C ω = c} =
      {ω | (E.X ω, E.Y ω) = (b, y) ∧ E.C ω = c} := by
    ext ω; simp [Prod.ext_iff, and_assoc]
  have hsXYC : MeasurableSet {ω | (E.X ω, E.Y ω) = (b, y) ∧ E.C ω = c} :=
    ((E.measurable_X.prodMk E.measurable_Y) (measurableSet_singleton (b, y))).inter
      (E.measurable_C (measurableSet_singleton c))
  rw [heq_pre]
  have heq_set' : {ω | (E.X ω, E.Y ω) = (b, y) ∧ E.C ω = c} ∩ {ω | E.Z ω = true} =
      {ω | (E.X ω, E.Y ω) = (b, y) ∧ E.C ω = c} ∩ {ω | E.Z_joint b y c ω = true} := by
    simpa [heq_pre] using heq_set
  have hpos' : E.P {ω | (E.X ω, E.Y ω) = (b, y) ∧ E.C ω = c} ≠ 0 := by
    rw [← heq_pre]; exact E.pos_inter_X_Y_C b y c
  rw [cond_real_apply_eq_div hsXYC, heq_set', ← cond_real_apply_eq_div hsXYC]
  exact cond_real_eq_of_indepFun_prod (E.measurable_X.prodMk E.measurable_Y) E.measurable_C
    (b, y) c hpos' (E.indepFun_XYC_Z_joint.comp measurable_id (measurable_pi_apply (b, y, c))) true

/-- Strict positivity $0 < P^E(X = 1 \mid C = c) < 1$ for every $c$. -/
lemma pX_cond_pos_lt_one (E : ConfoundedTridentSCM N M_dim Ω 𝒰) (c : Fin (M_dim + 1)) :
    0 < E.pX_cond c ∧ E.pX_cond c < 1 := by
  have := E.prob
  have hsC : MeasurableSet {ω | E.C ω = c} := E.measurable_C (measurableSet_singleton c)
  have hCpos : E.P {ω | E.C ω = c} ≠ 0 := E.posC c
  have : IsProbabilityMeasure (E.P[|{ω | E.C ω = c}]) := cond_isProbabilityMeasure hCpos
  have hposT : 0 < E.pX_cond c := by
    rw [pX_cond_def, cond_real_apply_eq_div hsC]
    refine div_pos ?_ (ENNReal.toReal_pos hCpos (measure_ne_top _ _))
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    have heq : {ω | E.C ω = c} ∩ {ω | E.X ω = true} = {ω | E.X ω = true ∧ E.C ω = c} := by
      ext ω; simp [and_comm]
    rw [heq]; exact E.posXC true c
  have hposF : 0 < (E.P[|{ω | E.C ω = c}]).real {ω | E.X ω = false} := by
    rw [cond_real_apply_eq_div hsC]
    refine div_pos ?_ (ENNReal.toReal_pos hCpos (measure_ne_top _ _))
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    have heq : {ω | E.C ω = c} ∩ {ω | E.X ω = false} = {ω | E.X ω = false ∧ E.C ω = c} := by
      ext ω; simp [and_comm]
    rw [heq]; exact E.posXC false c
  have hcomp : (E.P[|{ω | E.C ω = c}]).real {ω | E.X ω = false} = 1 - E.pX_cond c := by
    rw [pX_cond_def]; exact prob_real_false_eq_one_sub _ E.measurable_X
  exact ⟨hposT, by linarith⟩

/-- External marginalization within each $C$-stratum under confounding $C \to X$:
$p^E_{1ic} = P^E(X = 1 \mid C = c) P^E(Z = 1 \mid X = 1, Y = i, C = c) +
  (1 - P^E(X = 1 \mid C = c)) P^E(Z = 1 \mid X = 0, Y = i, C = c)$. -/
theorem pE_eq_weighted (E : ConfoundedTridentSCM N M_dim Ω 𝒰)
    (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    E.pE i c = E.pX_cond c * E.zCond true i c + (1 - E.pX_cond c) * E.zCond false i c := by
  have := E.prob
  have hsYC : MeasurableSet {ω | E.Y ω = i ∧ E.C ω = c} :=
    (E.measurable_Y (measurableSet_singleton i)).inter (E.measurable_C (measurableSet_singleton c))
  have hsC : MeasurableSet {ω | E.C ω = c} := E.measurable_C (measurableSet_singleton c)
  have hYCpos : E.P {ω | E.Y ω = i ∧ E.C ω = c} ≠ 0 := E.pos_inter_Y_C i c
  have hCpos : E.P {ω | E.C ω = c} ≠ 0 := E.posC c
  have hYpos : E.P.real {ω | E.Y ω = i} ≠ 0 := (measureReal_ne_zero_iff).mpr (E.posY i)
  have : IsProbabilityMeasure (E.P[|{ω | E.Y ω = i ∧ E.C ω = c}]) :=
    cond_isProbabilityMeasure hYCpos
  have : IsProbabilityMeasure (E.P[|{ω | E.C ω = c}]) := cond_isProbabilityMeasure hCpos
  have hindYC : IndepFun E.C E.Y E.P := E.indepFun_XC_Y.comp measurable_snd measurable_id
  have hP_YC : E.P.real {ω | E.Y ω = i ∧ E.C ω = c} =
      E.P.real {ω | E.C ω = c} * E.P.real {ω | E.Y ω = i} := by
    have heq : {ω | E.Y ω = i ∧ E.C ω = c} = E.C ⁻¹' {c} ∩ E.Y ⁻¹' {i} := by
      ext ω; simp [and_comm]
    rw [heq, measureReal_inter_eq_mul_of_indepFun hindYC (measurableSet_singleton c)
      (measurableSet_singleton i)]
    rfl
  have hXind (b : Bool) :
      (E.P[|{ω | E.Y ω = i ∧ E.C ω = c}]).real {ω | E.X ω = b} =
        (E.P[|{ω | E.C ω = c}]).real {ω | E.X ω = b} := by
    rw [cond_real_apply_eq_div hsYC, cond_real_apply_eq_div hsC]
    have heqL : {ω | E.Y ω = i ∧ E.C ω = c} ∩ {ω | E.X ω = b} =
        (fun ω ↦ (E.X ω, E.C ω)) ⁻¹' {(b, c)} ∩ E.Y ⁻¹' {i} := by
      ext ω; simp [Prod.ext_iff]; tauto
    have heqR : {ω | E.C ω = c} ∩ {ω | E.X ω = b} =
        (fun ω ↦ (E.X ω, E.C ω)) ⁻¹' {(b, c)} := by
      ext ω; simp [Prod.ext_iff, and_comm]
    have hypre : E.Y ⁻¹' {i} = {ω | E.Y ω = i} := rfl
    rw [heqL, heqR, measureReal_inter_eq_mul_of_indepFun E.indepFun_XC_Y
      (measurableSet_singleton (b, c)) (measurableSet_singleton i), hP_YC, hypre,
      mul_div_mul_right _ _ hYpos]
  have hpart := cond_real_bin_partition (E.P[|{ω | E.Y ω = i ∧ E.C ω = c}])
    E.measurable_X {ω | E.Z ω = true}
  have hXfalse : (E.P[|{ω | E.C ω = c}]).real {ω | E.X ω = false} = 1 - E.pX_cond c := by
    rw [pX_cond_def]; exact prob_real_false_eq_one_sub _ E.measurable_X
  have hcc (b : Bool) :
      (E.P[|{ω | E.Y ω = i ∧ E.C ω = c}])[|{ω | E.X ω = b}] =
        E.P[|{ω | E.X ω = b ∧ E.Y ω = i ∧ E.C ω = c}] := by
    have hsX : MeasurableSet {ω | E.X ω = b} := E.measurable_X (measurableSet_singleton b)
    rw [cond_cond_eq_cond_inter hsYC hsX]
    congr 1; ext ω; simp [and_comm, and_left_comm]
  rw [pE_def, hpart, hXind true, hXind false, ← pX_cond_def, hXfalse, hcc true, hcc false,
    ← zCond_def, ← zCond_def]

end ConfoundedTridentSCM

end ConfoundedTrident

section MergedTrident

variable {N M_dim : ℕ} {ΩT ΩE : Type*} [MeasurableSpace ΩT] [MeasurableSpace ΩE]
  {𝒰T 𝒰E : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]

/-- Compatibility and causal mechanism invariance between an unconfounded target `TridentSCM` `T`
and a confounded external `ConfoundedTridentSCM` `E` with stratum-wise shifts `δX : Fin (M + 1) →
ℝ`: matching $Y$ and $C$ marginals, $P^E(X = 1 \mid C = c) = P^T(X = 1) + \delta^c_X$, and
invariant interventional outcome probabilities $P^E(Z_{x, y, c} = 1) = P^T(Z_{x, y, c} = 1)$. -/
def IsMergedTrident (T : TridentSCM N M_dim ΩT 𝒰T)
    (E : ConfoundedTridentSCM N M_dim ΩE 𝒰E) (δX : Fin (M_dim + 1) → ℝ) : Prop :=
  (∀ i, E.pY i = T.pY i) ∧
    (∀ c, E.pC c = T.pC c) ∧
    (∀ c, E.pX_cond c = T.pX + δX c) ∧
    (∀ b i c, E.P.real {ω | E.Z_joint b i c ω = true} = T.P.real {ω | T.Z_joint b i c ω = true})

/-- Definitional characterization of `IsMergedTrident`. -/
lemma isMergedTrident_iff (T : TridentSCM N M_dim ΩT 𝒰T)
    (E : ConfoundedTridentSCM N M_dim ΩE 𝒰E) (δX : Fin (M_dim + 1) → ℝ) :
    IsMergedTrident T E δX ↔
      (∀ i, E.pY i = T.pY i) ∧
        (∀ c, E.pC c = T.pC c) ∧
        (∀ c, E.pX_cond c = T.pX + δX c) ∧
        (∀ b i c, E.P.real {ω | E.Z_joint b i c ω = true} =
          T.P.real {ω | T.Z_joint b i c ω = true}) :=
  .rfl

/-- Causal mechanism invariance identifies external and target conditionals within every stratum
$P^E(Z = 1 \mid X = b, Y = i, C = c) = P^T(Z = 1 \mid X = b, Y = i, C = c)$. -/
theorem E_zCond_eq_T_zCond_trident {T : TridentSCM N M_dim ΩT 𝒰T}
    {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E} {δX : Fin (M_dim + 1) → ℝ}
    (h : IsMergedTrident T E δX) (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) :
    E.zCond b i c = T.zCond b i c := by
  rw [E.zCond_eq_Z_joint, T.zCond_eq_Z_joint, h.2.2.2 b i c]

/-- Within each stratum $c : \mathrm{Fin}(M + 1)$, the target conditionals `fun b i ↦ T.zCond b i c`
satisfy `IsCompatibleCond` with $q_x = p_x + \delta^c_X$, target stratum marginals `T.pTC`, and
external stratum marginals `fun i ↦ E.pE i c`. -/
theorem isCompatibleCond_of_isMergedTrident {T : TridentSCM N M_dim ΩT 𝒰T}
    {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E} {δX : Fin (M_dim + 1) → ℝ}
    (h : IsMergedTrident T E δX) (c : Fin (M_dim + 1)) :
    IsCompatibleCond N (T.pX + δX c) T.pY (T.pTC false c) (T.pTC true c)
      (fun i ↦ E.pE i c) (fun b i ↦ T.zCond b i c) := by
  rw [isCompatibleCond_iff]
  refine ⟨fun b i ↦ T.standing_bounds.2.2.2.2.2 b i c, (T.pTC_eq_sum false c).symm,
    (T.pTC_eq_sum true c).symm, fun i ↦ ?_⟩
  rw [← h.2.2.1 c, E.pE_eq_weighted i c, E_zCond_eq_T_zCond_trident h true i c,
    E_zCond_eq_T_zCond_trident h false i c]

/-- Stratum-wise marginal compatibility identity for merged trident SCMs:
$p^T_{11c}(p_x + \delta^c_X) + p^T_{10c}(1 - p_x - \delta^c_X) = \sum_{i = 0}^N p_{y_i} p^E_{1ic}$.
-/
theorem compatibility_identity_of_isMergedTrident {T : TridentSCM N M_dim ΩT 𝒰T}
    {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E} {δX : Fin (M_dim + 1) → ℝ}
    (h : IsMergedTrident T E δX) (c : Fin (M_dim + 1)) :
    T.pTC true c * (T.pX + δX c) + T.pTC false c * (1 - T.pX - δX c) =
      ∑ i : Fin (N + 1), T.pY i * E.pE i c := by
  have hc := compatibility_identity (isCompatibleCond_of_isMergedTrident h c)
  linarith

end MergedTrident

end

end Papers.arxiv_2310_08406
