module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, Ekin Akyurek, Yuyang Wang,
   "Backpropagation through Back Substitution with a Backslash", arXiv:2303.15449 (v2),
   https://arxiv.org/abs/2303.15449. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15449.WeightedDAG
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Computational Graphs, Explicit Programs, and the Adjoint Method

Formalization of Sections 3.3 and 5.5 of Edelman, Akyürek, and Wang,
*Backpropagation through Back Substitution with a Backslash* (`arXiv:2303.15449v2`), under standard
Lean axioms:

1. **Computational graphs on acyclic digraphs** (Section 3.3, Definition 1):
   `ComputationalGraph V L` on canonical `Digraph V` with `Digraph.IsAcyclic`, plus unique
   topological evaluation `ComputationalGraph.eval`.
2. **General explicit computation and implicit residual** (Section 5.5, Algorithm `gen`,
   Equation `explicit`): causality predicate `IsCausal`, strong recursive evaluation
   `evalExplicit`, residual `implicitResidual Φ x p = x - Φ x p`, and uniqueness of solutions.
3. **Causality, strict triangularity, and the adjoint method** (Section 5.5 and Section 3.3.1,
   Equation `likeadjoint2`): causality implies strict lower triangularity of `Ltilde`, Fréchet
   differentiability of `implicitResidual` and `evalExplicit` with Jacobian `(1 - Ltilde)⁻¹ * MT`,
   the adjoint method via `backSubst`, its `HasGradientAt` form on `EuclideanSpace ℝ (Fin k)`,
   and specialization to the final scalar output as the last column of `Mᵀ (I - L̃ᵀ)⁻¹`.
4. **Concrete example** (Section 3.3, Figure `figcomp` and Algorithms `gen1`–`gen3`):
   `p = x * y`, `q = p ^ 2`, `r = exp (-q)` as a `ComputationalGraph (Fin 5) String` and an
   explicit causal program, matching `hw_pathWeights_eq`, identifying the gradient with the last
   column of `Mᵀ (I - L̃ᵀ)⁻¹` (`figcomp_grad_eq_lastCol`), proving exact partial derivatives, and
   exhibiting the `\tilde{L}` vs `\tilde{L}ᵀ` counterexample for the Section 3.3.1 printed matrix
   (`erratum_figcomp_tildeL_transpose_counterexample`).
-/

public section

open Matrix

namespace Papers.arxiv_2303_15449

/-! ### 1. Computational Graphs on Acyclic Digraphs -/

section ComputationalGraphs

/-- A computational graph on vertex set `V` with variable labels in `L`: an acyclic digraph where
each non-source vertex carries a local formula depending only on incoming neighbors. -/
structure ComputationalGraph (V L : Type*) where
  /-- Underlying directed graph of data dependencies. -/
  graph : Digraph V
  /-- Acyclicity of the dependency digraph. -/
  acyclic : graph.IsAcyclic
  /-- Variable name or label attached to each node. -/
  label : V → L
  /-- Local evaluation formula at each non-source node. -/
  formula : (v : V) → ¬ graph.IsSource v → (V → ℝ) → ℝ
  /-- Each local formula depends only on incoming neighbors in `graph`. -/
  local_dep :
    ∀ (v : V) (hv : ¬ graph.IsSource v) (x y : V → ℝ),
      (∀ u, graph.Adj u v → x u = y u) → formula v hv x = formula v hv y

variable {V L : Type*}

private noncomputable def evalByOrder [Fintype V] (G : ComputationalGraph V L)
    (σ : V ≃ Fin (Fintype.card V))
    (inputs : {v : V // G.graph.IsSource v} → ℝ) (v : V) : ℝ :=
  have : Decidable (G.graph.IsSource v) := Classical.dec _
  if hv : G.graph.IsSource v then
    inputs ⟨v, hv⟩
  else
    G.formula v hv fun u ↦
      if (σ u).val < (σ v).val then evalByOrder G σ inputs u else 0
termination_by (σ v).val

private theorem evalByOrder_of_isSource [Fintype V] (G : ComputationalGraph V L)
    (σ : V ≃ Fin (Fintype.card V)) (inputs : {v : V // G.graph.IsSource v} → ℝ)
    (v : V) (hv : G.graph.IsSource v) :
    evalByOrder G σ inputs v = inputs ⟨v, hv⟩ := by
  rw [evalByOrder]; simp [hv]

private theorem evalByOrder_of_not_isSource [Fintype V] (G : ComputationalGraph V L)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, G.graph.Adj u v → σ u < σ v)
    (inputs : {v : V // G.graph.IsSource v} → ℝ) (v : V) (hv : ¬ G.graph.IsSource v) :
    evalByOrder G σ inputs v = G.formula v hv (evalByOrder G σ inputs) := by
  rw [evalByOrder]; simp only [hv, ↓reduceDIte]
  refine G.local_dep v hv _ _ fun u huv ↦ ?_
  have hlt : (σ u).val < (σ v).val := hσ huv
  simp [hlt]

/-- Every finite computational graph admits a unique evaluation matching `inputs` on sources and
`G.formula` on non-sources. -/
theorem ComputationalGraph.existsUnique_eval [Finite V] (G : ComputationalGraph V L)
    (inputs : {v : V // G.graph.IsSource v} → ℝ) :
    ∃! x : V → ℝ,
      (∀ (v : V) (hv : G.graph.IsSource v), x v = inputs ⟨v, hv⟩) ∧
      (∀ (v : V) (hv : ¬ G.graph.IsSource v), x v = G.formula v hv x) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp G.acyclic
  refine ⟨evalByOrder G σ inputs,
    ⟨evalByOrder_of_isSource G σ inputs, evalByOrder_of_not_isSource G σ hσ inputs⟩, ?_⟩
  rintro x ⟨hsrc, hnsrc⟩
  suffices h : ∀ m : ℕ, ∀ v : V, (σ v).val = m → x v = evalByOrder G σ inputs v by
    exact funext fun v ↦ h (σ v).val v rfl
  intro m
  refine Nat.strongRecOn m fun m ih v hvm ↦ ?_
  by_cases hv : G.graph.IsSource v
  · rw [hsrc v hv, evalByOrder_of_isSource G σ inputs v hv]
  · rw [hnsrc v hv, evalByOrder_of_not_isSource G σ hσ inputs v hv]
    exact G.local_dep v hv x (evalByOrder G σ inputs) fun u huv ↦
      ih (σ u).val (hvm ▸ hσ huv) u rfl

/-- Unique evaluation of a finite computational graph given values on all source nodes. -/
noncomputable def ComputationalGraph.eval [Fintype V] (G : ComputationalGraph V L)
    (inputs : {v : V // G.graph.IsSource v} → ℝ) : V → ℝ :=
  (G.existsUnique_eval inputs).exists.choose

/-- Definitional unfolding of `ComputationalGraph.eval`. -/
theorem ComputationalGraph.eval_def [Fintype V] (G : ComputationalGraph V L)
    (inputs : {v : V // G.graph.IsSource v} → ℝ) :
    G.eval inputs = (G.existsUnique_eval inputs).exists.choose := by rfl

/-- At every source node `v`, `G.eval inputs v` equals `inputs ⟨v, hv⟩`. -/
@[simp]
theorem ComputationalGraph.eval_of_isSource [Fintype V] (G : ComputationalGraph V L)
    (inputs : {v : V // G.graph.IsSource v} → ℝ) {v : V} (hv : G.graph.IsSource v) :
    G.eval inputs v = inputs ⟨v, hv⟩ :=
  (G.existsUnique_eval inputs).exists.choose_spec.1 v hv

/-- At every non-source node `v`, `G.eval inputs v` satisfies the local formula `G.formula`. -/
theorem ComputationalGraph.eval_of_not_isSource [Fintype V] (G : ComputationalGraph V L)
    (inputs : {v : V // G.graph.IsSource v} → ℝ) {v : V} (hv : ¬ G.graph.IsSource v) :
    G.eval inputs v = G.formula v hv (G.eval inputs) :=
  (G.existsUnique_eval inputs).exists.choose_spec.2 v hv

/-- Uniqueness of computational-graph evaluation. -/
theorem ComputationalGraph.eval_unique [Fintype V] (G : ComputationalGraph V L)
    (inputs : {v : V // G.graph.IsSource v} → ℝ) {x : V → ℝ}
    (hsrc : ∀ (v : V) (hv : G.graph.IsSource v), x v = inputs ⟨v, hv⟩)
    (hnsrc : ∀ (v : V) (hv : ¬ G.graph.IsSource v), x v = G.formula v hv x) :
    x = G.eval inputs :=
  (G.existsUnique_eval inputs).unique ⟨hsrc, hnsrc⟩
    (G.existsUnique_eval inputs).exists.choose_spec

end ComputationalGraphs

/-! ### 2. General Explicit Computation and Implicit Residual -/

section ExplicitComputation

variable {N k : ℕ}

/-- A family of step maps `Φ` is causal (explicit) if `Φ i x p` depends only on
earlier coordinates `x j` with `j < i`. -/
def IsCausal (Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin N) (x y : Fin N → ℝ) (p : Fin k → ℝ),
    (∀ j : Fin N, j < i → x j = y j) → Φ i x p = Φ i y p

/-- Definitional unfolding of `IsCausal`. -/
theorem isCausal_def (Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ) :
    IsCausal Φ =
      ∀ (i : Fin N) (x y : Fin N → ℝ) (p : Fin k → ℝ),
        (∀ j : Fin N, j < i → x j = y j) → Φ i x p = Φ i y p := by rfl

/-- Characterization of `IsCausal`. -/
@[simp]
theorem isCausal_iff (Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ) :
    IsCausal Φ ↔
      ∀ (i : Fin N) (x y : Fin N → ℝ) (p : Fin k → ℝ),
        (∀ j : Fin N, j < i → x j = y j) → Φ i x p = Φ i y p := by rfl

/-- Explicit forward evaluation of a causal program by strong recursion on the step index. -/
def evalExplicit (Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (i : Fin N) : ℝ :=
  Φ i (fun j ↦ if j.val < i.val then evalExplicit Φ p j else 0) p
termination_by i.val

/-- Definitional unfolding of `evalExplicit`. -/
theorem evalExplicit_def (Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) :
    evalExplicit Φ p =
      fun i ↦ Φ i (fun j ↦ if j.val < i.val then evalExplicit Φ p j else 0) p := by
  ext i; rw [evalExplicit]

/-- For causal `Φ`, `evalExplicit Φ p` satisfies the explicit recurrence at every coordinate. -/
theorem evalExplicit_apply {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    (p : Fin k → ℝ) (i : Fin N) :
    evalExplicit Φ p i = Φ i (evalExplicit Φ p) p := by
  rw [evalExplicit]
  refine hΦ i _ (evalExplicit Φ p) p fun j hji ↦ ?_
  have hlt : j.val < i.val := hji
  simp [hlt]

/-- Implicit residual `f(x, p) = x - Φ(x, p)` associated to an explicit step family `Φ`. -/
def implicitResidual (Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ)
    (x : Fin N → ℝ) (p : Fin k → ℝ) : Fin N → ℝ :=
  fun i ↦ x i - Φ i x p

/-- Definitional unfolding of `implicitResidual`. -/
theorem implicitResidual_def (Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ)
    (x : Fin N → ℝ) (p : Fin k → ℝ) :
    implicitResidual Φ x p = fun i ↦ x i - Φ i x p := by rfl

/-- Coordinatewise evaluation of `implicitResidual`. -/
@[simp]
theorem implicitResidual_apply (Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ)
    (x : Fin N → ℝ) (p : Fin k → ℝ) (i : Fin N) :
    implicitResidual Φ x p i = x i - Φ i x p := by rfl

/-- The explicit state `x = evalExplicit Φ p` solves `implicitResidual Φ x p = 0`. -/
theorem implicitResidual_evalExplicit {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ}
    (hΦ : IsCausal Φ) (p : Fin k → ℝ) :
    implicitResidual Φ (evalExplicit Φ p) p = 0 := by
  ext i; simp [evalExplicit_apply hΦ]

/-- For causal `Φ`, `evalExplicit Φ p` is the unique solution to `implicitResidual Φ x p = 0`. -/
theorem evalExplicit_unique {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    {x : Fin N → ℝ} {p : Fin k → ℝ} (hx : implicitResidual Φ x p = 0) :
    x = evalExplicit Φ p := by
  suffices h : ∀ m : ℕ, ∀ i : Fin N, i.val = m → x i = evalExplicit Φ p i by
    exact funext fun i ↦ h i.val i rfl
  intro m
  refine Nat.strongRecOn m fun m ih i him ↦ ?_
  have hxi : x i = Φ i x p := sub_eq_zero.mp (congrFun hx i)
  rw [hxi, evalExplicit_apply hΦ]
  exact hΦ i x (evalExplicit Φ p) p fun j hji ↦ ih j.val (him ▸ hji) j rfl

end ExplicitComputation

/-! ### 3. Linear-Map Bridge, Strict Triangularity, and the Adjoint Method -/

section LinearMapBridge

variable {l m n : ℕ}

/-- Matrix-vector multiplication `v ↦ A *ᵥ v` as a continuous linear map on `Fin n → ℝ`. -/
noncomputable def mulVecCLM (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  (Matrix.mulVecLin A).toContinuousLinearMap

/-- Definitional unfolding of `mulVecCLM`. -/
theorem mulVecCLM_def (A : Matrix (Fin m) (Fin n) ℝ) :
    mulVecCLM A = (Matrix.mulVecLin A).toContinuousLinearMap := by rfl

/-- Evaluation of `mulVecCLM`. -/
@[simp]
theorem mulVecCLM_apply (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    mulVecCLM A v = A *ᵥ v := by rfl

/-- `mulVecCLM` sends the zero matrix to `0`. -/
@[simp]
theorem mulVecCLM_zero : mulVecCLM (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext v i; simp

/-- `mulVecCLM` sends the identity matrix to the identity continuous linear map. -/
@[simp]
theorem mulVecCLM_one :
    mulVecCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  ext v i; simp

/-- `mulVecCLM` respects matrix multiplication. -/
theorem mulVecCLM_mul (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    mulVecCLM (A * B) = (mulVecCLM A).comp (mulVecCLM B) := by
  ext v i; simp [Matrix.mulVec_mulVec]

/-- `mulVecCLM` respects matrix addition. -/
theorem mulVecCLM_add (A B : Matrix (Fin m) (Fin n) ℝ) :
    mulVecCLM (A + B) = mulVecCLM A + mulVecCLM B := by
  ext v i; simp [Matrix.add_mulVec]

/-- `mulVecCLM` respects matrix subtraction. -/
theorem mulVecCLM_sub (A B : Matrix (Fin m) (Fin n) ℝ) :
    mulVecCLM (A - B) = mulVecCLM A - mulVecCLM B := by
  ext v i; simp [Matrix.sub_mulVec]

/-- `mulVecCLM` respects matrix negation. -/
theorem mulVecCLM_neg (A : Matrix (Fin m) (Fin n) ℝ) :
    mulVecCLM (-A) = -mulVecCLM A := by
  ext v i; simp [Matrix.neg_mulVec]

/-- Linear functional `w ↦ v ⬝ᵥ w` as a continuous dual element on `Fin n → ℝ`. -/
noncomputable def dotProductCLM (v : Fin n → ℝ) : StrongDual ℝ (Fin n → ℝ) :=
  ({ toFun := fun w ↦ v ⬝ᵥ w
     map_add' := dotProduct_add v
     map_smul' := fun c w ↦ by simp [dotProduct_smul] } :
    (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Definitional unfolding of `dotProductCLM`. -/
theorem dotProductCLM_def (v : Fin n → ℝ) :
    dotProductCLM v =
      ({ toFun := fun w ↦ v ⬝ᵥ w
         map_add' := dotProduct_add v
         map_smul' := fun c w ↦ by simp [dotProduct_smul] } :
        (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap := by rfl

/-- Evaluation of `dotProductCLM`. -/
@[simp]
theorem dotProductCLM_apply (v w : Fin n → ℝ) : dotProductCLM v w = v ⬝ᵥ w := by rfl

/-- Precomposing `dotProductCLM v` with `mulVecCLM A` equals `dotProductCLM (v ᵥ* A)`. -/
theorem dotProductCLM_comp_mulVecCLM (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (dotProductCLM v).comp (mulVecCLM A) = dotProductCLM (v ᵥ* A) := by
  ext w; simp [Matrix.dotProduct_mulVec]

/-- `dotProductCLM` is injective. -/
theorem dotProductCLM_injective : Function.Injective (dotProductCLM (n := n)) := by
  intro u v huv; ext i
  have h := congrArg (fun f : StrongDual ℝ (Fin n → ℝ) ↦ f (Pi.single i 1)) huv
  simpa [dotProduct_single] using h

/-- Coordinate projection `proj i` equals `dotProductCLM (Pi.single i 1)`. -/
theorem proj_eq_dotProductCLM_single (i : Fin n) :
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i =
      dotProductCLM (Pi.single i 1) := by
  ext w; simp [single_dotProduct]

end LinearMapBridge

section AdjointMethodTheorems

variable {N k : ℕ}

private theorem hasFDerivAt_pi_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → Fin m → ℝ} {L : E →L[ℝ] (Fin m → ℝ)} {x : E} :
    HasFDerivAt f L x ↔
      ∀ i : Fin m, HasFDerivAt (fun y ↦ f y i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp L) x := by
  have hL : L = ContinuousLinearMap.pi
      (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp L) := by
    ext v i; rfl
  conv_lhs => rw [hL]
  exact hasFDerivAt_pi

/-- Causality of an explicit program forces the state Jacobian `Ltilde` to be strictly lower
triangular, i.e., `Ltildeᵀ` is strictly upper triangular. -/
theorem transpose_isStrictlyUpperTriangular_of_isCausal
    {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    {x : Fin N → ℝ} {p : Fin k → ℝ}
    {Ltilde : Matrix (Fin N) (Fin N) ℝ} {MT : Matrix (Fin N) (Fin k) ℝ}
    (hderiv : HasFDerivAt
      (fun xp : (Fin N → ℝ) × (Fin k → ℝ) ↦ fun i ↦ Φ i xp.1 xp.2)
      ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)))
      (x, p)) :
    Ltildeᵀ.IsStrictlyUpperTriangular := by
  rw [Matrix.isStrictlyUpperTriangular_iff]
  intro j i hlt
  change Ltilde i j = 0
  have hij : i ≤ j := not_lt.mp hlt
  let γ : ℝ → (Fin N → ℝ) × (Fin k → ℝ) := fun t ↦ (x + t • Pi.single j (1 : ℝ), p)
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
  have hγ : HasDerivAt γ (Pi.single j (1 : ℝ), (0 : Fin k → ℝ)) 0 :=
    h1.prodMk (hasDerivAt_const (0 : ℝ) p)
  have hFi := (hasFDerivAt_pi_iff.mp hderiv) i
  have hγ0 : γ 0 = (x, p) := by simp [γ]
  rw [← hγ0] at hFi
  have hcomp : HasDerivAt (fun t : ℝ ↦ Φ i (x + t • Pi.single j (1 : ℝ)) p) (Ltilde i j) 0 := by
    have hraw := hFi.comp_hasDerivAt (0 : ℝ) hγ
    simpa [γ, Function.comp_def, Matrix.mulVec_single] using hraw
  have hconst : (fun t : ℝ ↦ Φ i (x + t • Pi.single j (1 : ℝ)) p) = fun _ ↦ Φ i x p := by
    funext t
    refine hΦ i (x + t • Pi.single j (1 : ℝ)) x p fun l hli ↦ ?_
    simp [Pi.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le hli hij))]
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (Φ i x p))

/-- The Fréchet derivative of `implicitResidual Φ` has blocks `f_x = 1 - Ltilde` and `f_p = -MT`. -/
theorem hasFDerivAt_implicitResidual
    {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ}
    {x : Fin N → ℝ} {p : Fin k → ℝ}
    {Ltilde : Matrix (Fin N) (Fin N) ℝ} {MT : Matrix (Fin N) (Fin k) ℝ}
    (hderiv : HasFDerivAt
      (fun xp : (Fin N → ℝ) × (Fin k → ℝ) ↦ fun i ↦ Φ i xp.1 xp.2)
      ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)))
      (x, p)) :
    HasFDerivAt (fun xp : (Fin N → ℝ) × (Fin k → ℝ) ↦ implicitResidual Φ xp.1 xp.2)
      ((mulVecCLM (1 - Ltilde)).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM (-MT)).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)))
      (x, p) := by
  have hsub := hasFDerivAt_fst.sub hderiv
  have hclm :
      ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ) -
        ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
          (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ))) =
      (mulVecCLM (1 - Ltilde)).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM (-MT)).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)) := by
    refine ContinuousLinearMap.ext fun ⟨dx, dp⟩ ↦ funext fun i ↦ ?_
    change dx i - ((Ltilde *ᵥ dx) i + (MT *ᵥ dp) i) =
      ((1 - Ltilde) *ᵥ dx) i + ((-MT) *ᵥ dp) i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Pi.sub_apply,
      Pi.neg_apply]
    ring
  simpa [implicitResidual_def, hclm] using hsub

/-- Under causality and Fréchet differentiability of `Φ`, `1 - Ltilde` is invertible. -/
theorem isUnit_one_sub_of_isCausal
    {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    {x : Fin N → ℝ} {p : Fin k → ℝ}
    {Ltilde : Matrix (Fin N) (Fin N) ℝ} {MT : Matrix (Fin N) (Fin k) ℝ}
    (hderiv : HasFDerivAt
      (fun xp : (Fin N → ℝ) × (Fin k → ℝ) ↦ fun i ↦ Φ i xp.1 xp.2)
      ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)))
      (x, p)) :
    IsUnit (1 - Ltilde) :=
  isUnit_one_sub_of_transpose_isStrictlyUpperTriangular
    (transpose_isStrictlyUpperTriangular_of_isCausal hΦ hderiv)

/-- Matrix implicit-differentiation equations `f_x * x_p + f_p = 0` and
`x_p = -(1 - Ltilde)⁻¹ * (-MT)` for strictly lower-triangular `Ltilde`. -/
theorem implicit_diff_eq_zero {Ltilde : Matrix (Fin N) (Fin N) ℝ}
    (hL : Ltildeᵀ.IsStrictlyUpperTriangular) (MT : Matrix (Fin N) (Fin k) ℝ) :
    (1 - Ltilde) * ((1 - Ltilde)⁻¹ * MT) + (-MT) = 0 ∧
      -(1 - Ltilde)⁻¹ * (-MT) = (1 - Ltilde)⁻¹ * MT := by
  have hdet : IsUnit (1 - Ltilde).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_of_transpose_isStrictlyUpperTriangular hL)
  refine ⟨?_, by simp⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, add_neg_cancel]

private theorem mul_one_sub_inv_add_one {Ltilde : Matrix (Fin N) (Fin N) ℝ}
    (hL : Ltildeᵀ.IsStrictlyUpperTriangular) :
    Ltilde * (1 - Ltilde)⁻¹ + 1 = (1 - Ltilde)⁻¹ := by
  have hdet : IsUnit (1 - Ltilde).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_of_transpose_isStrictlyUpperTriangular hL)
  have hmul : (1 - Ltilde) * (1 - Ltilde)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  rw [sub_mul, Matrix.one_mul] at hmul
  calc Ltilde * (1 - Ltilde)⁻¹ + 1
      = Ltilde * (1 - Ltilde)⁻¹ + ((1 - Ltilde)⁻¹ - Ltilde * (1 - Ltilde)⁻¹) := by rw [hmul]
    _ = (1 - Ltilde)⁻¹ := by abel

/-- Explicit differentiation theorem: if `Φ` is causal and Fréchet differentiable
at `(evalExplicit Φ p, p)` with Jacobian blocks `(Ltilde, MT)`, then `evalExplicit Φ` is Fréchet
differentiable at `p` with Jacobian `(1 - Ltilde)⁻¹ * MT`. -/
theorem hasFDerivAt_evalExplicit
    {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    {p : Fin k → ℝ}
    {Ltilde : Matrix (Fin N) (Fin N) ℝ} {MT : Matrix (Fin N) (Fin k) ℝ}
    (hderiv : HasFDerivAt
      (fun xp : (Fin N → ℝ) × (Fin k → ℝ) ↦ fun i ↦ Φ i xp.1 xp.2)
      ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)))
      (evalExplicit Φ p, p)) :
    HasFDerivAt (evalExplicit Φ) (mulVecCLM ((1 - Ltilde)⁻¹ * MT)) p := by
  have hL := transpose_isStrictlyUpperTriangular_of_isCausal hΦ hderiv
  let proj : Fin N → ((Fin N → ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.proj (R := ℝ)
  let DΦ := (mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
    (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ))
  let B : Matrix (Fin N) (Fin k) ℝ := (1 - Ltilde)⁻¹ * MT
  let prefixEval : ℕ → (Fin k → ℝ) → (Fin N → ℝ) :=
    fun m q j ↦ if j.val < m then evalExplicit Φ q j else evalExplicit Φ p j
  let J : ℕ → Matrix (Fin N) (Fin k) ℝ :=
    fun m ↦ Matrix.of fun j c ↦ if j.val < m then B j c else 0
  have hB : Ltilde * B + MT = B := by
    calc Ltilde * B + MT
        = (Ltilde * (1 - Ltilde)⁻¹) * MT + (1 : Matrix (Fin N) (Fin N) ℝ) * MT := by
          rw [Matrix.mul_assoc, Matrix.one_mul]
      _ = (Ltilde * (1 - Ltilde)⁻¹ + 1) * MT := (Matrix.add_mul _ _ _).symm
      _ = B := by rw [mul_one_sub_inv_add_one hL]
  have hind : ∀ m : ℕ, m ≤ N → HasFDerivAt (prefixEval m) (mulVecCLM (J m)) p := by
    intro m
    induction m with
    | zero =>
      intro _
      have hpf : prefixEval 0 = fun _ ↦ evalExplicit Φ p := by ext q j; simp [prefixEval]
      have hJ : J 0 = 0 := by ext j c; simp [J]
      rw [hpf, hJ, mulVecCLM_zero]
      exact hasFDerivAt_const (evalExplicit Φ p) p
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      let i₀ : Fin N := ⟨m, hm⟩
      have hpref_p : prefixEval m p = evalExplicit Φ p := by ext j; simp [prefixEval]
      have heval_i₀ : (fun q ↦ evalExplicit Φ q i₀) = fun q ↦ Φ i₀ (prefixEval m q) q := by
        funext q; rw [evalExplicit_apply hΦ]
        refine hΦ i₀ (evalExplicit Φ q) (prefixEval m q) q fun j hji ↦ ?_
        have hlt : j.val < m := hji
        simp [prefixEval, hlt]
      have hFi₀ := hasFDerivAt_pi_iff.mp hderiv i₀
      rw [← hpref_p] at hFi₀
      have hpair : HasFDerivAt (fun q ↦ (prefixEval m q, q))
          ((mulVecCLM (J m)).prod (ContinuousLinearMap.id ℝ (Fin k → ℝ))) p :=
        ih'.prodMk (hasFDerivAt_id p)
      have hcomp_i₀ := hFi₀.comp (f := fun q ↦ (prefixEval m q, q)) p hpair
      change HasFDerivAt (fun q ↦ Φ i₀ (prefixEval m q) q)
        (((proj i₀).comp DΦ).comp
          ((mulVecCLM (J m)).prod (ContinuousLinearMap.id ℝ (Fin k → ℝ)))) p at hcomp_i₀
      rw [← heval_i₀] at hcomp_i₀
      have hrow_eq :
          ((proj i₀).comp DΦ).comp
            ((mulVecCLM (J m)).prod (ContinuousLinearMap.id ℝ (Fin k → ℝ))) =
          (proj i₀).comp (mulVecCLM (J (m + 1))) := by
        refine ContinuousLinearMap.ext fun w ↦ ?_
        have hLJ : (Ltilde * J m + MT) i₀ = B i₀ := by
          ext c
          have hsum : (Ltilde * J m) i₀ c = (Ltilde * B) i₀ c := by
            simp only [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hjm : j.val < m
            · simp [J, hjm]
            · have hzero : Ltilde i₀ j = 0 := Matrix.isStrictlyUpperTriangular_iff.mp hL hjm
              simp [hzero]
          change (Ltilde * J m) i₀ c + MT i₀ c = B i₀ c
          rw [hsum]; exact congrFun (congrFun hB i₀) c
        have hJsucc : J (m + 1) i₀ = B i₀ := by ext c; simp [J, i₀]
        change (Ltilde *ᵥ (J m *ᵥ w) + MT *ᵥ w) i₀ = (J (m + 1) *ᵥ w) i₀
        calc (Ltilde *ᵥ (J m *ᵥ w) + MT *ᵥ w) i₀
            = (Ltilde * J m + MT) i₀ ⬝ᵥ w := by
              rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]; rfl
          _ = J (m + 1) i₀ ⬝ᵥ w := by rw [hLJ, hJsucc]
      rw [hasFDerivAt_pi_iff]
      intro j
      by_cases hlt : j.val < m
      · have hfun : (fun q ↦ prefixEval (m + 1) q j) = fun q ↦ prefixEval m q j := by
          funext q; simp [prefixEval, hlt, Nat.lt_succ_of_lt hlt]
        have hclm : (proj j).comp (mulVecCLM (J (m + 1))) = (proj j).comp (mulVecCLM (J m)) := by
          refine ContinuousLinearMap.ext fun w ↦ ?_
          have hrow : J (m + 1) j = J m j := by ext c; simp [J, hlt, Nat.lt_succ_of_lt hlt]
          simp [proj, Matrix.mulVec, hrow]
        change HasFDerivAt (fun q ↦ prefixEval (m + 1) q j)
          ((proj j).comp (mulVecCLM (J (m + 1)))) p
        rw [hfun, hclm]
        exact hasFDerivAt_pi_iff.mp ih' j
      · by_cases heq : j.val = m
        · have hj : j = i₀ := Fin.ext heq
          subst hj
          have hfun : (fun q ↦ prefixEval (m + 1) q i₀) = fun q ↦ evalExplicit Φ q i₀ := by
            funext q; simp [prefixEval, i₀]
          change HasFDerivAt (fun q ↦ prefixEval (m + 1) q i₀)
            ((proj i₀).comp (mulVecCLM (J (m + 1)))) p
          rw [hfun, ← hrow_eq]
          exact hcomp_i₀
        · have hnot : ¬ (j.val < m + 1) := by omega
          have hfun : (fun q ↦ prefixEval (m + 1) q j) = fun _ ↦ evalExplicit Φ p j := by
            funext q; simp [prefixEval, hnot]
          have hclm : (proj j).comp (mulVecCLM (J (m + 1))) = 0 := by
            refine ContinuousLinearMap.ext fun w ↦ ?_
            have hrow : J (m + 1) j = 0 := by ext c; simp [J, hnot]
            simp [proj, Matrix.mulVec, hrow]
          change HasFDerivAt (fun q ↦ prefixEval (m + 1) q j)
            ((proj j).comp (mulVecCLM (J (m + 1)))) p
          rw [hfun, hclm]
          exact hasFDerivAt_const (evalExplicit Φ p j) p
  have hpfN : prefixEval N = evalExplicit Φ := by ext q j; simp [prefixEval, j.isLt]
  have hJN : J N = B := by ext j c; simp [J, j.isLt]
  simpa [hpfN, hJN, B] using hind N le_rfl

/-- Adjoint equation `f_xᵀ *ᵥ λ = g_x` solved by back substitution `λ = backSubst Ltildeᵀ g_x`. -/
theorem adjoint_eq_backSubst {Ltilde : Matrix (Fin N) (Fin N) ℝ}
    (hL : Ltildeᵀ.IsStrictlyUpperTriangular) (g_x : Fin N → ℝ) :
    (1 - Ltilde)ᵀ *ᵥ backSubst Ltildeᵀ g_x = g_x := by
  have hsub : (1 - Ltilde)ᵀ = 1 - Ltildeᵀ := by simp
  rw [hsub]
  exact one_sub_mulVec_backSubst hL g_x

/-- Equivalence between `MTᵀ *ᵥ backSubst Ltildeᵀ g_x`, `MTᵀ *ᵥ ((1 - Ltildeᵀ)⁻¹ *ᵥ g_x)`, and
`g_x ᵥ* ((1 - Ltilde)⁻¹ * MT)`. -/
theorem adjoint_vec_eq {Ltilde : Matrix (Fin N) (Fin N) ℝ}
    (hL : Ltildeᵀ.IsStrictlyUpperTriangular) (MT : Matrix (Fin N) (Fin k) ℝ) (g_x : Fin N → ℝ) :
    MTᵀ *ᵥ backSubst Ltildeᵀ g_x = MTᵀ *ᵥ ((1 - Ltildeᵀ)⁻¹ *ᵥ g_x) ∧
      MTᵀ *ᵥ ((1 - Ltildeᵀ)⁻¹ *ᵥ g_x) = g_x ᵥ* ((1 - Ltilde)⁻¹ * MT) :=
  ⟨by rw [backSubst_eq_inv_mulVec hL g_x], forward_eq_backward_pathWeights_matrix Ltilde MT g_x⟩

/-- Adjoint Method Theorem: if `g` has derivative `dotProductCLM g_x` at
`evalExplicit Φ p`, then `q ↦ g (evalExplicit Φ q)` has derivative
`dotProductCLM (MTᵀ *ᵥ backSubst Ltildeᵀ g_x)` at `p`. -/
theorem hasFDerivAt_comp_evalExplicit_adjoint
    {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    {p : Fin k → ℝ}
    {Ltilde : Matrix (Fin N) (Fin N) ℝ} {MT : Matrix (Fin N) (Fin k) ℝ}
    (hderiv : HasFDerivAt
      (fun xp : (Fin N → ℝ) × (Fin k → ℝ) ↦ fun i ↦ Φ i xp.1 xp.2)
      ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)))
      (evalExplicit Φ p, p))
    {g : (Fin N → ℝ) → ℝ} {g_x : Fin N → ℝ}
    (hg : HasFDerivAt g (dotProductCLM g_x) (evalExplicit Φ p)) :
    HasFDerivAt (fun q ↦ g (evalExplicit Φ q))
      (dotProductCLM (MTᵀ *ᵥ backSubst Ltildeᵀ g_x)) p := by
  have hL := transpose_isStrictlyUpperTriangular_of_isCausal hΦ hderiv
  have hcomp := hg.comp p (hasFDerivAt_evalExplicit hΦ hderiv)
  rwa [dotProductCLM_comp_mulVecCLM, ← forward_eq_backward_pathWeights hL MT g_x] at hcomp

/-- Euclidean `HasGradientAt` form of the Adjoint Method Theorem on `EuclideanSpace ℝ (Fin k)`. -/
theorem hasGradientAt_comp_evalExplicit_adjoint
    {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    {p : Fin k → ℝ}
    {Ltilde : Matrix (Fin N) (Fin N) ℝ} {MT : Matrix (Fin N) (Fin k) ℝ}
    (hderiv : HasFDerivAt
      (fun xp : (Fin N → ℝ) × (Fin k → ℝ) ↦ fun i ↦ Φ i xp.1 xp.2)
      ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)))
      (evalExplicit Φ p, p))
    {g : (Fin N → ℝ) → ℝ} {g_x : Fin N → ℝ}
    (hg : HasFDerivAt g (dotProductCLM g_x) (evalExplicit Φ p)) :
    HasGradientAt (fun q : EuclideanSpace ℝ (Fin k) ↦ g (evalExplicit Φ q.ofLp))
      (WithLp.toLp 2 (MTᵀ *ᵥ backSubst Ltildeᵀ g_x)) (WithLp.toLp 2 p) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let ofLpCLM : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap.toContinuousLinearMap
  have hfd := (hasFDerivAt_comp_evalExplicit_adjoint hΦ hderiv hg).comp
    (WithLp.toLp 2 p) ofLpCLM.hasFDerivAt
  have hdual :
      (dotProductCLM (MTᵀ *ᵥ backSubst Ltildeᵀ g_x)).comp ofLpCLM =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
          (WithLp.toLp 2 (MTᵀ *ᵥ backSubst Ltildeᵀ g_x)) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, dotProductCLM_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (MTᵀ *ᵥ backSubst Ltildeᵀ g_x) i * w.ofLp i =
      w.ofLp i * (MTᵀ *ᵥ backSubst Ltildeᵀ g_x) i
    ring
  rwa [hdual] at hfd

/-- Coordinate specialization of the adjoint theorem: the derivative of `q ↦ evalExplicit Φ q i`
is column `i` of `MTᵀ * (1 - Ltildeᵀ)⁻¹`. -/
theorem hasFDerivAt_evalExplicit_coord
    {Φ : Fin N → (Fin N → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    {p : Fin k → ℝ}
    {Ltilde : Matrix (Fin N) (Fin N) ℝ} {MT : Matrix (Fin N) (Fin k) ℝ}
    (hderiv : HasFDerivAt
      (fun xp : (Fin N → ℝ) × (Fin k → ℝ) ↦ fun i ↦ Φ i xp.1 xp.2)
      ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin k → ℝ)) +
        (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin k → ℝ)))
      (evalExplicit Φ p, p))
    (i : Fin N) :
    HasFDerivAt (fun q ↦ evalExplicit Φ q i)
      (dotProductCLM (MTᵀ *ᵥ ((1 - Ltildeᵀ)⁻¹ *ᵥ Pi.single i 1))) p := by
  have hL := transpose_isStrictlyUpperTriangular_of_isCausal hΦ hderiv
  have hproj : HasFDerivAt (fun x : Fin N → ℝ ↦ x i)
      (dotProductCLM (Pi.single i 1)) (evalExplicit Φ p) := by
    rw [← proj_eq_dotProductCLM_single]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
  have hadj := hasFDerivAt_comp_evalExplicit_adjoint hΦ hderiv hproj
  rwa [(adjoint_vec_eq hL MT (Pi.single i 1)).1] at hadj

/-- Column identity: `MTᵀ *ᵥ ((1 - Ltildeᵀ)⁻¹ *ᵥ Pi.single i 1)` equals column `i` of
`MTᵀ * (1 - Ltildeᵀ)⁻¹`. -/
theorem mulVec_one_sub_transpose_inv_single_eq_col
    (Ltilde : Matrix (Fin N) (Fin N) ℝ) (MT : Matrix (Fin N) (Fin k) ℝ) (i : Fin N) :
    MTᵀ *ᵥ ((1 - Ltildeᵀ)⁻¹ *ᵥ Pi.single i 1) = fun j ↦ (MTᵀ * (1 - Ltildeᵀ)⁻¹) j i := by
  rw [Matrix.mulVec_mulVec]
  ext j
  simp [Matrix.mulVec_single]

/-- Final-output specialization of the adjoint method: the derivative of the final scalar
output `evalExplicit Φ q (Fin.last N)` equals the last column of `MTᵀ * (1 - Ltildeᵀ)⁻¹`. -/
theorem hasFDerivAt_evalExplicit_last_eq_lastCol
    {Φ : Fin (N + 1) → (Fin (N + 1) → ℝ) → (Fin k → ℝ) → ℝ} (hΦ : IsCausal Φ)
    {p : Fin k → ℝ}
    {Ltilde : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {MT : Matrix (Fin (N + 1)) (Fin k) ℝ}
    (hderiv : HasFDerivAt
      (fun xp : (Fin (N + 1) → ℝ) × (Fin k → ℝ) ↦ fun i ↦ Φ i xp.1 xp.2)
      ((mulVecCLM Ltilde).comp (ContinuousLinearMap.fst ℝ (Fin (N + 1) → ℝ) (Fin k → ℝ)) +
        (mulVecCLM MT).comp (ContinuousLinearMap.snd ℝ (Fin (N + 1) → ℝ) (Fin k → ℝ)))
      (evalExplicit Φ p, p)) :
    HasFDerivAt (fun q ↦ evalExplicit Φ q (Fin.last N))
      (dotProductCLM (MTᵀ *ᵥ ((1 - Ltildeᵀ)⁻¹ *ᵥ Pi.single (Fin.last N) 1))) p :=
  hasFDerivAt_evalExplicit_coord hΦ hderiv (Fin.last N)

end AdjointMethodTheorems

/-! ### 4. Concrete Example: Figure `figcomp` and Algorithms `gen1`–`gen3` -/

section FigcompExample

/-- Underlying 5-node dependency digraph for `r = exp(-(x * y)^2)` (`0→2, 1→2, 2→3, 3→4`). -/
def figcompDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

/-- Definitional unfolding of `figcompDigraph`. -/
theorem figcompDigraph_def :
    figcompDigraph =
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)⟩ := by
  rfl

/-- Adjacency characterization for `figcompDigraph`. -/
@[simp]
theorem figcompDigraph_adj (u v : Fin 5) :
    figcompDigraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by rfl

/-- `figcompDigraph` is acyclic. -/
theorem figcompDigraph_isAcyclic : figcompDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨Equiv.refl (Fin 5), fun u v h ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp at h <;> decide

/-- The source nodes of `figcompDigraph` are precisely `0` (`"x"`) and `1` (`"y"`). -/
@[simp]
theorem figcompDigraph_isSource_iff (v : Fin 5) :
    figcompDigraph.IsSource v ↔ v = 0 ∨ v = 1 := by
  rw [Digraph.isSource_iff]
  fin_cases v
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ u h ↦ by fin_cases u <;> simp at h⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ u h ↦ by fin_cases u <;> simp at h⟩
  · exact ⟨fun h ↦ (h 0 (by simp)).elim, fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ (h 2 (by simp)).elim, fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ (h 3 (by simp)).elim, fun h ↦ by simp at h⟩

/-- Five-node computational graph for `r = exp(-(x * y)^2)` (`0="x"`, ..., `4="r"`). -/
noncomputable def figcompGraph : ComputationalGraph (Fin 5) String where
  graph := figcompDigraph
  acyclic := figcompDigraph_isAcyclic
  label := !["x", "y", "p", "q", "r"]
  formula v _ x :=
    match v.val with
    | 2 => x 0 * x 1
    | 3 => (x 2) ^ 2
    | 4 => Real.exp (-(x 3))
    | _ => 0
  local_dep := by
    intro v hv x y h
    fin_cases v
    · exact (hv (by simp)).elim
    · exact (hv (by simp)).elim
    · change x 0 * x 1 = y 0 * y 1; rw [h 0 (by simp), h 1 (by simp)]
    · change (x 2) ^ 2 = (y 2) ^ 2; rw [h 2 (by simp)]
    · change Real.exp (-(x 3)) = Real.exp (-(y 3)); rw [h 3 (by simp)]

/-- The underlying digraph of `figcompGraph` is `figcompDigraph`. -/
@[simp]
theorem figcompGraph_graph : figcompGraph.graph = figcompDigraph := by rfl

/-- The node labels of `figcompGraph` are `!["x", "y", "p", "q", "r"]`. -/
@[simp]
theorem figcompGraph_label : figcompGraph.label = !["x", "y", "p", "q", "r"] := by rfl

/-- Source input assignment `(x, y)` for `figcompGraph`. -/
def figcompInputs (x y : ℝ) : {v : Fin 5 // figcompGraph.graph.IsSource v} → ℝ :=
  fun v ↦ if v.1 = 0 then x else y

/-- Definitional unfolding of `figcompInputs`. -/
theorem figcompInputs_def (x y : ℝ) :
    figcompInputs x y = fun v ↦ if v.1 = 0 then x else y := by rfl

/-- Evaluation of `figcompInputs`. -/
@[simp]
theorem figcompInputs_apply (x y : ℝ) (v : {v : Fin 5 // figcompGraph.graph.IsSource v}) :
    figcompInputs x y v = if v.1 = 0 then x else y := by rfl

/-- Evaluating `figcompGraph` on `(x, y)` produces `![x, y, x * y, (x * y)^2, exp(-(x * y)^2)]`.
-/
theorem figcompGraph_eval_eq (x y : ℝ) :
    figcompGraph.eval (figcompInputs x y) =
      ![x, y, x * y, (x * y) ^ 2, Real.exp (-((x * y) ^ 2))] := by
  symm
  refine figcompGraph.eval_unique (figcompInputs x y) ?_ ?_
  · intro v hv; fin_cases v <;> simp at hv ⊢
  · intro v hv; fin_cases v <;> simp [figcompGraph] at hv ⊢

/-- Output node `r` (`4 : Fin 5`) of `figcompGraph` evaluates to `Real.exp (-((x * y) ^ 2))`. -/
theorem figcompGraph_eval_output (x y : ℝ) :
    figcompGraph.eval (figcompInputs x y) 4 = Real.exp (-((x * y) ^ 2)) := by
  rw [figcompGraph_eval_eq]; rfl

/-- Explicit causal step maps for `p = x * y`, `q = p ^ 2`, `r = exp (-q)`. -/
noncomputable def figcompPhi (i : Fin 3) (x : Fin 3 → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  match i.val with
  | 0 => p 0 * p 1
  | 1 => (x 0) ^ 2
  | _ => Real.exp (-(x 1))

/-- Definitional unfolding of `figcompPhi`. -/
theorem figcompPhi_def (i : Fin 3) (x : Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    figcompPhi i x p =
      match i.val with
      | 0 => p 0 * p 1
      | 1 => (x 0) ^ 2
      | _ => Real.exp (-(x 1)) := by rfl

/-- Evaluation of `figcompPhi` at coordinate `0`. -/
@[simp]
theorem figcompPhi_zero (x : Fin 3 → ℝ) (p : Fin 2 → ℝ) : figcompPhi 0 x p = p 0 * p 1 := by rfl

/-- Evaluation of `figcompPhi` at coordinate `1`. -/
@[simp]
theorem figcompPhi_one (x : Fin 3 → ℝ) (p : Fin 2 → ℝ) : figcompPhi 1 x p = (x 0) ^ 2 := by rfl

/-- Evaluation of `figcompPhi` at coordinate `2`. -/
@[simp]
theorem figcompPhi_two (x : Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    figcompPhi 2 x p = Real.exp (-(x 1)) := by rfl

/-- `figcompPhi` is causal. -/
theorem isCausal_figcompPhi : IsCausal figcompPhi := by
  intro i x y p h
  fin_cases i
  · rfl
  · simp [h 0 (by decide)]
  · simp [h 1 (by decide)]

/-- `evalExplicit figcompPhi ![x, y]` computes `![x * y, (x * y)^2, exp(-(x * y)^2)]`. -/
theorem evalExplicit_figcompPhi (x y : ℝ) :
    evalExplicit figcompPhi ![x, y] = ![x * y, (x * y) ^ 2, Real.exp (-((x * y) ^ 2))] := by
  symm
  refine evalExplicit_unique isCausal_figcompPhi ?_
  ext i; fin_cases i <;> simp

/-- State Jacobian `Ltilde` of `figcompPhi` at input `(x, y)`. -/
noncomputable def figcompLtilde (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 2 * (x * y), 0, 0; 0, -Real.exp (-((x * y) ^ 2)), 0]

/-- Definitional unfolding of `figcompLtilde`. -/
theorem figcompLtilde_def (x y : ℝ) :
    figcompLtilde x y =
      !![0, 0, 0; 2 * (x * y), 0, 0; 0, -Real.exp (-((x * y) ^ 2)), 0] := by rfl

/-- Parameter Jacobian `MT` of `figcompPhi` at input `(x, y)`. -/
def figcompMT (x y : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := !![y, x; 0, 0; 0, 0]

/-- Definitional unfolding of `figcompMT`. -/
theorem figcompMT_def (x y : ℝ) : figcompMT x y = !![y, x; 0, 0; 0, 0] := by rfl

/-- Fréchet differentiability of `figcompPhi` at `(evalExplicit figcompPhi ![x, y], ![x, y])`. -/
theorem hasFDerivAt_figcompPhi (x y : ℝ) :
    HasFDerivAt (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ fun i ↦ figcompPhi i xp.1 xp.2)
      ((mulVecCLM (figcompLtilde x y)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)) +
        (mulVecCLM (figcompMT x y)).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      (evalExplicit figcompPhi ![x, y], ![x, y]) := by
  let pt : (Fin 3 → ℝ) × (Fin 2 → ℝ) := (evalExplicit figcompPhi ![x, y], ![x, y])
  let proj3 : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.proj (R := ℝ)
  let DΦ :=
    (mulVecCLM (figcompLtilde x y)).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)) +
      (mulVecCLM (figcompMT x y)).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  let px (j : Fin 3) := (proj3 j).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  let pp (j : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  rw [hasFDerivAt_pi_iff]
  intro i; fin_cases i
  · have h0 : HasFDerivAt (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ xp.2 0) (pp 0) pt :=
      (pp 0).hasFDerivAt
    have h1 : HasFDerivAt (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ xp.2 1) (pp 1) pt :=
      (pp 1).hasFDerivAt
    have hmul := h0.mul h1
    have hclm : (![x, y] 0) • pp 1 + (![x, y] 1) • pp 0 = (proj3 0).comp DΦ := by
      refine ContinuousLinearMap.ext fun ⟨dx, dp⟩ ↦ ?_
      simp [proj3, DΦ, pp, figcompLtilde_def, figcompMT_def, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_three]
      ring
    change HasFDerivAt (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ xp.2 0 * xp.2 1) _ pt at hmul
    rwa [hclm] at hmul
  · have h0 : HasFDerivAt (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ xp.1 0) (px 0) pt :=
      (px 0).hasFDerivAt
    have hsq := h0.mul h0
    have hfun : (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ xp.1 0 * xp.1 0) =
        fun xp ↦ (xp.1 0) ^ 2 := by ext xp; ring
    have hclm : (evalExplicit figcompPhi ![x, y] 0) • px 0 +
          (evalExplicit figcompPhi ![x, y] 0) • px 0 = (proj3 1).comp DΦ := by
      refine ContinuousLinearMap.ext fun ⟨dx, dp⟩ ↦ ?_
      simp [proj3, DΦ, px, evalExplicit_figcompPhi, figcompLtilde_def, figcompMT_def, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    change HasFDerivAt (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ xp.1 0 * xp.1 0) _ pt at hsq
    rwa [hfun, hclm] at hsq
  · have h1 : HasFDerivAt (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ -(xp.1 1)) (-px 1) pt :=
      (px 1).hasFDerivAt.neg
    have hexp := (Real.hasDerivAt_exp (-(evalExplicit figcompPhi ![x, y] 1))).comp_hasFDerivAt
      pt h1
    have hclm :
        Real.exp (-(evalExplicit figcompPhi ![x, y] 1)) • (-px 1) = (proj3 2).comp DΦ := by
      refine ContinuousLinearMap.ext fun ⟨dx, dp⟩ ↦ ?_
      simp [proj3, DΦ, px, evalExplicit_figcompPhi, figcompLtilde_def, figcompMT_def, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three]
    change HasFDerivAt (fun xp : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ Real.exp (-(xp.1 1))) _ pt at hexp
    rwa [hclm] at hexp

/-- The adjoint gradient vector for `figcompPhi` matches the 5-node DAG path weights of
`hw_pathWeights_eq` (with `a = y`, `b = x`, `c = 2 * (x * y)`, `d = -exp(-(x * y)^2)`). -/
theorem figcomp_adjoint_eq_hw_pathWeights (x y : ℝ) :
    (figcompMT x y)ᵀ *ᵥ ((1 - (figcompLtilde x y)ᵀ)⁻¹ *ᵥ Pi.single (Fin.last 2) 1) =
      (hwSources (R := ℝ))ᵀ *ᵥ
        ((1 - hwEdgeMatrix y x (2 * (x * y)) (-Real.exp (-((x * y) ^ 2))))⁻¹ *ᵥ hwSink) := by
  have hinv :
      (1 - (figcompLtilde x y)ᵀ)⁻¹ =
        !![1, 2 * (x * y), 2 * (x * y) * (-Real.exp (-((x * y) ^ 2)));
           0, 1, -Real.exp (-((x * y) ^ 2));
           0, 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [figcompLtilde_def, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hinv, hw_pathWeights_eq]
  ext i
  fin_cases i <;>
    simp [figcompMT_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Total Fréchet derivative of `r(x, y) = exp(-(x * y)^2)` via
`hasFDerivAt_evalExplicit_last_eq_lastCol`. -/
theorem hasFDerivAt_figcomp_output (x y : ℝ) :
    HasFDerivAt (fun q : Fin 2 → ℝ ↦ evalExplicit figcompPhi q (Fin.last 2))
      (dotProductCLM
        ![y * (2 * (x * y)) * (-Real.exp (-((x * y) ^ 2))),
          x * (2 * (x * y)) * (-Real.exp (-((x * y) ^ 2)))])
      ![x, y] := by
  have h := hasFDerivAt_evalExplicit_last_eq_lastCol isCausal_figcompPhi
    (hasFDerivAt_figcompPhi x y)
  rwa [figcomp_adjoint_eq_hw_pathWeights, hw_pathWeights_eq] at h

/-- Exact partial derivative `∂r/∂x = y * (2 * (x * y)) * (-exp(-(x * y)^2))`. -/
theorem hasDerivAt_figcomp_output_fst (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evalExplicit figcompPhi ![t, y] (Fin.last 2))
      (y * (2 * (x * y)) * (-Real.exp (-((x * y) ^ 2)))) x := by
  have heq : (fun t : ℝ ↦ (![t, y] : Fin 2 → ℝ)) = fun t ↦ ![0, y] + t • ![1, 0] := by
    ext t i; fin_cases i <;> simp
  have hcurve : HasDerivAt (fun t : ℝ ↦ (![t, y] : Fin 2 → ℝ)) ![1, 0] x := by
    rw [heq]; simpa using ((hasDerivAt_id x).smul_const (![1, 0] : Fin 2 → ℝ)).const_add ![0, y]
  have hcomp := (hasFDerivAt_figcomp_output x y).comp_hasDerivAt x hcurve
  simpa [Function.comp_def, dotProduct, Fin.sum_univ_two] using hcomp

/-- Exact partial derivative `∂r/∂y = x * (2 * (x * y)) * (-exp(-(x * y)^2))`. -/
theorem hasDerivAt_figcomp_output_snd (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ evalExplicit figcompPhi ![x, t] (Fin.last 2))
      (x * (2 * (x * y)) * (-Real.exp (-((x * y) ^ 2)))) y := by
  have heq : (fun t : ℝ ↦ (![x, t] : Fin 2 → ℝ)) = fun t ↦ ![x, 0] + t • ![0, 1] := by
    ext t i; fin_cases i <;> simp
  have hcurve : HasDerivAt (fun t : ℝ ↦ (![x, t] : Fin 2 → ℝ)) ![0, 1] y := by
    rw [heq]; simpa using ((hasDerivAt_id y).smul_const (![0, 1] : Fin 2 → ℝ)).const_add ![x, 0]
  have hcomp := (hasFDerivAt_figcomp_output x y).comp_hasDerivAt y hcurve
  simpa [Function.comp_def, dotProduct, Fin.sum_univ_two] using hcomp

/-- For the `figcomp` program (`r = exp(-(x * y)^2)`), the gradient at `![x, y]` equals the
last column of `Mᵀ * (1 - Ltildeᵀ)⁻¹` (Equation `likeadjoint2`), with components
`y * (2 * (x * y)) * (-exp(-(x * y)^2))` and `x * (2 * (x * y)) * (-exp(-(x * y)^2))`. -/
theorem figcomp_grad_eq_lastCol (x y : ℝ) :
    HasFDerivAt (fun q : Fin 2 → ℝ ↦ evalExplicit figcompPhi q (Fin.last 2))
      (dotProductCLM
        (fun j ↦ ((figcompMT x y)ᵀ * (1 - (figcompLtilde x y)ᵀ)⁻¹) j (Fin.last 2)))
      ![x, y] ∧
    ((figcompMT x y)ᵀ * (1 - (figcompLtilde x y)ᵀ)⁻¹) 0 (Fin.last 2) =
      y * (2 * (x * y)) * (-Real.exp (-((x * y) ^ 2))) ∧
    ((figcompMT x y)ᵀ * (1 - (figcompLtilde x y)ᵀ)⁻¹) 1 (Fin.last 2) =
      x * (2 * (x * y)) * (-Real.exp (-((x * y) ^ 2))) := by
  have hcol :=
    mulVec_one_sub_transpose_inv_single_eq_col (figcompLtilde x y) (figcompMT x y) (Fin.last 2)
  have hderiv :=
    hasFDerivAt_evalExplicit_last_eq_lastCol isCausal_figcompPhi (hasFDerivAt_figcompPhi x y)
  rw [hcol] at hderiv
  have hvec :
      (fun j ↦ ((figcompMT x y)ᵀ * (1 - (figcompLtilde x y)ᵀ)⁻¹) j (Fin.last 2)) =
        ![y * (2 * (x * y)) * (-Real.exp (-((x * y) ^ 2))),
          x * (2 * (x * y)) * (-Real.exp (-((x * y) ^ 2)))] := by
    rw [← hcol, figcomp_adjoint_eq_hw_pathWeights, hw_pathWeights_eq]
  exact ⟨hderiv, congrFun hvec 0, congrFun hvec 1⟩

/-- Counterexample for the Section 3.3.1 `figcomp` display that prints `\tilde{L}` as strictly
upper triangular (`L_printed = (figcompLtilde 1 1)ᵀ`): at `(1, 1)`, the true partial derivative
`∂r/∂x` and the repaired formula with strictly lower-triangular `figcompLtilde` both equal
`-2 * exp(-1)`, whereas substituting `L_printed` for `\tilde{L}` in `Mᵀ (I - L̃ᵀ)⁻¹` gives
`0 ≠ -2 * exp(-1)`. -/
theorem erratum_figcomp_tildeL_transpose_counterexample :
    let L_printed : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, 2 * (1 * 1), 0; 0, 0, -Real.exp (-((1 * 1) ^ 2)); 0, 0, 0]
    L_printed = (figcompLtilde 1 1)ᵀ ∧
      deriv (fun t : ℝ ↦ evalExplicit figcompPhi ![t, 1] (Fin.last 2)) 1 = -2 * Real.exp (-1) ∧
      ((figcompMT 1 1)ᵀ *ᵥ ((1 - (figcompLtilde 1 1)ᵀ)⁻¹ *ᵥ ![0, 0, 1])) 0 = -2 * Real.exp (-1) ∧
      ((figcompMT 1 1)ᵀ *ᵥ ((1 - L_printedᵀ)⁻¹ *ᵥ ![0, 0, 1])) 0 = 0 ∧
      ((figcompMT 1 1)ᵀ *ᵥ ((1 - L_printedᵀ)⁻¹ *ᵥ ![0, 0, 1])) 0 ≠
        deriv (fun t : ℝ ↦ evalExplicit figcompPhi ![t, 1] (Fin.last 2)) 1 := by
  intro L_printed
  have hL_eq : L_printed = (figcompLtilde 1 1)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L_printed, figcompLtilde_def]
  have hsingle : (![0, 0, 1] : Fin 3 → ℝ) = Pi.single (Fin.last 2) 1 := by
    ext i; fin_cases i <;> simp [Fin.last]
  have htrue : deriv (fun t : ℝ ↦ evalExplicit figcompPhi ![t, 1] (Fin.last 2)) 1 =
      -2 * Real.exp (-1) := by
    rw [(hasDerivAt_figcomp_output_fst 1 1).deriv]
    simp
  have hrep : ((figcompMT 1 1)ᵀ *ᵥ ((1 - (figcompLtilde 1 1)ᵀ)⁻¹ *ᵥ ![0, 0, 1])) 0 =
      -2 * Real.exp (-1) := by
    rw [hsingle, figcomp_adjoint_eq_hw_pathWeights, hw_pathWeights_eq]
    simp
  have hL_sut : L_printedᵀᵀ.IsStrictlyUpperTriangular := by
    rw [Matrix.transpose_transpose, hL_eq]
    exact transpose_isStrictlyUpperTriangular_of_isCausal isCausal_figcompPhi
      (hasFDerivAt_figcompPhi 1 1)
  have hdet : IsUnit (1 - L_printedᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_of_transpose_isStrictlyUpperTriangular hL_sut)
  have hfix : (1 - L_printedᵀ) *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    ext i
    fin_cases i <;>
      simp [L_printed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hinv_vec : (1 - L_printedᵀ)⁻¹ *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    calc (1 - L_printedᵀ)⁻¹ *ᵥ ![0, 0, 1]
        = (1 - L_printedᵀ)⁻¹ *ᵥ ((1 - L_printedᵀ) *ᵥ ![0, 0, 1]) := by rw [hfix]
      _ = ((1 - L_printedᵀ)⁻¹ * (1 - L_printedᵀ)) *ᵥ ![0, 0, 1] := by rw [Matrix.mulVec_mulVec]
      _ = ![0, 0, 1] := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hwrong : ((figcompMT 1 1)ᵀ *ᵥ ((1 - L_printedᵀ)⁻¹ *ᵥ ![0, 0, 1])) 0 = 0 := by
    rw [hinv_vec]
    simp [figcompMT_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hne : ((figcompMT 1 1)ᵀ *ᵥ ((1 - L_printedᵀ)⁻¹ *ᵥ ![0, 0, 1])) 0 ≠
      deriv (fun t : ℝ ↦ evalExplicit figcompPhi ![t, 1] (Fin.last 2)) 1 := by
    rw [hwrong, htrue]
    exact (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (Real.exp_pos (-1)).ne').symm
  exact ⟨hL_eq, htrue, hrep, hwrong, hne⟩

end FigcompExample

end Papers.arxiv_2303_15449
