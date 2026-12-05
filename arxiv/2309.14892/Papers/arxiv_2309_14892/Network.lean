module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Combinatorial Characterization for Global Identifiability of Separable Networks with Partial
   Excitation and Measurement", arXiv:2309.14892 (v1), https://arxiv.org/abs/2309.14892v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Geometry.Complex.Analytic.AnalyticSet
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Normed

/-!
# Dynamical Networks, Resolvent Analyticity, Genericity, and Identifiability

This module formalizes the dynamical network setup, stability and closed-loop resolvent theory,
complex-analytic genericity on the stable parameter domain, the global, local, and decoupled
identifiability definitions, the algebraic rank characterization via the sensitivity matrix,
local identifiability sufficiency, and the decoupled network construction under standard Lean
axioms.

## Main declarations

* `DynamicalNetwork`: directed dynamical network on a finite vertex type `V` with disjoint known
  and unknown edges, excited nodes, and measured nodes.
* `DynamicalNetwork.excitationMatrix`, `DynamicalNetwork.measurementMatrix`,
  `DynamicalNetwork.unknownSelectionMatrix`: binary selection matrices `B`, `C`, and `I_{G^∘}`
  with full-rank and orthonormality identities.
* `IsStableMatrix`, `closedLoopMatrix`, `DynamicalNetwork.globalTransferMatrix`: Schur stability
  (`‖μ‖ < 1` for `μ ∈ spectrum ℂ G`), closed-loop transfer matrix `T(G) = (I - G)⁻¹`, block
  upper-triangular formulas, LTI input-output relation, and holomorphicity on the unit-resolvent
  locus.
* `DynamicalNetwork.stableParamSet`, `DynamicalNetwork.HoldsForAlmostAll`: open connected
  star-convex stable parameter domain and the analytic/polynomial genericity dichotomy.
* `DynamicalNetwork.IsGloballyIdentifiableAt`, `DynamicalNetwork.IsLocallyIdentifiableAt`,
  `DynamicalNetwork.sensitivityMatrix`, `DynamicalNetwork.rank_sensitivityMatrix_eq_iff`,
  `DynamicalNetwork.isLocallyIdentifiableAt_of_rank_eq`: identifiability definitions, sensitivity
  matrix `K(G)`, Fréchet derivative of the global transfer matrix, and full-rank sufficiency for
  local identifiability.

## Source correspondence

From `arXiv:2309.14892v1`:

* Section I (`1-intro.tex`), Subsection "Problem Statement" (`eq:networkModel`):
  `DynamicalNetwork`, `DynamicalNetwork.excitationMatrix`, `DynamicalNetwork.measurementMatrix`,
  `DynamicalNetwork.knownPart`, `DynamicalNetwork.unknownPart`,
  `DynamicalNetwork.lti_state_eq_iff`, `DynamicalNetwork.lti_output_eq_of_state`.
* Section I (`1-intro.tex`), Subsection "Framework" (Assumption 3, Genericity):
  `IsStableMatrix`, `DynamicalNetwork.stableParamSet`, `DynamicalNetwork.HoldsForAlmostAll`,
  `DynamicalNetwork.analytic_genericity_dichotomy`,
  `DynamicalNetwork.mvPolynomial_genericity_dichotomy`.
* Section II (`2-identif.tex`):
  - Global identifiability (`eq:def_global_identif`):
    `DynamicalNetwork.IsGloballyIdentifiableAt`,
    `DynamicalNetwork.IsGenericallyGloballyIdentifiable`.
  - Local identifiability (`eq:def_local_identif`):
    `DynamicalNetwork.IsLocallyIdentifiableAt`,
    `DynamicalNetwork.IsGenericallyLocallyIdentifiable`.
  - Sensitivity matrix (`eq:def_K`): `DynamicalNetwork.sensitivityMatrix`,
    `DynamicalNetwork.sensitivityMatrix_apply`, `DynamicalNetwork.sensitivityMatrix_mulVec`.
  - Rank equivalence and sufficiency for local identifiability (`eq:CTDeltaTB_Delta_net`):
    `DynamicalNetwork.rank_sensitivityMatrix_eq_iff`,
    `DynamicalNetwork.hasFDerivAt_globalTransfer_unknown`,
    `DynamicalNetwork.isLocallyIdentifiableAt_of_rank_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped Kronecker Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2309_14892

/-! ### 1. Dynamical Network Structure and Sparsity -/

/-- A directed dynamical network on a finite vertex type `V`, equipped with disjoint sets of
known edges `knownEdges` and unknown edges `unknownEdges`, a set of excited nodes `excitedNodes`,
and a set of measured nodes `measuredNodes`. Following the network matrix convention, a directed
edge `(j, i)` from node `j` to node `i` corresponds to matrix entry `G i j`. -/
@[ext]
structure DynamicalNetwork (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Directed edges `(j, i)` whose transfer weights are assumed known. -/
  knownEdges : Finset (V × V)
  /-- Directed edges `(j, i)` whose transfer weights are unknown and to be identified. -/
  unknownEdges : Finset (V × V)
  disjoint_edges : Disjoint knownEdges unknownEdges
  /-- Nodes receiving known excitation signals (`\mathcal{B}`). -/
  excitedNodes : Finset V
  /-- Nodes whose states are measured (`\mathcal{C}`). -/
  measuredNodes : Finset V

namespace DynamicalNetwork

section StructureAndSparsity

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- The set of all edges `knownEdges ∪ unknownEdges` of a dynamical network. -/
def allEdges : Finset (V × V) :=
  net.knownEdges ∪ net.unknownEdges

theorem allEdges_def : net.allEdges = net.knownEdges ∪ net.unknownEdges := rfl

@[simp, grind =]
theorem mem_allEdges_iff {e : V × V} :
    e ∈ net.allEdges ↔ e ∈ net.knownEdges ∨ e ∈ net.unknownEdges :=
  Finset.mem_union

/-- The total number of edges equals the sum of known and unknown edge counts. -/
theorem card_allEdges :
    net.allEdges.card = net.knownEdges.card + net.unknownEdges.card :=
  Finset.card_union_of_disjoint net.disjoint_edges

/-- The number `m_∘` of unknown transfer functions in the network. -/
def numUnknown : ℕ :=
  net.unknownEdges.card

theorem numUnknown_def : net.numUnknown = net.unknownEdges.card := rfl

/-- The number `n_B` of excited nodes in the network. -/
def numExcited : ℕ :=
  net.excitedNodes.card

theorem numExcited_def : net.numExcited = net.excitedNodes.card := rfl

/-- The number `n_C` of measured nodes in the network. -/
def numMeasured : ℕ :=
  net.measuredNodes.card

theorem numMeasured_def : net.numMeasured = net.measuredNodes.card := rfl

/-- The binary excitation selection matrix `B` of size `|V| × n_B`, with entry `(v, b) = 1` if
`v = b` and `0` otherwise. -/
def excitationMatrix : Matrix V net.excitedNodes ℂ :=
  Matrix.of fun v b ↦ if v = b.1 then 1 else 0

theorem excitationMatrix_def :
    net.excitationMatrix = Matrix.of fun v b ↦ if v = b.1 then 1 else 0 := rfl

@[simp, grind =]
theorem excitationMatrix_apply (v : V) (b : net.excitedNodes) :
    net.excitationMatrix v b = if v = b.1 then 1 else 0 := rfl

theorem excitationMatrix_apply_eq_zero_or_one (v : V) (b : net.excitedNodes) :
    net.excitationMatrix v b = 0 ∨ net.excitationMatrix v b = 1 := by
  by_cases h : v = b.1 <;> simp [h]

theorem excitationMatrix_col_sum (b : net.excitedNodes) :
    ∑ v : V, net.excitationMatrix v b = 1 := by
  simp [excitationMatrix_apply]

theorem excitationMatrix_col_unique (b : net.excitedNodes) :
    ∃! v : V, net.excitationMatrix v b = 1 := by
  refine ⟨b.1, by simp, fun v hv ↦ ?_⟩
  by_contra hne
  simp [hne] at hv

@[simp]
theorem excitationMatrix_transpose_mul :
    net.excitationMatrixᵀ * net.excitationMatrix = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, excitationMatrix_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hva : v = a.1
    · subst hva; simp [hne]
    · simp [hva]

theorem excitationMatrix_mulVec_injective :
    Function.Injective net.excitationMatrix.mulVecLin := by
  intro x y hxy
  have h1 : net.excitationMatrixᵀ *ᵥ (net.excitationMatrix *ᵥ x) =
      net.excitationMatrixᵀ *ᵥ (net.excitationMatrix *ᵥ y) := by
    simpa [Matrix.coe_mulVecLin] using congrArg (net.excitationMatrixᵀ *ᵥ ·) hxy
  simpa only [Matrix.mulVec_mulVec, excitationMatrix_transpose_mul, Matrix.one_mulVec] using h1

@[simp]
theorem rank_excitationMatrix : net.excitationMatrix.rank = net.numExcited := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj net.excitationMatrix_mulVec_injective,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, numExcited_def]

/-- The binary measurement selection matrix `C` of size `n_C × |V|`, with entry `(c, v) = 1` if
`v = c` and `0` otherwise. -/
def measurementMatrix : Matrix net.measuredNodes V ℂ :=
  Matrix.of fun c v ↦ if v = c.1 then 1 else 0

theorem measurementMatrix_def :
    net.measurementMatrix = Matrix.of fun c v ↦ if v = c.1 then 1 else 0 := rfl

@[simp, grind =]
theorem measurementMatrix_apply (c : net.measuredNodes) (v : V) :
    net.measurementMatrix c v = if v = c.1 then 1 else 0 := rfl

theorem measurementMatrix_apply_eq_zero_or_one (c : net.measuredNodes) (v : V) :
    net.measurementMatrix c v = 0 ∨ net.measurementMatrix c v = 1 := by
  by_cases h : v = c.1 <;> simp [h]

theorem measurementMatrix_row_sum (c : net.measuredNodes) :
    ∑ v : V, net.measurementMatrix c v = 1 := by
  simp [measurementMatrix_apply]

@[simp]
theorem measurementMatrix_mul_transpose :
    net.measurementMatrix * net.measurementMatrixᵀ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, measurementMatrix_apply, Matrix.one_apply]
  split_ifs with hab
  · subst hab; simp
  · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hva hvb
    · exact (hne (hva.symm.trans hvb)).elim
    · simp
    · simp
    · simp

theorem measurementMatrix_mulVec_surjective :
    Function.Surjective net.measurementMatrix.mulVecLin := by
  intro y
  refine ⟨net.measurementMatrixᵀ *ᵥ y, ?_⟩
  change net.measurementMatrix *ᵥ (net.measurementMatrixᵀ *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, measurementMatrix_mul_transpose, Matrix.one_mulVec]

@[simp]
theorem rank_measurementMatrix : net.measurementMatrix.rank = net.numMeasured := by
  rw [numMeasured_def, ← Fintype.card_coe net.measuredNodes,
    ← Matrix.mulVec_surjective_iff_rank_eq_card]
  exact net.measurementMatrix_mulVec_surjective

/-- The column-selection matrix `I_{G^∘}` of size `|V|² × m_∘` selecting the coordinates of
`Matrix.vec Δ` indexed by unknown edges `(j, i) ∈ unknownEdges`. -/
def unknownSelectionMatrix : Matrix (V × V) net.unknownEdges ℂ :=
  Matrix.of fun e α ↦ if e = α.1 then 1 else 0

theorem unknownSelectionMatrix_def :
    net.unknownSelectionMatrix = Matrix.of fun e α ↦ if e = α.1 then 1 else 0 := rfl

@[simp, grind =]
theorem unknownSelectionMatrix_apply (e : V × V) (α : net.unknownEdges) :
    net.unknownSelectionMatrix e α = if e = α.1 then 1 else 0 := rfl

@[simp]
theorem unknownSelectionMatrix_transpose_mul :
    net.unknownSelectionMatrixᵀ * net.unknownSelectionMatrix = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unknownSelectionMatrix_apply,
    Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hea : e = a.1
    · subst hea; simp [hne]
    · simp [hea]

/-- A network matrix `G` is supported on `net` if `G i j = 0` whenever `(j, i) ∉ net.allEdges`. -/
def IsSupported (G : Matrix V V ℂ) : Prop :=
  ∀ i j, (j, i) ∉ net.allEdges → G i j = 0

theorem isSupported_def (G : Matrix V V ℂ) :
    net.IsSupported G ↔ ∀ i j, (j, i) ∉ net.allEdges → G i j = 0 := Iff.rfl

/-- A matrix is supported on the known edges of `net`. -/
def IsKnownSupported (G : Matrix V V ℂ) : Prop :=
  ∀ i j, (j, i) ∉ net.knownEdges → G i j = 0

theorem isKnownSupported_def (G : Matrix V V ℂ) :
    net.IsKnownSupported G ↔ ∀ i j, (j, i) ∉ net.knownEdges → G i j = 0 := Iff.rfl

/-- A matrix is supported on the unknown edges of `net`. -/
def IsUnknownSupported (G : Matrix V V ℂ) : Prop :=
  ∀ i j, (j, i) ∉ net.unknownEdges → G i j = 0

theorem isUnknownSupported_def (G : Matrix V V ℂ) :
    net.IsUnknownSupported G ↔ ∀ i j, (j, i) ∉ net.unknownEdges → G i j = 0 := Iff.rfl

/-- Restrict a network matrix `G` to its known edges `G^•`. -/
def knownPart (G : Matrix V V ℂ) : Matrix V V ℂ :=
  Matrix.of fun i j ↦ if (j, i) ∈ net.knownEdges then G i j else 0

theorem knownPart_def (G : Matrix V V ℂ) :
    net.knownPart G = Matrix.of fun i j ↦ if (j, i) ∈ net.knownEdges then G i j else 0 := rfl

@[simp, grind =]
theorem knownPart_apply (G : Matrix V V ℂ) (i j : V) :
    net.knownPart G i j = if (j, i) ∈ net.knownEdges then G i j else 0 := rfl

/-- Restrict a network matrix `G` to its unknown edges `G^∘`. -/
def unknownPart (G : Matrix V V ℂ) : Matrix V V ℂ :=
  Matrix.of fun i j ↦ if (j, i) ∈ net.unknownEdges then G i j else 0

theorem unknownPart_def (G : Matrix V V ℂ) :
    net.unknownPart G = Matrix.of fun i j ↦ if (j, i) ∈ net.unknownEdges then G i j else 0 := rfl

@[simp, grind =]
theorem unknownPart_apply (G : Matrix V V ℂ) (i j : V) :
    net.unknownPart G i j = if (j, i) ∈ net.unknownEdges then G i j else 0 := rfl

@[simp]
theorem isKnownSupported_knownPart (G : Matrix V V ℂ) :
    net.IsKnownSupported (net.knownPart G) := fun i j h ↦ by simp [h]

@[simp]
theorem isUnknownSupported_unknownPart (G : Matrix V V ℂ) :
    net.IsUnknownSupported (net.unknownPart G) := fun i j h ↦ by simp [h]

theorem IsKnownSupported.isSupported {net : DynamicalNetwork V} {G : Matrix V V ℂ}
    (h : net.IsKnownSupported G) : net.IsSupported G :=
  fun i j hij ↦ h i j fun hk ↦ hij (Finset.mem_union_left _ hk)

theorem IsUnknownSupported.isSupported {net : DynamicalNetwork V} {G : Matrix V V ℂ}
    (h : net.IsUnknownSupported G) : net.IsSupported G :=
  fun i j hij ↦ h i j fun hu ↦ hij (Finset.mem_union_right _ hu)

theorem IsSupported.zero : net.IsSupported 0 := fun _ _ _ ↦ rfl

theorem IsSupported.add {net : DynamicalNetwork V} {A B : Matrix V V ℂ}
    (hA : net.IsSupported A) (hB : net.IsSupported B) :
    net.IsSupported (A + B) := fun i j h ↦ by simp [hA i j h, hB i j h]

theorem IsSupported.sub {net : DynamicalNetwork V} {A B : Matrix V V ℂ}
    (hA : net.IsSupported A) (hB : net.IsSupported B) :
    net.IsSupported (A - B) := fun i j h ↦ by simp [hA i j h, hB i j h]

theorem IsSupported.smul {net : DynamicalNetwork V} (c : ℂ) {A : Matrix V V ℂ}
    (hA : net.IsSupported A) :
    net.IsSupported (c • A) := fun i j h ↦ by simp [hA i j h]

theorem IsUnknownSupported.zero : net.IsUnknownSupported 0 := fun _ _ _ ↦ rfl

theorem IsUnknownSupported.add {net : DynamicalNetwork V} {A B : Matrix V V ℂ}
    (hA : net.IsUnknownSupported A) (hB : net.IsUnknownSupported B) :
    net.IsUnknownSupported (A + B) :=
  fun i j h ↦ by simp [hA i j h, hB i j h]

theorem IsUnknownSupported.sub {net : DynamicalNetwork V} {A B : Matrix V V ℂ}
    (hA : net.IsUnknownSupported A) (hB : net.IsUnknownSupported B) :
    net.IsUnknownSupported (A - B) :=
  fun i j h ↦ by simp [hA i j h, hB i j h]

theorem IsUnknownSupported.smul {net : DynamicalNetwork V} (c : ℂ) {A : Matrix V V ℂ}
    (hA : net.IsUnknownSupported A) :
    net.IsUnknownSupported (c • A) := fun i j h ↦ by simp [hA i j h]

@[simp]
theorem IsSupported.knownPart_add_unknownPart {net : DynamicalNetwork V} {G : Matrix V V ℂ}
    (hG : net.IsSupported G) :
    net.knownPart G + net.unknownPart G = G := by
  ext i j
  simp only [Matrix.add_apply, knownPart_apply, unknownPart_apply]
  by_cases hk : (j, i) ∈ net.knownEdges
  · have hu : (j, i) ∉ net.unknownEdges := Finset.disjoint_left.mp net.disjoint_edges hk
    simp [hk, hu]
  · by_cases hu : (j, i) ∈ net.unknownEdges
    · simp [hk, hu]
    · have hall : (j, i) ∉ net.allEdges := by simp [hk, hu]
      simp [hk, hu, (hG i j hall).symm]

theorem IsSupported.sub_eq_unknownPart_sub {net : DynamicalNetwork V} {G G' : Matrix V V ℂ}
    (hG : net.IsSupported G) (hG' : net.IsSupported G') (hk : net.knownPart G' = net.knownPart G) :
    G' - G = net.unknownPart G' - net.unknownPart G := by
  calc G' - G
      = (net.knownPart G' + net.unknownPart G') - (net.knownPart G + net.unknownPart G) := by
          rw [hG'.knownPart_add_unknownPart, hG.knownPart_add_unknownPart]
    _ = net.unknownPart G' - net.unknownPart G := by rw [hk]; abel

/-- Embed edge parameters `p : net.allEdges → ℂ` into a `V × V` network matrix. -/
def matrixOfParam : (net.allEdges → ℂ) →ₗ[ℂ] Matrix V V ℂ where
  toFun p := Matrix.of fun i j ↦ if h : (j, i) ∈ net.allEdges then p ⟨(j, i), h⟩ else 0
  map_add' p q := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c p := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

@[simp, grind =]
theorem matrixOfParam_apply (p : net.allEdges → ℂ) (i j : V) :
    net.matrixOfParam p i j = if h : (j, i) ∈ net.allEdges then p ⟨(j, i), h⟩ else 0 := rfl

/-- Extract the edge parameters `net.allEdges → ℂ` from a network matrix. -/
def paramOfMatrix : Matrix V V ℂ →ₗ[ℂ] (net.allEdges → ℂ) where
  toFun G e := G e.1.2 e.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem paramOfMatrix_apply (G : Matrix V V ℂ) (e : net.allEdges) :
    net.paramOfMatrix G e = G e.1.2 e.1.1 := rfl

@[simp]
theorem isSupported_matrixOfParam (p : net.allEdges → ℂ) :
    net.IsSupported (net.matrixOfParam p) := fun i j h ↦ by simp [h]

@[simp]
theorem paramOfMatrix_matrixOfParam (p : net.allEdges → ℂ) :
    net.paramOfMatrix (net.matrixOfParam p) = p := by
  ext e; simp [e.2]

@[simp]
theorem matrixOfParam_paramOfMatrix {G : Matrix V V ℂ} (hG : net.IsSupported G) :
    net.matrixOfParam (net.paramOfMatrix G) = G := by
  ext i j
  by_cases h : (j, i) ∈ net.allEdges
  · simp [h]
  · simp [h, (hG i j h).symm]

theorem matrixOfParam_injective : Function.Injective net.matrixOfParam := by
  intro p q h; simpa using congrArg net.paramOfMatrix h

/-- Embed unknown edge parameters `x : net.unknownEdges → ℂ` into a `V × V` matrix. -/
def unknownEmbed : (net.unknownEdges → ℂ) →ₗ[ℂ] Matrix V V ℂ where
  toFun x := Matrix.of fun i j ↦ if h : (j, i) ∈ net.unknownEdges then x ⟨(j, i), h⟩ else 0
  map_add' x y := by ext i j; by_cases h : (j, i) ∈ net.unknownEdges <;> simp [h]
  map_smul' c x := by ext i j; by_cases h : (j, i) ∈ net.unknownEdges <;> simp [h]

@[simp, grind =]
theorem unknownEmbed_apply (x : net.unknownEdges → ℂ) (i j : V) :
    net.unknownEmbed x i j = if h : (j, i) ∈ net.unknownEdges then x ⟨(j, i), h⟩ else 0 := rfl

/-- Extract the unknown edge entries `net.unknownEdges → ℂ` from a `V × V` matrix. -/
def unknownExtract : Matrix V V ℂ →ₗ[ℂ] (net.unknownEdges → ℂ) where
  toFun G α := G α.1.2 α.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem unknownExtract_apply (G : Matrix V V ℂ) (α : net.unknownEdges) :
    net.unknownExtract G α = G α.1.2 α.1.1 := rfl

@[simp]
theorem isUnknownSupported_unknownEmbed (x : net.unknownEdges → ℂ) :
    net.IsUnknownSupported (net.unknownEmbed x) := fun i j h ↦ by simp [h]

@[simp]
theorem unknownExtract_unknownEmbed (x : net.unknownEdges → ℂ) :
    net.unknownExtract (net.unknownEmbed x) = x := by
  ext α; simp [α.2]

@[simp]
theorem unknownEmbed_unknownExtract_eq_unknownPart (G : Matrix V V ℂ) :
    net.unknownEmbed (net.unknownExtract G) = net.unknownPart G := by
  ext i j; by_cases h : (j, i) ∈ net.unknownEdges <;> simp [h]

theorem unknownEmbed_unknownExtract {Δ : Matrix V V ℂ} (hΔ : net.IsUnknownSupported Δ) :
    net.unknownEmbed (net.unknownExtract Δ) = Δ := by
  ext i j
  by_cases h : (j, i) ∈ net.unknownEdges
  · simp [h]
  · simp [h, (hΔ i j h).symm]

theorem unknownEmbed_injective : Function.Injective net.unknownEmbed := by
  intro x y h; simpa using congrArg net.unknownExtract h

@[simp]
theorem isSupported_knownPart_add_unknownEmbed (G : Matrix V V ℂ) (x : net.unknownEdges → ℂ) :
    net.IsSupported (net.knownPart G + net.unknownEmbed x) :=
  (net.isKnownSupported_knownPart G).isSupported.add
    (net.isUnknownSupported_unknownEmbed x).isSupported

@[simp]
theorem knownPart_knownPart_add_unknownEmbed (G : Matrix V V ℂ) (x : net.unknownEdges → ℂ) :
    net.knownPart (net.knownPart G + net.unknownEmbed x) = net.knownPart G := by
  ext i j
  by_cases hk : (j, i) ∈ net.knownEdges
  · have hu : (j, i) ∉ net.unknownEdges := Finset.disjoint_left.mp net.disjoint_edges hk
    simp [hk, hu]
  · simp [hk]

@[simp]
theorem unknownPart_knownPart_add_unknownEmbed (G : Matrix V V ℂ) (x : net.unknownEdges → ℂ) :
    net.unknownPart (net.knownPart G + net.unknownEmbed x) = net.unknownEmbed x := by
  ext i j
  by_cases hu : (j, i) ∈ net.unknownEdges
  · have hk : (j, i) ∉ net.knownEdges := Finset.disjoint_right.mp net.disjoint_edges hu
    simp [hk, hu]
  · simp [hu]

theorem vec_unknownEmbed (x : net.unknownEdges → ℂ) :
    Matrix.vec (net.unknownEmbed x) = net.unknownSelectionMatrix *ᵥ x := by
  ext ⟨j, i⟩
  simp only [Matrix.vec, unknownEmbed_apply, Matrix.mulVec, dotProduct,
    unknownSelectionMatrix_apply, ite_mul, one_mul, zero_mul]
  by_cases h : (j, i) ∈ net.unknownEdges
  · rw [Finset.sum_eq_single ⟨(j, i), h⟩]
    · simp [h]
    · intro α _ hne
      have hne' : (j, i) ≠ α.1 := fun heq ↦ hne (Subtype.ext heq.symm)
      simp [hne']
    · simp
  · simp only [h, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hne : (j, i) ≠ α.1 := fun heq ↦ h (heq ▸ α.2)
    simp [hne]

end StructureAndSparsity

end DynamicalNetwork

/-! ### 2. Stability, Closed-Loop Matrix, and LTI Model -/

section StabilityAndClosedLoop

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A square complex matrix `G` is Schur stable if every eigenvalue `μ ∈ spectrum ℂ G`
satisfies `‖μ‖ < 1`. -/
def IsStableMatrix (G : Matrix V V ℂ) : Prop :=
  ∀ μ ∈ spectrum ℂ G, ‖μ‖ < 1

theorem isStableMatrix_def (G : Matrix V V ℂ) :
    IsStableMatrix G ↔ ∀ μ ∈ spectrum ℂ G, ‖μ‖ < 1 := Iff.rfl

theorem isStableMatrix_iff_charpoly_isRoot (G : Matrix V V ℂ) :
    IsStableMatrix G ↔ ∀ μ : ℂ, G.charpoly.IsRoot μ → ‖μ‖ < 1 := by
  simp only [isStableMatrix_def, Matrix.mem_spectrum_iff_isRoot_charpoly]

theorem isStableMatrix_iff_spectralRadius_lt_one (G : Matrix V V ℂ) :
    IsStableMatrix G ↔ spectralRadius ℂ G < 1 := by
  by_cases hV : IsEmpty V
  · have : Subsingleton (Matrix V V ℂ) := inferInstance
    have hsp : IsStableMatrix G := fun μ hμ ↦ by
      have hunit : IsUnit (algebraMap ℂ (Matrix V V ℂ) μ - G) :=
        ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
      exact (hμ hunit).elim
    simp [hsp, spectrum.SpectralRadius.of_subsingleton]
  · rw [not_isEmpty_iff] at hV
    constructor
    · intro hG
      exact mod_cast spectrum.spectralRadius_lt_of_forall_lt G (r := 1) fun μ hμ ↦
        mod_cast hG μ hμ
    · intro hlt μ hμ
      by_contra! hge
      have hnn : spectralRadius ℂ G < ENNReal.ofNNReal ‖μ‖₊ :=
        hlt.trans_le (mod_cast hge)
      have hres : μ ∈ resolventSet ℂ G := spectrum.mem_resolventSet_of_spectralRadius_lt hnn
      rw [spectrum.mem_iff] at hμ
      exact hμ hres

theorem IsStableMatrix.isUnit_one_sub {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    IsUnit (1 - G) := by
  by_contra hnu
  have hmem : (1 : ℂ) ∈ spectrum ℂ G := by rwa [spectrum.mem_iff, map_one]
  have hlt := hG 1 hmem
  norm_num at hlt

theorem IsStableMatrix.det_one_sub_ne_zero {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    (1 - G).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit_one_sub).ne_zero

theorem isStableMatrix_zero : IsStableMatrix (0 : Matrix V V ℂ) := by
  rw [isStableMatrix_iff_charpoly_isRoot]
  intro μ hμ
  rw [Matrix.charpoly_zero] at hμ
  rcases eq_or_ne (Fintype.card V) 0 with h0 | hpos
  · simp [h0] at hμ
  · have hμ0 : μ = 0 := by simpa [hpos] using hμ
    simp [hμ0]

theorem isStableMatrix_smul {c : ℂ} (hc : ‖c‖ ≤ 1) {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    IsStableMatrix (c • G) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using isStableMatrix_zero
  · intro μ hμ
    have hmem : μ / c ∈ spectrum ℂ G := by
      rw [spectrum.mem_iff] at hμ ⊢
      intro hu
      apply hμ
      have hunit : IsUnit (c • (1 : Matrix V V ℂ)) :=
        ⟨⟨c • 1, c⁻¹ • 1, by simp [hc0], by simp [hc0]⟩, rfl⟩
      have heq : algebraMap ℂ (Matrix V V ℂ) μ - c • G =
          (c • (1 : Matrix V V ℂ)) * (algebraMap ℂ (Matrix V V ℂ) (μ / c) - G) := by
        simp [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_div_cancel₀ _ hc0]
      rw [heq]
      exact hunit.mul hu
    have hlt := hG (μ / c) hmem
    rw [norm_div] at hlt
    have hnorm_c : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    calc ‖μ‖ = ‖c‖ * (‖μ‖ / ‖c‖) := (mul_div_cancel₀ _ hnorm_c.ne').symm
      _ ≤ 1 * (‖μ‖ / ‖c‖) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ < 1 := by simpa using hlt

theorem isStableMatrix_fromBlocks_iff {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix V V ℂ) (B : Matrix V W ℂ) (D : Matrix W W ℂ) :
    IsStableMatrix (Matrix.fromBlocks A B 0 D) ↔ IsStableMatrix A ∧ IsStableMatrix D := by
  simp only [isStableMatrix_iff_charpoly_isRoot, Matrix.charpoly_fromBlocks_zero₂₁,
    Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun μ hA ↦ h μ (Or.inl hA), fun μ hD ↦ h μ (Or.inr hD)⟩,
    fun ⟨hA, hD⟩ μ hAD ↦ hAD.elim (hA μ) (hD μ)⟩

private theorem isStableMatrix_iff_exists_pow_norm_lt_one (G : Matrix V V ℂ) :
    IsStableMatrix G ↔ ∃ k : ℕ, 0 < k ∧ ‖G ^ k‖ < 1 := by
  constructor
  · intro hG
    by_cases hV : IsEmpty V
    · refine ⟨1, Nat.one_pos, ?_⟩
      have : G ^ 1 = 0 := Subsingleton.elim _ _
      simp [this]
    · rw [not_isEmpty_iff] at hV
      have hrad : spectralRadius ℂ G < 1 := (isStableMatrix_iff_spectralRadius_lt_one G).mp hG
      have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius G
      have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖G ^ n‖ ^ (1 / (n : ℝ))) < 1 :=
        htend.eventually (gt_mem_nhds hrad)
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      let k : ℕ := max N 1
      have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_right N 1)
      have hlt : ENNReal.ofReal (‖G ^ k‖ ^ (1 / (k : ℝ))) < 1 := hN k (le_max_left N 1)
      have hreal : ‖G ^ k‖ ^ (1 / (k : ℝ)) < 1 := ENNReal.ofReal_lt_one.mp hlt
      refine ⟨k, hk_pos, ?_⟩
      have hinv_pos : 0 < (1 / (k : ℝ)) := by positivity
      by_contra! hge
      have hge' : 1 ≤ ‖G ^ k‖ ^ (1 / (k : ℝ)) := Real.one_le_rpow hge hinv_pos.le
      linarith
  · rintro ⟨k, hk, hnorm⟩ μ hμ
    by_cases hV : IsEmpty V
    · have : Subsingleton (Matrix V V ℂ) := inferInstance
      have hunit : IsUnit (algebraMap ℂ (Matrix V V ℂ) μ - G) :=
        ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
      exact (hμ hunit).elim
    · rw [not_isEmpty_iff] at hV
      have hpow_mem : μ ^ k ∈ spectrum ℂ (G ^ k) := spectrum.pow_mem_pow G k hμ
      have hle : ‖μ ^ k‖ ≤ ‖G ^ k‖ := spectrum.norm_le_norm_of_mem hpow_mem
      rw [norm_pow] at hle
      have hpow_lt : ‖μ‖ ^ k < 1 := hle.trans_lt hnorm
      by_contra! hge
      have h1 : 1 ≤ ‖μ‖ ^ k := one_le_pow₀ hge
      linarith

theorem isOpen_setOf_isStableMatrix : IsOpen {G : Matrix V V ℂ | IsStableMatrix G} := by
  have heq : {G : Matrix V V ℂ | IsStableMatrix G} = ⋃ k ∈ {k : ℕ | 0 < k}, {G | ‖G ^ k‖ < 1} := by
    ext G; simp [isStableMatrix_iff_exists_pow_norm_lt_one]
  rw [heq]
  refine isOpen_biUnion fun k _ ↦ ?_
  have hcont : Continuous (fun G : Matrix V V ℂ ↦ ‖G ^ k‖) := (continuous_pow k).norm
  exact isOpen_lt hcont continuous_const

/-- The closed-loop transfer matrix `T(G) = (I - G)⁻¹`. -/
noncomputable def closedLoopMatrix (G : Matrix V V ℂ) : Matrix V V ℂ :=
  (1 - G)⁻¹

theorem closedLoopMatrix_def (G : Matrix V V ℂ) : closedLoopMatrix G = (1 - G)⁻¹ := rfl

@[simp]
theorem closedLoopMatrix_zero : closedLoopMatrix (0 : Matrix V V ℂ) = 1 := by
  simp [closedLoopMatrix]

theorem one_sub_mul_closedLoopMatrix {G : Matrix V V ℂ} (hG : IsUnit (1 - G)) :
    (1 - G) * closedLoopMatrix G = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)

theorem closedLoopMatrix_mul_one_sub {G : Matrix V V ℂ} (hG : IsUnit (1 - G)) :
    closedLoopMatrix G * (1 - G) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)

theorem IsStableMatrix.one_sub_mul_closedLoopMatrix {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    (1 - G) * closedLoopMatrix G = 1 :=
  _root_.Papers.arxiv_2309_14892.one_sub_mul_closedLoopMatrix hG.isUnit_one_sub

theorem IsStableMatrix.closedLoopMatrix_mul_one_sub {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    closedLoopMatrix G * (1 - G) = 1 :=
  _root_.Papers.arxiv_2309_14892.closedLoopMatrix_mul_one_sub hG.isUnit_one_sub

theorem closedLoopMatrix_fromBlocks_zero₂₁ {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix V V ℂ} {B : Matrix V W ℂ} {D : Matrix W W ℂ}
    (hA : IsUnit (1 - A)) (hD : IsUnit (1 - D)) :
    closedLoopMatrix (Matrix.fromBlocks A B 0 D) =
      Matrix.fromBlocks (closedLoopMatrix A)
        (closedLoopMatrix A * B * closedLoopMatrix D) 0 (closedLoopMatrix D) := by
  rw [closedLoopMatrix]
  have hsub : (1 : Matrix (V ⊕ W) (V ⊕ W) ℂ) - Matrix.fromBlocks A B 0 D =
      Matrix.fromBlocks (1 - A) (-B) 0 (1 - D) := by
    rw [← Matrix.fromBlocks_one]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hsub, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true hA hD)]
  simp [closedLoopMatrix]

private lemma analyticOnNhd_matrix_of_entries {E m n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] [Fintype n]
    {f : E → Matrix m n ℂ} {s : Set E}
    (hf : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ f x i j) s) :
    AnalyticOnNhd ℂ f s := by
  classical
  have heq : f = ∑ i : m, ∑ j : n, fun x ↦ f x i j • Matrix.single i j (1 : ℂ) := by
    ext x r c
    simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r, Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [hj]
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi]
    · simp
  rw [heq]
  exact Finset.analyticOnNhd_sum Finset.univ fun i _ ↦
    Finset.analyticOnNhd_sum Finset.univ fun j _ ↦ (hf i j).smul analyticOnNhd_const

private lemma analyticOnNhd_matrix_det {m : Type*} [Fintype m] [DecidableEq m] :
    AnalyticOnNhd ℂ (fun A : Matrix m m ℂ ↦ A.det) Set.univ := by
  have hdet : (fun A : Matrix m m ℂ ↦ A.det) =
      ∑ σ : Equiv.Perm m, fun A ↦
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : m, A (σ i) i := by
    ext A
    simp only [Finset.sum_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine Finset.analyticOnNhd_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul ?_
  refine Finset.analyticOnNhd_fun_prod Finset.univ fun i _ ↦ ?_
  let L : Matrix m m ℂ →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ (σ i) i).toContinuousLinearMap
  exact fun A _ ↦ L.analyticAt A

private lemma analyticOnNhd_matrix_adjugate {m : Type*} [Fintype m] [DecidableEq m] :
    AnalyticOnNhd ℂ (fun A : Matrix m m ℂ ↦ A.adjugate) Set.univ := by
  refine analyticOnNhd_matrix_of_entries fun i j ↦ ?_
  have hadj : (fun A : Matrix m m ℂ ↦ A.adjugate i j) =
      fun A ↦ (A.updateRow j (Pi.single i (1 : ℂ))).det := by
    ext A; exact Matrix.adjugate_apply A i j
  rw [hadj]
  have hdet : (fun A : Matrix m m ℂ ↦ (A.updateRow j (Pi.single i (1 : ℂ))).det) =
      ∑ σ : Equiv.Perm m, fun A ↦
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : m, (A.updateRow j (Pi.single i (1 : ℂ))) (σ r) r := by
    ext A
    simp only [Finset.sum_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine Finset.analyticOnNhd_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul ?_
  refine Finset.analyticOnNhd_fun_prod Finset.univ fun r _ ↦ ?_
  by_cases hr : σ r = j
  · have hconst : (fun A : Matrix m m ℂ ↦ A.updateRow j (Pi.single i (1 : ℂ)) (σ r) r) =
        fun _ ↦ (Pi.single i (1 : ℂ) : m → ℂ) r := by
      ext A; simp [hr, Matrix.updateRow_apply]
    rw [hconst]
    exact analyticOnNhd_const
  · let L : Matrix m m ℂ →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ (σ r) r).toContinuousLinearMap
    have hlin : (fun A : Matrix m m ℂ ↦ A.updateRow j (Pi.single i (1 : ℂ)) (σ r) r) = L := by
      ext A; simp [L, Matrix.updateRow_apply, hr]
    rw [hlin]
    exact fun A _ ↦ L.analyticAt A

theorem analyticOnNhd_closedLoopMatrix :
    AnalyticOnNhd ℂ (closedLoopMatrix (V := V)) {G : Matrix V V ℂ | IsUnit (1 - G)} := by
  intro G hG
  have h1sub : AnalyticAt ℂ (fun A : Matrix V V ℂ ↦ 1 - A) G :=
    analyticAt_const.sub analyticAt_id
  have hdet_an : AnalyticAt ℂ (fun A : Matrix V V ℂ ↦ (1 - A).det) G :=
    (analyticOnNhd_matrix_det _ (Set.mem_univ (1 - G))).comp h1sub
  have hdet_ne : (1 - G).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hG).ne_zero
  have hinv_det : AnalyticAt ℂ (fun A : Matrix V V ℂ ↦ (1 - A).det⁻¹) G :=
    hdet_an.inv hdet_ne
  have hadj_an : AnalyticAt ℂ (fun A : Matrix V V ℂ ↦ (1 - A).adjugate) G :=
    (analyticOnNhd_matrix_adjugate _ (Set.mem_univ (1 - G))).comp h1sub
  have heq : closedLoopMatrix = fun A : Matrix V V ℂ ↦ (1 - A).det⁻¹ • (1 - A).adjugate := by
    ext A i j; simp [closedLoopMatrix, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact hinv_det.smul hadj_an

theorem continuousOn_closedLoopMatrix :
    ContinuousOn (closedLoopMatrix (V := V)) {G : Matrix V V ℂ | IsUnit (1 - G)} :=
  analyticOnNhd_closedLoopMatrix.continuousOn

theorem isOpen_setOf_isUnit_one_sub : IsOpen {G : Matrix V V ℂ | IsUnit (1 - G)} := by
  have heq : {G : Matrix V V ℂ | IsUnit (1 - G)} =
      {G : Matrix V V ℂ | (1 - G).det ≠ 0} := by
    ext G; simp [Matrix.isUnit_iff_isUnit_det]
  rw [heq]
  have hcont : Continuous (fun G : Matrix V V ℂ ↦ (1 - G).det) :=
    (continuousOn_univ.mp analyticOnNhd_matrix_det.continuousOn).comp
      (continuous_const.sub continuous_id)
  exact isOpen_ne_fun hcont continuous_const

end StabilityAndClosedLoop

namespace DynamicalNetwork

section TransferAndLTI

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- The global transfer matrix `C T(G) B` from excited nodes to measured nodes. -/
noncomputable def globalTransferMatrix (G : Matrix V V ℂ) :
    Matrix net.measuredNodes net.excitedNodes ℂ :=
  net.measurementMatrix * closedLoopMatrix G * net.excitationMatrix

theorem globalTransferMatrix_def (G : Matrix V V ℂ) :
    net.globalTransferMatrix G =
      net.measurementMatrix * closedLoopMatrix G * net.excitationMatrix := rfl

/-- Unique solution equivalence for the LTI network equation `w = G w + B r + v` when `I - G`
is invertible. -/
theorem lti_state_eq_iff {G : Matrix V V ℂ} (hG : IsUnit (1 - G))
    (w : V → ℂ) (r : net.excitedNodes → ℂ) (v : V → ℂ) :
    w = G *ᵥ w + net.excitationMatrix *ᵥ r + v ↔
      w = closedLoopMatrix G *ᵥ (net.excitationMatrix *ᵥ r + v) := by
  constructor
  · intro hw
    have hsub : (1 - G) *ᵥ w = net.excitationMatrix *ᵥ r + v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
      simpa [add_assoc, add_comm, add_left_comm] using hw
    have hmul := congrArg (closedLoopMatrix G *ᵥ ·) hsub
    simpa [Matrix.mulVec_mulVec, closedLoopMatrix_mul_one_sub hG, Matrix.one_mulVec] using hmul
  · intro hw
    have hmul := congrArg ((1 - G) *ᵥ ·) hw
    rw [Matrix.mulVec_mulVec, one_sub_mul_closedLoopMatrix hG, Matrix.one_mulVec] at hmul
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
    have h1 : w = net.excitationMatrix *ᵥ r + v + G *ᵥ w := sub_eq_iff_eq_add.mp hmul
    calc w = net.excitationMatrix *ᵥ r + v + G *ᵥ w := h1
      _ = G *ᵥ w + net.excitationMatrix *ᵥ r + v := by abel

/-- Output equation `y = C T(G) B r + C T(G) v` induced by the LTI network state equation. -/
theorem lti_output_eq_of_state {G : Matrix V V ℂ} (hG : IsUnit (1 - G))
    {w : V → ℂ} {r : net.excitedNodes → ℂ} {v : V → ℂ}
    (hw : w = G *ᵥ w + net.excitationMatrix *ᵥ r + v) :
    net.measurementMatrix *ᵥ w =
      net.globalTransferMatrix G *ᵥ r +
        (net.measurementMatrix * closedLoopMatrix G) *ᵥ v := by
  rw [(net.lti_state_eq_iff hG w r v).mp hw, Matrix.mulVec_add, Matrix.mulVec_add]
  congr 1
  · rw [globalTransferMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mulVec_mulVec]

end TransferAndLTI

/-! ### 3. Stable Parameter Domain and Analytic Genericity -/

section Genericity

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- The set of stable network parameters `p : net.allEdges → ℂ`. -/
def stableParamSet : Set (net.allEdges → ℂ) :=
  {p | IsStableMatrix (net.matrixOfParam p)}

theorem stableParamSet_def :
    net.stableParamSet = {p | IsStableMatrix (net.matrixOfParam p)} := rfl

@[simp, grind =]
theorem mem_stableParamSet_iff {p : net.allEdges → ℂ} :
    p ∈ net.stableParamSet ↔ IsStableMatrix (net.matrixOfParam p) := Iff.rfl

theorem isOpen_stableParamSet : IsOpen net.stableParamSet :=
  isOpen_setOf_isStableMatrix.preimage net.matrixOfParam.continuous_of_finiteDimensional

theorem zero_mem_stableParamSet : (0 : net.allEdges → ℂ) ∈ net.stableParamSet := by
  rw [mem_stableParamSet_iff, map_zero]
  exact isStableMatrix_zero

theorem starConvex_zero_stableParamSet :
    StarConvex ℝ (0 : net.allEdges → ℂ) net.stableParamSet := by
  intro p hp a b ha hb hab
  simp only [smul_zero, zero_add, mem_stableParamSet_iff]
  change IsStableMatrix (net.matrixOfParam ((b : ℂ) • p))
  rw [map_smul]
  have hnorm : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hb]; linarith
  exact isStableMatrix_smul hnorm hp

theorem isPreconnected_stableParamSet : IsPreconnected net.stableParamSet :=
  (net.starConvex_zero_stableParamSet.isPathConnected
    net.zero_mem_stableParamSet).isConnected.isPreconnected

theorem isConnected_stableParamSet : IsConnected net.stableParamSet :=
  ⟨⟨0, net.zero_mem_stableParamSet⟩, net.isPreconnected_stableParamSet⟩

theorem stableParamSet_volume_pos : 0 < volume net.stableParamSet :=
  net.isOpen_stableParamSet.measure_pos volume ⟨0, net.zero_mem_stableParamSet⟩

/-- A matrix predicate `P` holds for almost all stable network parameters on `net`. -/
def HoldsForAlmostAll (P : Matrix V V ℂ → Prop) : Prop :=
  ∀ᵐ p ∂(volume.restrict net.stableParamSet), P (net.matrixOfParam p)

theorem holdsForAlmostAll_def (P : Matrix V V ℂ → Prop) :
    net.HoldsForAlmostAll P ↔
      ∀ᵐ p ∂(volume.restrict net.stableParamSet), P (net.matrixOfParam p) := Iff.rfl

theorem volume_zero_locus_eq_zero_of_analyticOnNhd {f : (net.allEdges → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f net.stableParamSet) (hne : ∃ p₀ ∈ net.stableParamSet, f p₀ ≠ 0) :
    volume {p ∈ net.stableParamSet | f p = 0} = 0 := by
  let k := Fintype.card net.allEdges
  let e : Fin k ≃ net.allEdges := (Fintype.equivFin net.allEdges).symm
  let Φm : (Fin k → ℂ) ≃ᵐ (net.allEdges → ℂ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e.symm).symm
  let Φ : (Fin k → ℂ) ≃L[ℂ] (net.allEdges → ℂ) :=
    (LinearEquiv.piCongrLeft ℂ (fun _ ↦ ℂ) e.symm).symm.toContinuousLinearEquiv
  have hΦ_coe : (Φ : (Fin k → ℂ) → (net.allEdges → ℂ)) = Φm := rfl
  have hmp : MeasurePreserving Φm.symm volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℂ) e.symm
  let V' : Set (Fin k → ℂ) := Φ ⁻¹' net.stableParamSet
  have hV'o : IsOpen V' := net.isOpen_stableParamSet.preimage Φ.continuous
  have hV'conn : IsPreconnected V' :=
    Φ.toHomeomorph.isPreconnected_preimage.mpr net.isPreconnected_stableParamSet
  have hf' : AnalyticOnNhd ℂ (f ∘ Φ) V' := fun z hz ↦ (hf (Φ z) hz).comp (Φ.analyticAt z)
  obtain ⟨p₀, hp₀, hfp₀⟩ := hne
  have hne' : ∃ z₀ ∈ V', (f ∘ Φ) z₀ ≠ 0 :=
    ⟨Φ.symm p₀, by simpa [V'] using hp₀, by simpa using hfp₀⟩
  have hvol' : volume {z ∈ V' | (f ∘ Φ) z = 0} = 0 :=
    PaperLib.Geometry.Complex.Analytic.AnalyticOnNhd.volume_setOf_eq_zero hV'o hV'conn hf' hne'
  have himg : Φm.symm ⁻¹' {z ∈ V' | (f ∘ Φ) z = 0} = {p ∈ net.stableParamSet | f p = 0} := by
    ext p; simp [V', hΦ_coe]
  rw [← himg, hmp.measure_preimage_emb Φm.symm.measurableEmbedding, hvol']

/-- **Analytic genericity dichotomy**: any function `f` holomorphic on `net.stableParamSet` either
vanishes on a set of Lebesgue measure zero (so `f p ≠ 0` for almost all stable parameters) or
vanishes identically on `net.stableParamSet`, and never both. -/
theorem analytic_genericity_dichotomy {f : (net.allEdges → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f net.stableParamSet) :
    Xor
      ((∃ p ∈ net.stableParamSet, f p ≠ 0) ∧
        volume {p ∈ net.stableParamSet | f p = 0} = 0 ∧
        ∀ᵐ p ∂(volume.restrict net.stableParamSet), f p ≠ 0)
      (∀ p ∈ net.stableParamSet, f p = 0) := by
  by_cases hne : ∃ p ∈ net.stableParamSet, f p ≠ 0
  · refine Or.inl ⟨⟨hne, net.volume_zero_locus_eq_zero_of_analyticOnNhd hf hne, ?_⟩, ?_⟩
    · have hnull : volume {p ∈ net.stableParamSet | f p = 0} = 0 :=
        net.volume_zero_locus_eq_zero_of_analyticOnNhd hf hne
      rw [ae_restrict_iff' net.isOpen_stableParamSet.measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp hps hfp
      exact hp ⟨hps, hfp⟩
    · intro hall; obtain ⟨p, hp, hfp⟩ := hne; exact hfp (hall p hp)
  · push Not at hne
    refine Or.inr ⟨hne, ?_⟩
    rintro ⟨⟨p, hp, hfp⟩, _⟩
    exact hfp (hne p hp)

/-- **Polynomial genericity dichotomy**: any multivariate polynomial
`q : MvPolynomial net.allEdges ℂ` is either nonzero almost everywhere on `net.stableParamSet`
(equivalently `q ≠ 0`), or `q = 0` and it vanishes identically on `net.stableParamSet`. -/
theorem mvPolynomial_genericity_dichotomy (q : MvPolynomial net.allEdges ℂ) :
    Xor
      (q ≠ 0 ∧ volume {p ∈ net.stableParamSet | MvPolynomial.eval p q = 0} = 0 ∧
        ∀ᵐ p ∂(volume.restrict net.stableParamSet), MvPolynomial.eval p q ≠ 0)
      (q = 0 ∧ ∀ p ∈ net.stableParamSet, MvPolynomial.eval p q = 0) := by
  have han : AnalyticOnNhd ℂ (fun p : net.allEdges → ℂ ↦ MvPolynomial.eval p q) Set.univ :=
    AnalyticOnNhd.eval_mvPolynomial q
  have hvan_iff : (∀ p ∈ net.stableParamSet, MvPolynomial.eval p q = 0) ↔ q = 0 := by
    constructor
    · intro hall
      have hev : (fun p : net.allEdges → ℂ ↦ MvPolynomial.eval p q) =ᶠ[𝓝 0] 0 := by
        filter_upwards [net.isOpen_stableParamSet.mem_nhds net.zero_mem_stableParamSet] with p hp
        exact hall p hp
      have hall_univ : ∀ p : net.allEdges → ℂ, MvPolynomial.eval p q = 0 := fun p ↦
        han.eqOn_zero_of_preconnected_of_eventuallyEq_zero convex_univ.isPreconnected
          (Set.mem_univ 0) hev (Set.mem_univ p)
      exact MvPolynomial.funext fun p ↦ by simpa using hall_univ p
    · rintro rfl p _; simp
  rcases net.analytic_genericity_dichotomy (han.mono (Set.subset_univ _)) with
    ⟨⟨hne, hvol, hae⟩, hnot⟩ | ⟨hall, hnot⟩
  · refine Or.inl ⟨⟨fun hq ↦ hnot (hvan_iff.mpr hq), hvol, hae⟩, ?_⟩
    rintro ⟨hq, _⟩; exact hnot (hvan_iff.mpr hq)
  · refine Or.inr ⟨⟨hvan_iff.mp hall, hall⟩, ?_⟩
    rintro ⟨hq, _⟩; exact hq (hvan_iff.mp hall)

end Genericity

/-! ### 4. Identifiability Definitions, Sensitivity Matrix, and Sufficiency -/

section IdentifiabilityAndSensitivity

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- A network `net` is globally identifiable at `G` if every supported stable matrix `G'` with
the same known part and the same global transfer matrix has the same unknown part as `G`. -/
def IsGloballyIdentifiableAt (G : Matrix V V ℂ) : Prop :=
  ∀ G', net.IsSupported G' → IsStableMatrix G' → net.knownPart G' = net.knownPart G →
    net.globalTransferMatrix G' = net.globalTransferMatrix G →
    net.unknownPart G' = net.unknownPart G

theorem isGloballyIdentifiableAt_def (G : Matrix V V ℂ) :
    net.IsGloballyIdentifiableAt G ↔
      ∀ G', net.IsSupported G' → IsStableMatrix G' → net.knownPart G' = net.knownPart G →
        net.globalTransferMatrix G' = net.globalTransferMatrix G →
        net.unknownPart G' = net.unknownPart G := Iff.rfl

/-- A network `net` is generically globally identifiable if it is globally identifiable at
almost all stable parameter matrices. -/
def IsGenericallyGloballyIdentifiable : Prop :=
  net.HoldsForAlmostAll net.IsGloballyIdentifiableAt

theorem isGenericallyGloballyIdentifiable_def :
    net.IsGenericallyGloballyIdentifiable ↔
      net.HoldsForAlmostAll net.IsGloballyIdentifiableAt := Iff.rfl

/-- A network `net` is locally identifiable at `G` if there is a neighborhood of `G` (measured in
the `ℓ_∞` operator norm) on which every supported stable matrix `G'` with the same known part and
global transfer matrix has the same unknown part as `G`. -/
def IsLocallyIdentifiableAt (G : Matrix V V ℂ) : Prop :=
  ∃ ε > 0, ∀ G', net.IsSupported G' → IsStableMatrix G' → net.knownPart G' = net.knownPart G →
    ‖G' - G‖ < ε → net.globalTransferMatrix G' = net.globalTransferMatrix G →
    net.unknownPart G' = net.unknownPart G

theorem isLocallyIdentifiableAt_def (G : Matrix V V ℂ) :
    net.IsLocallyIdentifiableAt G ↔
      ∃ ε > 0, ∀ G', net.IsSupported G' → IsStableMatrix G' → net.knownPart G' = net.knownPart G →
        ‖G' - G‖ < ε → net.globalTransferMatrix G' = net.globalTransferMatrix G →
        net.unknownPart G' = net.unknownPart G := Iff.rfl

/-- A network `net` is generically locally identifiable if it is locally identifiable at almost
all stable parameter matrices. -/
def IsGenericallyLocallyIdentifiable : Prop :=
  net.HoldsForAlmostAll net.IsLocallyIdentifiableAt

theorem isGenericallyLocallyIdentifiable_def :
    net.IsGenericallyLocallyIdentifiable ↔
      net.HoldsForAlmostAll net.IsLocallyIdentifiableAt := Iff.rfl

theorem isLocallyIdentifiableAt_iff_nhds {G : Matrix V V ℂ} :
    net.IsLocallyIdentifiableAt G ↔
      ∃ U ∈ 𝓝 G, ∀ G' ∈ U, net.IsSupported G' → IsStableMatrix G' →
        net.knownPart G' = net.knownPart G →
        net.globalTransferMatrix G' = net.globalTransferMatrix G →
        net.unknownPart G' = net.unknownPart G := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨Metric.ball G ε, Metric.ball_mem_nhds G hε, fun G' hG' hsupp hstab hk hT ↦ ?_⟩
    exact h G' hsupp hstab hk (by simpa [dist_eq_norm] using hG') hT
  · rintro ⟨U, hU, h⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε, hε, fun G' hsupp hstab hk hdist hT ↦ ?_⟩
    exact h G' (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)) hsupp hstab hk hT

theorem isLocallyIdentifiableAt_iff_unconstrained {G : Matrix V V ℂ} (hstab : IsStableMatrix G) :
    net.IsLocallyIdentifiableAt G ↔
      ∃ ε > 0, ∀ G', net.IsSupported G' → net.knownPart G' = net.knownPart G →
        ‖G' - G‖ < ε → net.globalTransferMatrix G' = net.globalTransferMatrix G →
        net.unknownPart G' = net.unknownPart G := by
  constructor
  · rintro ⟨ε, hε, h⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_setOf_isStableMatrix G hstab
    refine ⟨min ε δ, lt_min hε hδ, fun G' hsupp hk hdist hT ↦ ?_⟩
    have hG'stab : IsStableMatrix G' :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hdist (min_le_right _ _))
    exact h G' hsupp hG'stab hk (lt_of_lt_of_le hdist (min_le_left _ _)) hT
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun G' hsupp _ hk hdist hT ↦ h G' hsupp hk hdist hT⟩

theorem IsGloballyIdentifiableAt.isLocallyIdentifiableAt {G : Matrix V V ℂ}
    (h : net.IsGloballyIdentifiableAt G) : net.IsLocallyIdentifiableAt G :=
  ⟨1, zero_lt_one, fun G' hsupp hstab hk _ hT ↦ h G' hsupp hstab hk hT⟩

theorem IsGenericallyGloballyIdentifiable.isGenericallyLocallyIdentifiable
    {net : DynamicalNetwork V} (h : net.IsGenericallyGloballyIdentifiable) :
    net.IsGenericallyLocallyIdentifiable :=
  h.mono fun _ hp ↦ hp.isLocallyIdentifiableAt

/-- The sensitivity matrix `K(G) = (Bᵀ T(G)ᵀ ⊗ C T(G)) I_{G^∘}` of size
`(n_B * n_C) × m_∘`. -/
noncomputable def sensitivityMatrix (G : Matrix V V ℂ) :
    Matrix (net.excitedNodes × net.measuredNodes) net.unknownEdges ℂ :=
  ((net.excitationMatrixᵀ * (closedLoopMatrix G)ᵀ) ⊗ₖ
    (net.measurementMatrix * closedLoopMatrix G)) * net.unknownSelectionMatrix

theorem sensitivityMatrix_def (G : Matrix V V ℂ) :
    net.sensitivityMatrix G =
      ((net.excitationMatrixᵀ * (closedLoopMatrix G)ᵀ) ⊗ₖ
        (net.measurementMatrix * closedLoopMatrix G)) * net.unknownSelectionMatrix := rfl

@[simp, grind =]
theorem sensitivityMatrix_apply (G : Matrix V V ℂ)
    (b : net.excitedNodes) (c : net.measuredNodes) (α : net.unknownEdges) :
    net.sensitivityMatrix G (b, c) α =
      closedLoopMatrix G α.1.1 b.1 * closedLoopMatrix G c.1 α.1.2 := by
  simp only [sensitivityMatrix_def, Matrix.mul_apply, unknownSelectionMatrix_apply]
  rw [Finset.sum_eq_single α.1]
  · simp only [kroneckerMap_apply, Matrix.mul_apply, Matrix.transpose_apply,
      excitationMatrix_apply, measurementMatrix_apply, ite_mul, one_mul, zero_mul,
      mul_one, ↓reduceIte]
    have h1 : (∑ v : V, if v = b.1 then closedLoopMatrix G α.1.1 v else 0) =
        closedLoopMatrix G α.1.1 b.1 := by simp
    have h2 : (∑ v : V, if v = c.1 then closedLoopMatrix G v α.1.2 else 0) =
        closedLoopMatrix G c.1 α.1.2 := by simp
    rw [h1, h2]
  · intro e _ he; simp [he]
  · simp

theorem sensitivityMatrix_mulVec (G : Matrix V V ℂ) (x : net.unknownEdges → ℂ) :
    net.sensitivityMatrix G *ᵥ x =
      Matrix.vec (net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed x *
        closedLoopMatrix G * net.excitationMatrix) := by
  rw [sensitivityMatrix_def, ← Matrix.mulVec_mulVec, ← net.vec_unknownEmbed x,
    Matrix.kronecker_mulVec_vec]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem rank_sensitivityMatrix_eq_iff (G : Matrix V V ℂ) :
    (net.sensitivityMatrix G).rank = net.numUnknown ↔
      ∀ Δ, net.IsUnknownSupported Δ →
        net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G *
          net.excitationMatrix = 0 → Δ = 0 := by
  have hrank_inj : (net.sensitivityMatrix G).rank = net.numUnknown ↔
      Function.Injective (net.sensitivityMatrix G).mulVecLin := by
    have hbal := (net.sensitivityMatrix G).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      ← numUnknown_def] at hbal
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  rw [hrank_inj, injective_iff_map_eq_zero]
  constructor
  · intro hinj Δ hΔ hmul
    have hx0 : net.sensitivityMatrix G *ᵥ net.unknownExtract Δ = 0 := by
      change (net.sensitivityMatrix G).mulVecLin (net.unknownExtract Δ) = 0
      rw [Matrix.coe_mulVecLin, net.sensitivityMatrix_mulVec,
        net.unknownEmbed_unknownExtract hΔ, hmul, Matrix.vec_zero]
    have hx := hinj (net.unknownExtract Δ) hx0
    rw [← net.unknownEmbed_unknownExtract hΔ, hx, map_zero]
  · intro hΔ x hx
    have hmul : net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed x *
        closedLoopMatrix G * net.excitationMatrix = 0 := by
      rw [← Matrix.vec_eq_zero_iff, ← net.sensitivityMatrix_mulVec]
      exact hx
    have hemb : net.unknownEmbed x = 0 :=
      hΔ (net.unknownEmbed x) (net.isUnknownSupported_unknownEmbed x) hmul
    exact net.unknownEmbed_injective (hemb.trans (map_zero net.unknownEmbed).symm)

/-- Square reindexing of `K(G)` by a bijection
`e : net.unknownEdges ≃ net.excitedNodes × net.measuredNodes`. Its determinant vanishes iff `K(G)`
fails to have full column rank `m_∘`. -/
noncomputable def sensitivitySquareMatrix
    (e : net.unknownEdges ≃ net.excitedNodes × net.measuredNodes) (G : Matrix V V ℂ) :
    Matrix net.unknownEdges net.unknownEdges ℂ :=
  (net.sensitivityMatrix G).submatrix e id

@[simp, grind =]
theorem sensitivitySquareMatrix_apply
    (e : net.unknownEdges ≃ net.excitedNodes × net.measuredNodes)
    (G : Matrix V V ℂ) (α₁ α₂ : net.unknownEdges) :
    net.sensitivitySquareMatrix e G α₁ α₂ =
      closedLoopMatrix G α₂.1.1 (e α₁).1.1 * closedLoopMatrix G (e α₁).2.1 α₂.1.2 := by
  rw [sensitivitySquareMatrix, Matrix.submatrix_apply, id_eq]
  simpa using net.sensitivityMatrix_apply G (e α₁).1 (e α₁).2 α₂

theorem det_sensitivitySquareMatrix_ne_zero_iff_rank_eq
    (e : net.unknownEdges ≃ net.excitedNodes × net.measuredNodes) (G : Matrix V V ℂ) :
    (net.sensitivitySquareMatrix e G).det ≠ 0 ↔
      (net.sensitivityMatrix G).rank = net.numUnknown := by
  have hrank_inj : (net.sensitivityMatrix G).rank = net.numUnknown ↔
      Function.Injective (net.sensitivityMatrix G).mulVecLin := by
    have hbal := (net.sensitivityMatrix G).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      ← numUnknown_def] at hbal
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  rw [hrank_inj, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  refine ⟨fun h x₁ x₂ hx ↦ h ?_, fun h x₁ x₂ hx ↦ h ?_⟩
  · ext α
    simpa [sensitivitySquareMatrix, Matrix.mulVec, dotProduct] using congrFun hx (e α)
  · ext bc
    obtain ⟨α, rfl⟩ := e.surjective bc
    simpa [sensitivitySquareMatrix, Matrix.mulVec, dotProduct] using congrFun hx α

theorem closedLoopMatrix_sub_closedLoopMatrix {G G' : Matrix V V ℂ}
    (hG : IsUnit (1 - G)) (hG' : IsUnit (1 - G')) :
    closedLoopMatrix G' - closedLoopMatrix G =
      closedLoopMatrix G * (G' - G) * closedLoopMatrix G' := by
  calc closedLoopMatrix G' - closedLoopMatrix G
      = closedLoopMatrix G * (1 - G) * (closedLoopMatrix G' - closedLoopMatrix G) := by
          rw [closedLoopMatrix_mul_one_sub hG, Matrix.one_mul]
    _ = closedLoopMatrix G * ((1 - G) * closedLoopMatrix G' -
          (1 - G) * closedLoopMatrix G) := by
          rw [Matrix.mul_assoc, Matrix.mul_sub]
    _ = closedLoopMatrix G * ((1 - G) * closedLoopMatrix G' - 1) := by
          rw [one_sub_mul_closedLoopMatrix hG]
    _ = closedLoopMatrix G * ((1 - G) * closedLoopMatrix G' -
          (1 - G') * closedLoopMatrix G') := by
          rw [one_sub_mul_closedLoopMatrix hG']
    _ = closedLoopMatrix G * (G' - G) * closedLoopMatrix G' := by
          rw [← Matrix.sub_mul, Matrix.mul_assoc]; congr 2; abel

theorem closedLoopMatrix_sub_closedLoopMatrix_right {G G' : Matrix V V ℂ}
    (hG : IsUnit (1 - G)) (hG' : IsUnit (1 - G')) :
    closedLoopMatrix G' - closedLoopMatrix G =
      closedLoopMatrix G' * (G' - G) * closedLoopMatrix G := by
  have h := closedLoopMatrix_sub_closedLoopMatrix hG' hG
  rw [show closedLoopMatrix G - closedLoopMatrix G' = -(closedLoopMatrix G' - closedLoopMatrix G)
      by abel,
    show G - G' = -(G' - G) by abel, Matrix.mul_neg, Matrix.neg_mul] at h
  exact neg_inj.mp h

theorem closedLoopMatrix_second_order_identity {G G' : Matrix V V ℂ}
    (hG : IsUnit (1 - G)) (hG' : IsUnit (1 - G')) :
    closedLoopMatrix G' - closedLoopMatrix G =
      closedLoopMatrix G * (G' - G) * closedLoopMatrix G +
        closedLoopMatrix G * (G' - G) * closedLoopMatrix G' * (G' - G) * closedLoopMatrix G := by
  have h1 := closedLoopMatrix_sub_closedLoopMatrix hG hG'
  have h2 := closedLoopMatrix_sub_closedLoopMatrix_right hG hG'
  have hT' : closedLoopMatrix G' =
      closedLoopMatrix G + closedLoopMatrix G' * (G' - G) * closedLoopMatrix G :=
    eq_add_of_sub_eq' h2
  conv_lhs => rw [h1, hT']
  simp only [Matrix.mul_add, Matrix.mul_assoc]

theorem globalTransferMatrix_second_order_identity {G G' : Matrix V V ℂ}
    (hG : IsUnit (1 - G)) (hG' : IsUnit (1 - G')) :
    net.globalTransferMatrix G' - net.globalTransferMatrix G =
      net.measurementMatrix * closedLoopMatrix G * (G' - G) * closedLoopMatrix G *
        net.excitationMatrix +
      net.measurementMatrix * closedLoopMatrix G * (G' - G) * closedLoopMatrix G' * (G' - G) *
        closedLoopMatrix G * net.excitationMatrix := by
  have hT := closedLoopMatrix_second_order_identity hG hG'
  have h1 : net.globalTransferMatrix G' - net.globalTransferMatrix G =
      net.measurementMatrix * (closedLoopMatrix G' - closedLoopMatrix G) *
        net.excitationMatrix := by
    simp only [globalTransferMatrix_def, Matrix.mul_sub, Matrix.sub_mul]
  rw [h1, hT]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

private lemma linfty_opNorm_unknownEmbed_le (x : net.unknownEdges → ℂ) :
    ‖net.unknownEmbed x‖ ≤ (Fintype.card V : ℝ) * ‖x‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hnn : (Finset.univ : Finset V).sup (fun i : V ↦ ∑ j : V, ‖net.unknownEmbed x i j‖₊) ≤
      (Fintype.card V : ℝ≥0) * ‖x‖₊ := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hrow : (∑ j : V, ‖net.unknownEmbed x i j‖₊) ≤ ∑ _j : V, ‖x‖₊ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hmem : (j, i) ∈ net.unknownEdges
      · simp only [unknownEmbed_apply, hmem, ↓reduceDIte]
        exact nnNorm_le_pi_nnNorm x ⟨(j, i), hmem⟩
      · simp [hmem]
    simpa [Finset.sum_const, nsmul_eq_mul] using hrow
  exact_mod_cast hnn

private lemma linfty_opNorm_second_order_le (G G' Δ : Matrix V V ℂ) :
    ‖net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G' * Δ *
        closedLoopMatrix G * net.excitationMatrix‖ ≤
      ‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * ‖closedLoopMatrix G'‖ *
        ‖closedLoopMatrix G‖ * ‖net.excitationMatrix‖ * ‖Δ‖ * ‖Δ‖ := by
  calc _ ≤ ‖net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G' * Δ *
          closedLoopMatrix G‖ * ‖net.excitationMatrix‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G' * Δ‖ *
          ‖closedLoopMatrix G‖) * ‖net.excitationMatrix‖ := by
        gcongr; exact Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G'‖ * ‖Δ‖ *
          ‖closedLoopMatrix G‖) * ‖net.excitationMatrix‖ := by
        gcongr; exact Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖net.measurementMatrix * closedLoopMatrix G * Δ‖ * ‖closedLoopMatrix G'‖ * ‖Δ‖ *
          ‖closedLoopMatrix G‖) * ‖net.excitationMatrix‖ := by
        gcongr; exact Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖net.measurementMatrix * closedLoopMatrix G‖ * ‖Δ‖ * ‖closedLoopMatrix G'‖ * ‖Δ‖ *
          ‖closedLoopMatrix G‖) * ‖net.excitationMatrix‖ := by
        gcongr; exact Matrix.linfty_opNorm_mul _ _
    _ ≤ (‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * ‖Δ‖ * ‖closedLoopMatrix G'‖ * ‖Δ‖ *
          ‖closedLoopMatrix G‖) * ‖net.excitationMatrix‖ := by
        gcongr; exact Matrix.linfty_opNorm_mul _ _
    _ = ‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * ‖closedLoopMatrix G'‖ *
          ‖closedLoopMatrix G‖ * ‖net.excitationMatrix‖ * ‖Δ‖ * ‖Δ‖ := by ring

theorem hasFDerivAt_globalTransfer_unknown {G : Matrix V V ℂ}
    (hG : net.IsSupported G) (hunit : IsUnit (1 - G)) :
    let L : (net.unknownEdges → ℂ) →L[ℂ] Matrix net.measuredNodes net.excitedNodes ℂ :=
      ({ toFun := fun h ↦ net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed h *
            closedLoopMatrix G * net.excitationMatrix
         map_add' := fun h₁ h₂ ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c h ↦ by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] } :
        (net.unknownEdges → ℂ) →ₗ[ℂ]
          Matrix net.measuredNodes net.excitedNodes ℂ).toContinuousLinearMap
    HasFDerivAt (fun x ↦ net.globalTransferMatrix (net.knownPart G + net.unknownEmbed x))
      L (net.unknownExtract G) := by
  intro L
  let x₀ := net.unknownExtract G
  have hx₀ : net.knownPart G + net.unknownEmbed x₀ = G := by
    simp [x₀, hG.knownPart_add_unknownPart]
  let φ : (net.unknownEdges → ℂ) → Matrix V V ℂ := fun h ↦ G + net.unknownEmbed h
  have hφ_cont : Continuous φ :=
    continuous_const.add net.unknownEmbed.continuous_of_finiteDimensional
  have hU_nhds : {h : net.unknownEdges → ℂ | IsUnit (1 - φ h)} ∈ 𝓝 0 := by
    refine (isOpen_setOf_isUnit_one_sub.preimage hφ_cont).mem_nhds ?_
    simpa [φ] using hunit
  have hT_cont : ContinuousAt (fun h ↦ closedLoopMatrix (φ h)) 0 := by
    have hcont_at : ContinuousAt (closedLoopMatrix (V := V)) G :=
      continuousOn_closedLoopMatrix.continuousAt
        (isOpen_setOf_isUnit_one_sub.mem_nhds hunit)
    have hG0 : φ 0 = G := by simp [φ]
    rw [← hG0] at hcont_at
    exact hcont_at.comp hφ_cont.continuousAt
  have hT_bd : ∀ᶠ h in 𝓝 (0 : net.unknownEdges → ℂ),
      ‖closedLoopMatrix (φ h)‖ ≤ ‖closedLoopMatrix G‖ + 1 := by
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousAt_iff.mp hT_cont 1 zero_lt_one
    filter_upwards [Metric.ball_mem_nhds (0 : net.unknownEdges → ℂ) hδ₀] with h hh
    have h1 : ‖closedLoopMatrix (φ h) - closedLoopMatrix G‖ < 1 := by
      simpa [φ, dist_eq_norm] using hball₀ hh
    calc ‖closedLoopMatrix (φ h)‖
        = ‖(closedLoopMatrix (φ h) - closedLoopMatrix G) + closedLoopMatrix G‖ := by simp
      _ ≤ ‖closedLoopMatrix (φ h) - closedLoopMatrix G‖ + ‖closedLoopMatrix G‖ := norm_add_le _ _
      _ ≤ 1 + ‖closedLoopMatrix G‖ := by linarith
      _ = ‖closedLoopMatrix G‖ + 1 := add_comm _ _
  let K₁ : ℝ := (Fintype.card V : ℝ)
  let M : ℝ := ‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * (‖closedLoopMatrix G‖ + 1) *
    ‖closedLoopMatrix G‖ * ‖net.excitationMatrix‖ * K₁ * K₁
  have hM_nn : 0 ≤ M := by positivity
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hsmall : ∀ᶠ h in 𝓝 (0 : net.unknownEdges → ℂ), M * ‖h‖ ≤ c := by
    by_cases hM0 : M = 0
    · exact Eventually.of_forall fun _ ↦ by simpa [hM0] using hc.le
    · have hMpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      have hball : Metric.ball (0 : net.unknownEdges → ℂ) (c / M) ∈ 𝓝 0 :=
        Metric.ball_mem_nhds 0 (div_pos hc hMpos)
      filter_upwards [hball] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      exact (mul_le_mul_of_nonneg_left hh.le hM_nn).trans_eq (mul_div_cancel₀ c hM0)
  filter_upwards [hU_nhds, hT_bd, hsmall] with h hh_unit hh_bd hh_sm
  have harg : net.knownPart G + net.unknownEmbed (net.unknownExtract G + h) = φ h := by
    simp [φ, map_add, ← add_assoc, hG.knownPart_add_unknownPart]
  rw [harg, hx₀]
  have hid := net.globalTransferMatrix_second_order_identity hunit hh_unit
  have hdiff : net.globalTransferMatrix (φ h) - net.globalTransferMatrix G - L h =
      net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed h * closedLoopMatrix (φ h) *
        net.unknownEmbed h * closedLoopMatrix G * net.excitationMatrix := by
    have hsub : φ h - G = net.unknownEmbed h := by simp [φ]
    rw [hid, hsub]
    change _ + _ - (net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed h *
        closedLoopMatrix G * net.excitationMatrix) = _
    abel
  have hemb_bd : ‖net.unknownEmbed h‖ ≤ K₁ * ‖h‖ := net.linfty_opNorm_unknownEmbed_le h
  have hnorm_le :
      ‖net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed h * closedLoopMatrix (φ h) *
          net.unknownEmbed h * closedLoopMatrix G * net.excitationMatrix‖ ≤
        M * ‖h‖ * ‖h‖ := by
    calc ‖net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed h * closedLoopMatrix (φ h) *
            net.unknownEmbed h * closedLoopMatrix G * net.excitationMatrix‖
        ≤ ‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * ‖closedLoopMatrix (φ h)‖ *
            ‖closedLoopMatrix G‖ * ‖net.excitationMatrix‖ *
            ‖net.unknownEmbed h‖ * ‖net.unknownEmbed h‖ :=
          net.linfty_opNorm_second_order_le G (φ h) (net.unknownEmbed h)
      _ ≤ ‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * (‖closedLoopMatrix G‖ + 1) *
            ‖closedLoopMatrix G‖ * ‖net.excitationMatrix‖ * (K₁ * ‖h‖) * (K₁ * ‖h‖) := by gcongr
      _ = M * ‖h‖ * ‖h‖ := by dsimp [M]; ring
  calc ‖net.globalTransferMatrix (φ h) - net.globalTransferMatrix G - L h‖
      = ‖net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed h * closedLoopMatrix (φ h) *
          net.unknownEmbed h * closedLoopMatrix G * net.excitationMatrix‖ := by
        convert congrArg norm hdiff
    _ ≤ M * ‖h‖ * ‖h‖ := hnorm_le
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh_sm (norm_nonneg h)

/-- **Local identifiability sufficiency**: if `G` is supported, Schur stable, and `K(G)` has full
column rank `m_∘`, then `net` is locally identifiable at `G`. -/
theorem isLocallyIdentifiableAt_of_rank_eq {G : Matrix V V ℂ} (hG : net.IsSupported G)
    (hstab : IsStableMatrix G) (hrank : (net.sensitivityMatrix G).rank = net.numUnknown) :
    net.IsLocallyIdentifiableAt G := by
  have hunit : IsUnit (1 - G) := hstab.isUnit_one_sub
  let L : (net.unknownEdges → ℂ) →ₗ[ℂ] Matrix net.measuredNodes net.excitedNodes ℂ :=
    { toFun := fun x ↦ net.measurementMatrix * closedLoopMatrix G * net.unknownEmbed x *
        closedLoopMatrix G * net.excitationMatrix
      map_add' := fun x y ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : net.unknownEmbed x = 0 :=
      (net.rank_sensitivityMatrix_eq_iff G).mp hrank (net.unknownEmbed x)
        (net.isUnknownSupported_unknownEmbed x) hx
    exact net.unknownEmbed_injective (h0.trans (map_zero net.unknownEmbed).symm)
  obtain ⟨K₀, hK₀_pos, hanti⟩ := L.injective_iff_antilipschitz.mp hLinj
  have hK₀_real : (0 : ℝ) < (K₀ : ℝ) := NNReal.coe_pos.mpr hK₀_pos
  let C₁ : ℝ := (Fintype.card V : ℝ)
  have hT_cont : ContinuousAt (closedLoopMatrix (V := V)) G :=
    continuousOn_closedLoopMatrix.continuousAt
      (isOpen_setOf_isUnit_one_sub.mem_nhds hunit)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.continuousAt_iff.mp hT_cont 1 zero_lt_one
  let M : ℝ := ‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * (‖closedLoopMatrix G‖ + 1) *
    ‖closedLoopMatrix G‖ * ‖net.excitationMatrix‖
  let δ : ℝ := 1 / ((K₀ : ℝ) * max C₁ 1)
  have hδ : 0 < δ := by positivity
  let ε : ℝ := min ε₁ (if M = 0 then 1 else δ / (2 * M))
  have hε : 0 < ε := by
    refine lt_min hε₁ ?_
    split_ifs with hM
    · exact zero_lt_one
    · have hMpos : 0 < M := lt_of_le_of_ne (by positivity) (Ne.symm hM)
      positivity
  refine ⟨ε, hε, fun G' hG' hstab' hk' hdist hT ↦ ?_⟩
  have hunit' : IsUnit (1 - G') := hstab'.isUnit_one_sub
  have hT'bd : ‖closedLoopMatrix G'‖ ≤ ‖closedLoopMatrix G‖ + 1 := by
    have h1 : dist (closedLoopMatrix G') (closedLoopMatrix G) < 1 :=
      hball₁ (by simpa [dist_eq_norm] using lt_of_lt_of_le hdist (min_le_left _ _))
    rw [dist_eq_norm] at h1
    calc ‖closedLoopMatrix G'‖
        = ‖(closedLoopMatrix G' - closedLoopMatrix G) + closedLoopMatrix G‖ := by simp
      _ ≤ ‖closedLoopMatrix G' - closedLoopMatrix G‖ + ‖closedLoopMatrix G‖ := norm_add_le _ _
      _ ≤ 1 + ‖closedLoopMatrix G‖ := by linarith
      _ = ‖closedLoopMatrix G‖ + 1 := add_comm _ _
  let Δ := G' - G
  have hΔ_unk : Δ = net.unknownPart G' - net.unknownPart G := hG.sub_eq_unknownPart_sub hG' hk'
  have hΔ_supp : net.IsUnknownSupported Δ := by
    rw [hΔ_unk]
    exact (net.isUnknownSupported_unknownPart G').sub (net.isUnknownSupported_unknownPart G)
  let x := net.unknownExtract Δ
  have hx_emb : net.unknownEmbed x = Δ := net.unknownEmbed_unknownExtract hΔ_supp
  have hanti_x : ‖x‖ ≤ (K₀ : ℝ) * ‖L x‖ := ZeroHomClass.bound_of_antilipschitz L hanti x
  have hLx_eq : L x = -(net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G' *
      Δ * closedLoopMatrix G * net.excitationMatrix) := by
    have hid := net.globalTransferMatrix_second_order_identity hunit hunit'
    rw [hT, sub_self] at hid
    have hLΔ : L x = net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G *
        net.excitationMatrix := by
      simp [L, hx_emb]
    rw [hLΔ]
    exact eq_neg_of_add_eq_zero_left hid.symm
  have hLx_norm : ‖L x‖ ≤ M * ‖Δ‖ * ‖Δ‖ := by
    rw [hLx_eq, norm_neg]
    calc ‖net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G' * Δ *
            closedLoopMatrix G * net.excitationMatrix‖
        ≤ ‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * ‖closedLoopMatrix G'‖ *
            ‖closedLoopMatrix G‖ * ‖net.excitationMatrix‖ * ‖Δ‖ * ‖Δ‖ :=
          net.linfty_opNorm_second_order_le G G' Δ
      _ ≤ ‖net.measurementMatrix‖ * ‖closedLoopMatrix G‖ * (‖closedLoopMatrix G‖ + 1) *
            ‖closedLoopMatrix G‖ * ‖net.excitationMatrix‖ * ‖Δ‖ * ‖Δ‖ := by gcongr
      _ = M * ‖Δ‖ * ‖Δ‖ := by ring
  have hΔ_le_x : ‖Δ‖ ≤ max C₁ 1 * ‖x‖ := by
    calc ‖Δ‖ = ‖net.unknownEmbed x‖ := by rw [hx_emb]
      _ ≤ C₁ * ‖x‖ := net.linfty_opNorm_unknownEmbed_le x
      _ ≤ max C₁ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hδΔ_le : δ * ‖Δ‖ ≤ ‖L x‖ := by
    have hmax_pos : 0 < max C₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc δ * ‖Δ‖ = (1 / ((K₀ : ℝ) * max C₁ 1)) * ‖Δ‖ := rfl
      _ ≤ (1 / ((K₀ : ℝ) * max C₁ 1)) * (max C₁ 1 * ‖x‖) := by gcongr
      _ = (1 / (K₀ : ℝ)) * ‖x‖ := by field_simp [hmax_pos.ne']
      _ ≤ ‖L x‖ := by
          rw [one_div_mul_eq_div, div_le_iff₀ hK₀_real, mul_comm]
          exact hanti_x
  have hΔ_zero : Δ = 0 := by
    by_contra hΔ_ne
    have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ_ne
    by_cases hM0 : M = 0
    · have hL0 : ‖L x‖ ≤ 0 := by simpa [hM0] using hLx_norm
      linarith [mul_pos hδ hΔ_pos]
    · have hMpos : 0 < M := lt_of_le_of_ne (by positivity) (Ne.symm hM0)
      have hΔ_lt : ‖Δ‖ < δ / (2 * M) := by
        have h1 : ε ≤ δ / (2 * M) := by simp [ε, hM0]
        exact hdist.trans_le h1
      have h1 : δ * ‖Δ‖ ≤ M * ‖Δ‖ * ‖Δ‖ := hδΔ_le.trans hLx_norm
      have h2 : M * ‖Δ‖ * ‖Δ‖ < M * (δ / (2 * M)) * ‖Δ‖ := by gcongr
      have h3 : M * (δ / (2 * M)) * ‖Δ‖ = (δ / 2) * ‖Δ‖ := by field_simp [hM0]
      linarith [mul_pos hδ hΔ_pos]
  have hunk_eq : net.unknownPart G' - net.unknownPart G = 0 := hΔ_unk ▸ hΔ_zero
  exact sub_eq_zero.mp hunk_eq

end IdentifiabilityAndSensitivity

end DynamicalNetwork

end Papers.arxiv_2309_14892
