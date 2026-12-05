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

public import Papers.arxiv_2309_14892.WalkSeries

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bijective Path Collections, Monomial Repetition, and Polydisc Determinant Expansions

This module develops the combinatorial expansion of `det K(G)` in terms of bijective collections
of paths, monomial edge-multiplicity vectors, finite monomial fibers, signed repetitions, and
convergent multivariate power series on the polydisc under standard Lean axioms.

## Main declarations

* `DynamicalNetwork.Assignation`, `assignExcitation`, `assignMeasurement`, `assignSign`,
  `DynamicalNetwork.det_sensitivitySquareMatrix_eq_sum_assignation`: bijective assignations between
  unknown edges and excitation-measurement pairs, relative assignation signs, and the Leibniz
  determinant formula for `det K(G)`.
* `DynamicalNetwork.BijectivePathCollection`, `evalMonomial`,
  `DynamicalNetwork.BijectivePathCollection.monomial`,
  `DynamicalNetwork.BijectivePathCollection.weight_matrixOfParam_eq_evalMonomial`: bijective
  collections of directed paths, their total walks, monomials, and algebraic weights.
* `DynamicalNetwork.finsetPathCollectionsWithMonomial`, `DynamicalNetwork.IsRealizableMonomial`,
  `DynamicalNetwork.repetition`, `DynamicalNetwork.repetition_change_base`: finite monomial fibers
  `Π_μ`, realizable monomials, and signed repetition counts `r(μ)`.
* `DynamicalNetwork.hasSum_det_sensitivitySquareMatrix_pathCollections`,
  `DynamicalNetwork.hasSum_det_sensitivitySquareMatrix_monomial`,
  `DynamicalNetwork.forall_stableParam_det_sensitivitySquareMatrix_eq_zero_iff`,
  `DynamicalNetwork.exists_stableParam_det_sensitivitySquareMatrix_ne_zero_iff`: polydisc
  expansions of `det K(G)` over path collections and monomials, and the equivalence between
  nonvanishing `det K` on stable parameters and existence of a realizable monomial with nonzero
  repetition.

## Source correspondence

From `arXiv:2309.14892v1`:

* Section IV (`4-combi.tex`), Leibniz determinant expansion (`eq:leibniz_formula`):
  `DynamicalNetwork.Assignation`, `assignExcitation`, `assignMeasurement`, `assignSign`,
  `assignSign_change_base`, `DynamicalNetwork.det_sensitivitySquareMatrix_eq_sum_assignation`.
* Section IV (`4-combi.tex`), Definition 4.1 (`def:pi`) and monomial weights
  (`eq:detK_sum_sigma_pi`):
  `DynamicalNetwork.BijectivePathCollection`, `evalMonomial`,
  `DynamicalNetwork.BijectivePathCollection.assignation`,
  `DynamicalNetwork.BijectivePathCollection.sign`,
  `DynamicalNetwork.BijectivePathCollection.totalWalk`,
  `DynamicalNetwork.BijectivePathCollection.monomial`,
  `DynamicalNetwork.BijectivePathCollection.weight`,
  `DynamicalNetwork.BijectivePathCollection.weight_matrixOfParam_eq_evalMonomial`.
* Section IV (`4-combi.tex`), finite monomial fibers `Π_μ` and repetition `r(μ)`
  (`eq:detK_sum_pi`, `eq:detK_sum_mu`):
  `DynamicalNetwork.finsetPathCollectionsWithMonomial`,
  `DynamicalNetwork.mem_finsetPathCollectionsWithMonomial_iff`,
  `DynamicalNetwork.IsRealizableMonomial`, `DynamicalNetwork.repetition`,
  `DynamicalNetwork.hasSum_det_sensitivitySquareMatrix_pathCollections`,
  `DynamicalNetwork.hasSum_det_sensitivitySquareMatrix_monomial`.
* Section IV (`4-combi.tex`), nonvanishing characterization (`thm:combinatorial_charac` core):
  `DynamicalNetwork.forall_stableParam_det_sensitivitySquareMatrix_eq_zero_iff`,
  `DynamicalNetwork.exists_stableParam_det_sensitivitySquareMatrix_ne_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2309_14892

/-! ### 1. Bijective Assignations and the Leibniz Formula -/

namespace DynamicalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A bijective assignation between unknown edges and excitation-measurement pairs. -/
abbrev Assignation (net : DynamicalNetwork V) : Type _ :=
  net.unknownEdges ≃ net.excitedNodes × net.measuredNodes

end DynamicalNetwork

section Assignations

variable {V : Type*} [Fintype V] [DecidableEq V] {net : DynamicalNetwork V}

/-- The excited node assigned to unknown edge `α` under `σ`. -/
def assignExcitation (σ : net.Assignation) (α : net.unknownEdges) : net.excitedNodes :=
  (σ α).1

theorem assignExcitation_def (σ : net.Assignation) (α : net.unknownEdges) :
    assignExcitation σ α = (σ α).1 := rfl

/-- The measured node assigned to unknown edge `α` under `σ`. -/
def assignMeasurement (σ : net.Assignation) (α : net.unknownEdges) : net.measuredNodes :=
  (σ α).2

theorem assignMeasurement_def (σ : net.Assignation) (α : net.unknownEdges) :
    assignMeasurement σ α = (σ α).2 := rfl

/-- The relative sign of an assignation `σ` with respect to a reference assignation `e`. -/
def assignSign (e σ : net.Assignation) : ℤ :=
  Equiv.Perm.sign (σ.trans e.symm)

theorem assignSign_def (e σ : net.Assignation) :
    assignSign e σ = Equiv.Perm.sign (σ.trans e.symm) := rfl

@[simp]
theorem assignSign_self (e : net.Assignation) : assignSign e e = 1 := by
  simp [assignSign]

theorem assignSign_symm (e₁ e₂ : net.Assignation) :
    assignSign e₁ e₂ = assignSign e₂ e₁ := by
  have hinv : (e₂.trans e₁.symm)⁻¹ = e₁.trans e₂.symm :=
    Equiv.ext fun _ ↦ rfl
  rw [assignSign, ← Equiv.Perm.sign_inv, hinv, assignSign]

theorem assignSign_change_base (e₁ e₂ σ : net.Assignation) :
    assignSign e₁ σ = assignSign e₁ e₂ * assignSign e₂ σ := by
  have hcomp : σ.trans e₁.symm = (e₂.trans e₁.symm) * (σ.trans e₂.symm) :=
    Equiv.ext fun α ↦ by simp [Equiv.Perm.mul_apply]
  rw [assignSign, hcomp, Equiv.Perm.sign_mul]
  simp [assignSign]

@[simp]
theorem assignSign_mul_self (e σ : net.Assignation) :
    assignSign e σ * assignSign e σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ.trans e.symm)) with h | h <;>
    simp [assignSign_def, h]

theorem assignSign_ne_zero (e σ : net.Assignation) : assignSign e σ ≠ 0 := by
  intro h
  have h1 := assignSign_mul_self e σ
  simp [h] at h1

theorem norm_assignSign_cast (e σ : net.Assignation) : ‖(assignSign e σ : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ.trans e.symm)) with h | h <;>
    simp [assignSign_def, h]

end Assignations

namespace DynamicalNetwork

section Leibniz

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- Leibniz expansion of `det K(G)` over all bijective assignations between unknown edges and
excitation-measurement pairs. -/
theorem det_sensitivitySquareMatrix_eq_sum_assignation
    (e : net.Assignation) (G : Matrix V V ℂ) :
    (net.sensitivitySquareMatrix e G).det =
      ∑ σ : net.Assignation, (assignSign e σ : ℂ) *
        ∏ α : net.unknownEdges,
          closedLoopMatrix G (assignMeasurement σ α).1 α.1.2 *
            closedLoopMatrix G α.1.1 (assignExcitation σ α).1 := by
  rw [Matrix.det_apply]
  let Φ : Equiv.Perm net.unknownEdges ≃ net.Assignation :=
    { toFun := fun τ ↦ τ.trans e
      invFun := fun σ ↦ σ.trans e.symm
      left_inv := fun τ ↦ Equiv.ext fun α ↦ e.symm_apply_apply (τ α)
      right_inv := fun σ ↦ Equiv.ext fun α ↦ e.apply_symm_apply (σ α) }
  refine Fintype.sum_equiv Φ _ _ fun τ ↦ ?_
  simp only [Φ, Equiv.coe_fn_mk, Units.smul_def, zsmul_eq_mul]
  congr 1
  · have hτ : (τ.trans e).trans e.symm = τ := Equiv.ext fun α ↦ e.symm_apply_apply (τ α)
    rw [assignSign_def, hτ]
  · refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [net.sensitivitySquareMatrix_apply, mul_comm]
    rfl

end Leibniz

end DynamicalNetwork

/-! ### 2. Bijective Path Collections and Monomials -/

/-- Evaluate a finitely supported edge-multiplicity monomial `μ` at edge parameters `par`. -/
def evalMonomial {ι : Type*} [Fintype ι] (μ : ι →₀ ℕ) (par : ι → ℂ) : ℂ :=
  ∏ ed : ι, par ed ^ μ ed

theorem evalMonomial_def {ι : Type*} [Fintype ι] (μ : ι →₀ ℕ) (par : ι → ℂ) :
    evalMonomial μ par = ∏ ed : ι, par ed ^ μ ed := rfl

@[simp]
theorem evalMonomial_zero {ι : Type*} [Fintype ι] (par : ι → ℂ) :
    evalMonomial (0 : ι →₀ ℕ) par = 1 := by
  simp [evalMonomial]

@[simp]
theorem evalMonomial_add {ι : Type*} [Fintype ι] (μ₁ μ₂ : ι →₀ ℕ) (par : ι → ℂ) :
    evalMonomial (μ₁ + μ₂) par = evalMonomial μ₁ par * evalMonomial μ₂ par := by
  simp [evalMonomial, pow_add, Finset.prod_mul_distrib]

theorem norm_evalMonomial_le {ι : Type*} [Fintype ι] (μ : ι →₀ ℕ) {par : ι → ℂ} {r : ℝ}
    (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    ‖evalMonomial μ par‖ ≤ r ^ ∑ ed : ι, μ ed := by
  rw [evalMonomial_def, norm_prod]
  calc ∏ ed : ι, ‖par ed ^ μ ed‖
      = ∏ ed : ι, ‖par ed‖ ^ μ ed := by simp
    _ ≤ ∏ ed : ι, r ^ μ ed := by
        gcongr with ed _
        exact hpar ed
    _ = r ^ ∑ ed : ι, μ ed := Finset.prod_pow_eq_pow_sum Finset.univ (fun ed ↦ μ ed) r

namespace DynamicalNetwork

section PathCollections

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A bijective collection of paths in `net`: for each unknown edge `α`, a pair of walks
connecting an excited node `startNode α` to the source of `α` and the target of `α` to a
measured node `endNode α`, such that the induced map `α ↦ (startNode α, endNode α)` is
bijective. -/
@[ext]
structure BijectivePathCollection (net : DynamicalNetwork V) where
  /-- Excited starting node assigned to each unknown edge `α`. -/
  startNode : net.unknownEdges → net.excitedNodes
  /-- Measured ending node assigned to each unknown edge `α`. -/
  endNode : net.unknownEdges → net.measuredNodes
  /-- Directed walk in `net` from `(startNode α).1` to the source `α.1.1` of `α`. -/
  prefixWalk : ∀ α : net.unknownEdges, net.NetworkWalk (startNode α).1 α.1.1
  /-- Directed walk in `net` from the target `α.1.2` of `α` to `(endNode α).1`. -/
  suffixWalk : ∀ α : net.unknownEdges, net.NetworkWalk α.1.2 (endNode α).1
  bijective : Function.Bijective (fun α ↦ (startNode α, endNode α))

namespace BijectivePathCollection

variable {net : DynamicalNetwork V} (π : net.BijectivePathCollection)

/-- The bijective assignation induced by a bijective path collection. -/
noncomputable def assignation : net.Assignation :=
  Equiv.ofBijective (fun α ↦ (π.startNode α, π.endNode α)) π.bijective

@[simp, grind =]
theorem assignation_apply (α : net.unknownEdges) :
    π.assignation α = (π.startNode α, π.endNode α) := rfl

@[simp, grind =]
theorem assignExcitation_assignation (α : net.unknownEdges) :
    assignExcitation π.assignation α = π.startNode α := rfl

@[simp, grind =]
theorem assignMeasurement_assignation (α : net.unknownEdges) :
    assignMeasurement π.assignation α = π.endNode α := rfl

/-- The sign of a bijective path collection `π` relative to a reference assignation `e`. -/
noncomputable def sign (e : net.Assignation) : ℤ :=
  assignSign e π.assignation

theorem sign_def (e : net.Assignation) : π.sign e = assignSign e π.assignation := rfl

theorem sign_change_base (e₁ e₂ : net.Assignation) :
    π.sign e₁ = assignSign e₁ e₂ * π.sign e₂ :=
  assignSign_change_base e₁ e₂ π.assignation

@[simp]
theorem sign_mul_self (e : net.Assignation) : π.sign e * π.sign e = 1 :=
  assignSign_mul_self e π.assignation

theorem sign_ne_zero (e : net.Assignation) : π.sign e ≠ 0 :=
  assignSign_ne_zero e π.assignation

theorem norm_sign_cast (e : net.Assignation) : ‖(π.sign e : ℂ)‖ = 1 :=
  norm_assignSign_cast e π.assignation

/-- The full directed walk from `(π.startNode α).1` to `(π.endNode α).1` traversing
`prefixWalk α`, the unknown edge `α`, and `suffixWalk α`. -/
def totalWalk (α : net.unknownEdges) :
    net.NetworkWalk (π.startNode α).1 (π.endNode α).1 :=
  TauCeti.ArrowWalk.comp
    (TauCeti.ArrowWalk.cons (π.prefixWalk α) ⟨net.mem_allEdges_iff.mpr (Or.inr α.2)⟩)
    (π.suffixWalk α)

@[simp]
theorem walkEdgeCount_totalWalk (α : net.unknownEdges) :
    net.walkEdgeCount (π.totalWalk α) =
      net.walkEdgeCount (π.prefixWalk α) +
        Finsupp.single ⟨α.1, net.mem_allEdges_iff.mpr (Or.inr α.2)⟩ 1 +
        net.walkEdgeCount (π.suffixWalk α) := by
  simp [totalWalk]

@[simp]
theorem length_totalWalk (α : net.unknownEdges) :
    (π.totalWalk α).length = (π.prefixWalk α).length + 1 + (π.suffixWalk α).length := by
  simp only [← TauCeti.ArrowWalk.length_arrows, totalWalk, TauCeti.ArrowWalk.arrows_comp,
    TauCeti.ArrowWalk.arrows_cons, List.length_append, List.length_singleton]

/-- The edge-multiplicity monomial `μ(π)` recording how many times each edge is traversed in the
prefix and suffix walks of `π`. -/
noncomputable def monomial : net.allEdges →₀ ℕ :=
  ∑ α : net.unknownEdges, (net.walkEdgeCount (π.prefixWalk α) + net.walkEdgeCount (π.suffixWalk α))

theorem monomial_def :
    π.monomial =
      ∑ α : net.unknownEdges,
        (net.walkEdgeCount (π.prefixWalk α) + net.walkEdgeCount (π.suffixWalk α)) := rfl

@[simp, grind =]
theorem monomial_apply (ed : net.allEdges) :
    π.monomial ed =
      ∑ α : net.unknownEdges,
        (net.walkEdgeCount (π.prefixWalk α) ed + net.walkEdgeCount (π.suffixWalk α) ed) := by
  simp [monomial]

theorem sum_monomial :
    ∑ ed : net.allEdges, π.monomial ed =
      ∑ α : net.unknownEdges, ((π.prefixWalk α).length + (π.suffixWalk α).length) := by
  simp_rw [monomial_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_add_distrib, net.sum_walkEdgeCount, net.sum_walkEdgeCount]

theorem length_prefixWalk_le_sum_monomial (α : net.unknownEdges) :
    (π.prefixWalk α).length ≤ ∑ ed : net.allEdges, π.monomial ed := by
  rw [π.sum_monomial]
  have hsingle :
      (π.prefixWalk α).length + (π.suffixWalk α).length ≤
        ∑ α' : net.unknownEdges, ((π.prefixWalk α').length + (π.suffixWalk α').length) :=
    Finset.single_le_sum
      (f := fun α' : net.unknownEdges ↦ (π.prefixWalk α').length + (π.suffixWalk α').length)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
  exact (Nat.le_add_right _ _).trans hsingle

theorem length_suffixWalk_le_sum_monomial (α : net.unknownEdges) :
    (π.suffixWalk α).length ≤ ∑ ed : net.allEdges, π.monomial ed := by
  rw [π.sum_monomial]
  have hsingle :
      (π.prefixWalk α).length + (π.suffixWalk α).length ≤
        ∑ α' : net.unknownEdges, ((π.prefixWalk α').length + (π.suffixWalk α').length) :=
    Finset.single_le_sum
      (f := fun α' : net.unknownEdges ↦ (π.prefixWalk α').length + (π.suffixWalk α').length)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
  exact (Nat.le_add_left _ _).trans hsingle

/-- The matrix weight of a bijective path collection `π` at `G`. -/
def weight (G : Matrix V V ℂ) : ℂ :=
  ∏ α : net.unknownEdges, net.walkWeight G (π.suffixWalk α) * net.walkWeight G (π.prefixWalk α)

theorem weight_def (G : Matrix V V ℂ) :
    π.weight G =
      ∏ α : net.unknownEdges,
        net.walkWeight G (π.suffixWalk α) * net.walkWeight G (π.prefixWalk α) := rfl

/-- For `G = net.matrixOfParam par`, the weight of `π` equals `evalMonomial π.monomial par`. -/
@[simp]
theorem weight_matrixOfParam_eq_evalMonomial (par : net.allEdges → ℂ) :
    π.weight (net.matrixOfParam par) = evalMonomial π.monomial par := by
  rw [weight_def, evalMonomial_def]
  simp_rw [net.walkWeight_matrixOfParam, ← Finset.prod_mul_distrib, ← pow_add]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ed _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [monomial_apply]
  refine Finset.sum_congr rfl fun α _ ↦ add_comm _ _

theorem norm_weight_matrixOfParam_le {par : net.allEdges → ℂ} {r : ℝ}
    (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    ‖π.weight (net.matrixOfParam par)‖ ≤ r ^ ∑ ed : net.allEdges, π.monomial ed := by
  rw [π.weight_matrixOfParam_eq_evalMonomial]
  exact norm_evalMonomial_le π.monomial hpar

end BijectivePathCollection

end PathCollections

/-! ### 3. Finite Monomial Fibers and Signed Repetitions -/

section MonomialFibers

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- Finite set of directed walks from `u` to `v` in `net` of length at most `N`. -/
noncomputable def finsetWalkLengthLe (u v : V) (N : ℕ) : Finset (net.NetworkWalk u v) := by
  classical
  exact (Finset.range (N + 1)).biUnion fun k ↦ net.toDigraph.finsetWalkLength k u v

@[simp, grind =]
theorem mem_finsetWalkLengthLe_iff {u v : V} {N : ℕ} {p : net.NetworkWalk u v} :
    p ∈ net.finsetWalkLengthLe u v N ↔ p.length ≤ N := by
  classical
  simp only [finsetWalkLengthLe, Finset.mem_biUnion, Finset.mem_range,
    Digraph.mem_finsetWalkLength_iff, Nat.lt_succ_iff]
  exact ⟨fun ⟨k, hk, hlen⟩ ↦ hlen ▸ hk, fun hle ↦ ⟨p.length, hle, rfl⟩⟩

/-- Canonical decomposition of a bijective path collection into its assignation and its family
of prefix-suffix walk pairs. -/
noncomputable def bijectivePathCollectionEquivSigma :
    net.BijectivePathCollection ≃
      Σ σ : net.Assignation,
        ∀ α : net.unknownEdges,
          net.NetworkWalk (assignExcitation σ α).1 α.1.1 ×
            net.NetworkWalk α.1.2 (assignMeasurement σ α).1 where
  toFun π := ⟨π.assignation, fun α ↦ (π.prefixWalk α, π.suffixWalk α)⟩
  invFun x :=
    { startNode := assignExcitation x.1
      endNode := assignMeasurement x.1
      prefixWalk := fun α ↦ (x.2 α).1
      suffixWalk := fun α ↦ (x.2 α).2
      bijective := by
        simpa [assignExcitation, assignMeasurement, Prod.mk.eta] using x.1.bijective }
  left_inv π := rfl
  right_inv x := by
    rcases x with ⟨σ, f⟩
    refine Sigma.ext ?_ ?_
    · ext α <;> rfl
    · exact HEq.rfl

/-- Finite set of bijective path collections whose prefix and suffix walks all have length at
most `N`. -/
noncomputable def finsetPathCollectionsLengthLe (N : ℕ) :
    Finset net.BijectivePathCollection := by
  classical
  exact ((Finset.univ : Finset net.Assignation).sigma fun σ ↦
    Fintype.piFinset fun α : net.unknownEdges ↦
      net.finsetWalkLengthLe (assignExcitation σ α).1 α.1.1 N ×ˢ
        net.finsetWalkLengthLe α.1.2 (assignMeasurement σ α).1 N).map
    net.bijectivePathCollectionEquivSigma.symm.toEmbedding

theorem mem_finsetPathCollectionsLengthLe_iff {N : ℕ} {π : net.BijectivePathCollection} :
    π ∈ net.finsetPathCollectionsLengthLe N ↔
      ∀ α : net.unknownEdges, (π.prefixWalk α).length ≤ N ∧ (π.suffixWalk α).length ≤ N := by
  classical
  simp only [finsetPathCollectionsLengthLe, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
    Fintype.mem_piFinset, Finset.mem_product, mem_finsetWalkLengthLe_iff, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨σ, f⟩, hf, hπ⟩
    intro α
    have hα := hf α
    subst hπ
    exact hα
  · intro hlen
    refine ⟨net.bijectivePathCollectionEquivSigma π, hlen, ?_⟩
    exact net.bijectivePathCollectionEquivSigma.left_inv π

/-- The finite set `Π_μ` of all bijective path collections having monomial `μ`. -/
noncomputable def finsetPathCollectionsWithMonomial (μ : net.allEdges →₀ ℕ) :
    Finset net.BijectivePathCollection := by
  classical
  exact (net.finsetPathCollectionsLengthLe (∑ ed : net.allEdges, μ ed)).filter
    fun π ↦ π.monomial = μ

@[simp, grind =]
theorem mem_finsetPathCollectionsWithMonomial_iff {μ : net.allEdges →₀ ℕ}
    {π : net.BijectivePathCollection} :
    π ∈ net.finsetPathCollectionsWithMonomial μ ↔ π.monomial = μ := by
  classical
  simp only [finsetPathCollectionsWithMonomial, Finset.mem_filter,
    mem_finsetPathCollectionsLengthLe_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun α ↦ ?_, h⟩⟩
  rw [← h]
  exact ⟨π.length_prefixWalk_le_sum_monomial α, π.length_suffixWalk_le_sum_monomial α⟩

/-- A monomial `μ` is realizable (`μ ∈ M`) if at least one bijective path collection has
monomial `μ`. -/
def IsRealizableMonomial (μ : net.allEdges →₀ ℕ) : Prop :=
  (net.finsetPathCollectionsWithMonomial μ).Nonempty

theorem isRealizableMonomial_def (μ : net.allEdges →₀ ℕ) :
    net.IsRealizableMonomial μ ↔ (net.finsetPathCollectionsWithMonomial μ).Nonempty := Iff.rfl

theorem isRealizableMonomial_iff_exists (μ : net.allEdges →₀ ℕ) :
    net.IsRealizableMonomial μ ↔ ∃ π : net.BijectivePathCollection, π.monomial = μ := by
  simp [isRealizableMonomial_def, Finset.Nonempty, mem_finsetPathCollectionsWithMonomial_iff]

/-- The signed repetition `r(μ) = ∑ π ∈ Π_μ, sgn(π)` of monomial `μ` relative to reference
assignation `e`. -/
noncomputable def repetition (e : net.Assignation) (μ : net.allEdges →₀ ℕ) : ℤ :=
  ∑ π ∈ net.finsetPathCollectionsWithMonomial μ, π.sign e

theorem repetition_def (e : net.Assignation) (μ : net.allEdges →₀ ℕ) :
    net.repetition e μ = ∑ π ∈ net.finsetPathCollectionsWithMonomial μ, π.sign e := rfl

theorem repetition_change_base (e₁ e₂ : net.Assignation) (μ : net.allEdges →₀ ℕ) :
    net.repetition e₁ μ = assignSign e₁ e₂ * net.repetition e₂ μ := by
  simp only [repetition_def, BijectivePathCollection.sign_change_base _ e₁ e₂, Finset.mul_sum]

theorem repetition_eq_zero_of_not_isRealizableMonomial {μ : net.allEdges →₀ ℕ}
    (hμ : ¬ net.IsRealizableMonomial μ) (e : net.Assignation) :
    net.repetition e μ = 0 := by
  rw [isRealizableMonomial_def, Finset.not_nonempty_iff_eq_empty] at hμ
  simp [repetition_def, hμ]

theorem isRealizableMonomial_of_repetition_ne_zero {e : net.Assignation} {μ : net.allEdges →₀ ℕ}
    (h : net.repetition e μ ≠ 0) : net.IsRealizableMonomial μ := by
  by_contra hnot
  exact h (net.repetition_eq_zero_of_not_isRealizableMonomial hnot e)

end MonomialFibers

end DynamicalNetwork

/-! ### 4. Polydisc Expansions and Combinatorial Nonvanishing Characterization -/

section PolydiscExpansions

private def insertPiEquiv {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (a : ι) (s : Finset ι) (ha : a ∉ s) :
    (∀ i : ↥(insert a s), X i.1) ≃ X a × (∀ i : ↥s, X i.1) where
  toFun g := (g ⟨a, Finset.mem_insert_self a s⟩, fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun := fun p ⟨i, hi⟩ ↦
    if h : i = a then h.symm ▸ p.1 else p.2 ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
  left_inv g := funext fun ⟨x, hx⟩ ↦ by
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]
  right_inv := fun ⟨xa, hs⟩ ↦ Prod.ext (by simp) (funext fun ⟨x, hx⟩ ↦ by
    have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
    simp [hxa])

private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (a : ι) (s : Finset ι) (ha : a ∉ s) (g : ∀ i : ↥(insert a s), X i.1) :
    (insertPiEquiv a s ha g).1 = g ⟨a, Finset.mem_insert_self a s⟩ := rfl

private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (a : ι) (s : Finset ι) (ha : a ∉ s) (g : ∀ i : ↥(insert a s), X i.1) (i : ↥s) :
    (insertPiEquiv a s ha g).2 i = g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private def insertOptionEquiv {ι : Type*} [DecidableEq ι]
    (a : ι) (s : Finset ι) (ha : a ∉ s) :
    ↥(insert a s) ≃ Option ↥s where
  toFun := fun ⟨i, hi⟩ ↦
    if h : i = a then none else some ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
  invFun := fun o ↦ match o with
    | none => ⟨a, Finset.mem_insert_self a s⟩
    | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
  left_inv := fun ⟨i, hi⟩ ↦ by
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv := fun o ↦ by
    cases o with
    | none => simp
    | some i =>
      have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
      simp [hne]

private lemma insertOptionEquiv_symm_none {ι : Type*} [DecidableEq ι]
    (a : ι) (s : Finset ι) (ha : a ∉ s) :
    (insertOptionEquiv a s ha).symm none = ⟨a, Finset.mem_insert_self a s⟩ := rfl

private lemma insertOptionEquiv_symm_some {ι : Type*} [DecidableEq ι]
    (a : ι) (s : Finset ι) (ha : a ∉ s) (i : ↥s) :
    (insertOptionEquiv a s ha).symm (some i) = ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private def insertSigmaEquiv {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (a : ι) (s : Finset ι) (ha : a ∉ s) :
    X a ⊕ (Σ i : ↥s, X i.1) ≃ (Σ i : ↥(insert a s), X i.1) where
  toFun := fun x ↦ match x with
    | Sum.inl c => ⟨⟨a, Finset.mem_insert_self a s⟩, c⟩
    | Sum.inr ⟨⟨i, hi⟩, c⟩ => ⟨⟨i, Finset.mem_insert_of_mem hi⟩, c⟩
  invFun := fun ⟨⟨i, hi⟩, c⟩ ↦
    if h : i = a then Sum.inl (h ▸ c)
    else Sum.inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩, c⟩
  left_inv := fun x ↦ by
    cases x with
    | inl c => simp
    | inr p =>
      rcases p with ⟨⟨i, hi⟩, c⟩
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [hne]
  right_inv := fun ⟨⟨i, hi⟩, c⟩ ↦ by
    by_cases h : i = a
    · subst h; simp
    · simp [h]

private lemma hasSum_finset_pi_prod {ι : Type*} {X : ι → Type*}
    {f : ∀ i : ι, X i → ℂ} {L : ι → ℂ}
    (hnorm : ∀ i, Summable (fun x : X i ↦ ‖f i x‖))
    (hsum : ∀ i, HasSum (f i) (L i)) :
    ∀ s : Finset ι,
      Summable (fun g : (∀ i : ↥s, X i.1) ↦ ‖∏ i : ↥s, f i.1 (g i)‖) ∧
        HasSum (fun g : (∀ i : ↥s, X i.1) ↦ ∏ i : ↥s, f i.1 (g i)) (∏ i ∈ s, L i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    have : Unique (∀ i : ↥(∅ : Finset ι), X i.1) :=
      { default := fun i ↦ (Finset.notMem_empty i.1 i.2).elim
        uniq := fun g ↦ funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim }
    simp [Finset.prod_empty]
  | @insert a s ha ih =>
    rcases ih with ⟨ih_norm, ih_sum⟩
    let e := insertPiEquiv (X := X) a s ha
    let eIdx := insertOptionEquiv a s ha
    have hprod_eq : ∀ g : (∀ i : ↥(insert a s), X i.1),
        (∏ i : ↥(insert a s), f i.1 (g i)) =
          f a (e g).1 * ∏ i : ↥s, f i.1 ((e g).2 i) := by
      intro g
      have hpe := Fintype.prod_equiv eIdx.symm
        (fun o : Option ↥s ↦ f (eIdx.symm o).1 (g (eIdx.symm o)))
        (fun i : ↥(insert a s) ↦ f i.1 (g i))
        (fun _ ↦ rfl)
      rw [← hpe, Fintype.prod_option]
      dsimp only [eIdx, e]
      rw [insertOptionEquiv_symm_none, insertPiEquiv_fst]
      simp_rw [insertOptionEquiv_symm_some, insertPiEquiv_snd]
    have hF_norm : Summable (fun p : X a × (∀ i : ↥s, X i.1) ↦
        ‖f a p.1 * ∏ i : ↥s, f i.1 (p.2 i)‖) :=
      Summable.mul_norm (R := ℂ) (f := f a)
        (g := fun q : (∀ i : ↥s, X i.1) ↦ ∏ i : ↥s, f i.1 (q i)) (hnorm a) ih_norm
    have hF_summ : Summable (fun p : X a × (∀ i : ↥s, X i.1) ↦
        f a p.1 * ∏ i : ↥s, f i.1 (p.2 i)) :=
      summable_mul_of_summable_norm (R := ℂ) (f := f a)
        (g := fun q : (∀ i : ↥s, X i.1) ↦ ∏ i : ↥s, f i.1 (q i)) (hnorm a) ih_norm
    have hF_sum : HasSum (fun p : X a × (∀ i : ↥s, X i.1) ↦
        f a p.1 * ∏ i : ↥s, f i.1 (p.2 i)) (L a * ∏ i ∈ s, L i) :=
      (hsum a).mul ih_sum hF_summ
    refine ⟨?_, ?_⟩
    · exact ((e.summable_iff).mpr hF_norm).congr fun g ↦ congrArg norm (hprod_eq g).symm
    · rw [Finset.prod_insert ha]
      exact ((e.hasSum_iff).mpr hF_sum).congr_fun fun g ↦ hprod_eq g

private lemma hasSum_fintype_pi_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    {f : ∀ i : ι, X i → ℂ} {L : ι → ℂ}
    (hnorm : ∀ i, Summable (fun x : X i ↦ ‖f i x‖))
    (hsum : ∀ i, HasSum (f i) (L i)) :
    Summable (fun g : (∀ i : ι, X i) ↦ ‖∏ i : ι, f i (g i)‖) ∧
      HasSum (fun g : (∀ i : ι, X i) ↦ ∏ i : ι, f i (g i)) (∏ i : ι, L i) := by
  rcases hasSum_finset_pi_prod hnorm hsum Finset.univ with ⟨hn, hs⟩
  let e : (∀ i : ι, X i) ≃ (∀ i : ↥(Finset.univ : Finset ι), X i.1) :=
    { toFun := fun g i ↦ g i.1
      invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eIdx : ↥(Finset.univ : Finset ι) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hprod : ∀ g : (∀ i : ι, X i),
      (∏ i : ↥(Finset.univ : Finset ι), f i.1 (e g i)) = ∏ i : ι, f i (g i) := fun g ↦
    Fintype.prod_equiv eIdx _ _ fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · exact ((e.summable_iff).mpr hn).congr fun g ↦ congrArg norm (hprod g)
  · exact ((e.hasSum_iff).mpr hs).congr_fun fun g ↦ (hprod g).symm

private lemma hasSum_sigma_of_fintype {ι : Type*} [Fintype ι] {X : ι → Type*}
    {f : (Σ i : ι, X i) → ℂ} {L : ι → ℂ}
    (hnorm : ∀ i, Summable (fun x : X i ↦ ‖f ⟨i, x⟩‖))
    (hsum : ∀ i, HasSum (fun x : X i ↦ f ⟨i, x⟩) (L i)) :
    Summable (fun p : (Σ i : ι, X i) ↦ ‖f p‖) ∧ HasSum f (∑ i : ι, L i) := by
  classical
  have hfin : ∀ s : Finset ι,
      Summable (fun p : (Σ i : ↥s, X i.1) ↦ ‖f ⟨p.1.1, p.2⟩‖) ∧
        HasSum (fun p : (Σ i : ↥s, X i.1) ↦ f ⟨p.1.1, p.2⟩) (∑ i ∈ s, L i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty (Σ i : ↥(∅ : Finset ι), X i.1) := ⟨fun p ↦ Finset.notMem_empty p.1.1 p.1.2⟩
      simp
    | @insert a s ha ih =>
      rcases ih with ⟨ih_norm, ih_sum⟩
      let e := insertSigmaEquiv (X := X) a s ha
      have hsum_lr : HasSum ((fun p : (Σ i : ↥(insert a s), X i.1) ↦ f ⟨p.1.1, p.2⟩) ∘ e)
          (L a + ∑ i ∈ s, L i) :=
        HasSum.sum ((hsum a).congr_fun fun _ ↦ rfl) (ih_sum.congr_fun fun _ ↦ rfl)
      have hnorm_lr :
          Summable ((fun p : (Σ i : ↥(insert a s), X i.1) ↦ ‖f ⟨p.1.1, p.2⟩‖) ∘ e) :=
        Summable.sum _ ((hnorm a).congr fun _ ↦ rfl) (ih_norm.congr fun _ ↦ rfl)
      rw [Finset.sum_insert ha]
      exact ⟨e.summable_iff.mp hnorm_lr, e.hasSum_iff.mp hsum_lr⟩
  rcases hfin Finset.univ with ⟨hn, hs⟩
  let eUniv : (Σ i : ι, X i) ≃ (Σ i : ↥(Finset.univ : Finset ι), X i.1) :=
    { toFun := fun p ↦ ⟨⟨p.1, Finset.mem_univ p.1⟩, p.2⟩
      invFun := fun p ↦ ⟨p.1.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨(eUniv.summable_iff).mpr hn, (eUniv.hasSum_iff).mpr hs⟩

end PolydiscExpansions

namespace DynamicalNetwork

section PolydiscSeries

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

private lemma hasSum_sigma_pathCollections_of_bound (e : net.Assignation)
    {par : net.allEdges → ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (Fintype.card V : ℝ) * r < 1) (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    Summable (fun p : (Σ σ : net.Assignation,
        ∀ α : net.unknownEdges,
          net.NetworkWalk (assignExcitation σ α).1 α.1.1 ×
            net.NetworkWalk α.1.2 (assignMeasurement σ α).1) ↦
      ‖(assignSign e p.1 : ℂ) * ∏ α : net.unknownEdges,
        net.walkWeight (net.matrixOfParam par) (p.2 α).2 *
          net.walkWeight (net.matrixOfParam par) (p.2 α).1‖) ∧
      HasSum (fun p : (Σ σ : net.Assignation,
          ∀ α : net.unknownEdges,
            net.NetworkWalk (assignExcitation σ α).1 α.1.1 ×
              net.NetworkWalk α.1.2 (assignMeasurement σ α).1) ↦
        (assignSign e p.1 : ℂ) * ∏ α : net.unknownEdges,
          net.walkWeight (net.matrixOfParam par) (p.2 α).2 *
            net.walkWeight (net.matrixOfParam par) (p.2 α).1)
        (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det := by
  let X : net.Assignation → Type _ := fun σ ↦
    ∀ α : net.unknownEdges,
      net.NetworkWalk (assignExcitation σ α).1 α.1.1 ×
        net.NetworkWalk α.1.2 (assignMeasurement σ α).1
  let F : (Σ σ : net.Assignation, X σ) → ℂ := fun p ↦
    (assignSign e p.1 : ℂ) * ∏ α : net.unknownEdges,
      net.walkWeight (net.matrixOfParam par) (p.2 α).2 *
        net.walkWeight (net.matrixOfParam par) (p.2 α).1
  let L : net.Assignation → ℂ := fun σ ↦
    (assignSign e σ : ℂ) * ∏ α : net.unknownEdges,
      closedLoopMatrix (net.matrixOfParam par) (assignMeasurement σ α).1 α.1.2 *
        closedLoopMatrix (net.matrixOfParam par) α.1.1 (assignExcitation σ α).1
  have hfiber : ∀ σ : net.Assignation,
      Summable (fun f : X σ ↦ ‖F ⟨σ, f⟩‖) ∧ HasSum (fun f : X σ ↦ F ⟨σ, f⟩) (L σ) := by
    intro σ
    let Xα : net.unknownEdges → Type _ := fun α ↦
      net.NetworkWalk (assignExcitation σ α).1 α.1.1 ×
        net.NetworkWalk α.1.2 (assignMeasurement σ α).1
    let fα : ∀ α : net.unknownEdges, Xα α → ℂ := fun _ pq ↦
      net.walkWeight (net.matrixOfParam par) pq.2 *
        net.walkWeight (net.matrixOfParam par) pq.1
    let Lα : net.unknownEdges → ℂ := fun α ↦
      closedLoopMatrix (net.matrixOfParam par) (assignMeasurement σ α).1 α.1.2 *
        closedLoopMatrix (net.matrixOfParam par) α.1.1 (assignExcitation σ α).1
    have hα_norm : ∀ α : net.unknownEdges, Summable (fun pq : Xα α ↦ ‖fα α pq‖) := by
      intro α
      have h1 := net.summable_norm_walkWeight_matrixOfParam_of_bound hr0 hr hpar
        α.1.2 (assignMeasurement σ α).1
      have h2 := net.summable_norm_walkWeight_matrixOfParam_of_bound hr0 hr hpar
        (assignExcitation σ α).1 α.1.1
      exact ((Equiv.prodComm _ _).summable_iff).mpr (h1.mul_norm h2)
    have hα_sum : ∀ α : net.unknownEdges, HasSum (fα α) (Lα α) := by
      intro α
      have h1_norm := net.summable_norm_walkWeight_matrixOfParam_of_bound hr0 hr hpar
        α.1.2 (assignMeasurement σ α).1
      have h2_norm := net.summable_norm_walkWeight_matrixOfParam_of_bound hr0 hr hpar
        (assignExcitation σ α).1 α.1.1
      have h1 := net.hasSum_walkWeight_matrixOfParam_of_bound hr0 hr hpar
        α.1.2 (assignMeasurement σ α).1
      have h2 := net.hasSum_walkWeight_matrixOfParam_of_bound hr0 hr hpar
        (assignExcitation σ α).1 α.1.1
      have hm := h1.mul h2 (summable_mul_of_summable_norm h1_norm h2_norm)
      exact ((Equiv.prodComm _ _).hasSum_iff).mpr hm
    rcases hasSum_fintype_pi_prod (f := fα) (L := Lα) hα_norm hα_sum with ⟨hpi_norm, hpi_sum⟩
    refine ⟨?_, ?_⟩
    · refine hpi_norm.congr fun f ↦ ?_
      dsimp only [F]
      rw [norm_mul, norm_assignSign_cast, one_mul]
    · exact hpi_sum.mul_left (assignSign e σ : ℂ)
  rcases hasSum_sigma_of_fintype (X := X) (f := F) (L := L)
      (fun σ ↦ (hfiber σ).1) (fun σ ↦ (hfiber σ).2) with ⟨hsn, hss⟩
  rw [← net.det_sensitivitySquareMatrix_eq_sum_assignation e (net.matrixOfParam par)] at hss
  exact ⟨hsn, hss⟩

/-- Absolute summability of monomial weights over all bijective path collections on any polydisc
`∀ ed, ‖par ed‖ ≤ r` with `|V| * r < 1`. -/
theorem summable_norm_bijectivePathCollection_of_bound {par : net.allEdges → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1) (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    Summable (fun π : net.BijectivePathCollection ↦ ‖evalMonomial π.monomial par‖) := by
  by_cases hEmpty : IsEmpty net.Assignation
  · have : IsEmpty net.BijectivePathCollection := ⟨fun π ↦ hEmpty.false π.assignation⟩
    exact summable_empty
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨e⟩ := hEmpty
    have hs := (net.hasSum_sigma_pathCollections_of_bound e hr0 hr hpar).1
    have hpi := (net.bijectivePathCollectionEquivSigma.summable_iff).mpr hs
    refine hpi.congr fun π ↦ ?_
    change ‖(assignSign e π.assignation : ℂ) * ∏ α : net.unknownEdges,
        net.walkWeight (net.matrixOfParam par) (π.suffixWalk α) *
          net.walkWeight (net.matrixOfParam par) (π.prefixWalk α)‖ =
      ‖evalMonomial π.monomial par‖
    rw [← BijectivePathCollection.weight_def, π.weight_matrixOfParam_eq_evalMonomial, norm_mul,
      norm_assignSign_cast, one_mul]

/-- Polydisc series expansion of `det K(G)` over all bijective path collections. -/
theorem hasSum_det_sensitivitySquareMatrix_pathCollections (e : net.Assignation)
    {par : net.allEdges → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1)
    (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    HasSum
      (fun π : net.BijectivePathCollection ↦ (π.sign e : ℂ) * evalMonomial π.monomial par)
      (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det := by
  have hs := (net.hasSum_sigma_pathCollections_of_bound e hr0 hr hpar).2
  have hpi := (net.bijectivePathCollectionEquivSigma.hasSum_iff).mpr hs
  refine hpi.congr_fun fun π ↦ ?_
  change (π.sign e : ℂ) * evalMonomial π.monomial par =
    (assignSign e π.assignation : ℂ) * ∏ α : net.unknownEdges,
      net.walkWeight (net.matrixOfParam par) (π.suffixWalk α) *
        net.walkWeight (net.matrixOfParam par) (π.prefixWalk α)
  rw [← BijectivePathCollection.sign_def, ← BijectivePathCollection.weight_def,
    π.weight_matrixOfParam_eq_evalMonomial]

theorem det_sensitivitySquareMatrix_eq_tsum_pathCollections (e : net.Assignation)
    {par : net.allEdges → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1)
    (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det =
      ∑' π : net.BijectivePathCollection, (π.sign e : ℂ) * evalMonomial π.monomial par :=
  (net.hasSum_det_sensitivitySquareMatrix_pathCollections e hr0 hr hpar).tsum_eq.symm

/-- Absolute summability of the monomial-grouped series `∑ r(μ) μ(par)` on any polydisc
`∀ ed, ‖par ed‖ ≤ r` with `|V| * r < 1`. -/
theorem summable_norm_repetition_monomial_of_bound (e : net.Assignation)
    {par : net.allEdges → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1)
    (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    Summable (fun μ : net.allEdges →₀ ℕ ↦ ‖(net.repetition e μ : ℂ) * evalMonomial μ par‖) := by
  classical
  let g : net.BijectivePathCollection → (net.allEdges →₀ ℕ) := fun π ↦ π.monomial
  have hfib : Summable (fun μ : net.allEdges →₀ ℕ ↦
      ∑' π : g ⁻¹' {μ}, ‖evalMonomial π.1.monomial par‖) :=
    ((net.summable_norm_bijectivePathCollection_of_bound hr0 hr hpar).hasSum.tsum_fiberwise
      g).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun μ ↦ ?_) hfib
  let eSet : g ⁻¹' {μ} ≃ ↥(net.finsetPathCollectionsWithMonomial μ) :=
    { toFun := fun π ↦ ⟨π.1, (net.mem_finsetPathCollectionsWithMonomial_iff).mpr
        (Set.mem_singleton_iff.mp π.2)⟩
      invFun := fun π ↦ ⟨π.1, Set.mem_preimage.mpr <| Set.mem_singleton_iff.mpr <|
        (net.mem_finsetPathCollectionsWithMonomial_iff).mp π.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrw : (∑' π : g ⁻¹' {μ}, ‖evalMonomial π.1.monomial par‖) =
      ∑ _π ∈ net.finsetPathCollectionsWithMonomial μ, ‖evalMonomial μ par‖ := by
    rw [← eSet.symm.tsum_eq, tsum_fintype]
    dsimp only [eSet, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_coe_sort (net.finsetPathCollectionsWithMonomial μ)
      (fun π ↦ ‖evalMonomial π.monomial par‖)]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [(net.mem_finsetPathCollectionsWithMonomial_iff).mp hπ]
  rw [hrw]
  calc ‖(net.repetition e μ : ℂ) * evalMonomial μ par‖
      = ‖∑ π ∈ net.finsetPathCollectionsWithMonomial μ,
          (π.sign e : ℂ) * evalMonomial μ par‖ := by
          simp [repetition_def, Finset.sum_mul]
    _ ≤ ∑ π ∈ net.finsetPathCollectionsWithMonomial μ,
          ‖(π.sign e : ℂ) * evalMonomial μ par‖ := norm_sum_le _ _
    _ = ∑ _π ∈ net.finsetPathCollectionsWithMonomial μ, ‖evalMonomial μ par‖ := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [norm_mul, π.norm_sign_cast e, one_mul]

/-- Polydisc multivariate power-series expansion of `det K(G)` grouped by monomials `μ` with
coefficients `r(μ)`. -/
theorem hasSum_det_sensitivitySquareMatrix_monomial (e : net.Assignation)
    {par : net.allEdges → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1)
    (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    HasSum
      (fun μ : net.allEdges →₀ ℕ ↦ (net.repetition e μ : ℂ) * evalMonomial μ par)
      (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det := by
  classical
  let g : net.BijectivePathCollection → (net.allEdges →₀ ℕ) := fun π ↦ π.monomial
  have hpi := net.hasSum_det_sensitivitySquareMatrix_pathCollections e hr0 hr hpar
  have hfib := hpi.tsum_fiberwise g
  refine hfib.congr_fun fun μ ↦ ?_
  let eSet : g ⁻¹' {μ} ≃ ↥(net.finsetPathCollectionsWithMonomial μ) :=
    { toFun := fun π ↦ ⟨π.1, (net.mem_finsetPathCollectionsWithMonomial_iff).mpr
        (Set.mem_singleton_iff.mp π.2)⟩
      invFun := fun π ↦ ⟨π.1, Set.mem_preimage.mpr <| Set.mem_singleton_iff.mpr <|
        (net.mem_finsetPathCollectionsWithMonomial_iff).mp π.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eSet.symm.tsum_eq, tsum_fintype]
  dsimp only [eSet, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_coe_sort (net.finsetPathCollectionsWithMonomial μ)
    (fun π ↦ (π.sign e : ℂ) * evalMonomial π.monomial par)]
  have hconst : ∀ π ∈ net.finsetPathCollectionsWithMonomial μ,
      (π.sign e : ℂ) * evalMonomial π.monomial par = (π.sign e : ℂ) * evalMonomial μ par := by
    intro π hπ
    rw [(net.mem_finsetPathCollectionsWithMonomial_iff).mp hπ]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, repetition_def]
  simp

theorem det_sensitivitySquareMatrix_eq_tsum_monomial (e : net.Assignation)
    {par : net.allEdges → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1)
    (hpar : ∀ ed, ‖par ed‖ ≤ r) :
    (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det =
      ∑' μ : net.allEdges →₀ ℕ, (net.repetition e μ : ℂ) * evalMonomial μ par :=
  (net.hasSum_det_sensitivitySquareMatrix_monomial e hr0 hr hpar).tsum_eq.symm

/-- `par ↦ det K(matrixOfParam par)` is complex-analytic on `net.stableParamSet`. -/
theorem analyticOnNhd_det_sensitivitySquareMatrix (e : net.Assignation) :
    AnalyticOnNhd ℂ
      (fun par : net.allEdges → ℂ ↦
        (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det)
      net.stableParamSet := by
  have hmat : AnalyticOnNhd ℂ (fun par : net.allEdges → ℂ ↦ net.matrixOfParam par) Set.univ :=
    fun par _ ↦ net.matrixOfParam.toContinuousLinearMap.analyticAt par
  have hcl : AnalyticOnNhd ℂ
      (fun par : net.allEdges → ℂ ↦ closedLoopMatrix (net.matrixOfParam par))
      net.stableParamSet := fun par hpar ↦
    (analyticOnNhd_closedLoopMatrix _ ((net.mem_stableParamSet_iff).mp hpar).isUnit_one_sub).comp
      (hmat par (Set.mem_univ par))
  have hentry : ∀ i j : V, AnalyticOnNhd ℂ
      (fun par : net.allEdges → ℂ ↦ closedLoopMatrix (net.matrixOfParam par) i j)
      net.stableParamSet := by
    intro i j par hpar
    let L : Matrix V V ℂ →L[ℂ] ℂ :=
      ({ toFun := fun M ↦ M i j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Matrix V V ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    exact (L.analyticAt _).comp (hcl par hpar)
  have hdet :
      (fun par : net.allEdges → ℂ ↦
        (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det) =
        ∑ σ : net.Assignation, fun par ↦ (assignSign e σ : ℂ) *
          ∏ α : net.unknownEdges,
            closedLoopMatrix (net.matrixOfParam par) (assignMeasurement σ α).1 α.1.2 *
              closedLoopMatrix (net.matrixOfParam par) α.1.1 (assignExcitation σ α).1 := by
    ext par
    simp [net.det_sensitivitySquareMatrix_eq_sum_assignation e (net.matrixOfParam par)]
  rw [hdet]
  refine Finset.analyticOnNhd_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul ?_
  refine Finset.analyticOnNhd_fun_prod Finset.univ fun α _ ↦ ?_
  exact (hentry (assignMeasurement σ α).1 α.1.2).mul
    (hentry α.1.1 (assignExcitation σ α).1)

/-- `det K(G)` vanishes at all stable parameter matrices if and only if every monomial has
repetition `0`. -/
theorem forall_stableParam_det_sensitivitySquareMatrix_eq_zero_iff (e : net.Assignation) :
    (∀ par ∈ net.stableParamSet,
        (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det = 0) ↔
      ∀ μ : net.allEdges →₀ ℕ, net.repetition e μ = 0 := by
  constructor
  · intro hall μ
    have hcoeff : (net.repetition e μ : ℂ) = 0 := by
      refine mvPowerSeries_coeff_eq_zero_of_tsum_eq_zero
        (c := fun μ' : net.allEdges →₀ ℕ ↦ (net.repetition e μ' : ℂ))
        (polydiscRadius_pos V) (fun par hpar ↦ ?_) (fun par hpar ↦ ?_) μ
      · have hs := net.summable_norm_repetition_monomial_of_bound e (polydiscRadius_pos V).le
          (card_mul_polydiscRadius_lt_one V) (fun ed ↦ (hpar ed).le)
        exact hs.of_norm
      · have hstab : par ∈ net.stableParamSet :=
          net.mem_stableParamSet_of_norm_lt_polydiscRadius hpar
        have hsum := net.det_sensitivitySquareMatrix_eq_tsum_monomial e (polydiscRadius_pos V).le
          (card_mul_polydiscRadius_lt_one V) (fun ed ↦ (hpar ed).le)
        simpa [evalMonomial_def, hall par hstab] using hsum.symm
    exact Int.cast_eq_zero.mp hcoeff
  · intro hrep
    let f : (net.allEdges → ℂ) → ℂ :=
      fun par ↦ (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det
    have hf : AnalyticOnNhd ℂ f net.stableParamSet :=
      net.analyticOnNhd_det_sensitivitySquareMatrix e
    rcases net.analytic_genericity_dichotomy hf with ⟨⟨_, hvol, _⟩, _⟩ | ⟨hall, _⟩
    · exfalso
      have hsub : Metric.ball (0 : net.allEdges → ℂ) (polydiscRadius V) ⊆
          {par ∈ net.stableParamSet | f par = 0} := by
        intro par hpar
        rw [Metric.mem_ball, dist_zero_right] at hpar
        have hlt : ∀ ed : net.allEdges, ‖par ed‖ < polydiscRadius V :=
          fun ed ↦ (norm_le_pi_norm par ed).trans_lt hpar
        refine ⟨net.mem_stableParamSet_of_norm_lt_polydiscRadius hlt, ?_⟩
        dsimp only [f]
        rw [net.det_sensitivitySquareMatrix_eq_tsum_monomial e (polydiscRadius_pos V).le
          (card_mul_polydiscRadius_lt_one V) (fun ed ↦ (hlt ed).le)]
        simp [hrep]
      have hpos : 0 < volume (Metric.ball (0 : net.allEdges → ℂ) (polydiscRadius V)) :=
        Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (polydiscRadius_pos V)⟩
      have hle : volume (Metric.ball (0 : net.allEdges → ℂ) (polydiscRadius V)) ≤ 0 :=
        (measure_mono hsub).trans_eq hvol
      exact hpos.not_ge hle
    · exact hall

/-- There exists a stable parameter matrix where `det K(G) ≠ 0` if and only if there exists a
realizable monomial `μ` with nonzero repetition `r(μ) ≠ 0`. -/
theorem exists_stableParam_det_sensitivitySquareMatrix_ne_zero_iff (e : net.Assignation) :
    (∃ par ∈ net.stableParamSet,
        (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det ≠ 0) ↔
      ∃ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0 := by
  have hneg := not_congr (net.forall_stableParam_det_sensitivitySquareMatrix_eq_zero_iff e)
  push Not at hneg
  refine hneg.trans ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun ⟨μ, _, hμ⟩ ↦ ⟨μ, hμ⟩⟩
  exact ⟨μ, net.isRealizableMonomial_of_repetition_ne_zero hμ, hμ⟩

/-- Analytic genericity dichotomy for `det K(G)` in terms of realizable monomials with nonzero
repetition: either some realizable monomial has nonzero repetition and `det K` is nonzero almost
everywhere on `stableParamSet`, or every realizable monomial has repetition `0` and `det K`
vanishes everywhere on `stableParamSet`. -/
theorem det_sensitivitySquareMatrix_genericity_dichotomy (e : net.Assignation) :
    Xor
      ((∃ μ : net.allEdges →₀ ℕ, net.IsRealizableMonomial μ ∧ net.repetition e μ ≠ 0) ∧
        volume {par ∈ net.stableParamSet |
          (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det = 0} = 0 ∧
        ∀ᵐ par ∂(volume.restrict net.stableParamSet),
          (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det ≠ 0)
      ((∀ μ : net.allEdges →₀ ℕ, net.repetition e μ = 0) ∧
        ∀ par ∈ net.stableParamSet,
          (net.sensitivitySquareMatrix e (net.matrixOfParam par)).det = 0) := by
  have han := net.analyticOnNhd_det_sensitivitySquareMatrix e
  have hex := net.exists_stableParam_det_sensitivitySquareMatrix_ne_zero_iff e
  have hall := net.forall_stableParam_det_sensitivitySquareMatrix_eq_zero_iff e
  rcases net.analytic_genericity_dichotomy han with ⟨⟨h1, hvol, hae⟩, hnot⟩ | ⟨hzero, hnot⟩
  · refine Or.inl ⟨⟨hex.mp h1, hvol, hae⟩, ?_⟩
    rintro ⟨_, hz⟩
    exact hnot hz
  · refine Or.inr ⟨⟨hall.mp hzero, hzero⟩, ?_⟩
    rintro ⟨hm, hvol, hae⟩
    exact hnot ⟨hex.mpr hm, hvol, hae⟩

end PolydiscSeries

end DynamicalNetwork

end Papers.arxiv_2309_14892
