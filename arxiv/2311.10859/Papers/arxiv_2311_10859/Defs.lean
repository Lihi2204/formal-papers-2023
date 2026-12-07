module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisca Vasconcelos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Panayotis Mertikopoulos, Georgios Piliouras, Michael I. Jordan, "A
   Quadratic Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games", arXiv:2311.10859
   (v2), https://arxiv.org/abs/2311.10859, DOI: https://doi.org/10.22331/q-2025-05-06-1737.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Core Definitions for Quantum Zero-Sum Games (`arXiv:2311.10859v2`)

This module defines the core mathematical objects of Vasconcelos–Vlatakis-Gkaragkounis–
Mertikopoulos–Piliouras–Jordan (*A Quadratic Speedup in Finding Nash Equilibria of Quantum
Zero-Sum Games*, `arXiv:2311.10859v2`, Section 2):

- Individual and joint spectraplexes on canonical `Matrix.IsDensityMatrix` carriers;
- Two-player finite-valued quantum zero-sum games (`QuantumZeroSumGame`) with POVM measurements
  and normalized utilities in `[-1, 1]`, payoff observable `U`, and expected payoff `u(α, β)`;
- Channel-based superoperators `Ξ`, `Ξ*` and gradient-based payoff feedback operators
  `F_α`, `F_β`, `F`;
- Exact and `ε`-approximate Nash equilibria, duality gap `DG`, variational inequality strong and
  weak solutions, and the merit/error function `Error`;
- Joint trace inner product, Frobenius norm, Schatten 1-norm, and L2 operator (Schatten ∞) norm
  on the product space of Hermitian matrices;
- Qubit index type `QubitIdx n := Fin n → Fin 2` of cardinality `2 ^ n`.
-/

public section

namespace Papers.arxiv_2311_10859

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ### Qubit Index Type and Spectraplexes -/

/-- Canonical index type for an `n`-qubit Hilbert space `ℂ^(2^n)`. -/
abbrev QubitIdx (n : ℕ) : Type := Fin n → Fin 2

/-- The cardinality of `QubitIdx n` is `2 ^ n`. -/
theorem card_qubitIdx (n : ℕ) : Fintype.card (QubitIdx n) = 2 ^ n := by
  simp [QubitIdx]

/-- The spectraplex of density matrices on a finite-dimensional Hilbert space indexed by `ι`. -/
def spectraplex (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {X : Matrix ι ι ℂ | X.IsDensityMatrix}

theorem spectraplex_def (ι : Type*) [Fintype ι] :
    spectraplex ι = {X : Matrix ι ι ℂ | X.IsDensityMatrix} := by rfl

@[simp]
theorem mem_spectraplex_iff {ι : Type*} [Fintype ι] {X : Matrix ι ι ℂ} :
    X ∈ spectraplex ι ↔ X.IsDensityMatrix := by rfl

/-- The joint spectraplex `C = A × B` of unentangled strategy pairs `(α, β)`. -/
def jointSpectraplex (ιA ιB : Type*) [Fintype ιA] [Fintype ιB] :
    Set (Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :=
  spectraplex ιA ×ˢ spectraplex ιB

theorem jointSpectraplex_def (ιA ιB : Type*) [Fintype ιA] [Fintype ιB] :
    jointSpectraplex ιA ιB = spectraplex ιA ×ˢ spectraplex ιB := by rfl

@[simp]
theorem mem_jointSpectraplex_iff {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} :
    Ψ ∈ jointSpectraplex ιA ιB ↔ Ψ.1.IsDensityMatrix ∧ Ψ.2.IsDensityMatrix := by rfl

/-- The maximally mixed quantum state `(card ι)⁻¹ • I` on `ι`. -/
noncomputable def maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ)

theorem maximallyMixed_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    maximallyMixed ι = ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by rfl

/-- The maximally mixed state is positive definite when `ι` is nonempty. -/
theorem posDef_maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (maximallyMixed ι).PosDef :=
  Matrix.posDef_inv_card_smul_one

/-- The maximally mixed state lies in the spectraplex when `ι` is nonempty. -/
theorem maximallyMixed_mem_spectraplex (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    maximallyMixed ι ∈ spectraplex ι :=
  Matrix.isDensityMatrix_inv_card_smul_one

/-- The initial joint state `Φ₀ = (I_A / |ιA|, I_B / |ιB|)`. -/
noncomputable def initJointState (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (maximallyMixed ιA, maximallyMixed ιB)

theorem initJointState_def (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] :
    initJointState ιA ιB = (maximallyMixed ιA, maximallyMixed ιB) := by rfl

@[simp]
theorem initJointState_fst (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] :
    (initJointState ιA ιB).1 = maximallyMixed ιA := by rfl

@[simp]
theorem initJointState_snd (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] :
    (initJointState ιA ιB).2 = maximallyMixed ιB := by rfl

theorem initJointState_mem_jointSpectraplex (ιA ιB : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Nonempty ιA] [Nonempty ιB] :
    initJointState ιA ιB ∈ jointSpectraplex ιA ιB :=
  ⟨maximallyMixed_mem_spectraplex ιA, maximallyMixed_mem_spectraplex ιB⟩

/-! ### Joint Inner Product and Product Matrix Norms -/

/-- The real Hilbert–Schmidt (Frobenius) inner product on `Matrix ιA ιA ℂ × Matrix ιB ιB ℂ`:
`⟨(A₁, B₁), (A₂, B₂)⟩ = Re Tr(A₁ᴴ A₂) + Re Tr(B₁ᴴ B₂)`.
For Hermitian matrices, `Aᴴ = A`, so this matches `Tr[A₁ A₂] + Tr[B₁ B₂]` (`prelims.tex:136`). -/
noncomputable def jointInner {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  Complex.re (X.1ᴴ * Y.1).trace + Complex.re (X.2ᴴ * Y.2).trace

theorem jointInner_def {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointInner X Y = Complex.re (X.1ᴴ * Y.1).trace + Complex.re (X.2ᴴ * Y.2).trace := by rfl

@[simp]
theorem jointInner_apply {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (A₁ A₂ : Matrix ιA ιA ℂ) (B₁ B₂ : Matrix ιB ιB ℂ) :
    jointInner (A₁, B₁) (A₂, B₂) =
      Complex.re (A₁ᴴ * A₂).trace + Complex.re (B₁ᴴ * B₂).trace := by rfl

/-- The squared Frobenius norm on the product matrix space `‖(A, B)‖_F² = ‖A‖_2² + ‖B‖_2²`. -/
noncomputable def jointFrobNormSq {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  Matrix.schattenNorm 2 X.1 ^ 2 + Matrix.schattenNorm 2 X.2 ^ 2

theorem jointFrobNormSq_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointFrobNormSq X = Matrix.schattenNorm 2 X.1 ^ 2 + Matrix.schattenNorm 2 X.2 ^ 2 := by rfl

/-- The Frobenius norm on the product matrix space `‖(A, B)‖_F = √(‖A‖_2² + ‖B‖_2²)`. -/
noncomputable def jointFrobNorm {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  Real.sqrt (jointFrobNormSq X)

theorem jointFrobNorm_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointFrobNorm X = Real.sqrt (jointFrobNormSq X) := by rfl

/-- The product Schatten 1-norm `‖(A, B)‖_(1) = √(‖A‖_1² + ‖B‖_1²)`, with respect to which the
product negative von Neumann entropy is 1-strongly convex. -/
noncomputable def jointSchattenOneNorm {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  Real.sqrt (Matrix.schattenNorm 1 X.1 ^ 2 + Matrix.schattenNorm 1 X.2 ^ 2)

theorem jointSchattenOneNorm_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointSchattenOneNorm X =
      Real.sqrt (Matrix.schattenNorm 1 X.1 ^ 2 + Matrix.schattenNorm 1 X.2 ^ 2) := by rfl

/-- The dual product spectral (Schatten ∞) norm `‖(A, B)‖_(∞) = √(‖A‖_∞² + ‖B‖_∞²)`. -/
noncomputable def jointOpNorm {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  Real.sqrt (‖X.1‖ ^ 2 + ‖X.2‖ ^ 2)

theorem jointOpNorm_def {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    jointOpNorm X = Real.sqrt (‖X.1‖ ^ 2 + ‖X.2‖ ^ 2) := by rfl

/-- Componentwise Hermitian predicate on pairs of matrices. -/
def IsJointHermitian {ιA ιB : Type*} (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Prop :=
  X.1.IsHermitian ∧ X.2.IsHermitian

theorem isJointHermitian_def {ιA ιB : Type*} (X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    IsJointHermitian X = (X.1.IsHermitian ∧ X.2.IsHermitian) := by rfl

@[simp]
theorem isJointHermitian_iff {ιA ιB : Type*} {X : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} :
    IsJointHermitian X ↔ X.1.IsHermitian ∧ X.2.IsHermitian := by rfl

/-! ### Quantum Zero-Sum Games -/

/-- A finite-valued two-player quantum zero-sum game (`prelims.tex:16-56`):
Alice plays density matrices on `ιA`, Bob plays density matrices on `ιB`, the referee Roger
performs a finite-outcome POVM `{P_ω}_{ω ∈ Ω}` summing to `1`, and assigns Alice normalized
utility `U(ω) ∈ [-1, 1]` (and Bob `-U(ω)`). -/
structure QuantumZeroSumGame (ιA ιB Ω : Type*) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype Ω] where
  /-- The referee's positive operator-valued measurement `{P_ω}_{ω ∈ Ω}`. -/
  povm : Ω → Matrix (ιA × ιB) (ιA × ιB) ℂ
  /-- Each POVM element is positive semidefinite. -/
  povm_posSemidef : ∀ ω, (povm ω).PosSemidef
  /-- The POVM elements sum to the identity operator. -/
  povm_sum_eq_one : ∑ ω : Ω, povm ω = 1
  /-- Alice's finite-valued utility function `U : Ω → ℝ`. -/
  utility : Ω → ℝ
  /-- Normalized utilities lie in `[-1, 1]`. -/
  utility_mem_Icc : ∀ ω, utility ω ∈ Set.Icc (-1 : ℝ) 1

namespace QuantumZeroSumGame

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

/-- Alice's payoff observable `U = ∑_ω U(ω) P_ω` (`prelims.tex:46`). -/
noncomputable def payoffObservable (G : QuantumZeroSumGame ιA ιB Ω) :
    Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  ∑ ω : Ω, (G.utility ω : ℂ) • G.povm ω

theorem payoffObservable_def (G : QuantumZeroSumGame ιA ιB Ω) :
    G.payoffObservable = ∑ ω : Ω, (G.utility ω : ℂ) • G.povm ω := by rfl

/-- The measurement outcome probability `p_ω(α, β) = Re Tr(P_ωᴴ (α ⊗ β))` (`prelims.tex:38`). -/
noncomputable def outcomeProb (G : QuantumZeroSumGame ιA ιB Ω) (ω : Ω)
    (α : Matrix ιA ιA ℂ) (β : Matrix ιB ιB ℂ) : ℝ :=
  Complex.re ((G.povm ω)ᴴ * (α ⊗ₖ β)).trace

theorem outcomeProb_def (G : QuantumZeroSumGame ιA ιB Ω) (ω : Ω)
    (α : Matrix ιA ιA ℂ) (β : Matrix ιB ιB ℂ) :
    G.outcomeProb ω α β = Complex.re ((G.povm ω)ᴴ * (α ⊗ₖ β)).trace := by rfl

/-- Alice's expected payoff `u(α, β) = Re Tr(Uᴴ (α ⊗ β))` (`prelims.tex:50`). -/
noncomputable def expectedPayoff (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) (β : Matrix ιB ιB ℂ) : ℝ :=
  Complex.re (G.payoffObservableᴴ * (α ⊗ₖ β)).trace

theorem expectedPayoff_def (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) (β : Matrix ιB ιB ℂ) :
    G.expectedPayoff α β = Complex.re (G.payoffObservableᴴ * (α ⊗ₖ β)).trace := by rfl

/-- Jain–Watrous feedback superoperator `Ξ(β) = Tr_B[U (I_A ⊗ βᵀ)]` (`prelims.tex:82`). -/
noncomputable def aliceSuperop (G : QuantumZeroSumGame ιA ιB Ω)
    (β : Matrix ιB ιB ℂ) : Matrix ιA ιA ℂ :=
  (G.payoffObservable * ((1 : Matrix ιA ιA ℂ) ⊗ₖ βᵀ)).partialTraceRight

theorem aliceSuperop_def (G : QuantumZeroSumGame ιA ιB Ω) (β : Matrix ιB ιB ℂ) :
    G.aliceSuperop β =
      (G.payoffObservable * ((1 : Matrix ιA ιA ℂ) ⊗ₖ βᵀ)).partialTraceRight := by rfl

/-- Adjoint feedback superoperator `Ξ*(α) = Tr_A[U (αᵀ ⊗ I_B)]` (`prelims.tex:91`). -/
noncomputable def bobSuperop (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) : Matrix ιB ιB ℂ :=
  (G.payoffObservable * (αᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ))).partialTraceLeft

theorem bobSuperop_def (G : QuantumZeroSumGame ιA ιB Ω) (α : Matrix ιA ιA ℂ) :
    G.bobSuperop α =
      (G.payoffObservable * (αᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ))).partialTraceLeft := by rfl

/-- Alice's payoff gradient `F_α(β) = Tr_B[Uᴴ (I_A ⊗ β)]` (`prelims.tex:105`). -/
noncomputable def aliceGrad (G : QuantumZeroSumGame ιA ιB Ω)
    (β : Matrix ιB ιB ℂ) : Matrix ιA ιA ℂ :=
  (G.payoffObservableᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ β)).partialTraceRight

theorem aliceGrad_def (G : QuantumZeroSumGame ιA ιB Ω) (β : Matrix ιB ιB ℂ) :
    G.aliceGrad β =
      (G.payoffObservableᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ β)).partialTraceRight := by rfl

/-- Bob's payoff gradient `F_β(α) = -Tr_A[Uᴴ (α ⊗ I_B)]` (`prelims.tex:109`). -/
noncomputable def bobGrad (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) : Matrix ιB ιB ℂ :=
  -((G.payoffObservableᴴ * (α ⊗ₖ (1 : Matrix ιB ιB ℂ))).partialTraceLeft)

theorem bobGrad_def (G : QuantumZeroSumGame ιA ιB Ω) (α : Matrix ιA ιA ℂ) :
    G.bobGrad α =
      -((G.payoffObservableᴴ * (α ⊗ₖ (1 : Matrix ιB ιB ℂ))).partialTraceLeft) := by rfl

/-- The joint feedback gradient operator `F(α, β) = (F_α(β), F_β(α))` (`prelims.tex:123`). -/
noncomputable def jointGrad (G : QuantumZeroSumGame ιA ιB Ω)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
  (G.aliceGrad Ψ.2, G.bobGrad Ψ.1)

theorem jointGrad_def (G : QuantumZeroSumGame ιA ιB Ω)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.jointGrad Ψ = (G.aliceGrad Ψ.2, G.bobGrad Ψ.1) := by rfl

@[simp]
theorem jointGrad_fst (G : QuantumZeroSumGame ιA ιB Ω)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    (G.jointGrad Ψ).1 = G.aliceGrad Ψ.2 := by rfl

@[simp]
theorem jointGrad_snd (G : QuantumZeroSumGame ιA ιB Ω)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    (G.jointGrad Ψ).2 = G.bobGrad Ψ.1 := by rfl

/-! ### Nash Equilibria, Variational Inequalities, and Duality Gap -/

/-- Exact quantum Nash equilibrium (`prelims.tex:68-69`). -/
def IsNashEquilibrium (G : QuantumZeroSumGame ιA ιB Ω)
    (ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Prop :=
  ΨStar ∈ jointSpectraplex ιA ιB ∧
    (∀ α ∈ spectraplex ιA, G.expectedPayoff α ΨStar.2 ≤ G.expectedPayoff ΨStar.1 ΨStar.2) ∧
    (∀ β ∈ spectraplex ιB, G.expectedPayoff ΨStar.1 ΨStar.2 ≤ G.expectedPayoff ΨStar.1 β)

theorem isNashEquilibrium_def (G : QuantumZeroSumGame ιA ιB Ω)
    (ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.IsNashEquilibrium ΨStar =
      (ΨStar ∈ jointSpectraplex ιA ιB ∧
        (∀ α ∈ spectraplex ιA, G.expectedPayoff α ΨStar.2 ≤ G.expectedPayoff ΨStar.1 ΨStar.2) ∧
        (∀ β ∈ spectraplex ιB, G.expectedPayoff ΨStar.1 ΨStar.2 ≤ G.expectedPayoff ΨStar.1 β)) := by
  rfl

/-- Additive `ε`-approximate Nash equilibrium (duality-gap sense with tolerance `ε`). -/
def IsAdditiveEpsNash (G : QuantumZeroSumGame ιA ιB Ω) (ε : ℝ)
    (ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Prop :=
  ΨTilde ∈ jointSpectraplex ιA ιB ∧
    (∀ α ∈ spectraplex ιA,
      G.expectedPayoff α ΨTilde.2 - ε ≤ G.expectedPayoff ΨTilde.1 ΨTilde.2) ∧
    (∀ β ∈ spectraplex ιB,
      G.expectedPayoff ΨTilde.1 ΨTilde.2 ≤ G.expectedPayoff ΨTilde.1 β + ε)

theorem isAdditiveEpsNash_def (G : QuantumZeroSumGame ιA ιB Ω) (ε : ℝ)
    (ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.IsAdditiveEpsNash ε ΨTilde =
      (ΨTilde ∈ jointSpectraplex ιA ιB ∧
        (∀ α ∈ spectraplex ιA,
          G.expectedPayoff α ΨTilde.2 - ε ≤ G.expectedPayoff ΨTilde.1 ΨTilde.2) ∧
        (∀ β ∈ spectraplex ιB,
          G.expectedPayoff ΨTilde.1 ΨTilde.2 ≤ G.expectedPayoff ΨTilde.1 β + ε)) := by
  rfl

/-- Jain–Watrous `ε`-approximate Nash equilibrium scaled by `‖U‖_∞` (`prelims.tex:166`). -/
def IsEpsNashEquilibrium (G : QuantumZeroSumGame ιA ιB Ω) (ε : ℝ)
    (ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Prop :=
  G.IsAdditiveEpsNash (ε * ‖G.payoffObservable‖) ΨTilde

theorem isEpsNashEquilibrium_def (G : QuantumZeroSumGame ιA ιB Ω) (ε : ℝ)
    (ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.IsEpsNashEquilibrium ε ΨTilde = G.IsAdditiveEpsNash (ε * ‖G.payoffObservable‖) ΨTilde := by
  rfl

/-- Strong solution to the maximization variational inequality (`prelims.tex:134`):
`⟨Ψ - Ψ*, F(Ψ*)⟩ ≤ 0` for all `Ψ ∈ C`. -/
def IsStrongVI (G : QuantumZeroSumGame ιA ιB Ω)
    (ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Prop :=
  ΨStar ∈ jointSpectraplex ιA ιB ∧
    ∀ Ψ ∈ jointSpectraplex ιA ιB, jointInner (Ψ - ΨStar) (G.jointGrad ΨStar) ≤ 0

theorem isStrongVI_def (G : QuantumZeroSumGame ιA ιB Ω)
    (ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.IsStrongVI ΨStar =
      (ΨStar ∈ jointSpectraplex ιA ιB ∧
        ∀ Ψ ∈ jointSpectraplex ιA ιB, jointInner (Ψ - ΨStar) (G.jointGrad ΨStar) ≤ 0) := by
  rfl

/-- Weak solution to the maximization variational inequality (`prelims.tex:139`):
`⟨Ψ* - Ψ, F(Ψ)⟩ ≥ 0` for all `Ψ ∈ C`. -/
def IsWeakVI (G : QuantumZeroSumGame ιA ιB Ω)
    (ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : Prop :=
  ΨStar ∈ jointSpectraplex ιA ιB ∧
    ∀ Ψ ∈ jointSpectraplex ιA ιB, 0 ≤ jointInner (ΨStar - Ψ) (G.jointGrad Ψ)

theorem isWeakVI_def (G : QuantumZeroSumGame ιA ιB Ω)
    (ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.IsWeakVI ΨStar =
      (ΨStar ∈ jointSpectraplex ιA ιB ∧
        ∀ Ψ ∈ jointSpectraplex ιA ιB, 0 ≤ jointInner (ΨStar - Ψ) (G.jointGrad Ψ)) := by
  rfl

/-- The duality gap `DG(α', β') = sup_{α ∈ A} u(α, β') - inf_{β ∈ B} u(α', β)`
(`prelims.tex:175`). -/
noncomputable def dualityGap (G : QuantumZeroSumGame ιA ιB Ω)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  sSup ((fun α ↦ G.expectedPayoff α Ψ.2) '' spectraplex ιA) -
    sInf ((fun β ↦ G.expectedPayoff Ψ.1 β) '' spectraplex ιB)

theorem dualityGap_def (G : QuantumZeroSumGame ιA ιB Ω)
    (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.dualityGap Ψ =
      sSup ((fun α ↦ G.expectedPayoff α Ψ.2) '' spectraplex ιA) -
        sInf ((fun β ↦ G.expectedPayoff Ψ.1 β) '' spectraplex ιB) := by rfl

/-- The variational-inequality merit/error function
`Error(Ψ̃) = sup_{Ψ ∈ C} ⟨Ψ - Ψ̃, F(Ψ)⟩` (`prelims.tex:183`). -/
noncomputable def viError (G : QuantumZeroSumGame ιA ιB Ω)
    (ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) : ℝ :=
  sSup ((fun Ψ ↦ jointInner (Ψ - ΨTilde) (G.jointGrad Ψ)) '' jointSpectraplex ιA ιB)

theorem viError_def (G : QuantumZeroSumGame ιA ιB Ω)
    (ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.viError ΨTilde =
      sSup ((fun Ψ ↦ jointInner (Ψ - ΨTilde) (G.jointGrad Ψ)) '' jointSpectraplex ιA ιB) := by rfl

end QuantumZeroSumGame

end Papers.arxiv_2311_10859

end
