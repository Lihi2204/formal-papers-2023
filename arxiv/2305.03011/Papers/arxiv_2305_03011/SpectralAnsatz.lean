module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cansu Özdemir, Ilmar Gahramanov, "Algebraic
   Structures Behind the Yang-Baxterization Process", arXiv:2305.03011 (v1),
   https://arxiv.org/abs/2305.03011v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03011.Defs
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.KnotTheory.Markov.Basic
public import TauCeti.KnotTheory.Markov.Closure
public import TauCeti.KnotTheory.TemperleyLieb

/-!
# Braid Group Representations, Markov Moves, and Li's Spectral Ansatz

Formalizes Sections 3 and 4.1 of `arXiv:2305.03011v1`: Artin braid relations, constant
spectral specialization of Yang-Baxter operators to `TauCeti.BraidGroup` homomorphisms, Markov
moves bridged to `TauCeti.IsMarkovMove`, `TauCeti.MarkovEquiv`, `TauCeti.MarkovEquiv.jonesTrace_eq`,
and `TauCeti.MarkovEquiv.reidemeisterEquiv_closure`, Lagrange spectral projectors and their
uniqueness, Li's spectral parameter ansatz `liLambda`, and a concrete $3 \times 3$ rational matrix
witness.

## Main declarations

* `Papers.arxiv_2305_03011.SatisfiesBraidRelations`,
  `Papers.arxiv_2305_03011.braidGroupHomOfBraidRelations`,
  `Papers.arxiv_2305_03011.braidGroupHomOfConstYBE`,
  `Papers.arxiv_2305_03011.braidGroupMatrixHomOfConstYBE`: Artin relations and braid group
  representations from constant-parameter Yang-Baxter operators.
* `Papers.arxiv_2305_03011.MarkovMoveRel`: conjugation and stabilization Markov moves, proved
  equivalent to `TauCeti.MarkovEquiv` and preserving closures and the Jones Markov trace.
* `Papers.arxiv_2305_03011.sum_lagrangeProjector`,
  `Papers.arxiv_2305_03011.lagrangeProjector_mul_self`,
  `Papers.arxiv_2305_03011.lagrangeProjector_mul_ne`,
  `Papers.arxiv_2305_03011.sum_smul_lagrangeProjector`,
  `Papers.arxiv_2305_03011.projector_decomposition_unique`: complete orthogonal idempotent
  spectral decomposition and uniqueness.
* `Papers.arxiv_2305_03011.liLambda_at_root`, `Papers.arxiv_2305_03011.liLambda_at_zero`,
  `Papers.arxiv_2305_03011.liLambda_mul_neg_const`: root, initial-condition, and unitarity
  identities for Li's spectral ansatz and `baxterizedOfProj`.

## Source correspondence

* `main.tex:796-799`: `SatisfiesBraidRelations`, `braidGroup_sigma_satisfiesBraidRelations`,
  `braidGroupHomOfBraidRelations`.
* `main.tex:960-965`: `satisfiesBraidRelations_of_const_abstractBraidYBE`,
  `braidGroupHomOfConstYBE`, `braidGroupMatrixHomOfConstYBE`.
* `main.tex:970-1110`: `MarkovMoveRel`, `eqvGen_markovMoveRel_iff_markovEquiv`,
  `MarkovMoveRel.reidemeisterEquiv_closure`, `MarkovMoveRel.jonesTrace_eq`.
* `main.tex:1130-1142`: `sum_lagrangeProjector`, `lagrangeProjector_mul_self`,
  `lagrangeProjector_mul_ne`, `sum_smul_lagrangeProjector`, `projector_decomposition_unique`.
* `main.tex:1144-1166`: `baxterizedOfProj_mul`, `liLambda_at_root`,
  `baxterizedOfProj_liLambda_at_root`, `liLambda_at_zero`, `baxterizedOfProj_liLambda_at_zero`,
  `liLambda_mul_neg_const`, `baxterizedOfProj_liLambda_unitarity`.
-/

public section

namespace Papers.arxiv_2305_03011

open TauCeti
open scoped BigOperators

/-! ### 1. Artin braid relations and constant spectral specialization -/

section BraidRelations

/-- Artin braid relations for an indexed family of elements `B i`: generators at distance at
least two commute, and adjacent generators satisfy `B i * B j * B i = B j * B i * B j`. -/
def SatisfiesBraidRelations {A : Type*} [Mul A] (m : ℕ) (B : Fin (m - 1) → A) : Prop :=
  (∀ {i j : Fin (m - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → B i * B j = B j * B i) ∧
  (∀ {i j : Fin (m - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
    B i * B j * B i = B j * B i * B j)

theorem satisfiesBraidRelations_def {A : Type*} [Mul A] (m : ℕ) (B : Fin (m - 1) → A) :
    SatisfiesBraidRelations m B =
      ((∀ {i j : Fin (m - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → B i * B j = B j * B i) ∧
        (∀ {i j : Fin (m - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
          B i * B j * B i = B j * B i * B j)) := (rfl)

@[simp]
theorem satisfiesBraidRelations_iff {A : Type*} [Mul A] (m : ℕ) (B : Fin (m - 1) → A) :
    SatisfiesBraidRelations m B ↔
      (∀ {i j : Fin (m - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → B i * B j = B j * B i) ∧
      (∀ {i j : Fin (m - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
        B i * B j * B i = B j * B i * B j) := by
  rw [satisfiesBraidRelations_def]

/-- The canonical elementary generators of `TauCeti.BraidGroup m` satisfy
`SatisfiesBraidRelations`. -/
theorem braidGroup_sigma_satisfiesBraidRelations (m : ℕ) :
    SatisfiesBraidRelations m (BraidGroup.sigma (n := m)) := by
  rw [satisfiesBraidRelations_iff]
  exact ⟨fun h ↦ BraidGroup.sigma_mul_sigma_comm h, fun h ↦ BraidGroup.sigma_braid h⟩

/-- A family of units in a monoid satisfies the Artin braid relations whenever their underlying
values in the monoid do. -/
theorem satisfiesBraidRelations_units {A : Type*} [Monoid A] {m : ℕ} (B : Fin (m - 1) → Aˣ)
    (hB : SatisfiesBraidRelations m (fun i ↦ (B i : A))) :
    SatisfiesBraidRelations m B := by
  rw [satisfiesBraidRelations_iff] at hB ⊢
  refine ⟨fun hij ↦ Units.ext ?_, fun hij ↦ Units.ext ?_⟩
  · simpa only [Units.val_mul] using hB.1 hij
  · simpa only [Units.val_mul] using hB.2 hij

/-- Universal homomorphism from `TauCeti.BraidGroup m` into any group whose generators satisfy
the Artin braid relations. -/
def braidGroupHomOfBraidRelations {G : Type*} [Group G] {m : ℕ}
    (B : Fin (m - 1) → G) (hB : SatisfiesBraidRelations m B) : BraidGroup m →* G :=
  BraidGroup.lift B (satisfiesBraidRelations_iff m B |>.mp hB).1
    (satisfiesBraidRelations_iff m B |>.mp hB).2

theorem braidGroupHomOfBraidRelations_def {G : Type*} [Group G] {m : ℕ}
    (B : Fin (m - 1) → G) (hB : SatisfiesBraidRelations m B) :
    braidGroupHomOfBraidRelations B hB =
      BraidGroup.lift B (satisfiesBraidRelations_iff m B |>.mp hB).1
        (satisfiesBraidRelations_iff m B |>.mp hB).2 := (rfl)

@[simp]
theorem braidGroupHomOfBraidRelations_sigma {G : Type*} [Group G] {m : ℕ}
    (B : Fin (m - 1) → G) (hB : SatisfiesBraidRelations m B) (i : Fin (m - 1)) :
    braidGroupHomOfBraidRelations B hB (BraidGroup.sigma i) = B i := by
  rw [braidGroupHomOfBraidRelations_def, BraidGroup.lift_sigma]

/-- Homomorphism from `TauCeti.BraidGroup m` into the group of units `Aˣ` of a monoid `A`
induced by invertible generators satisfying the Artin braid relations. -/
def braidGroupUnitsHomOfBraidRelations {A : Type*} [Monoid A] {m : ℕ}
    (B : Fin (m - 1) → Aˣ) (hB : SatisfiesBraidRelations m (fun i ↦ (B i : A))) :
    BraidGroup m →* Aˣ :=
  braidGroupHomOfBraidRelations B (satisfiesBraidRelations_units B hB)

theorem braidGroupUnitsHomOfBraidRelations_def {A : Type*} [Monoid A] {m : ℕ}
    (B : Fin (m - 1) → Aˣ) (hB : SatisfiesBraidRelations m (fun i ↦ (B i : A))) :
    braidGroupUnitsHomOfBraidRelations B hB =
      braidGroupHomOfBraidRelations B (satisfiesBraidRelations_units B hB) := (rfl)

@[simp]
theorem braidGroupUnitsHomOfBraidRelations_sigma {A : Type*} [Monoid A] {m : ℕ}
    (B : Fin (m - 1) → Aˣ) (hB : SatisfiesBraidRelations m (fun i ↦ (B i : A)))
    (i : Fin (m - 1)) :
    braidGroupUnitsHomOfBraidRelations B hB (BraidGroup.sigma i) = B i := by
  rw [braidGroupUnitsHomOfBraidRelations_def, braidGroupHomOfBraidRelations_sigma]

/-- Setting the spectral parameters equal at `u₀` (`u = u + v = v`, i.e. `R i u₀ = R i (u₀ + u₀)`)
specializes a Yang-Baxter operator family to generators satisfying the Artin braid relations. -/
theorem satisfiesBraidRelations_of_const_abstractBraidYBE {K A : Type*} [Add K] [Mul A] {m : ℕ}
    (R : Fin (m - 1) → K → A) (u₀ : K)
    (hYBE : SatisfiesAbstractBraidYBE m R)
    (hconst : ∀ i, R i u₀ = R i (u₀ + u₀)) :
    SatisfiesBraidRelations m (fun i ↦ R i u₀) := by
  rw [satisfiesAbstractBraidYBE_iff] at hYBE
  rw [satisfiesBraidRelations_iff]
  refine ⟨fun hij ↦ hYBE.1 u₀ u₀ hij, fun {i j} hij ↦ ?_⟩
  have hspec := hYBE.2 u₀ u₀ hij
  rwa [← hconst j, ← hconst i] at hspec

/-- Specialization at zero (`u = v = 0`) turns an abstract Yang-Baxter operator family into a
solution of the Artin braid relations. -/
theorem satisfiesBraidRelations_at_zero_of_abstractBraidYBE {K A : Type*} [AddZeroClass K] [Mul A]
    {m : ℕ} (R : Fin (m - 1) → K → A) (hYBE : SatisfiesAbstractBraidYBE m R) :
    SatisfiesBraidRelations m (fun i ↦ R i 0) :=
  satisfiesBraidRelations_of_const_abstractBraidYBE R 0 hYBE (fun _ ↦ by rw [add_zero])

/-- Braid group representation `TauCeti.BraidGroup m →* Aˣ` obtained by specializing a
unit-valued Yang-Baxter family at a spectral parameter `u₀` satisfying `R i u₀ = R i (u₀ + u₀)`. -/
def braidGroupHomOfConstYBE {K A : Type*} [Add K] [Monoid A] {m : ℕ}
    (R : Fin (m - 1) → K → Aˣ) (u₀ : K)
    (hYBE : SatisfiesAbstractBraidYBE m (fun i u ↦ (R i u : A)))
    (hconst : ∀ i, R i u₀ = R i (u₀ + u₀)) :
    BraidGroup m →* Aˣ :=
  braidGroupUnitsHomOfBraidRelations (fun i ↦ R i u₀)
    (satisfiesBraidRelations_of_const_abstractBraidYBE (fun i u ↦ (R i u : A)) u₀ hYBE
      (fun i ↦ congrArg Units.val (hconst i)))

theorem braidGroupHomOfConstYBE_def {K A : Type*} [Add K] [Monoid A] {m : ℕ}
    (R : Fin (m - 1) → K → Aˣ) (u₀ : K)
    (hYBE : SatisfiesAbstractBraidYBE m (fun i u ↦ (R i u : A)))
    (hconst : ∀ i, R i u₀ = R i (u₀ + u₀)) :
    braidGroupHomOfConstYBE R u₀ hYBE hconst =
      braidGroupUnitsHomOfBraidRelations (fun i ↦ R i u₀)
        (satisfiesBraidRelations_of_const_abstractBraidYBE (fun i u ↦ (R i u : A)) u₀ hYBE
          (fun i ↦ congrArg Units.val (hconst i))) := (rfl)

@[simp]
theorem braidGroupHomOfConstYBE_sigma {K A : Type*} [Add K] [Monoid A] {m : ℕ}
    (R : Fin (m - 1) → K → Aˣ) (u₀ : K)
    (hYBE : SatisfiesAbstractBraidYBE m (fun i u ↦ (R i u : A)))
    (hconst : ∀ i, R i u₀ = R i (u₀ + u₀)) (i : Fin (m - 1)) :
    braidGroupHomOfConstYBE R u₀ hYBE hconst (BraidGroup.sigma i) = R i u₀ := by
  rw [braidGroupHomOfConstYBE_def, braidGroupUnitsHomOfBraidRelations_sigma]

/-- Embed an invertible two-site matrix as a unit in the $m$-strand tensor-power matrix ring. -/
def embedAdjacentUnit {K : Type*} [Semiring K] {m N : ℕ} (i : Fin (m - 1))
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ) :
    (Matrix (Fin m → Fin N) (Fin m → Fin N) K)ˣ where
  val := embedAdjacent i (B : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
  inv := embedAdjacent i ((B⁻¹ : _) : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
  val_inv := by rw [← embedAdjacent_mul, Units.mul_inv, embedAdjacent_one]
  inv_val := by rw [← embedAdjacent_mul, Units.inv_mul, embedAdjacent_one]

@[simp]
theorem embedAdjacentUnit_val {K : Type*} [Semiring K] {m N : ℕ} (i : Fin (m - 1))
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ) :
    (embedAdjacentUnit (m := m) i B : Matrix (Fin m → Fin N) (Fin m → Fin N) K) =
      embedAdjacent i (B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) := (rfl)

@[simp]
theorem embedAdjacentUnit_inv_val {K : Type*} [Semiring K] {m N : ℕ} (i : Fin (m - 1))
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ) :
    (((embedAdjacentUnit (m := m) i B)⁻¹ :
        (Matrix (Fin m → Fin N) (Fin m → Fin N) K)ˣ) :
        Matrix (Fin m → Fin N) (Fin m → Fin N) K) =
      embedAdjacent i ((B⁻¹ : _) : Matrix (Fin N × Fin N) (Fin N × Fin N) K) := (rfl)

/-- Matrix Yang-Baxter operators specialized at a constant point `Rc u₀ = Rc (u₀ + u₀)` satisfy
the Artin braid relations on $m$ tensor factors. -/
theorem embedAdjacent_satisfiesBraidRelations_of_const_YBO {K : Type*} [Semiring K] {m N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (u₀ : K)
    (hYBO : SatisfiesYangBaxterOperators m N Rc)
    (hconst : Rc u₀ = Rc (u₀ + u₀)) :
    SatisfiesBraidRelations m (fun i ↦ embedAdjacent i (Rc u₀)) := by
  rw [satisfiesYangBaxterOperators_iff] at hYBO
  exact satisfiesBraidRelations_of_const_abstractBraidYBE (fun i u ↦ embedAdjacent i (Rc u)) u₀
    hYBO (fun i ↦ congrArg (embedAdjacent i) hconst)

/-- Matrix representation of `TauCeti.BraidGroup m` on tensor space $(\mathrm{Fin}\,m \to
\mathrm{Fin}\,N)$ induced by an invertible constant specialization `B = Rc u₀` of a
Yang-Baxter operator family. -/
def braidGroupMatrixHomOfConstYBE {K : Type*} [Semiring K] {m N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (u₀ : K)
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ)
    (hB : (B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = Rc u₀)
    (hYBO : SatisfiesYangBaxterOperators m N Rc)
    (hconst : Rc u₀ = Rc (u₀ + u₀)) :
    BraidGroup m →* (Matrix (Fin m → Fin N) (Fin m → Fin N) K)ˣ :=
  braidGroupUnitsHomOfBraidRelations (fun i ↦ embedAdjacentUnit i B) <| by
    have hrel := embedAdjacent_satisfiesBraidRelations_of_const_YBO Rc u₀ hYBO hconst
    simpa only [embedAdjacentUnit_val, hB] using hrel

theorem braidGroupMatrixHomOfConstYBE_def {K : Type*} [Semiring K] {m N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (u₀ : K)
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ)
    (hB : (B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = Rc u₀)
    (hYBO : SatisfiesYangBaxterOperators m N Rc)
    (hconst : Rc u₀ = Rc (u₀ + u₀)) :
    braidGroupMatrixHomOfConstYBE Rc u₀ B hB hYBO hconst =
      braidGroupUnitsHomOfBraidRelations (fun i ↦ embedAdjacentUnit i B)
        (by
          have hrel := embedAdjacent_satisfiesBraidRelations_of_const_YBO Rc u₀ hYBO hconst
          simpa only [embedAdjacentUnit_val, hB] using hrel) := (rfl)

@[simp]
theorem braidGroupMatrixHomOfConstYBE_sigma {K : Type*} [Semiring K] {m N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (u₀ : K)
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ)
    (hB : (B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = Rc u₀)
    (hYBO : SatisfiesYangBaxterOperators m N Rc)
    (hconst : Rc u₀ = Rc (u₀ + u₀)) (i : Fin (m - 1)) :
    braidGroupMatrixHomOfConstYBE Rc u₀ B hB hYBO hconst (BraidGroup.sigma i) =
      embedAdjacentUnit i B := by
  rw [braidGroupMatrixHomOfConstYBE_def, braidGroupUnitsHomOfBraidRelations_sigma]

/-- Three-strand matrix representation of `TauCeti.BraidGroup 3` induced by an invertible
constant specialization of a braid Yang-Baxter matrix `Rc`. -/
def braidGroupThreeMatrixHomOfConstYBE {K : Type*} [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (u₀ : K)
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ)
    (hB : (B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = Rc u₀)
    (hYBE : SatisfiesBraidYBE Rc)
    (hconst : Rc u₀ = Rc (u₀ + u₀)) :
    BraidGroup 3 →* (Matrix (Fin 3 → Fin N) (Fin 3 → Fin N) K)ˣ :=
  braidGroupMatrixHomOfConstYBE Rc u₀ B hB
    ((satisfiesYangBaxterOperators_three_iff Rc).mpr hYBE) hconst

theorem braidGroupThreeMatrixHomOfConstYBE_def {K : Type*} [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (u₀ : K)
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ)
    (hB : (B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = Rc u₀)
    (hYBE : SatisfiesBraidYBE Rc)
    (hconst : Rc u₀ = Rc (u₀ + u₀)) :
    braidGroupThreeMatrixHomOfConstYBE Rc u₀ B hB hYBE hconst =
      braidGroupMatrixHomOfConstYBE Rc u₀ B hB
        ((satisfiesYangBaxterOperators_three_iff Rc).mpr hYBE) hconst := (rfl)

@[simp]
theorem braidGroupThreeMatrixHomOfConstYBE_sigma {K : Type*} [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (u₀ : K)
    (B : (Matrix (Fin N × Fin N) (Fin N × Fin N) K)ˣ)
    (hB : (B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = Rc u₀)
    (hYBE : SatisfiesBraidYBE Rc)
    (hconst : Rc u₀ = Rc (u₀ + u₀)) (i : Fin 2) :
    braidGroupThreeMatrixHomOfConstYBE Rc u₀ B hB hYBE hconst (BraidGroup.sigma i) =
      embedAdjacentUnit i B := by
  rw [braidGroupThreeMatrixHomOfConstYBE_def, braidGroupMatrixHomOfConstYBE_sigma]

end BraidRelations

/-! ### 2. Markov moves and link-closure bridge -/

section MarkovMoves

/-- Elementary Markov moves as presented in the paper: cyclic swap `A * B ↦ B * A` (Markov I)
and positive/negative stabilization `A ↦ strandIncl A * σ_last^{±1}` (Markov II). -/
inductive MarkovMoveRel : MarkovBraid → MarkovBraid → Prop
  | swap {n : ℕ} (A B : BraidGroup (n + 1)) :
      MarkovMoveRel ⟨n, A * B⟩ ⟨n, B * A⟩
  | stabilize {n : ℕ} (A : BraidGroup (n + 1)) :
      MarkovMoveRel ⟨n, A⟩ ⟨n + 1, BraidGroup.strandIncl A * BraidGroup.sigma (Fin.last n)⟩
  | stabilizeInv {n : ℕ} (A : BraidGroup (n + 1)) :
      MarkovMoveRel ⟨n, A⟩
        ⟨n + 1, BraidGroup.strandIncl A * (BraidGroup.sigma (Fin.last n))⁻¹⟩

/-- Every single paper Markov move yields `TauCeti.MarkovEquiv`. -/
theorem MarkovMoveRel.markovEquiv {β γ : MarkovBraid} (h : MarkovMoveRel β γ) :
    MarkovEquiv β γ := by
  cases h with
  | swap A B =>
    have hconj := (IsMarkovMove.conj (B * A) A).markovEquiv
    have heq : A * (B * A) * A⁻¹ = A * B := by
      rw [mul_assoc A (B * A) A⁻¹, mul_inv_cancel_right]
    rwa [heq] at hconj
  | stabilize A => exact (IsMarkovMove.stabilize A).markovEquiv.symm
  | stabilizeInv A => exact (IsMarkovMove.stabilizeInv A).markovEquiv.symm

/-- Every `TauCeti.IsMarkovMove` lies in the equivalence relation generated by `MarkovMoveRel`. -/
theorem isMarkovMove_eqvGen_markovMoveRel {β γ : MarkovBraid} (h : IsMarkovMove β γ) :
    Relation.EqvGen MarkovMoveRel β γ := by
  cases h with
  | conj b c =>
    have hswap := Relation.EqvGen.rel _ _ (MarkovMoveRel.swap (c * b) c⁻¹)
    rwa [inv_mul_cancel_left] at hswap
  | stabilize b => exact (Relation.EqvGen.rel _ _ (MarkovMoveRel.stabilize b)).symm
  | stabilizeInv b => exact (Relation.EqvGen.rel _ _ (MarkovMoveRel.stabilizeInv b)).symm

/-- The equivalence relation generated by `MarkovMoveRel` coincides with `TauCeti.MarkovEquiv`. -/
theorem eqvGen_markovMoveRel_iff_markovEquiv (β γ : MarkovBraid) :
    Relation.EqvGen MarkovMoveRel β γ ↔ MarkovEquiv β γ := by
  constructor
  · intro h
    induction h with
    | rel _ _ hrel => exact hrel.markovEquiv
    | refl x => exact MarkovEquiv.refl x
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    exact h.induction (fun hm ↦ isMarkovMove_eqvGen_markovMoveRel hm)
      (fun x ↦ Relation.EqvGen.refl x)
      (fun _ ih ↦ Relation.EqvGen.symm _ _ ih)
      (fun _ _ ih₁ ih₂ ↦ Relation.EqvGen.trans _ _ _ ih₁ ih₂)

/-- A single paper Markov move preserves the oriented braid closure up to Reidemeister
equivalence. -/
theorem MarkovMoveRel.reidemeisterEquiv_closure {β γ : MarkovBraid} (h : MarkovMoveRel β γ)
    {w : BraidWord (β.predStrands + 1)} {w' : BraidWord (γ.predStrands + 1)}
    (hw : w.toBraid = β.braid) (hw' : w'.toBraid = γ.braid) :
    OrientedPDCode.ReidemeisterEquiv w.closure w'.closure :=
  h.markovEquiv.reidemeisterEquiv_closure hw hw'

/-- A chain of paper Markov moves preserves the oriented braid closure up to Reidemeister
equivalence. -/
theorem eqvGen_markovMoveRel_reidemeisterEquiv_closure {β γ : MarkovBraid}
    (h : Relation.EqvGen MarkovMoveRel β γ)
    {w : BraidWord (β.predStrands + 1)} {w' : BraidWord (γ.predStrands + 1)}
    (hw : w.toBraid = β.braid) (hw' : w'.toBraid = γ.braid) :
    OrientedPDCode.ReidemeisterEquiv w.closure w'.closure :=
  ((eqvGen_markovMoveRel_iff_markovEquiv β γ).mp h).reidemeisterEquiv_closure hw hw'

/-- A single paper Markov move preserves the writhe-normalized Jones Markov trace. -/
theorem MarkovMoveRel.jonesTrace_eq {R : Type*} [CommRing R] {β γ : MarkovBraid}
    (h : MarkovMoveRel β γ) (a : Rˣ) :
    β.jonesTrace a = γ.jonesTrace (R := R) a :=
  h.markovEquiv.jonesTrace_eq a

/-- A chain of paper Markov moves preserves the writhe-normalized Jones Markov trace. -/
theorem eqvGen_markovMoveRel_jonesTrace_eq {R : Type*} [CommRing R] {β γ : MarkovBraid}
    (h : Relation.EqvGen MarkovMoveRel β γ) (a : Rˣ) :
    β.jonesTrace a = γ.jonesTrace (R := R) a :=
  ((eqvGen_markovMoveRel_iff_markovEquiv β γ).mp h).jonesTrace_eq a

/-- A single paper Markov move preserves the number of components of the braid closure. -/
theorem MarkovMoveRel.componentCount_eq {β γ : MarkovBraid} (h : MarkovMoveRel β γ) :
    β.componentCount = γ.componentCount :=
  h.markovEquiv.componentCount_eq

end MarkovMoves

/-! ### 3. Lagrange spectral projectors and uniqueness -/

section SpectralProjectors

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem prod_X_sub_C_dvd_of_eval_eq_zero {n : ℕ} (lam : Fin n → K)
    (hinj : Function.Injective lam) {p : Polynomial K}
    (hp : ∀ k : Fin n, p.eval (lam k) = 0) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) ∣ p := by
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    refine ⟨-Polynomial.C (lam i - lam j)⁻¹, Polynomial.C (lam i - lam j)⁻¹, ?_⟩
    have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hinj.ne hij)
    calc
      -Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam i)) +
          Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
          = Polynomial.C (lam i - lam j)⁻¹ *
              (Polynomial.C (lam i) - Polynomial.C (lam j)) := by ring
      _ = Polynomial.C ((lam i - lam j)⁻¹ * (lam i - lam j)) := by
            rw [← Polynomial.C_sub, ← Polynomial.C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hne, Polynomial.C_1]
  · intro i _
    exact Polynomial.dvd_iff_isRoot.mpr (hp i)

private theorem aeval_eq_zero_of_forall_eval_eq_zero {n : ℕ} (lam : Fin n → K)
    (hinj : Function.Injective lam) (B : A)
    (hpoly : Polynomial.aeval B (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) = 0)
    {p : Polynomial K} (hp : ∀ k : Fin n, p.eval (lam k) = 0) :
    Polynomial.aeval B p = 0 := by
  obtain ⟨q, hq⟩ := prod_X_sub_C_dvd_of_eval_eq_zero lam hinj hp
  rw [hq, map_mul, hpoly, zero_mul]

private theorem aeval_commute (B : A) (p q : Polynomial K) :
    Commute (Polynomial.aeval B p) (Polynomial.aeval B q) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- Any two Lagrange spectral projectors associated to the same element `B` commute. -/
theorem lagrangeProjector_commute {n : ℕ} (lam : Fin n → K) (B : A) (i j : Fin n) :
    Commute (lagrangeProjector lam B i) (lagrangeProjector lam B j) := by
  rw [lagrangeProjector_def, lagrangeProjector_def]
  exact aeval_commute B _ _

/-- Each Lagrange spectral projector associated to `B` commutes with `B`. -/
theorem commute_self_lagrangeProjector {n : ℕ} (lam : Fin n → K) (B : A) (i : Fin n) :
    Commute B (lagrangeProjector lam B i) := by
  simpa only [Polynomial.aeval_X, lagrangeProjector_def] using
    aeval_commute B Polynomial.X (Lagrange.basis Finset.univ lam i)

/-- Partition of unity: for $n \ge 1$ and distinct nodes $\lambda_i$, the Lagrange spectral
projectors sum to $1$. -/
theorem sum_lagrangeProjector {n : ℕ} [NeZero n] (lam : Fin n → K)
    (hinj : Function.Injective lam) (B : A) :
    ∑ i : Fin n, lagrangeProjector lam B i = 1 := by
  simp_rw [lagrangeProjector_def]
  rw [← map_sum, Lagrange.sum_basis hinj.injOn Finset.univ_nonempty, map_one]

/-- Idempotency of Lagrange spectral projectors when `B` is annihilated by
$\prod_i (X - \lambda_i)$. -/
theorem lagrangeProjector_mul_self {n : ℕ} (lam : Fin n → K)
    (hinj : Function.Injective lam) (B : A)
    (hpoly : Polynomial.aeval B (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) = 0)
    (i : Fin n) :
    lagrangeProjector lam B i * lagrangeProjector lam B i = lagrangeProjector lam B i := by
  classical
  set b : Polynomial K := Lagrange.basis Finset.univ lam i
  have hzero : Polynomial.aeval B (b * b - b) = 0 := by
    refine aeval_eq_zero_of_forall_eval_eq_zero lam hinj B hpoly fun k ↦ ?_
    rw [Polynomial.eval_sub, Polynomial.eval_mul]
    by_cases hki : k = i
    · subst hki
      rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ k), mul_one, sub_self]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hki) (Finset.mem_univ k), mul_zero, sub_self]
  rw [map_sub, map_mul, sub_eq_zero] at hzero
  simpa only [lagrangeProjector_def] using hzero

/-- Mutual orthogonality of distinct Lagrange spectral projectors when `B` is annihilated by
$\prod_i (X - \lambda_i)$. -/
theorem lagrangeProjector_mul_ne {n : ℕ} (lam : Fin n → K)
    (hinj : Function.Injective lam) (B : A)
    (hpoly : Polynomial.aeval B (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) = 0)
    {i j : Fin n} (hij : i ≠ j) :
    lagrangeProjector lam B i * lagrangeProjector lam B j = 0 := by
  classical
  set bi : Polynomial K := Lagrange.basis Finset.univ lam i
  set bj : Polynomial K := Lagrange.basis Finset.univ lam j
  have hzero : Polynomial.aeval B (bi * bj) = 0 := by
    refine aeval_eq_zero_of_forall_eval_eq_zero lam hinj B hpoly fun k ↦ ?_
    rw [Polynomial.eval_mul]
    by_cases hki : k = i
    · subst hki
      rw [Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ k), mul_zero]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hki) (Finset.mem_univ k), zero_mul]
  rw [map_mul] at hzero
  simpa only [lagrangeProjector_def] using hzero

/-- Combined orthogonality and idempotency relation `P i * P j = if i = j then P i else 0`. -/
theorem lagrangeProjector_mul {n : ℕ} (lam : Fin n → K)
    (hinj : Function.Injective lam) (B : A)
    (hpoly : Polynomial.aeval B (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) = 0)
    (i j : Fin n) :
    lagrangeProjector lam B i * lagrangeProjector lam B j =
      if i = j then lagrangeProjector lam B i else 0 := by
  split_ifs with hij
  · subst hij; exact lagrangeProjector_mul_self lam hinj B hpoly i
  · exact lagrangeProjector_mul_ne lam hinj B hpoly hij

/-- Spectral reconstruction $B = \sum_i \lambda_i P_i$ when `B` is annihilated by
$\prod_i (X - \lambda_i)$. -/
theorem sum_smul_lagrangeProjector {n : ℕ} (lam : Fin n → K)
    (hinj : Function.Injective lam) (B : A)
    (hpoly : Polynomial.aeval B (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) = 0) :
    ∑ i : Fin n, lam i • lagrangeProjector lam B i = B := by
  classical
  set p : Polynomial K := Polynomial.X - Lagrange.interpolate Finset.univ lam lam
  have hzero : Polynomial.aeval B p = 0 := by
    refine aeval_eq_zero_of_forall_eval_eq_zero lam hinj B hpoly fun k ↦ ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X,
      Lagrange.eval_interpolate_at_node lam hinj.injOn (Finset.mem_univ k), sub_self]
  have hinterp : Polynomial.aeval B (Lagrange.interpolate Finset.univ lam lam) =
      ∑ i : Fin n, lam i • lagrangeProjector lam B i := by
    rw [Lagrange.interpolate_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, Algebra.smul_def, lagrangeProjector_def]
  rw [map_sub, Polynomial.aeval_X, hinterp, sub_eq_zero] at hzero
  exact hzero.symm

private theorem aeval_mul_of_mul_eq_smul {B Q : A} {μ : K}
    (hBQ : B * Q = μ • Q) (p : Polynomial K) :
    Polynomial.aeval B p * Q = p.eval μ • Q := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.eval_C, Algebra.smul_def]
  | add p q ihp ihq =>
    rw [map_add, add_mul, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial m a ih =>
    have heq : Polynomial.C a * Polynomial.X ^ (m + 1) =
        (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [heq, map_mul, Polynomial.aeval_X, mul_assoc, hBQ, mul_smul_comm, ih, smul_smul,
      mul_comm μ]
    conv_rhs => rw [Polynomial.eval_mul, Polynomial.eval_X]

private theorem mul_eq_smul_of_projector_decomp {n : ℕ} (lam : Fin n → K) (B : A)
    (Q : Fin n → A) (hmul : ∀ i j : Fin n, Q i * Q j = if i = j then Q i else 0)
    (hB : ∑ i : Fin n, lam i • Q i = B) (j : Fin n) :
    B * Q j = lam j • Q j := by
  rw [← hB, Finset.sum_mul]
  calc
    ∑ k : Fin n, (lam k • Q k) * Q j
        = ∑ k : Fin n, lam k • (Q k * Q j) :=
          Finset.sum_congr rfl fun k _ ↦ smul_mul_assoc _ _ _
    _ = ∑ k : Fin n, (if k = j then lam j • Q j else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hmul k j]
          split_ifs with hkj
          · subst hkj; rfl
          · rw [smul_zero]
    _ = lam j • Q j := by
          rw [Finset.sum_ite_eq' Finset.univ j (fun _ ↦ lam j • Q j),
            ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ j)).elim)]

/-- Uniqueness of the spectral projector decomposition: any family `Q : Fin n → A` summing to `1`,
orthogonal-idempotent, and satisfying `∑ i, lam i • Q i = B` equals `lagrangeProjector lam B`. -/
theorem projector_decomposition_unique {n : ℕ} (lam : Fin n → K)
    (hinj : Function.Injective lam) (B : A) (Q : Fin n → A)
    (hsum : ∑ i : Fin n, Q i = 1)
    (hmul : ∀ i j : Fin n, Q i * Q j = if i = j then Q i else 0)
    (hB : ∑ i : Fin n, lam i • Q i = B) (i : Fin n) :
    Q i = lagrangeProjector lam B i := by
  classical
  have hBQ := mul_eq_smul_of_projector_decomp lam B Q hmul hB
  have hPQ : ∀ j : Fin n, lagrangeProjector lam B i * Q j = if i = j then Q j else 0 := fun j ↦ by
    rw [lagrangeProjector_def, aeval_mul_of_mul_eq_smul (hBQ j)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i), one_smul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
        Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), zero_smul]
  calc
    Q i = ∑ j : Fin n, (if i = j then Q j else 0) := by
          rw [Finset.sum_ite_eq Finset.univ i Q,
            ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ i)).elim)]
    _ = ∑ j : Fin n, lagrangeProjector lam B i * Q j := by
          refine Finset.sum_congr rfl fun j _ ↦ (hPQ j).symm
    _ = lagrangeProjector lam B i * ∑ j : Fin n, Q j := (Finset.mul_sum _ _ _).symm
    _ = lagrangeProjector lam B i := by rw [hsum, mul_one]

/-- Any operator admitting an orthogonal-idempotent spectral decomposition `B = ∑ i, lam i • Q i`
with `∑ i, Q i = 1` automatically satisfies the $n$-th order reduction relation
$\prod_i (B - \lambda_i I) = 0$. -/
theorem aeval_prod_eq_zero_of_projector_decomp {n : ℕ} (lam : Fin n → K) (B : A)
    (Q : Fin n → A) (hsum : ∑ i : Fin n, Q i = 1)
    (hmul : ∀ i j : Fin n, Q i * Q j = if i = j then Q i else 0)
    (hB : ∑ i : Fin n, lam i • Q i = B) :
    Polynomial.aeval B (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) = 0 := by
  have hBQ := mul_eq_smul_of_projector_decomp lam B Q hmul hB
  set p : Polynomial K := ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))
  have hpQ : ∀ j : Fin n, Polynomial.aeval B p * Q j = 0 := fun j ↦ by
    rw [aeval_mul_of_mul_eq_smul (hBQ j) p]
    have hev : p.eval (lam j) = 0 := by
      dsimp only [p]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hev, zero_smul]
  calc
    Polynomial.aeval B p
        = Polynomial.aeval B p * ∑ j : Fin n, Q j := by rw [hsum, mul_one]
    _ = ∑ j : Fin n, Polynomial.aeval B p * Q j := Finset.mul_sum _ _ _
    _ = 0 := Finset.sum_eq_zero fun j _ ↦ hpQ j

/-- Multiplying two linear combinations of an orthogonal-idempotent family multiplies their
coefficients pointwise. -/
theorem sum_smul_mul_sum_smul_of_orthogonal_idempotent {n : ℕ} (P : Fin n → A)
    (hP : ∀ i j : Fin n, P i * P j = if i = j then P i else 0) (a b : Fin n → K) :
    (∑ i : Fin n, a i • P i) * (∑ j : Fin n, b j • P j) = ∑ i : Fin n, (a i * b i) • P i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  calc
    ∑ j : Fin n, (a i • P i) * (b j • P j)
        = ∑ j : Fin n, (a i * b j) • (P i * P j) := by
          refine Finset.sum_congr rfl fun j _ ↦ smul_mul_smul_comm _ _ _ _
    _ = ∑ j : Fin n, (if i = j then (a i * b i) • P i else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hP i j]
          split_ifs with hij
          · subst hij; rfl
          · rw [smul_zero]
    _ = (a i * b i) • P i := by
          rw [Finset.sum_ite_eq Finset.univ i (fun _ ↦ (a i * b i) • P i),
            ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ i)).elim)]

/-- Multiplication rule for Yang-Baxterized operators built from Lagrange spectral projectors. -/
theorem baxterizedOfProj_mul {n : ℕ} (lam : Fin n → K) (hinj : Function.Injective lam)
    (Lambda₁ Lambda₂ : Fin n → K → K) (B : A)
    (hpoly : Polynomial.aeval B (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) = 0)
    (u v : K) :
    baxterizedOfProj lam Lambda₁ B u * baxterizedOfProj lam Lambda₂ B v =
      ∑ i : Fin n, (Lambda₁ i u * Lambda₂ i v) • lagrangeProjector lam B i := by
  simp_rw [baxterizedOfProj_def]
  exact sum_smul_mul_sum_smul_of_orthogonal_idempotent (lagrangeProjector lam B)
    (lagrangeProjector_mul lam hinj B hpoly) (fun i ↦ Lambda₁ i u) (fun j ↦ Lambda₂ j v)

/-- Constant coefficient weights give a scalar multiple of the identity when $n \ge 1$. -/
theorem baxterizedOfProj_const {n : ℕ} [NeZero n] (lam : Fin n → K)
    (hinj : Function.Injective lam) (c : K) (B : A) (u : K) :
    baxterizedOfProj lam (fun _ _ ↦ c) B u = c • (1 : A) := by
  rw [baxterizedOfProj_def, ← Finset.smul_sum, sum_lagrangeProjector lam hinj B]

/-- Eigenvalue weights recover `B` from `baxterizedOfProj`. -/
theorem baxterizedOfProj_self {n : ℕ} (lam : Fin n → K) (hinj : Function.Injective lam)
    (B : A) (hpoly : Polynomial.aeval B (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) = 0)
    (u : K) :
    baxterizedOfProj lam (fun i _ ↦ lam i) B u = B := by
  rw [baxterizedOfProj_def]
  exact sum_smul_lagrangeProjector lam hinj B hpoly

end SpectralProjectors

/-! ### 4. Li's spectral parameter ansatz and constraints -/

section LiAnsatz

variable {K A : Type*} [Field K]

private theorem liLambda_root_aux {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) :
    ∀ (d a : ℕ) (ha : a + d = n),
      (∏ j : Fin n, if a ≤ (j : ℕ) then
          lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩
        else 1) * lam (Fin.last n) = lam ⟨a, by omega⟩ := by
  intro d
  induction d with
  | zero =>
    intro a ha
    have hprod : (∏ j : Fin n, if a ≤ (j : ℕ) then
        lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩ else 1) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
    rw [hprod, one_mul]
    congr 1
    exact Fin.ext (by simp; omega)
  | succ d ih =>
    intro a ha
    let j₀ : Fin n := ⟨a, by omega⟩
    have hj₀ : (j₀ : ℕ) = a := rfl
    have hsplit := (Finset.mul_prod_erase Finset.univ
      (fun j : Fin n ↦ if a ≤ (j : ℕ) then
        lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩ else 1)
      (Finset.mem_univ j₀)).symm
    have hhead : (if a ≤ (j₀ : ℕ) then
        lam ⟨j₀, by omega⟩ / lam ⟨(j₀ : ℕ) + 1, by omega⟩ else 1) =
        lam ⟨a, by omega⟩ / lam ⟨a + 1, by omega⟩ :=
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)
    have htail :
        (∏ j ∈ Finset.univ.erase j₀, if a ≤ (j : ℕ) then
          lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩ else 1) =
        ∏ j : Fin n, if a + 1 ≤ (j : ℕ) then
          lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩ else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin n ↦ if a + 1 ≤ (j : ℕ) then
          lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩ else 1)
        (Finset.mem_univ j₀)]
      have h1 : (if a + 1 ≤ (j₀ : ℕ) then
          lam ⟨j₀, by omega⟩ / lam ⟨(j₀ : ℕ) + 1, by omega⟩ else 1) = 1 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hnev : (j : ℕ) ≠ a := fun hv ↦ hne (Fin.ext hv)
      have hiff : a ≤ (j : ℕ) ↔ a + 1 ≤ (j : ℕ) := by omega
      simp only [hiff]
    rw [hsplit, hhead, htail, mul_assoc, ih (a + 1) (by omega),
      div_mul_cancel₀ _ (hlam ⟨a + 1, by omega⟩)]

/-- At any common root `u₀` of `f l`, Li's spectral parameter ansatz evaluates to the
eigenvalue `lam i` by telescoping cancellation. -/
theorem liLambda_at_root {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (f : Fin n → K → K) (u₀ : K)
    (hf : ∀ l : Fin n, f l u₀ = 0) (i : Fin (n + 1)) :
    liLambda lam f i u₀ = lam i := by
  rw [liLambda_def]
  have hprod :
      (∏ j : Fin n, if (j : ℕ) < i then
          (lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩) * f j u₀ + 1
        else
          f j u₀ + lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩) =
      ∏ j : Fin n, if (i : ℕ) ≤ (j : ℕ) then
        lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩ else 1 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hf j, mul_zero, zero_add, zero_add]
    by_cases hij : (j : ℕ) < i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  rw [hprod]
  have haux := liLambda_root_aux lam hlam (n - (i : ℕ)) (i : ℕ) (by omega)
  simpa only [Fin.eta] using haux

/-- Specialization of `baxterizedOfProj` at a common root `u₀` recovers `B`. -/
theorem baxterizedOfProj_liLambda_at_root [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin (n + 1) → K) (hinj : Function.Injective lam)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (f : Fin n → K → K) (u₀ : K)
    (hf : ∀ l : Fin n, f l u₀ = 0) (B : A)
    (hpoly : Polynomial.aeval B (∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (lam i))) = 0) :
    baxterizedOfProj lam (liLambda lam f) B u₀ = B := by
  rw [baxterizedOfProj_def]
  have hsum : (∑ i : Fin (n + 1), liLambda lam f i u₀ • lagrangeProjector lam B i) =
      ∑ i : Fin (n + 1), lam i • lagrangeProjector lam B i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [liLambda_at_root lam hlam f u₀ hf i]
  rw [hsum]
  exact sum_smul_lagrangeProjector lam hinj B hpoly

/-- Whenever `f l u₁ = 1` for all `l`, Li's `liLambda lam f i u₁` takes the same value for every
index `i`, equal to `(∏ j : Fin n, (1 + lam j.castSucc / lam j.succ)) * lam (Fin.last n)`. -/
theorem liLambda_eq_of_eq_one {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (f : Fin n → K → K)
    (u₁ : K) (hf : ∀ l : Fin n, f l u₁ = 1) (i : Fin (n + 1)) :
    liLambda lam f i u₁ =
      (∏ j : Fin n, (1 + lam j.castSucc / lam j.succ)) * lam (Fin.last n) := by
  rw [liLambda_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hf j, mul_one]
  split_ifs
  · change lam j.castSucc / lam j.succ + 1 = 1 + lam j.castSucc / lam j.succ
    rw [div_add_one (hlam j.succ), one_add_div (hlam j.succ), add_comm]
  · rfl

/-- At `u = 0` with `f l 0 = 1`, `liLambda` is independent of `i` and evaluates to the closed
product `(∏ j, (1 + lam j.castSucc / lam j.succ)) * lam (Fin.last n)`. -/
theorem liLambda_at_zero {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (f : Fin n → K → K)
    (hf0 : ∀ l : Fin n, f l 0 = 1) (i : Fin (n + 1)) :
    liLambda lam f i 0 =
      (∏ j : Fin n, (1 + lam j.castSucc / lam j.succ)) * lam (Fin.last n) :=
  liLambda_eq_of_eq_one lam hlam f 0 hf0 i

/-- Index-independence of `liLambda` at `u = 0` when `f l 0 = 1`. -/
theorem liLambda_at_zero_eq {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (f : Fin n → K → K)
    (hf0 : ∀ l : Fin n, f l 0 = 1) (i j : Fin (n + 1)) :
    liLambda lam f i 0 = liLambda lam f j 0 := by
  rw [liLambda_at_zero lam hlam f hf0 i, liLambda_at_zero lam hlam f hf0 j]

/-- Initial condition $\check{R}(0) = C \cdot I$ for `baxterizedOfProj` with Li's spectral
ansatz when `f l 0 = 1`. -/
theorem baxterizedOfProj_liLambda_at_zero [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin (n + 1) → K) (hinj : Function.Injective lam)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (f : Fin n → K → K)
    (hf0 : ∀ l : Fin n, f l 0 = 1) (B : A) :
    baxterizedOfProj lam (liLambda lam f) B 0 = liLambda lam f 0 0 • (1 : A) := by
  rw [baxterizedOfProj_def]
  have hsum : (∑ i : Fin (n + 1), liLambda lam f i 0 • lagrangeProjector lam B i) =
      ∑ i : Fin (n + 1), liLambda lam f 0 0 • lagrangeProjector lam B i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [liLambda_at_zero_eq lam hlam f hf0 i 0]
  rw [hsum, ← Finset.smul_sum, sum_lagrangeProjector lam hinj B]

private theorem liLambda_mul_neg_formula {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (y : K → K) (u : K)
    (hy : y u * y (-u) = 1) (i : Fin (n + 1)) :
    liLambda lam (fun _ ↦ y) i u * liLambda lam (fun _ ↦ y) i (-u) =
      (∏ j : Fin n,
        (y u + lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩) *
          (y (-u) + lam ⟨j, by omega⟩ / lam ⟨(j : ℕ) + 1, by omega⟩)) *
        (lam (Fin.last n) * lam (Fin.last n)) := by
  rw [liLambda_def, liLambda_def, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs
  · set a : K := lam ⟨j, by omega⟩
    set b : K := lam ⟨(j : ℕ) + 1, by omega⟩
    have hb : b ≠ 0 := hlam ⟨(j : ℕ) + 1, by omega⟩
    field_simp [hb]
    calc
      (a * y u + b) * (a * y (-u) + b)
          = a * a * (y u * y (-u)) + a * b * (y u + y (-u)) + b * b := by ring
      _ = a * a * 1 + a * b * (y u + y (-u)) + b * b := by rw [hy]
      _ = a * a + a * b * (y u + y (-u)) + b * b * (y u * y (-u)) := by rw [hy]; ring
      _ = (b * y u + a) * (b * y (-u) + a) := by ring
  · rfl

/-- For index-independent `f l = y` satisfying `y u * y (-u) = 1`, the product
`liLambda lam (fun _ ↦ y) i u * liLambda lam (fun _ ↦ y) i (-u)` is independent of `i`. -/
theorem liLambda_mul_neg_const {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (y : K → K) (u : K)
    (hy : y u * y (-u) = 1) (i : Fin (n + 1)) :
    liLambda lam (fun _ ↦ y) i u * liLambda lam (fun _ ↦ y) i (-u) =
      liLambda lam (fun _ ↦ y) 0 u * liLambda lam (fun _ ↦ y) 0 (-u) := by
  rw [liLambda_mul_neg_formula lam hlam y u hy i, liLambda_mul_neg_formula lam hlam y u hy 0]

/-- Equality of `Λ_i(u) Λ_i(-u)` and `Λ_j(u) Λ_j(-u)` for index-independent `f l = y`
satisfying `y u * y (-u) = 1`. -/
theorem liLambda_mul_neg_eq {n : ℕ} (lam : Fin (n + 1) → K)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (y : K → K) (u : K)
    (hy : y u * y (-u) = 1) (i j : Fin (n + 1)) :
    liLambda lam (fun _ ↦ y) i u * liLambda lam (fun _ ↦ y) i (-u) =
      liLambda lam (fun _ ↦ y) j u * liLambda lam (fun _ ↦ y) j (-u) := by
  rw [liLambda_mul_neg_const lam hlam y u hy i, liLambda_mul_neg_const lam hlam y u hy j]

/-- First inversion (unitarity) relation $\check{R}(u) \check{R}(-u) = \rho(u) I$ for
`baxterizedOfProj` with Li's index-independent ansatz when `y u * y (-u) = 1`. -/
theorem baxterizedOfProj_liLambda_unitarity [Ring A] [Algebra K A] {n : ℕ}
    (lam : Fin (n + 1) → K) (hinj : Function.Injective lam)
    (hlam : ∀ j : Fin (n + 1), lam j ≠ 0) (y : K → K) (u : K)
    (hy : y u * y (-u) = 1) (B : A)
    (hpoly : Polynomial.aeval B (∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (lam i))) = 0) :
    baxterizedOfProj lam (liLambda lam (fun _ ↦ y)) B u *
        baxterizedOfProj lam (liLambda lam (fun _ ↦ y)) B (-u) =
      (liLambda lam (fun _ ↦ y) 0 u * liLambda lam (fun _ ↦ y) 0 (-u)) • (1 : A) := by
  rw [baxterizedOfProj_mul lam hinj _ _ B hpoly]
  have hsum :
      (∑ i : Fin (n + 1),
        (liLambda lam (fun _ ↦ y) i u * liLambda lam (fun _ ↦ y) i (-u)) •
          lagrangeProjector lam B i) =
      ∑ i : Fin (n + 1),
        (liLambda lam (fun _ ↦ y) 0 u * liLambda lam (fun _ ↦ y) 0 (-u)) •
          lagrangeProjector lam B i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [liLambda_mul_neg_const lam hlam y u hy i]
  rw [hsum, ← Finset.smul_sum, sum_lagrangeProjector lam hinj B]

end LiAnsatz

/-! ### 5. Concrete 3×3 rational diagonal witness and Markov non-vacuity -/

section NonVacuity

/-- Three distinct nonzero rational eigenvalues `(1, 2, 3)`. -/
def exampleEigenvalues : Fin 3 → ℚ := ![1, 2, 3]

theorem exampleEigenvalues_def : exampleEigenvalues = ![1, 2, 3] := (rfl)

@[simp]
theorem exampleEigenvalues_zero : exampleEigenvalues 0 = 1 := (rfl)

@[simp]
theorem exampleEigenvalues_one : exampleEigenvalues 1 = 2 := (rfl)

@[simp]
theorem exampleEigenvalues_two : exampleEigenvalues 2 = 3 := (rfl)

/-- Concrete $3 \times 3$ diagonal rational matrix $B = \mathrm{diag}(1, 2, 3)$. -/
def exampleDiagMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal exampleEigenvalues

theorem exampleDiagMatrix_def :
    exampleDiagMatrix = Matrix.diagonal exampleEigenvalues := (rfl)

/-- Rational spectral function `y(u) = (1 + u) / (1 - u)` with `y(0) = 1`, `y(-1) = 0`, and
`y(u) * y(-u) = 1` away from `±1`. -/
def exampleSpecFun (u : ℚ) : ℚ := (1 + u) / (1 - u)

theorem exampleSpecFun_def (u : ℚ) : exampleSpecFun u = (1 + u) / (1 - u) := (rfl)

private theorem aeval_diagonal {N : ℕ} (v : Fin N → ℚ) (p : Polynomial ℚ) :
    Polynomial.aeval (Matrix.diagonal v) p = Matrix.diagonal (fun i ↦ p.eval (v i)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, Matrix.diagonal_add]
    simp only [Polynomial.eval_add]
  | monomial m a ih =>
    have heq : Polynomial.C a * Polynomial.X ^ (m + 1) =
        (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [heq, map_mul, ih, Polynomial.aeval_X, Matrix.diagonal_mul_diagonal]
    simp only [Polynomial.eval_mul, Polynomial.eval_X]

theorem exampleEigenvalues_injective : Function.Injective exampleEigenvalues := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem exampleEigenvalues_ne_zero (j : Fin 3) : exampleEigenvalues j ≠ 0 := by
  fin_cases j <;> norm_num

theorem exampleDiagMatrix_annihilated :
    Polynomial.aeval exampleDiagMatrix
      (∏ i : Fin 3, (Polynomial.X - Polynomial.C (exampleEigenvalues i))) = 0 := by
  rw [exampleDiagMatrix_def, aeval_diagonal]
  have hzero : ∀ k : Fin 3,
      (∏ i : Fin 3, (Polynomial.X - Polynomial.C (exampleEigenvalues i))).eval
        (exampleEigenvalues k) = 0 := fun k ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  ext i j
  simp [Matrix.diagonal_apply, hzero]

theorem example_lagrangeProjector_eq_diagonal (i : Fin 3) :
    lagrangeProjector exampleEigenvalues exampleDiagMatrix i =
      Matrix.diagonal (fun k : Fin 3 ↦ if k = i then (1 : ℚ) else 0) := by
  rw [lagrangeProjector_def, exampleDiagMatrix_def, aeval_diagonal]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Lagrange.eval_basis_self exampleEigenvalues_injective.injOn (Finset.mem_univ k)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hki h).elim),
      Lagrange.eval_basis_of_ne (Ne.symm hki) (Finset.mem_univ k)]

theorem example_sum_lagrangeProjector :
    ∑ i : Fin 3, lagrangeProjector exampleEigenvalues exampleDiagMatrix i = 1 :=
  sum_lagrangeProjector exampleEigenvalues exampleEigenvalues_injective exampleDiagMatrix

theorem example_lagrangeProjector_mul_self (i : Fin 3) :
    lagrangeProjector exampleEigenvalues exampleDiagMatrix i *
        lagrangeProjector exampleEigenvalues exampleDiagMatrix i =
      lagrangeProjector exampleEigenvalues exampleDiagMatrix i :=
  lagrangeProjector_mul_self exampleEigenvalues exampleEigenvalues_injective exampleDiagMatrix
    exampleDiagMatrix_annihilated i

theorem example_lagrangeProjector_mul_ne {i j : Fin 3} (hij : i ≠ j) :
    lagrangeProjector exampleEigenvalues exampleDiagMatrix i *
        lagrangeProjector exampleEigenvalues exampleDiagMatrix j = 0 :=
  lagrangeProjector_mul_ne exampleEigenvalues exampleEigenvalues_injective exampleDiagMatrix
    exampleDiagMatrix_annihilated hij

theorem example_sum_smul_lagrangeProjector :
    ∑ i : Fin 3, exampleEigenvalues i •
      lagrangeProjector exampleEigenvalues exampleDiagMatrix i = exampleDiagMatrix :=
  sum_smul_lagrangeProjector exampleEigenvalues exampleEigenvalues_injective exampleDiagMatrix
    exampleDiagMatrix_annihilated

theorem exampleSpecFun_neg_one : exampleSpecFun (-1) = 0 := by
  rw [exampleSpecFun_def]; norm_num

theorem exampleSpecFun_zero : exampleSpecFun 0 = 1 := by
  rw [exampleSpecFun_def]; norm_num

theorem exampleSpecFun_mul_neg {u : ℚ} (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    exampleSpecFun u * exampleSpecFun (-u) = 1 := by
  rw [exampleSpecFun_def, exampleSpecFun_def]
  have h1 : (1 - u : ℚ) ≠ 0 := sub_ne_zero.mpr hu1.symm
  have h2 : (1 - -u : ℚ) ≠ 0 := by
    intro h
    apply hu2
    linarith
  field_simp [h1, h2]
  ring

theorem example_baxterized_at_root :
    baxterizedOfProj exampleEigenvalues
        (liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun)) exampleDiagMatrix (-1) =
      exampleDiagMatrix :=
  baxterizedOfProj_liLambda_at_root exampleEigenvalues exampleEigenvalues_injective
    exampleEigenvalues_ne_zero (fun _ ↦ exampleSpecFun) (-1)
    (fun _ ↦ exampleSpecFun_neg_one) exampleDiagMatrix exampleDiagMatrix_annihilated

theorem example_baxterized_at_zero :
    baxterizedOfProj exampleEigenvalues
        (liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun)) exampleDiagMatrix 0 =
      (15 / 2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  rw [baxterizedOfProj_liLambda_at_zero exampleEigenvalues exampleEigenvalues_injective
      exampleEigenvalues_ne_zero (fun _ ↦ exampleSpecFun) (fun _ ↦ exampleSpecFun_zero)
      exampleDiagMatrix,
    liLambda_at_zero exampleEigenvalues exampleEigenvalues_ne_zero (fun _ ↦ exampleSpecFun)
      (fun _ ↦ exampleSpecFun_zero)]
  have hval : (∏ j : Fin 2, (1 + exampleEigenvalues j.castSucc / exampleEigenvalues j.succ)) *
      exampleEigenvalues (Fin.last 2) = (15 / 2 : ℚ) := by
    rw [Fin.prod_univ_two]
    norm_num
  rw [hval]

theorem example_baxterized_unitarity {u : ℚ} (hu1 : u ≠ 1) (hu2 : u ≠ -1) :
    baxterizedOfProj exampleEigenvalues
        (liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun)) exampleDiagMatrix u *
      baxterizedOfProj exampleEigenvalues
        (liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun)) exampleDiagMatrix (-u) =
      (liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun) 0 u *
        liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun) 0 (-u)) •
        (1 : Matrix (Fin 3) (Fin 3) ℚ) :=
  baxterizedOfProj_liLambda_unitarity exampleEigenvalues exampleEigenvalues_injective
    exampleEigenvalues_ne_zero exampleSpecFun u (exampleSpecFun_mul_neg hu1 hu2)
    exampleDiagMatrix exampleDiagMatrix_annihilated

theorem example_baxterized_unitarity_half :
    baxterizedOfProj exampleEigenvalues
        (liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun)) exampleDiagMatrix (1 / 2) *
      baxterizedOfProj exampleEigenvalues
        (liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun)) exampleDiagMatrix (-(1 / 2)) =
      (385 / 4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  rw [example_baxterized_unitarity (by norm_num) (by norm_num)]
  have hval :
      liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun) 0 (1 / 2) *
        liLambda exampleEigenvalues (fun _ ↦ exampleSpecFun) 0 (-(1 / 2)) = (385 / 4 : ℚ) := by
    rw [liLambda_def, liLambda_def, Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [exampleSpecFun_def]
  rw [hval]

/-- Non-vacuous stabilization example via `MarkovMoveRel`: the single crossing on two strands
has the same closure (up to Reidemeister moves) and Jones Markov trace as the one-strand trivial
braid. -/
theorem example_markovMoveRel_unknot {R : Type*} [CommRing R] (a : Rˣ) :
    MarkovMoveRel ⟨0, (1 : BraidGroup 1)⟩ ⟨1, BraidGroup.sigma (Fin.last 0)⟩ ∧
      (⟨1, BraidGroup.sigma (Fin.last 0)⟩ : MarkovBraid).jonesTrace a =
        TemperleyLieb.jonesDelta a := by
  have hmove : MarkovMoveRel ⟨0, (1 : BraidGroup 1)⟩ ⟨1, BraidGroup.sigma (Fin.last 0)⟩ := by
    simpa only [map_one, one_mul] using MarkovMoveRel.stabilize (1 : BraidGroup 1)
  refine ⟨hmove, ?_⟩
  rw [← hmove.jonesTrace_eq a, MarkovBraid.jonesTrace_one_strand]

end NonVacuity

end Papers.arxiv_2305_03011
