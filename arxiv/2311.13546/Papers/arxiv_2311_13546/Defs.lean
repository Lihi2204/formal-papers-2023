module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Ayanzadeh, Ahmad Mousavi, Amirhossein
   Basareh, Narges Alavisamani, Kazem Taram, "Enigma: Application-Layer Privacy for Quantum
   Optimization on Untrusted Computers", arXiv:2311.13546, https://arxiv.org/abs/2311.13546.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Enigma (arXiv:2311.13546)

Core mathematical definitions and basic properties for the Ising Hamiltonian, Quadratic
Unconstrained Binary Optimization (QUBO), spin/binary encodings, problem graphs, global minima,
spectral gap, and Approximation Ratio / Restricted Approximation Ratio metrics from Sections 2–3
of `arXiv:2311.13546` (`main.tex`).

## Main definitions

* `IsSpinVec`, `IsBinaryVec`, `spinOfBinary`, `binaryOfSpin`, `spinOfBool`, `binaryOfBool`:
  spin (`{-1, +1}`) and binary (`{0, 1}`) vector predicates and conversions.
* `IsingHamiltonian`: the Ising Hamiltonian objective `eqn:Ising` (`main.tex:275-281`), its
  evaluation `IsingHamiltonian.eval`, problem graph `IsingHamiltonian.problemGraph`, global
  minimum value `IsingHamiltonian.globalMinVal`, global minimizer predicate
  `IsingHamiltonian.IsGlobalMin`, and spectral gap `IsingHamiltonian.spectralGap`.
* `quboEval`, `IsQuboGlobalMin`, `quboMinVal`, `matrixSupportGraph`: QUBO quadratic objective
  `xᵀ A x` (`eqn:x_A_x`, `main.tex:766-770`) and its off-diagonal support graph.
* `IsProbDist`, `expectedEnergy`, `approxRatio`, `restrictedExpectedEnergy`,
  `restrictedApproxRatio`: Approximation Ratio (`eqn:AR`) and Restricted Approximation Ratio
  (`eqn:RAR`) (`main.tex:419-432`).

## Main results

* `approxRatio_le_one`, `restrictedApproxRatio_le_one`: when the global minimum is negative,
  `AR ≤ 1` and `RAR ≤ 1` (`main.tex:424`, `main.tex:431`).
-/

public section

namespace Papers.arxiv_2311_13546

open Finset Matrix

/-! ### Spin and binary vectors -/

/-- A real vector `z : ι → ℝ` is a spin vector if every entry lies in `{-1, +1}`
(`main.tex:281`). -/
def IsSpinVec {ι : Type*} (z : ι → ℝ) : Prop :=
  ∀ i, z i = -1 ∨ z i = 1

/-- Characterization of `IsSpinVec`. -/
theorem isSpinVec_iff {ι : Type*} {z : ι → ℝ} :
    IsSpinVec z ↔ ∀ i, z i = -1 ∨ z i = 1 := by
  rfl

/-- A real vector `x : ι → ℝ` is a binary vector if every entry lies in `{0, 1}`
(`main.tex:737`, `main.tex:765`). -/
def IsBinaryVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

/-- Characterization of `IsBinaryVec`. -/
theorem isBinaryVec_iff {ι : Type*} {x : ι → ℝ} :
    IsBinaryVec x ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  rfl

/-- Convert a Boolean assignment to a spin vector (`false ↦ -1`, `true ↦ 1`). -/
def spinOfBool {ι : Type*} (b : ι → Bool) : ι → ℝ :=
  fun i ↦ if b i then 1 else -1

/-- Convert a spin vector to a Boolean assignment (`z i = 1 ↦ true`, otherwise `false`). -/
noncomputable def boolOfSpin {ι : Type*} (z : ι → ℝ) : ι → Bool :=
  fun i ↦ by classical exact decide (z i = 1)

/-- Convert a Boolean assignment to a binary vector (`false ↦ 0`, `true ↦ 1`). -/
def binaryOfBool {ι : Type*} (b : ι → Bool) : ι → ℝ :=
  fun i ↦ if b i then 1 else 0

/-- Convert a binary vector to a Boolean assignment (`x i = 1 ↦ true`, otherwise `false`). -/
noncomputable def boolOfBinary {ι : Type*} (x : ι → ℝ) : ι → Bool :=
  fun i ↦ by classical exact decide (x i = 1)

/-- Linear bijection from binary variables `x ∈ {0, 1}ⁿ` to spin variables `z ∈ {-1, +1}ⁿ`
given by `zᵢ = 2 xᵢ - 1` (`main.tex:737-741`). -/
def spinOfBinary {ι : Type*} (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ 2 * x i - 1

/-- Linear bijection from spin variables `z ∈ {-1, +1}ⁿ` to binary variables `x ∈ {0, 1}ⁿ`
given by `xᵢ = (zᵢ + 1) / 2` (`main.tex:737-741`). -/
noncomputable def binaryOfSpin {ι : Type*} (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ (z i + 1) / 2

/-- Coordinate value of `spinOfBool` at `true`. -/
@[simp]
theorem spinOfBool_eq_one_of_true {ι : Type*} {b : ι → Bool} {i : ι} (h : b i = true) :
    spinOfBool b i = 1 := by
  simp [spinOfBool, h]

/-- Coordinate value of `spinOfBool` at `false`. -/
@[simp]
theorem spinOfBool_eq_neg_one_of_false {ι : Type*} {b : ι → Bool} {i : ι} (h : b i = false) :
    spinOfBool b i = -1 := by
  simp [spinOfBool, h]

/-- Coordinate formula for `spinOfBool`. -/
theorem spinOfBool_apply {ι : Type*} (b : ι → Bool) (i : ι) :
    spinOfBool b i = if b i then 1 else -1 := by
  rfl

/-- Coordinate formula for `binaryOfBool`. -/
theorem binaryOfBool_apply {ι : Type*} (b : ι → Bool) (i : ι) :
    binaryOfBool b i = if b i then 1 else 0 := by
  rfl

/-- Coordinate formula for `spinOfBinary`. -/
theorem spinOfBinary_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    spinOfBinary x i = 2 * x i - 1 := by
  rfl

/-- Coordinate formula for `binaryOfSpin`. -/
theorem binaryOfSpin_apply {ι : Type*} (z : ι → ℝ) (i : ι) :
    binaryOfSpin z i = (z i + 1) / 2 := by
  rfl

/-- Every `spinOfBool b` is a spin vector. -/
theorem isSpinVec_spinOfBool {ι : Type*} (b : ι → Bool) :
    IsSpinVec (spinOfBool b) := by
  intro i
  cases h : b i <;> simp [spinOfBool, h]

/-- Every `binaryOfBool b` is a binary vector. -/
theorem isBinaryVec_binaryOfBool {ι : Type*} (b : ι → Bool) :
    IsBinaryVec (binaryOfBool b) := by
  intro i
  cases h : b i <;> simp [binaryOfBool, h]

/-- Round-trip: `spinOfBool (boolOfSpin z) = z` on spin vectors. -/
theorem spinOfBool_boolOfSpin {ι : Type*} {z : ι → ℝ} (hz : IsSpinVec z) :
    spinOfBool (boolOfSpin z) = z := by
  funext i
  classical
  rcases hz i with hi | hi
  · simp [spinOfBool, boolOfSpin, hi]
    norm_num
  · simp [spinOfBool, boolOfSpin, hi]

/-- Round-trip: `boolOfSpin (spinOfBool b) = b`. -/
theorem boolOfSpin_spinOfBool {ι : Type*} (b : ι → Bool) :
    boolOfSpin (spinOfBool b) = b := by
  funext i
  classical
  cases h : b i
  · simp [boolOfSpin, spinOfBool, h]
    norm_num
  · simp [boolOfSpin, spinOfBool, h]

/-- Round-trip: `binaryOfBool (boolOfBinary x) = x` on binary vectors. -/
theorem binaryOfBool_boolOfBinary {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) :
    binaryOfBool (boolOfBinary x) = x := by
  funext i
  classical
  rcases hx i with hi | hi <;> simp [binaryOfBool, boolOfBinary, hi]

/-- Round-trip: `boolOfBinary (binaryOfBool b) = b`. -/
theorem boolOfBinary_binaryOfBool {ι : Type*} (b : ι → Bool) :
    boolOfBinary (binaryOfBool b) = b := by
  funext i
  classical
  cases h : b i <;> simp [boolOfBinary, binaryOfBool, h]

/-- `spinOfBinary` maps binary vectors to spin vectors. -/
theorem isSpinVec_spinOfBinary {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) :
    IsSpinVec (spinOfBinary x) := by
  intro i
  rcases hx i with hi | hi
  · left; simp [spinOfBinary, hi]
  · right; simp [spinOfBinary, hi]; ring

/-- `binaryOfSpin` maps spin vectors to binary vectors. -/
theorem isBinaryVec_binaryOfSpin {ι : Type*} {z : ι → ℝ} (hz : IsSpinVec z) :
    IsBinaryVec (binaryOfSpin z) := by
  intro i
  rcases hz i with hi | hi
  · left; simp [binaryOfSpin, hi]
  · right; simp [binaryOfSpin, hi]

/-- Round-trip: `spinOfBinary (binaryOfSpin z) = z` for all `z : ι → ℝ`. -/
@[simp]
theorem spinOfBinary_binaryOfSpin {ι : Type*} (z : ι → ℝ) :
    spinOfBinary (binaryOfSpin z) = z := by
  funext i
  simp only [spinOfBinary, binaryOfSpin]
  ring

/-- Round-trip: `binaryOfSpin (spinOfBinary x) = x` for all `x : ι → ℝ`. -/
@[simp]
theorem binaryOfSpin_spinOfBinary {ι : Type*} (x : ι → ℝ) :
    binaryOfSpin (spinOfBinary x) = x := by
  funext i
  simp only [binaryOfSpin, spinOfBinary]
  ring

/-- `spinOfBinary` agrees with `spinOfBool` on `binaryOfBool`. -/
theorem spinOfBinary_binaryOfBool {ι : Type*} (b : ι → Bool) :
    spinOfBinary (binaryOfBool b) = spinOfBool b := by
  funext i
  cases h : b i
  · simp [spinOfBinary, binaryOfBool, spinOfBool, h]
  · simp [spinOfBinary, binaryOfBool, spinOfBool, h]
    ring

/-- `binaryOfSpin` agrees with `binaryOfBool` on `spinOfBool`. -/
theorem binaryOfSpin_spinOfBool {ι : Type*} (b : ι → Bool) :
    binaryOfSpin (spinOfBool b) = binaryOfBool b := by
  rw [← spinOfBinary_binaryOfBool, binaryOfSpin_spinOfBinary]

/-- Every entry of a binary vector is idempotent: `x i * x i = x i`. -/
theorem IsBinaryVec.mul_self {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) (i : ι) :
    x i * x i = x i := by
  rcases hx i with hi | hi <;> simp [hi]

/-- Every entry of a binary vector is nonnegative. -/
theorem IsBinaryVec.nonneg {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) (i : ι) :
    0 ≤ x i := by
  rcases hx i with hi | hi <;> linarith

/-- Every entry of a spin vector squares to `1`. -/
theorem IsSpinVec.mul_self {ι : Type*} {z : ι → ℝ} (hz : IsSpinVec z) (i : ι) :
    z i * z i = 1 := by
  rcases hz i with hi | hi <;> simp [hi]

/-- The zero vector is a binary vector. -/
theorem isBinaryVec_zero {ι : Type*} : IsBinaryVec (0 : ι → ℝ) :=
  fun _ ↦ Or.inl rfl

/-- `Sum.elim x y` is binary iff both `x` and `y` are binary. -/
theorem isBinaryVec_sumElim_iff {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} :
    IsBinaryVec (Sum.elim x y) ↔ IsBinaryVec x ∧ IsBinaryVec y := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (.inl i), fun j ↦ h (.inr j)⟩
  · rintro ⟨hx, hy⟩ (i | j)
    · exact hx i
    · exact hy j

/-- Composing a binary vector with a bijection preserves `IsBinaryVec`. -/
theorem isBinaryVec_comp_equiv_iff {ι κ : Type*} (e : ι ≃ κ) {x : κ → ℝ} :
    IsBinaryVec (x ∘ e) ↔ IsBinaryVec x := by
  constructor
  · intro h k
    simpa using h (e.symm k)
  · intro h i
    exact h (e i)

/-- Composing a spin vector with a bijection preserves `IsSpinVec`. -/
theorem isSpinVec_comp_equiv_iff {ι κ : Type*} (e : ι ≃ κ) {z : κ → ℝ} :
    IsSpinVec (z ∘ e) ↔ IsSpinVec z := by
  constructor
  · intro h k
    simpa using h (e.symm k)
  · intro h i
    exact h (e i)

/-! ### Ising Hamiltonian -/

/-- An Ising Hamiltonian on `n` spin variables (`eqn:Ising`, `main.tex:275-281`), specifying
linear coefficients `h`, quadratic coefficients `J` (evaluated on pairs `i < j`), and constant
`offset`. -/
@[ext]
structure IsingHamiltonian (n : ℕ) where
  /-- Linear coefficients `hᵢ ∈ ℝ`. -/
  h : Fin n → ℝ
  /-- Quadratic interaction coefficients `Jᵢⱼ ∈ ℝ` (summed over `i < j`). -/
  J : Fin n → Fin n → ℝ
  /-- Additive constant offset. -/
  offset : ℝ

namespace IsingHamiltonian

/-- An Ising Hamiltonian is in canonical strictly-upper-triangular form if `J i j = 0` whenever
`j ≤ i` (matching the index range `i < j` in `eqn:Ising`). -/
def IsCanonical {n : ℕ} (H : IsingHamiltonian n) : Prop :=
  ∀ i j : Fin n, j ≤ i → H.J i j = 0

/-- Characterization of `IsCanonical`. -/
theorem isCanonical_iff {n : ℕ} {H : IsingHamiltonian n} :
    H.IsCanonical ↔ ∀ i j : Fin n, j ≤ i → H.J i j = 0 := by
  rfl

/-- Project an Ising Hamiltonian to canonical strictly-upper-triangular form without changing its
evaluation on any vector. -/
def canonicalize {n : ℕ} (H : IsingHamiltonian n) : IsingHamiltonian n where
  h := H.h
  J := fun i j ↦ if i < j then H.J i j else 0
  offset := H.offset

/-- Evaluation of an Ising Hamiltonian on a vector `z : Fin n → ℝ` (`eqn:Ising`,
`main.tex:276-278`):
`f(z) = ∑ i, h i * z i + ∑ i, ∑ j with i < j, J i j * z i * z j + offset`. -/
def eval {n : ℕ} (H : IsingHamiltonian n) (z : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, H.h i * z i) +
    (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * z i * z j) + H.offset

/-- Formula for `IsingHamiltonian.eval`. -/
theorem eval_eq {n : ℕ} (H : IsingHamiltonian n) (z : Fin n → ℝ) :
    H.eval z =
      (∑ i : Fin n, H.h i * z i) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * z i * z j) + H.offset := by
  rfl

/-- `canonicalize H` is always canonical. -/
theorem isCanonical_canonicalize {n : ℕ} (H : IsingHamiltonian n) :
    H.canonicalize.IsCanonical := by
  intro i j hji
  simp [canonicalize, not_lt.mpr hji]

/-- `canonicalize` preserves evaluation identically. -/
theorem eval_canonicalize {n : ℕ} (H : IsingHamiltonian n) (z : Fin n → ℝ) :
    H.canonicalize.eval z = H.eval z := by
  unfold eval canonicalize
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  simp [hij]

/-- The undirected problem graph of an Ising Hamiltonian (`main.tex:283`): vertices are the `n`
spin variables and `{i, j}` is an edge iff the corresponding quadratic coefficient `J i j` (for
`i < j`) is nonzero. -/
def problemGraph {n : ℕ} (H : IsingHamiltonian n) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ H.J i j ≠ 0) ∨ (j < i ∧ H.J j i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl i h⟩

/-- Adjacency characterization for `problemGraph`. -/
theorem problemGraph_adj_iff {n : ℕ} (H : IsingHamiltonian n) (i j : Fin n) :
    H.problemGraph.Adj i j ↔ (i < j ∧ H.J i j ≠ 0) ∨ (j < i ∧ H.J j i ≠ 0) := by
  rfl

/-- For `i < j`, adjacency in `problemGraph` is equivalent to `H.J i j ≠ 0`. -/
theorem problemGraph_adj_of_lt {n : ℕ} (H : IsingHamiltonian n) {i j : Fin n}
    (hij : i < j) : H.problemGraph.Adj i j ↔ H.J i j ≠ 0 := by
  constructor
  · rintro (⟨_, hne⟩ | ⟨hji, _⟩)
    · exact hne
    · exact False.elim (not_lt_of_gt hij hji)
  · intro hne
    exact Or.inl ⟨hij, hne⟩

/-- `canonicalize` preserves the problem graph. -/
theorem problemGraph_canonicalize {n : ℕ} (H : IsingHamiltonian n) :
    H.canonicalize.problemGraph = H.problemGraph := by
  ext i j
  simp only [problemGraph_adj_iff, canonicalize]
  constructor
  · rintro (⟨hij, hne⟩ | ⟨hji, hne⟩)
    · exact Or.inl ⟨hij, by simpa [hij] using hne⟩
    · exact Or.inr ⟨hji, by simpa [hji] using hne⟩
  · rintro (⟨hij, hne⟩ | ⟨hji, hne⟩)
    · exact Or.inl ⟨hij, by simpa [hij] using hne⟩
    · exact Or.inr ⟨hji, by simpa [hji] using hne⟩

/-- `z` is a global minimizer of `H` over all spin vectors `{-1, +1}ⁿ`. -/
def IsGlobalMin {n : ℕ} (H : IsingHamiltonian n) (z : Fin n → ℝ) : Prop :=
  IsSpinVec z ∧ ∀ w, IsSpinVec w → H.eval z ≤ H.eval w

/-- Characterization of `IsGlobalMin`. -/
theorem isGlobalMin_iff {n : ℕ} {H : IsingHamiltonian n} {z : Fin n → ℝ} :
    H.IsGlobalMin z ↔ IsSpinVec z ∧ ∀ w, IsSpinVec w → H.eval z ≤ H.eval w := by
  rfl

/-- The finite set of all energy levels attained by `H` on spin vectors `{-1, +1}ⁿ`. -/
noncomputable def energySet {n : ℕ} (H : IsingHamiltonian n) : Finset ℝ :=
  by classical exact Finset.univ.image (fun b : Fin n → Bool ↦ H.eval (spinOfBool b))

/-- `H.energySet` is always nonempty because `Fin n → Bool` is inhabited. -/
theorem energySet_nonempty {n : ℕ} (H : IsingHamiltonian n) :
    H.energySet.Nonempty := by
  classical
  exact (Finset.univ_nonempty (α := Fin n → Bool)).image _

/-- Membership in `energySet` characterizes spin evaluations of `H`. -/
theorem mem_energySet_iff {n : ℕ} (H : IsingHamiltonian n) (r : ℝ) :
    r ∈ H.energySet ↔ ∃ z, IsSpinVec z ∧ H.eval z = r := by
  classical
  simp only [energySet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨spinOfBool b, isSpinVec_spinOfBool b, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨boolOfSpin z, by rw [spinOfBool_boolOfSpin hz]⟩

/-- The global minimum value of `H` over all spin vectors `{-1, +1}ⁿ`. -/
noncomputable def globalMinVal {n : ℕ} (H : IsingHamiltonian n) : ℝ :=
  H.energySet.min' H.energySet_nonempty

/-- Every spin vector has energy at least `H.globalMinVal`. -/
theorem globalMinVal_le_eval {n : ℕ} (H : IsingHamiltonian n) {z : Fin n → ℝ}
    (hz : IsSpinVec z) : H.globalMinVal ≤ H.eval z :=
  Finset.min'_le H.energySet (H.eval z) ((H.mem_energySet_iff _).2 ⟨z, hz, rfl⟩)

/-- Every Ising Hamiltonian attains its global minimum at some spin vector. -/
theorem exists_isGlobalMin {n : ℕ} (H : IsingHamiltonian n) :
    ∃ z, H.IsGlobalMin z ∧ H.eval z = H.globalMinVal := by
  have hmem : H.globalMinVal ∈ H.energySet := Finset.min'_mem H.energySet H.energySet_nonempty
  obtain ⟨z, hz, hval⟩ := (H.mem_energySet_iff _).1 hmem
  refine ⟨z, ⟨hz, fun w hw ↦ ?_⟩, hval⟩
  rw [hval]
  exact H.globalMinVal_le_eval hw

/-- `z` is a global minimizer iff `z` is a spin vector with `H.eval z = H.globalMinVal`. -/
theorem isGlobalMin_iff_eval_eq_globalMinVal {n : ℕ} (H : IsingHamiltonian n)
    {z : Fin n → ℝ} :
    H.IsGlobalMin z ↔ IsSpinVec z ∧ H.eval z = H.globalMinVal := by
  constructor
  · rintro ⟨hz, hmin⟩
    refine ⟨hz, le_antisymm ?_ (H.globalMinVal_le_eval hz)⟩
    obtain ⟨w, ⟨hw, _⟩, hval⟩ := H.exists_isGlobalMin
    rw [← hval]
    exact hmin w hw
  · rintro ⟨hz, hval⟩
    exact ⟨hz, fun w hw ↦ hval ▸ H.globalMinVal_le_eval hw⟩

/-- `H` has an excited state if some spin vector achieves energy strictly above the global
minimum (i.e., `H` is non-constant on spin vectors). -/
def HasExcitedState {n : ℕ} (H : IsingHamiltonian n) : Prop :=
  ∃ z, IsSpinVec z ∧ H.globalMinVal < H.eval z

/-- Characterization of `HasExcitedState`. -/
theorem hasExcitedState_iff {n : ℕ} {H : IsingHamiltonian n} :
    H.HasExcitedState ↔ ∃ z, IsSpinVec z ∧ H.globalMinVal < H.eval z := by
  rfl

/-- The finite set of excited energy levels (those strictly above `H.globalMinVal`). -/
noncomputable def excitedEnergySet {n : ℕ} (H : IsingHamiltonian n) : Finset ℝ :=
  H.energySet.filter (fun r ↦ H.globalMinVal < r)

/-- Membership characterization for `excitedEnergySet`. -/
theorem mem_excitedEnergySet_iff {n : ℕ} (H : IsingHamiltonian n) (r : ℝ) :
    r ∈ H.excitedEnergySet ↔ r ∈ H.energySet ∧ H.globalMinVal < r := by
  simp [excitedEnergySet]

/-- `excitedEnergySet` is nonempty iff `H.HasExcitedState`. -/
theorem excitedEnergySet_nonempty_iff {n : ℕ} (H : IsingHamiltonian n) :
    H.excitedEnergySet.Nonempty ↔ H.HasExcitedState := by
  constructor
  · rintro ⟨r, hr⟩
    rw [H.mem_excitedEnergySet_iff] at hr
    obtain ⟨z, hz, rfl⟩ := (H.mem_energySet_iff r).1 hr.1
    exact ⟨z, hz, hr.2⟩
  · rintro ⟨z, hz, hlt⟩
    refine ⟨H.eval z, ?_⟩
    rw [H.mem_excitedEnergySet_iff]
    exact ⟨(H.mem_energySet_iff _).2 ⟨z, hz, rfl⟩, hlt⟩

/-- The spectral gap between the global minimum and the first excited state (`main.tex:570`),
defined as `0` when `H` is constant on spin vectors. -/
noncomputable def spectralGap {n : ℕ} (H : IsingHamiltonian n) : ℝ :=
  if h : H.excitedEnergySet.Nonempty then
    H.excitedEnergySet.min' h - H.globalMinVal
  else
    0

/-- Formula for `spectralGap` when `H.HasExcitedState`. -/
theorem spectralGap_eq_of_hasExcitedState {n : ℕ} {H : IsingHamiltonian n}
    (h : H.HasExcitedState) :
    H.spectralGap =
      H.excitedEnergySet.min' ((H.excitedEnergySet_nonempty_iff).2 h) - H.globalMinVal := by
  have hne : H.excitedEnergySet.Nonempty := (H.excitedEnergySet_nonempty_iff).2 h
  simp [spectralGap, hne]

/-- `spectralGap` is `0` when `H` has no excited states. -/
theorem spectralGap_eq_zero_of_not_hasExcitedState {n : ℕ} {H : IsingHamiltonian n}
    (h : ¬ H.HasExcitedState) : H.spectralGap = 0 := by
  have hne : ¬ H.excitedEnergySet.Nonempty := by
    rwa [H.excitedEnergySet_nonempty_iff]
  simp [spectralGap, hne]

/-- When `H` has an excited state, `H.spectralGap` is strictly positive. -/
theorem spectralGap_pos {n : ℕ} {H : IsingHamiltonian n} (h : H.HasExcitedState) :
    0 < H.spectralGap := by
  rw [H.spectralGap_eq_of_hasExcitedState h]
  have hne : H.excitedEnergySet.Nonempty := (H.excitedEnergySet_nonempty_iff).2 h
  have hmem := (H.mem_excitedEnergySet_iff _).1 (Finset.min'_mem H.excitedEnergySet hne)
  linarith

/-- `H.spectralGap` is always nonnegative. -/
theorem spectralGap_nonneg {n : ℕ} (H : IsingHamiltonian n) :
    0 ≤ H.spectralGap := by
  by_cases h : H.HasExcitedState
  · exact le_of_lt (H.spectralGap_pos h)
  · rw [H.spectralGap_eq_zero_of_not_hasExcitedState h]

end IsingHamiltonian

/-! ### QUBO quadratic objective -/

/-- Evaluation of the QUBO quadratic objective `xᵀ A x` (`eqn:x_A_x`, `main.tex:766-770`). -/
def quboEval {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

/-- Formula for `quboEval`. -/
theorem quboEval_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    quboEval A x = x ⬝ᵥ (A *ᵥ x) := by
  rfl

/-- `x` is a global minimizer of the QUBO objective `xᵀ A x` over binary vectors `{0, 1}ⁱ`. -/
def IsQuboGlobalMin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ w, IsBinaryVec w → quboEval A x ≤ quboEval A w

/-- Characterization of `IsQuboGlobalMin`. -/
theorem isQuboGlobalMin_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {x : ι → ℝ} :
    IsQuboGlobalMin A x ↔ IsBinaryVec x ∧ ∀ w, IsBinaryVec w → quboEval A x ≤ quboEval A w := by
  rfl

/-- The finite set of all values attained by `quboEval A` on binary vectors `{0, 1}ⁱ`. -/
noncomputable def quboValueSet {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Finset ℝ :=
  by classical exact Finset.univ.image (fun b : ι → Bool ↦ quboEval A (binaryOfBool b))

/-- `quboValueSet A` is always nonempty. -/
theorem quboValueSet_nonempty {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (quboValueSet A).Nonempty := by
  classical
  exact (Finset.univ_nonempty (α := ι → Bool)).image _

/-- Membership in `quboValueSet A` characterizes binary evaluations of `quboEval A`. -/
theorem mem_quboValueSet_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (r : ℝ) :
    r ∈ quboValueSet A ↔ ∃ x, IsBinaryVec x ∧ quboEval A x = r := by
  classical
  simp only [quboValueSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨binaryOfBool b, isBinaryVec_binaryOfBool b, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨boolOfBinary x, by rw [binaryOfBool_boolOfBinary hx]⟩

/-- The global minimum value of `quboEval A` over all binary vectors `{0, 1}ⁱ`. -/
noncomputable def quboMinVal {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  (quboValueSet A).min' (quboValueSet_nonempty A)

/-- Every binary vector has QUBO objective at least `quboMinVal A`. -/
theorem quboMinVal_le_eval {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) {x : ι → ℝ}
    (hx : IsBinaryVec x) : quboMinVal A ≤ quboEval A x :=
  Finset.min'_le (quboValueSet A) (quboEval A x) ((mem_quboValueSet_iff A _).2 ⟨x, hx, rfl⟩)

/-- Every QUBO matrix attains its global minimum on `{0, 1}ⁱ`. -/
theorem exists_isQuboGlobalMin {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ∃ x, IsQuboGlobalMin A x ∧ quboEval A x = quboMinVal A := by
  have hmem : quboMinVal A ∈ quboValueSet A :=
    Finset.min'_mem (quboValueSet A) (quboValueSet_nonempty A)
  obtain ⟨x, hx, hval⟩ := (mem_quboValueSet_iff A _).1 hmem
  refine ⟨x, ⟨hx, fun w hw ↦ ?_⟩, hval⟩
  rw [hval]
  exact quboMinVal_le_eval A hw

/-- `x` is a QUBO global minimizer iff `x` is binary with `quboEval A x = quboMinVal A`. -/
theorem isQuboGlobalMin_iff_eval_eq_quboMinVal {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {x : ι → ℝ} :
    IsQuboGlobalMin A x ↔ IsBinaryVec x ∧ quboEval A x = quboMinVal A := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, le_antisymm ?_ (quboMinVal_le_eval A hx)⟩
    obtain ⟨w, ⟨hw, _⟩, hval⟩ := exists_isQuboGlobalMin A
    rw [← hval]
    exact hmin w hw
  · rintro ⟨hx, hval⟩
    exact ⟨hx, fun w hw ↦ hval ▸ quboMinVal_le_eval A hw⟩

/-- The off-diagonal support graph of a matrix `A : Matrix ι ι ℝ`: vertices `i ≠ j` are adjacent
iff `A i j ≠ 0 ∨ A j i ≠ 0` (the quadratic-interaction graph of a QUBO matrix). -/
def matrixSupportGraph {ι : Type*} (A : Matrix ι ι ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `matrixSupportGraph`. -/
theorem matrixSupportGraph_adj_iff {ι : Type*} (A : Matrix ι ι ℝ) (i j : ι) :
    (matrixSupportGraph A).Adj i j ↔ i ≠ j ∧ (A i j ≠ 0 ∨ A j i ≠ 0) := by
  rfl

/-- For a symmetric matrix `A`, adjacency in `matrixSupportGraph A` simplifies to
`i ≠ j ∧ A i j ≠ 0`. -/
theorem matrixSupportGraph_adj_of_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (i j : ι) : (matrixSupportGraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
  have hji : A j i = A i j := by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply] using this
  simp [matrixSupportGraph_adj_iff, hji]

/-! ### Approximation Ratio and Restricted Approximation Ratio -/

/-- A real-valued weight function `p : α → ℝ` on a finite type is a probability distribution if
every weight is nonnegative and the weights sum to `1`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Characterization of `IsProbDist`. -/
theorem isProbDist_iff {α : Type*} [Fintype α] {p : α → ℝ} :
    IsProbDist p ↔ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 := by
  rfl

/-- Expected Ising energy under a probability distribution `p` over Boolean assignments. -/
def expectedEnergy {n : ℕ} (H : IsingHamiltonian n) (p : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, p b * H.eval (spinOfBool b)

/-- Formula for `expectedEnergy`. -/
theorem expectedEnergy_eq {n : ℕ} (H : IsingHamiltonian n) (p : (Fin n → Bool) → ℝ) :
    expectedEnergy H p = ∑ b : Fin n → Bool, p b * H.eval (spinOfBool b) := by
  rfl

/-- Approximation Ratio `AR = Expected Value / Global Minimum` (`eqn:AR`, `main.tex:420-423`). -/
noncomputable def approxRatio {n : ℕ} (H : IsingHamiltonian n)
    (p : (Fin n → Bool) → ℝ) : ℝ :=
  expectedEnergy H p / H.globalMinVal

/-- Formula for `approxRatio`. -/
theorem approxRatio_eq {n : ℕ} (H : IsingHamiltonian n) (p : (Fin n → Bool) → ℝ) :
    approxRatio H p = expectedEnergy H p / H.globalMinVal := by
  rfl

/-- Expected Ising energy restricted (conditioned) to a subset `S` of outcomes (e.g., the top `k`
outcomes in `eqn:RAR`, `main.tex:427-429`). -/
noncomputable def restrictedExpectedEnergy {n : ℕ} (H : IsingHamiltonian n)
    (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n → Bool)) : ℝ :=
  (∑ b ∈ S, p b * H.eval (spinOfBool b)) / (∑ b ∈ S, p b)

/-- Restricted Approximation Ratio `RAR = (EV for top k outcomes) / Global Minimum`
(`eqn:RAR`, `main.tex:427-432`). -/
noncomputable def restrictedApproxRatio {n : ℕ} (H : IsingHamiltonian n)
    (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n → Bool)) : ℝ :=
  restrictedExpectedEnergy H p S / H.globalMinVal

/-- Expected energy is always at least the global minimum value. -/
theorem globalMinVal_le_expectedEnergy {n : ℕ} (H : IsingHamiltonian n)
    {p : (Fin n → Bool) → ℝ} (hp : IsProbDist p) :
    H.globalMinVal ≤ expectedEnergy H p := by
  calc
    H.globalMinVal = (∑ b : Fin n → Bool, p b) * H.globalMinVal := by rw [hp.2, one_mul]
    _ = ∑ b : Fin n → Bool, p b * H.globalMinVal := by rw [Finset.sum_mul]
    _ ≤ ∑ b : Fin n → Bool, p b * H.eval (spinOfBool b) := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (H.globalMinVal_le_eval (isSpinVec_spinOfBool b)) (hp.1 b)

/-- For benchmarks with negative global minimum, `AR ≤ 1` (`main.tex:424`). -/
theorem approxRatio_le_one {n : ℕ} (H : IsingHamiltonian n)
    {p : (Fin n → Bool) → ℝ} (hp : IsProbDist p) (hneg : H.globalMinVal < 0) :
    approxRatio H p ≤ 1 := by
  rw [approxRatio, div_le_iff_of_neg hneg, one_mul]
  exact globalMinVal_le_expectedEnergy H hp

/-- For benchmarks with negative global minimum, `AR = 1` iff every positively weighted outcome is
a global minimizer. -/
theorem approxRatio_eq_one_iff {n : ℕ} (H : IsingHamiltonian n)
    {p : (Fin n → Bool) → ℝ} (hp : IsProbDist p) (hneg : H.globalMinVal < 0) :
    approxRatio H p = 1 ↔ ∀ b, 0 < p b → H.IsGlobalMin (spinOfBool b) := by
  have hne : H.globalMinVal ≠ 0 := ne_of_lt hneg
  rw [approxRatio, div_eq_one_iff_eq hne]
  constructor
  · intro heq b hpb
    rw [H.isGlobalMin_iff_eval_eq_globalMinVal]
    refine ⟨isSpinVec_spinOfBool b, ?_⟩
    have hsum_zero :
        ∑ c : Fin n → Bool, p c * (H.eval (spinOfBool c) - H.globalMinVal) = 0 := by
      have hexp :
          ∑ c : Fin n → Bool, p c * (H.eval (spinOfBool c) - H.globalMinVal) =
            expectedEnergy H p - (∑ c : Fin n → Bool, p c) * H.globalMinVal := by
        simp only [expectedEnergy, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hexp, hp.2, one_mul, heq, sub_self]
    have hnonneg : ∀ c ∈ (Finset.univ : Finset (Fin n → Bool)),
        0 ≤ p c * (H.eval (spinOfBool c) - H.globalMinVal) := by
      intro c _
      exact mul_nonneg (hp.1 c) (sub_nonneg.mpr (H.globalMinVal_le_eval (isSpinVec_spinOfBool c)))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_zero b (Finset.mem_univ b)
    rcases mul_eq_zero.1 hterm with h0 | hdiff
    · linarith
    · linarith
  · intro hall
    calc
      expectedEnergy H p = ∑ b : Fin n → Bool, p b * H.globalMinVal := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases h0 : p b = 0
        · simp [h0]
        · have hpos : 0 < p b := lt_of_le_of_ne (hp.1 b) (Ne.symm h0)
          rw [((H.isGlobalMin_iff_eval_eq_globalMinVal).1 (hall b hpos)).2]
      _ = (∑ b : Fin n → Bool, p b) * H.globalMinVal := (Finset.sum_mul _ _ _).symm
      _ = H.globalMinVal := by rw [hp.2, one_mul]

/-- Restricted expected energy on any positively weighted outcome subset is at least the global
minimum value. -/
theorem globalMinVal_le_restrictedExpectedEnergy {n : ℕ} (H : IsingHamiltonian n)
    {p : (Fin n → Bool) → ℝ} {S : Finset (Fin n → Bool)}
    (hp : ∀ b ∈ S, 0 ≤ p b) (hpos : 0 < ∑ b ∈ S, p b) :
    H.globalMinVal ≤ restrictedExpectedEnergy H p S := by
  rw [restrictedExpectedEnergy, le_div_iff₀ hpos, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (H.globalMinVal_le_eval (isSpinVec_spinOfBool b)) (hp b hb)

/-- For benchmarks with negative global minimum, `RAR ≤ 1` (`main.tex:431`). -/
theorem restrictedApproxRatio_le_one {n : ℕ} (H : IsingHamiltonian n)
    {p : (Fin n → Bool) → ℝ} {S : Finset (Fin n → Bool)}
    (hp : ∀ b ∈ S, 0 ≤ p b) (hpos : 0 < ∑ b ∈ S, p b) (hneg : H.globalMinVal < 0) :
    restrictedApproxRatio H p S ≤ 1 := by
  rw [restrictedApproxRatio, div_le_iff_of_neg hneg, one_mul]
  exact globalMinVal_le_restrictedExpectedEnergy H hp hpos

end Papers.arxiv_2311_13546
