module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, Dominic Widdows,
   "Mod2VQLS: a Variational Quantum Algorithm for Solving Systems of Linear Equations Modulo 2",
   arXiv:2311.12771 (v1), https://arxiv.org/abs/2311.12771v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Data.ZMod.Basic

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Binary Vector Encodings, Register Concatenation, and Pauli-$X$ State Preparation

This module establishes the canonical bijection between binary vectors over
$\mathbb{F}_2 = \mathrm{ZMod}\,2$ and multi-qubit computational basis states in
`QuantumInformation.QubitSpace n`, two-register concatenation for $(n + m)$-qubit input/ancilla
systems, left-register operator lifting $U \otimes I_m$, and computational basis state preparation
via at most $m$ Pauli-$X$ gates under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_12771.zmodToBool`, `Papers.arxiv_2311_12771.boolToZMod`,
  `Papers.arxiv_2311_12771.zmodEquivBool`: canonical equivalence between $\mathbb{F}_2$ and
  `Bool` mapping addition to `xor` and multiplication to `&&`.
- `Papers.arxiv_2311_12771.vecToBits`, `Papers.arxiv_2311_12771.bitsToVec`,
  `Papers.arxiv_2311_12771.vecEquivBits`, `Papers.arxiv_2311_12771.ketF2`: coordinatewise
  equivalence $\mathbb{F}_2^n \simeq (\mathrm{Fin}\,n \to \mathrm{Bool})$ and computational basis
  kets $|x\rangle \in \mathrm{QubitSpace}(n)$.
- `Papers.arxiv_2311_12771.appendBits`, `Papers.arxiv_2311_12771.leftBits`,
  `Papers.arxiv_2311_12771.rightBits`, `Papers.arxiv_2311_12771.appendBitsEquiv`,
  `Papers.arxiv_2311_12771.ketAppend`, `Papers.arxiv_2311_12771.liftLeftOp`: concatenation of
  $n$-qubit and $m$-qubit registers and tensor-product operator lifting $U \otimes I_m$.
- `Papers.arxiv_2311_12771.statePrepX`, `Papers.arxiv_2311_12771.statePrepXGateCount`,
  `Papers.arxiv_2311_12771.statePrepXGateCount_le`,
  `Papers.arxiv_2311_12771.statePrepX_ket_zero`: preparation of $|b\rangle$ from
  $|0\rangle^{\otimes m}$ using at most $m$ Pauli-$X$ gates.

## Source correspondence

- `linear_systems_mod_2.tex`, Section 1 (binary field conventions),
  Section 2 (`\label{sec:intro_gates}`, Pauli-$X$ computational basis preparation), Section 3
  (`\label{sec:mat-vec-product}`, two-register state $|x\rangle|y\rangle$), and Section 6
  (`\label{sec:related}`, loading $b$ with at most $m$ Pauli-$X$ gates) (`arXiv:2311.12771v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2311_12771

open QuantumInformation

/-! ### 1. Equivalence between $\mathbb{F}_2$ vectors and multi-qubit bitstrings -/

section BitEquiv

/-- Convert an element of $\mathbb{F}_2 = \mathrm{ZMod}\,2$ to a Boolean bit (`1 ↦ true`,
`0 ↦ false`). -/
def zmodToBool (a : ZMod 2) : Bool :=
  decide (a = 1)

lemma zmodToBool_def (a : ZMod 2) : zmodToBool a = decide (a = 1) := by rfl

/-- Convert a Boolean bit to an element of $\mathbb{F}_2 = \mathrm{ZMod}\,2$ (`true ↦ 1`,
`false ↦ 0`). -/
def boolToZMod (b : Bool) : ZMod 2 :=
  if b then 1 else 0

lemma boolToZMod_def (b : Bool) : boolToZMod b = if b then 1 else 0 := by rfl

@[simp]
lemma zmodToBool_zero : zmodToBool 0 = false := by rfl

@[simp]
lemma zmodToBool_one : zmodToBool 1 = true := by rfl

@[simp]
lemma zmodToBool_eq_true (a : ZMod 2) : zmodToBool a = true ↔ a = 1 := by
  rw [zmodToBool_def, decide_eq_true_eq]

/-- Every element of $\mathbb{F}_2 = \mathrm{ZMod}\,2$ is either $0$ or $1$. -/
theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp]
lemma zmodToBool_eq_false (a : ZMod 2) : zmodToBool a = false ↔ a = 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> simp

@[simp]
lemma boolToZMod_false : boolToZMod false = 0 := by rfl

@[simp]
lemma boolToZMod_true : boolToZMod true = 1 := by rfl

@[simp]
lemma boolToZMod_zmodToBool (a : ZMod 2) : boolToZMod (zmodToBool a) = a := by
  fin_cases a <;> rfl

@[simp]
lemma zmodToBool_boolToZMod (b : Bool) : zmodToBool (boolToZMod b) = b := by
  cases b <;> rfl

/-- Addition in $\mathbb{F}_2$ corresponds to Boolean exclusive-or `xor`. -/
theorem zmodToBool_add (a b : ZMod 2) :
    zmodToBool (a + b) = xor (zmodToBool a) (zmodToBool b) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Multiplication in $\mathbb{F}_2$ corresponds to Boolean conjunction `&&`. -/
theorem zmodToBool_mul (a b : ZMod 2) :
    zmodToBool (a * b) = (zmodToBool a && zmodToBool b) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Canonical equivalence between $\mathbb{F}_2 = \mathrm{ZMod}\,2$ and `Bool`. -/
def zmodEquivBool : ZMod 2 ≃ Bool where
  toFun := zmodToBool
  invFun := boolToZMod
  left_inv := boolToZMod_zmodToBool
  right_inv := zmodToBool_boolToZMod

@[simp]
lemma zmodEquivBool_apply (a : ZMod 2) : zmodEquivBool a = zmodToBool a := by rfl

@[simp]
lemma zmodEquivBool_symm_apply (b : Bool) : zmodEquivBool.symm b = boolToZMod b := by rfl

/-- Coordinatewise conversion from $\mathbb{F}_2^n$ to Boolean bitstrings `Fin n → Bool`. -/
def vecToBits {n : ℕ} (x : Fin n → ZMod 2) : Fin n → Bool :=
  fun j ↦ zmodToBool (x j)

lemma vecToBits_def {n : ℕ} (x : Fin n → ZMod 2) :
    vecToBits x = fun j ↦ zmodToBool (x j) := by rfl

@[simp]
lemma vecToBits_apply {n : ℕ} (x : Fin n → ZMod 2) (j : Fin n) :
    vecToBits x j = zmodToBool (x j) := by rfl

/-- Coordinatewise conversion from Boolean bitstrings `Fin n → Bool` to $\mathbb{F}_2^n$. -/
def bitsToVec {n : ℕ} (b : Fin n → Bool) : Fin n → ZMod 2 :=
  fun j ↦ boolToZMod (b j)

lemma bitsToVec_def {n : ℕ} (b : Fin n → Bool) :
    bitsToVec b = fun j ↦ boolToZMod (b j) := by rfl

@[simp]
lemma bitsToVec_apply {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    bitsToVec b j = boolToZMod (b j) := by rfl

@[simp]
lemma bitsToVec_vecToBits {n : ℕ} (x : Fin n → ZMod 2) : bitsToVec (vecToBits x) = x := by
  ext j
  exact boolToZMod_zmodToBool (x j)

@[simp]
lemma vecToBits_bitsToVec {n : ℕ} (b : Fin n → Bool) : vecToBits (bitsToVec b) = b := by
  ext j
  exact zmodToBool_boolToZMod (b j)

/-- Canonical equivalence between $\mathbb{F}_2^n$ and `Fin n → Bool`. -/
def vecEquivBits (n : ℕ) : (Fin n → ZMod 2) ≃ (Fin n → Bool) where
  toFun := vecToBits
  invFun := bitsToVec
  left_inv := bitsToVec_vecToBits
  right_inv := vecToBits_bitsToVec

@[simp]
lemma vecEquivBits_apply {n : ℕ} (x : Fin n → ZMod 2) : vecEquivBits n x = vecToBits x := by rfl

@[simp]
lemma vecEquivBits_symm_apply {n : ℕ} (b : Fin n → Bool) :
    (vecEquivBits n).symm b = bitsToVec b := by rfl

@[simp]
lemma vecToBits_zero {n : ℕ} : vecToBits (0 : Fin n → ZMod 2) = fun _ ↦ false := by rfl

/-- Coordinatewise exclusive-or law for `vecToBits (x + y)`. -/
theorem vecToBits_add {n : ℕ} (x y : Fin n → ZMod 2) (j : Fin n) :
    vecToBits (x + y) j = xor (vecToBits x j) (vecToBits y j) :=
  zmodToBool_add (x j) (y j)

/-- Bitstring representation of the $j$-th standard basis vector $e_j \in \mathbb{F}_2^n$. -/
theorem vecToBits_single {n : ℕ} (j : Fin n) :
    vecToBits (Pi.single j 1) = Function.update (fun _ ↦ false) j true := by
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- Computational basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ associated with
$x \in \mathbb{F}_2^n$. -/
noncomputable def ketF2 {n : ℕ} (x : Fin n → ZMod 2) : QubitSpace n :=
  ket (vecToBits x)

lemma ketF2_def {n : ℕ} (x : Fin n → ZMod 2) : ketF2 x = ket (vecToBits x) := by rfl

@[simp]
lemma ketF2_apply {n : ℕ} (x : Fin n → ZMod 2) (w : Fin n → Bool) :
    (ketF2 x).ofLp w = if w = vecToBits x then 1 else 0 := by
  exact ket_apply (vecToBits x) w

/-- Left inner product with $|x\rangle$ extracts the bitstring amplitude at `vecToBits x`. -/
theorem inner_ketF2_left {n : ℕ} (x : Fin n → ZMod 2) (ψ : QubitSpace n) :
    ⟪ketF2 x, ψ⟫_ℂ = ψ.ofLp (vecToBits x) := by
  exact inner_ket_left (vecToBits x) ψ

/-- Right inner product with $|x\rangle$ extracts the conjugated amplitude at `vecToBits x`. -/
theorem inner_ketF2_right {n : ℕ} (ψ : QubitSpace n) (x : Fin n → ZMod 2) :
    ⟪ψ, ketF2 x⟫_ℂ = starRingEnd ℂ (ψ.ofLp (vecToBits x)) := by
  exact inner_ket_right ψ (vecToBits x)

@[simp]
lemma inner_ketF2_ketF2 {n : ℕ} (x y : Fin n → ZMod 2) :
    ⟪ketF2 x, ketF2 y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_ketF2_left, ketF2_apply]
  by_cases h : x = y
  · subst h; simp
  · have hne : vecToBits x ≠ vecToBits y := (vecEquivBits n).injective.ne h
    simp [h, hne]

/-- Every computational basis ket $|x\rangle$ has unit norm. -/
theorem isNormalizedState_ketF2 {n : ℕ} (x : Fin n → ZMod 2) : IsNormalizedState (ketF2 x) := by
  exact isNormalizedState_ket (vecToBits x)

/-- Expansion of any $n$-qubit state $\psi \in \mathrm{QubitSpace}(n)$ in the $\mathbb{F}_2^n$
computational basis. -/
theorem eq_sum_ketF2 {n : ℕ} (ψ : QubitSpace n) :
    ψ = ∑ x : Fin n → ZMod 2, ψ.ofLp (vecToBits x) • ketF2 x := by
  ext w
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ketF2_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (bitsToVec w)]
  · simp
  · intro x _ hx
    have hne : w ≠ vecToBits x := fun hw ↦ hx (by rw [hw, bitsToVec_vecToBits])
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

end BitEquiv

/-! ### 2. Two-register concatenation and left-register operator lifting -/

section RegisterConcat

/-- Concatenate an $n$-bit string and an $m$-bit string into an $(n + m)$-bit string. -/
def appendBits {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) : Fin (n + m) → Bool :=
  Fin.append x y

lemma appendBits_def {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    appendBits x y = Fin.append x y := by rfl

@[simp]
lemma appendBits_castAdd {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) (j : Fin n) :
    appendBits x y (Fin.castAdd m j) = x j := by
  exact Fin.append_left x y j

@[simp]
lemma appendBits_natAdd {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) (i : Fin m) :
    appendBits x y (Fin.natAdd n i) = y i := by
  exact Fin.append_right x y i

/-- Extract the leading $n$ bits of an $(n + m)$-bit string. -/
def leftBits {n m : ℕ} (w : Fin (n + m) → Bool) : Fin n → Bool :=
  fun j ↦ w (Fin.castAdd m j)

lemma leftBits_def {n m : ℕ} (w : Fin (n + m) → Bool) :
    leftBits w = fun j ↦ w (Fin.castAdd m j) := by rfl

@[simp]
lemma leftBits_apply {n m : ℕ} (w : Fin (n + m) → Bool) (j : Fin n) :
    leftBits w j = w (Fin.castAdd m j) := by rfl

/-- Extract the trailing $m$ bits of an $(n + m)$-bit string. -/
def rightBits {n m : ℕ} (w : Fin (n + m) → Bool) : Fin m → Bool :=
  fun i ↦ w (Fin.natAdd n i)

lemma rightBits_def {n m : ℕ} (w : Fin (n + m) → Bool) :
    rightBits w = fun i ↦ w (Fin.natAdd n i) := by rfl

@[simp]
lemma rightBits_apply {n m : ℕ} (w : Fin (n + m) → Bool) (i : Fin m) :
    rightBits w i = w (Fin.natAdd n i) := by rfl

@[simp]
lemma leftBits_appendBits {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    leftBits (appendBits x y) = x := by
  ext j
  simp

@[simp]
lemma rightBits_appendBits {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    rightBits (appendBits x y) = y := by
  ext i
  simp

@[simp]
lemma appendBits_left_right {n m : ℕ} (w : Fin (n + m) → Bool) :
    appendBits (leftBits w) (rightBits w) = w := by
  ext k
  refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
  · simp
  · simp

/-- Concatenation of $n$-bit and $m$-bit strings is injective in both registers. -/
theorem appendBits_inj {n m : ℕ} {x₁ x₂ : Fin n → Bool} {y₁ y₂ : Fin m → Bool} :
    appendBits x₁ y₁ = appendBits x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  exact ⟨by simpa using congrArg leftBits h, by simpa using congrArg rightBits h⟩

/-- Equivalence decomposing $(n + m)$-qubit bitstrings into $n$-qubit and $m$-qubit registers. -/
def appendBitsEquiv (n m : ℕ) : (Fin n → Bool) × (Fin m → Bool) ≃ (Fin (n + m) → Bool) where
  toFun p := appendBits p.1 p.2
  invFun w := (leftBits w, rightBits w)
  left_inv p := by simp
  right_inv w := appendBits_left_right w

@[simp]
lemma appendBitsEquiv_apply {n m : ℕ} (p : (Fin n → Bool) × (Fin m → Bool)) :
    appendBitsEquiv n m p = appendBits p.1 p.2 := by rfl

@[simp]
lemma appendBitsEquiv_symm_apply {n m : ℕ} (w : Fin (n + m) → Bool) :
    (appendBitsEquiv n m).symm w = (leftBits w, rightBits w) := by rfl

/-- Concatenated computational basis state $|x\rangle|y\rangle \in \mathrm{QubitSpace}(n + m)$ for
$x \in \mathbb{F}_2^n$ and $y \in \mathbb{F}_2^m$. -/
noncomputable def ketAppend {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    QubitSpace (n + m) :=
  ket (appendBits (vecToBits x) (vecToBits y))

lemma ketAppend_def {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    ketAppend x y = ket (appendBits (vecToBits x) (vecToBits y)) := by rfl

@[simp]
lemma ketAppend_apply {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2)
    (w : Fin (n + m) → Bool) :
    (ketAppend x y).ofLp w = if w = appendBits (vecToBits x) (vecToBits y) then 1 else 0 := by
  exact ket_apply _ w

/-- Left inner product with $|x\rangle|y\rangle$ extracts the amplitude at
`appendBits (vecToBits x) (vecToBits y)`. -/
theorem inner_ketAppend_left {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2)
    (ψ : QubitSpace (n + m)) :
    ⟪ketAppend x y, ψ⟫_ℂ = ψ.ofLp (appendBits (vecToBits x) (vecToBits y)) := by
  exact inner_ket_left _ ψ

@[simp]
lemma inner_ketAppend_ketAppend {n m : ℕ} (x₁ x₂ : Fin n → ZMod 2) (y₁ y₂ : Fin m → ZMod 2) :
    ⟪ketAppend x₁ y₁, ketAppend x₂ y₂⟫_ℂ = if x₁ = x₂ ∧ y₁ = y₂ then 1 else 0 := by
  rw [inner_ketAppend_left, ketAppend_apply]
  by_cases h : x₁ = x₂ ∧ y₁ = y₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hne : appendBits (vecToBits x₁) (vecToBits y₁) ≠
        appendBits (vecToBits x₂) (vecToBits y₂) := by
      intro heq
      rcases appendBits_inj.mp heq with ⟨hx, hy⟩
      exact h ⟨(vecEquivBits n).injective hx, (vecEquivBits m).injective hy⟩
    simp [h, hne]

/-- Every concatenated computational basis ket $|x\rangle|y\rangle$ has unit norm. -/
theorem isNormalizedState_ketAppend {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    IsNormalizedState (ketAppend x y) := by
  exact isNormalizedState_ket _

/-- Extract the $n$-qubit slice of $\psi \in \mathrm{QubitSpace}(n + m)$ at trailing bitstring
$z \in \mathrm{Fin}\,m \to \mathrm{Bool}$. -/
def rightSlice {n m : ℕ} (ψ : QubitSpace (n + m)) (z : Fin m → Bool) : QubitSpace n :=
  WithLp.toLp 2 (fun u ↦ ψ.ofLp (appendBits u z))

lemma rightSlice_def {n m : ℕ} (ψ : QubitSpace (n + m)) (z : Fin m → Bool) :
    rightSlice ψ z = WithLp.toLp 2 (fun u ↦ ψ.ofLp (appendBits u z)) := by rfl

@[simp]
lemma rightSlice_apply {n m : ℕ} (ψ : QubitSpace (n + m)) (z : Fin m → Bool)
    (u : Fin n → Bool) :
    (rightSlice ψ z).ofLp u = ψ.ofLp (appendBits u z) := by rfl

lemma rightSlice_add {n m : ℕ} (φ ψ : QubitSpace (n + m)) (z : Fin m → Bool) :
    rightSlice (φ + ψ) z = rightSlice φ z + rightSlice ψ z := by rfl

lemma rightSlice_smul {n m : ℕ} (c : ℂ) (ψ : QubitSpace (n + m)) (z : Fin m → Bool) :
    rightSlice (c • ψ) z = c • rightSlice ψ z := by rfl

/-- Tensor-product lifting $U \otimes I_m$ of an $n$-qubit linear operator $U$ to
$\mathrm{QubitSpace}(n + m)$. -/
def liftLeftOp {n m : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m) where
  toFun ψ := WithLp.toLp 2 fun w ↦ (U (rightSlice ψ (rightBits w))).ofLp (leftBits w)
  map_add' φ ψ := by
    ext w
    simp [rightSlice_add, map_add]
  map_smul' c ψ := by
    ext w
    simp [rightSlice_smul, map_smul]

@[simp]
lemma liftLeftOp_apply {n m : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (ψ : QubitSpace (n + m)) (w : Fin (n + m) → Bool) :
    (liftLeftOp U ψ).ofLp w = (U (rightSlice ψ (rightBits w))).ofLp (leftBits w) := by rfl

/-- Lifting the identity operator yields the identity on `QubitSpace (n + m)`. -/
theorem liftLeftOp_id {n m : ℕ} :
    liftLeftOp (m := m) (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n) = LinearMap.id := by
  ext ψ w
  simp

/-- Left-register lifting respects operator composition:
$(U \circ V) \otimes I_m = (U \otimes I_m) \circ (V \otimes I_m)$. -/
theorem liftLeftOp_comp {n m : ℕ} (U V : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    liftLeftOp (m := m) (U ∘ₗ V) = liftLeftOp U ∘ₗ liftLeftOp V := by
  ext ψ w
  have hslice : rightSlice (liftLeftOp V ψ) (rightBits w) = V (rightSlice ψ (rightBits w)) := by
    ext u
    simp
  simp [hslice]

/-- Action of $U \otimes I_m$ on a concatenated basis ket $|x\rangle|y\rangle$. -/
theorem liftLeftOp_ketAppend {n m : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) :
    liftLeftOp U (ketAppend x y) =
      ∑ x' : Fin n → ZMod 2, (U (ketF2 x)).ofLp (vecToBits x') • ketAppend x' y := by
  ext w
  rw [WithLp.ofLp_sum, Finset.sum_apply, liftLeftOp_apply]
  have hslice : rightSlice (ketAppend x y) (rightBits w) =
      if rightBits w = vecToBits y then ketF2 x else 0 := by
    ext u
    rw [rightSlice_apply, ketAppend_apply]
    by_cases hy : rightBits w = vecToBits y
    · by_cases hu : u = vecToBits x
      · rw [hy, hu]; simp
      · simp [appendBits_inj, hy, hu]
    · simp [appendBits_inj, hy]
  rw [hslice]
  by_cases hy : rightBits w = vecToBits y
  · simp only [hy, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, ketAppend_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (bitsToVec (leftBits w))]
    · have hw : w = appendBits (vecToBits (bitsToVec (leftBits w))) (vecToBits y) := by
        rw [vecToBits_bitsToVec, ← hy, appendBits_left_right]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, vecToBits_bitsToVec]
    · intro x' _ hx'
      have hne : w ≠ appendBits (vecToBits x') (vecToBits y) := fun hw ↦ hx' <| by
        rw [← bitsToVec_vecToBits x']
        exact congrArg bitsToVec (by rw [hw, leftBits_appendBits])
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · simp only [hy, ↓reduceIte, map_zero, WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_smul,
      Pi.smul_apply, ketAppend_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    symm
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    have hne : w ≠ appendBits (vecToBits x') (vecToBits y) :=
      fun hw ↦ hy (by rw [hw, rightBits_appendBits])
    simp [hne]

/-- If $U$ preserves inner products on `QubitSpace n`, then $U \otimes I_m$ preserves inner
products on `QubitSpace (n + m)`. -/
theorem inner_liftLeftOp {n m : ℕ} {U : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hU : ∀ φ ψ : QubitSpace n, ⟪U φ, U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (φ ψ : QubitSpace (n + m)) :
    ⟪liftLeftOp U φ, liftLeftOp U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hinner : ∀ a b : QubitSpace (n + m),
      ⟪a, b⟫_ℂ = ∑ z : Fin m → Bool, ⟪rightSlice a z, rightSlice b z⟫_ℂ := by
    intro a b
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    rw [← (appendBitsEquiv n m).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦ rfl
  rw [hinner, hinner]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 : rightSlice (liftLeftOp U φ) z = U (rightSlice φ z) := by
    ext u; simp
  have h2 : rightSlice (liftLeftOp U ψ) z = U (rightSlice ψ z) := by
    ext u; simp
  rw [h1, h2, hU]

end RegisterConcat

/-! ### 3. Pauli-$X$ computational basis state preparation -/

section StatePrep

/-- Action of the $j$-th Pauli-$X$ gate on $|x\rangle$: flips coordinate $j$ in $\mathbb{F}_2^n$. -/
theorem pauliXOp_ketF2 {n : ℕ} (j : Fin n) (x : Fin n → ZMod 2) :
    pauliXOp j (ketF2 x) = ketF2 (x + Pi.single j 1) := by
  rw [ketF2_def, pauliXOp_ket, ketF2_def]
  congr 1
  ext k
  rw [bitFlip_eval, vecToBits_add, vecToBits_single]
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- Pauli-$X$ gates on any two indices commute. -/
theorem pauliXOp_comm_indices {n : ℕ} (i j : Fin n) :
    (pauliXOp i : QubitSpace n →ₗ[ℂ] QubitSpace n) ∘ₗ pauliXOp j = pauliXOp j ∘ₗ pauliXOp i := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext ψ w
    simp only [LinearMap.comp_apply, pauliXOp_apply]
    refine congrArg ψ.ofLp ?_
    ext k
    by_cases hki : k = i
    · subst hki; simp [bitFlip_apply, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [bitFlip_apply, Ne.symm hij]
      · simp [bitFlip_apply, hki, hkj]

/-- Circuit of Pauli-$X$ gates preparing $|b\rangle$ from $|0\rangle^{\otimes m}$ by flipping each
qubit $i$ with $b_i = 1$. -/
def statePrepX {m : ℕ} (b : Fin m → ZMod 2) : QubitSpace m →ₗ[ℂ] QubitSpace m :=
  (List.finRange m).foldr
    (fun i acc ↦ if b i = 1 then pauliXOp i ∘ₗ acc else acc) LinearMap.id

lemma statePrepX_def {m : ℕ} (b : Fin m → ZMod 2) :
    statePrepX b = (List.finRange m).foldr
      (fun i acc ↦ if b i = 1 then pauliXOp i ∘ₗ acc else acc) LinearMap.id := by rfl

/-- Number of Pauli-$X$ gates used by `statePrepX b`. -/
def statePrepXGateCount {m : ℕ} (b : Fin m → ZMod 2) : ℕ :=
  ((List.finRange m).filter fun i ↦ decide (b i = 1)).length

lemma statePrepXGateCount_def {m : ℕ} (b : Fin m → ZMod 2) :
    statePrepXGateCount b = ((List.finRange m).filter fun i ↦ decide (b i = 1)).length := by rfl

/-- Preparing $|b\rangle \in \mathrm{QubitSpace}(m)$ requires at most $m$ Pauli-$X$ gates. -/
theorem statePrepXGateCount_le {m : ℕ} (b : Fin m → ZMod 2) :
    statePrepXGateCount b ≤ m := by
  rw [statePrepXGateCount_def]
  calc
    ((List.finRange m).filter fun i ↦ decide (b i = 1)).length
      ≤ (List.finRange m).length := List.length_filter_le _ _
    _ = m := List.length_finRange

/-- Applying `statePrepX b` to the $m$-qubit all-zero state $|0\rangle^{\otimes m}$ prepares
$|b\rangle$. -/
theorem statePrepX_ket_zero {m : ℕ} (b : Fin m → ZMod 2) :
    statePrepX b (ketF2 0) = ketF2 b := by
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      (l.foldr (fun i acc ↦ if b i = 1 then pauliXOp i ∘ₗ acc else acc) LinearMap.id) (ketF2 0) =
        ketF2 (∑ i ∈ l.toFinset, if b i = 1 then Pi.single i 1 else 0) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, List.toFinset_cons]
      rw [Finset.sum_insert (List.mem_toFinset.not.mpr hl.1)]
      split_ifs with hb
      · simp only [LinearMap.comp_apply]
        rw [ih hl.2, pauliXOp_ketF2, add_comm]
      · simp [ih hl.2]
  rw [statePrepX_def, hfold (List.finRange m) (List.nodup_finRange m)]
  congr 1
  ext j
  have hj : j ∈ (List.finRange m).toFinset := by simp
  rw [Finset.sum_apply j, Finset.sum_eq_single j]
  · by_cases hbj : b j = 1
    · simp [hbj]
    · simp only [hbj, ↓reduceIte, Pi.zero_apply]
      generalize hbx : b j = x at hbj ⊢
      fin_cases x
      · rfl
      · exact absurd rfl hbj
  · intro i _ hij
    by_cases hbi : b i = 1
    · simp [hbi, Pi.single_eq_of_ne hij.symm]
    · simp [hbi]
  · intro hnot
    exact absurd hj hnot

end StatePrep

end Papers.arxiv_2311_12771
