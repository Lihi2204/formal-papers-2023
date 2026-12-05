module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Este Jaloveckas, Minh Tham Pham
   Nguyen, Lilly Palackal, Jeanette Miriam Lorenz, Hans Ehm, "Efficient learning of Sparse Pauli
   Lindblad models for fully connected qubit topology", arXiv:2311.11639 (v1),
   https://arxiv.org/abs/2311.11639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Pauli Strings, Locality Weights, and Qubit-Topology Edge Coverings

This module formalizes the foundational definitions of Section 2 (`sec:preliminaries`) and
Section 3 (`sec:main_results`) of Jaloveckas, Pham Nguyen, Palackal, Lorenz, and Ehm,
`arXiv:2311.11639v1`:

1. Single-qubit Pauli labels (`SinglePauli` for `{I, X, Y, Z}` and `NonIdPauli` for `{X, Y, Z}`)
   bridged directly to the canonical `2 × 2` and `2^N × 2^N` unitary Pauli matrices
   `QuantumInformation.pauliBitMat` and `QuantumInformation.pauliNMat`.
2. Binary weight patterns `weightPattern`, Pauli string weights `pauliWeight` (`w_{pt}(P_k)`),
   `k`-local Pauli strings, and two-local Pauli strings compatible with a qubit-topology graph
   `G : SimpleGraph V`.
3. Pairwise `{X, Y, Z}^{⊗ 2}` edge-covering and exact-covering predicates for measurement-basis
   arrangements (`CoversPauliPairsOnEdges`, `ExactlyCoversPauliPairsOnEdges`,
   `SinglePauliCoversEdges`, `SinglePauliExactlyCoversEdges`), their equivalence on `9`-string
   families, and sufficiency of `{X, Y, Z}^{⊗ 2}` edge coverings for measuring all two-local
   Pauli strings supported on `G`.

## Main declarations

* `Papers.arxiv_2311_11639.SinglePauli`: single-qubit Pauli alphabet `{I, X, Y, Z}`.
* `Papers.arxiv_2311_11639.NonIdPauli`: non-identity Pauli alphabet `{X, Y, Z}`.
* `Papers.arxiv_2311_11639.SinglePauli.toMatrix`: canonical `2 × 2` complex Pauli matrix.
* `Papers.arxiv_2311_11639.pauliStringMatrix`: canonical `N`-qubit tensor-product Pauli matrix.
* `Papers.arxiv_2311_11639.weightPattern`, `Papers.arxiv_2311_11639.pauliWeight`: binary
  support indicator and Hamming weight `w_{pt}(P)` of a Pauli string.
* `Papers.arxiv_2311_11639.IsTwoLocalOnGraph`: Pauli strings of weight `1` or of weight `2`
  supported on an edge of a qubit-topology graph `G`.
* `Papers.arxiv_2311_11639.CoversPauliPairsOnEdges`,
  `Papers.arxiv_2311_11639.ExactlyCoversPauliPairsOnEdges`: `{X, Y, Z}^{⊗ 2}` edge-covering and
  bijective edge-covering predicates on `SimpleGraph V`.
* `Papers.arxiv_2311_11639.SinglePauliCoversEdges`,
  `Papers.arxiv_2311_11639.SinglePauliExactlyCoversEdges`: `SinglePauli`-valued formulations
  and equivalence with `NonIdPauli` families for `9`-basis arrangements.

## Source correspondence

* `main.tex`, lines 78–91 (`sec:preliminaries`): local Pauli
  strings `P_k = σ_{k_1} ⊗ ⋯ ⊗ σ_{k_N}`, weight pattern, Pauli weight `w_{pt}(P_k)`, two-local
  SPL models, qubit topology `G = (V, E)`, and `{X, Y, Z}^{⊗ 2}` edge-covering condition.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_11639

open Matrix QuantumInformation

/-! ### Single-qubit and multi-qubit Pauli alphabets and matrix bridges -/

/-- Single-qubit Pauli alphabet `{I, X, Y, Z}` indexing local factors of a Pauli string. -/
inductive SinglePauli : Type
  /-- The `2 × 2` identity factor `I`. -/
  | I : SinglePauli
  /-- The Pauli `X` factor. -/
  | X : SinglePauli
  /-- The Pauli `Y` factor. -/
  | Y : SinglePauli
  /-- The Pauli `Z` factor. -/
  | Z : SinglePauli
  deriving DecidableEq, Repr

/-- Non-identity single-qubit Pauli basis alphabet `{X, Y, Z}` used for cycle-benchmarking
measurement bases. -/
inductive NonIdPauli : Type
  /-- The Pauli `X` measurement basis. -/
  | X : NonIdPauli
  /-- The Pauli `Y` measurement basis. -/
  | Y : NonIdPauli
  /-- The Pauli `Z` measurement basis. -/
  | Z : NonIdPauli
  deriving DecidableEq, Repr

/-- Canonical equivalence between `Fin 4` and `SinglePauli`. -/
def finFourEquivSinglePauli : Fin 4 ≃ SinglePauli where
  toFun
    | 0 => .I
    | 1 => .X
    | 2 => .Y
    | 3 => .Z
  invFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by cases p <;> rfl

/-- Finite enumeration of `SinglePauli`. -/
instance instFintypeSinglePauli : Fintype SinglePauli :=
  Fintype.ofEquiv (Fin 4) finFourEquivSinglePauli

@[simp]
lemma card_singlePauli : Fintype.card SinglePauli = 4 :=
  Fintype.card_congr finFourEquivSinglePauli.symm

/-- Canonical equivalence between `Fin 3` and `NonIdPauli`. -/
def finThreeEquivNonIdPauli : Fin 3 ≃ NonIdPauli where
  toFun
    | 0 => .X
    | 1 => .Y
    | 2 => .Z
  invFun
    | .X => 0
    | .Y => 1
    | .Z => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by cases p <;> rfl

/-- Finite enumeration of `NonIdPauli`. -/
instance instFintypeNonIdPauli : Fintype NonIdPauli :=
  Fintype.ofEquiv (Fin 3) finThreeEquivNonIdPauli

@[simp]
lemma card_nonIdPauli : Fintype.card NonIdPauli = 3 :=
  Fintype.card_congr finThreeEquivNonIdPauli.symm

/-- The product `NonIdPauli × NonIdPauli` (`{X, Y, Z}^{⊗ 2}`) has cardinality `9`. -/
lemma card_nonIdPauli_prod : Fintype.card (NonIdPauli × NonIdPauli) = 9 := by
  simp

/-- Inclusion of `NonIdPauli` (`{X, Y, Z}`) into `SinglePauli` (`{I, X, Y, Z}`). -/
def NonIdPauli.toSinglePauli : NonIdPauli → SinglePauli
  | .X => .X
  | .Y => .Y
  | .Z => .Z

@[simp]
lemma NonIdPauli.toSinglePauli_X : NonIdPauli.X.toSinglePauli = .X := by rfl

@[simp]
lemma NonIdPauli.toSinglePauli_Y : NonIdPauli.Y.toSinglePauli = .Y := by rfl

@[simp]
lemma NonIdPauli.toSinglePauli_Z : NonIdPauli.Z.toSinglePauli = .Z := by rfl

@[simp]
lemma NonIdPauli.toSinglePauli_ne_I (p : NonIdPauli) : p.toSinglePauli ≠ .I := by
  cases p <;> decide

/-- `NonIdPauli.toSinglePauli` is injective. -/
theorem NonIdPauli.toSinglePauli_injective : Function.Injective NonIdPauli.toSinglePauli := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Equivalence between `NonIdPauli` and non-identity elements `{p : SinglePauli // p ≠ .I}`. -/
def nonIdPauliEquivSubtype : NonIdPauli ≃ {p : SinglePauli // p ≠ .I} where
  toFun p := ⟨p.toSinglePauli, p.toSinglePauli_ne_I⟩
  invFun q := match q with
    | ⟨.X, _⟩ => .X
    | ⟨.Y, _⟩ => .Y
    | ⟨.Z, _⟩ => .Z
    | ⟨.I, h⟩ => (h rfl).elim
  left_inv p := by cases p <;> rfl
  right_inv q := by
    rcases q with ⟨_ | _ | _ | _, h⟩
    · exact (h rfl).elim
    · rfl
    · rfl
    · rfl

@[simp]
lemma coe_nonIdPauliEquivSubtype (p : NonIdPauli) :
    (nonIdPauliEquivSubtype p : SinglePauli) = p.toSinglePauli := by rfl

/-- Symplectic bit-pair encoding `(x, z) : Bool × Bool` of `SinglePauli` matching
`QuantumInformation.pauliBitMat` (`I ↔ (false, false)`, `X ↔ (true, false)`,
`Y ↔ (true, true)`, `Z ↔ (false, true)`). -/
def SinglePauli.toBitPair : SinglePauli ≃ Bool × Bool where
  toFun
    | .I => (false, false)
    | .X => (true, false)
    | .Y => (true, true)
    | .Z => (false, true)
  invFun
    | (false, false) => .I
    | (true, false) => .X
    | (true, true) => .Y
    | (false, true) => .Z
  left_inv p := by cases p <;> rfl
  right_inv b := by rcases b with ⟨_ | _, _ | _⟩ <;> rfl

@[simp]
lemma SinglePauli.toBitPair_I : SinglePauli.toBitPair .I = (false, false) := by rfl

@[simp]
lemma SinglePauli.toBitPair_X : SinglePauli.toBitPair .X = (true, false) := by rfl

@[simp]
lemma SinglePauli.toBitPair_Y : SinglePauli.toBitPair .Y = (true, true) := by rfl

@[simp]
lemma SinglePauli.toBitPair_Z : SinglePauli.toBitPair .Z = (false, true) := by rfl

/-- Canonical `2 × 2` complex matrix representation of a `SinglePauli` operator via
`QuantumInformation.pauliBitMat`. -/
noncomputable def SinglePauli.toMatrix (p : SinglePauli) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliBitMat (p.toBitPair).1 (p.toBitPair).2

lemma SinglePauli.toMatrix_def (p : SinglePauli) :
    p.toMatrix = pauliBitMat (p.toBitPair).1 (p.toBitPair).2 := by rfl

@[simp]
lemma SinglePauli.toMatrix_I : SinglePauli.I.toMatrix = 1 := by
  simp [SinglePauli.toMatrix]

@[simp]
lemma SinglePauli.toMatrix_X : SinglePauli.X.toMatrix = pauliXMatC := by
  simp [SinglePauli.toMatrix]

@[simp]
lemma SinglePauli.toMatrix_Y : SinglePauli.Y.toMatrix = pauliYMat := by
  simp [SinglePauli.toMatrix]

@[simp]
lemma SinglePauli.toMatrix_Z : SinglePauli.Z.toMatrix = pauliZMatC := by
  simp [SinglePauli.toMatrix]

/-- Every single-qubit Pauli matrix is Hermitian (`P† = P`). -/
theorem SinglePauli.isHermitian_toMatrix (p : SinglePauli) : p.toMatrix.IsHermitian :=
  pauliBitMat_isHermitian _ _

/-- Every single-qubit Pauli matrix is involutive (`P * P = 1`). -/
@[simp]
theorem SinglePauli.toMatrix_mul_self (p : SinglePauli) : p.toMatrix * p.toMatrix = 1 :=
  pauliBitMat_mul_self _ _

/-- Canonical `2^N × 2^N` tensor-product matrix `P = σ_{k_1} ⊗ ⋯ ⊗ σ_{k_N}` of an `N`-qubit
Pauli string `P : Fin N → SinglePauli`, defined via `QuantumInformation.pauliNMat`. -/
noncomputable def pauliStringMatrix {N : ℕ} (P : Fin N → SinglePauli) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  pauliNMat 0 (fun i ↦ (P i).toBitPair.1) (fun i ↦ (P i).toBitPair.2)

lemma pauliStringMatrix_def {N : ℕ} (P : Fin N → SinglePauli) :
    pauliStringMatrix P =
      pauliNMat 0 (fun i ↦ (P i).toBitPair.1) (fun i ↦ (P i).toBitPair.2) := by rfl

@[simp]
lemma pauliStringMatrix_const_I {N : ℕ} :
    pauliStringMatrix (fun _ : Fin N ↦ SinglePauli.I) = 1 := by
  simp [pauliStringMatrix]

/-- Every `N`-qubit Pauli string matrix is Hermitian (`P† = P`). -/
@[simp]
theorem conjTranspose_pauliStringMatrix {N : ℕ} (P : Fin N → SinglePauli) :
    (pauliStringMatrix P)ᴴ = pauliStringMatrix P := by
  simp [pauliStringMatrix]

/-- Every `N`-qubit Pauli string matrix lies in the unitary group. -/
theorem pauliStringMatrix_mem_unitaryGroup {N : ℕ} (P : Fin N → SinglePauli) :
    pauliStringMatrix P ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  pauliNMat_mem_unitaryGroup 0 _ _

/-- Every `N`-qubit Pauli string matrix squares to the identity (`P * P = 1`). -/
@[simp]
theorem pauliStringMatrix_mul_self {N : ℕ} (P : Fin N → SinglePauli) :
    pauliStringMatrix P * pauliStringMatrix P = 1 := by
  have hmem := (Matrix.mem_unitaryGroup_iff).mp (pauliStringMatrix_mem_unitaryGroup P)
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_pauliStringMatrix] using hmem

/-- `pauliStringMatrix` is injective on `N`-qubit Pauli strings. -/
theorem pauliStringMatrix_injective {N : ℕ} :
    Function.Injective (pauliStringMatrix (N := N)) := by
  intro P Q hPQ
  let p₁ : ZMod 4 × (Fin N → Bool) × (Fin N → Bool) :=
    (0, (fun i ↦ (P i).toBitPair.1, fun i ↦ (P i).toBitPair.2))
  let p₂ : ZMod 4 × (Fin N → Bool) × (Fin N → Bool) :=
    (0, (fun i ↦ (Q i).toBitPair.1, fun i ↦ (Q i).toBitPair.2))
  have hunit : pauliNUnitary p₁.1 p₁.2.1 p₁.2.2 = pauliNUnitary p₂.1 p₂.2.1 p₂.2.2 := by
    apply Subtype.ext
    rw [coe_pauliNUnitary, coe_pauliNUnitary]
    exact hPQ
  have hinj : p₁ = p₂ := pauliNUnitary_injective (n := N) hunit
  have hx : (fun i ↦ (P i).toBitPair.1) = fun i ↦ (Q i).toBitPair.1 :=
    congrArg (fun t ↦ t.2.1) hinj
  have hz : (fun i ↦ (P i).toBitPair.2) = fun i ↦ (Q i).toBitPair.2 :=
    congrArg (fun t ↦ t.2.2) hinj
  funext i
  apply SinglePauli.toBitPair.injective
  exact Prod.ext (congrFun hx i) (congrFun hz i)

/-! ### Weight pattern, Pauli weight `w_{pt}`, and two-local SPL support -/

section Locality

variable {V : Type*}

/-- Binary weight pattern of a Pauli string `P : V → SinglePauli`, taking value `0` on `I` and
`1` on `{X, Y, Z}` (`sec:preliminaries`, lines 83–84). -/
def weightPattern (P : V → SinglePauli) (v : V) : ℕ :=
  if P v = .I then 0 else 1

lemma weightPattern_def (P : V → SinglePauli) (v : V) :
    weightPattern P v = if P v = .I then 0 else 1 := by rfl

@[simp]
lemma weightPattern_apply_of_eq_I {P : V → SinglePauli} {v : V} (hv : P v = .I) :
    weightPattern P v = 0 := by
  simp [weightPattern, hv]

@[simp]
lemma weightPattern_apply_of_ne_I {P : V → SinglePauli} {v : V} (hv : P v ≠ .I) :
    weightPattern P v = 1 := by
  simp [weightPattern, hv]

lemma weightPattern_le_one (P : V → SinglePauli) (v : V) : weightPattern P v ≤ 1 := by
  by_cases hv : P v = .I <;> simp [hv]

/-- Support set `{v : V | P v ≠ .I}` of non-identity sites of a Pauli string `P`. -/
def pauliSupport (P : V → SinglePauli) : Set V :=
  {v : V | P v ≠ .I}

@[simp]
lemma mem_pauliSupport_iff {P : V → SinglePauli} {v : V} :
    v ∈ pauliSupport P ↔ P v ≠ .I := by rfl

/-- Weight `w_{pt}(P)` of a Pauli string `P : V → SinglePauli` on a finite qubit set `V`,
defined as the element-wise sum of `weightPattern P` (`sec:preliminaries`, line 84). -/
def pauliWeight [Fintype V] (P : V → SinglePauli) : ℕ :=
  ∑ v : V, weightPattern P v

lemma pauliWeight_def [Fintype V] (P : V → SinglePauli) :
    pauliWeight P = ∑ v : V, weightPattern P v := by rfl

/-- `pauliWeight P` equals the cardinality of `pauliSupport P`. -/
theorem pauliWeight_eq_ncard_pauliSupport [Fintype V] (P : V → SinglePauli) :
    pauliWeight P = (pauliSupport P).ncard := by
  classical
  let s : Finset V := Finset.univ.filter fun v ↦ P v ≠ .I
  have hsum : (∑ v : V, if P v = .I then (0 : ℕ) else 1) = s.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : P v = .I <;> simp [hv]
  have hncard : (pauliSupport P).ncard = s.card := by
    have hcoe : (s : Set V) = pauliSupport P := by
      ext v
      simp [s, pauliSupport]
    rw [← hcoe, Set.ncard_coe_finset]
  simpa [pauliWeight, weightPattern, hncard] using hsum

@[simp]
lemma pauliWeight_const_I [Fintype V] : pauliWeight (fun _ : V ↦ SinglePauli.I) = 0 := by
  simp [pauliWeight]

@[simp]
lemma pauliWeight_comp_toSinglePauli [Fintype V] (B : V → NonIdPauli) :
    pauliWeight (fun v ↦ (B v).toSinglePauli) = Fintype.card V := by
  simp [pauliWeight]

/-- A Pauli string `P` has exact locality weight `k` (`w_{pt}(P) = k`, `main.tex` line 87). -/
def HasPauliWeight [Fintype V] (k : ℕ) (P : V → SinglePauli) : Prop :=
  pauliWeight P = k

@[simp]
lemma hasPauliWeight_iff [Fintype V] {k : ℕ} {P : V → SinglePauli} :
    HasPauliWeight k P ↔ pauliWeight P = k := by rfl

/-- Two-local Pauli strings compatible with a qubit-topology graph `G = (V, E)`:
Pauli strings of weight `1` at a single qubit or of weight `2` supported on an edge of `G`
(`sec:preliminaries`, lines 87–88). -/
def IsTwoLocalOnGraph [Fintype V] (G : SimpleGraph V) (P : V → SinglePauli) : Prop :=
  pauliWeight P = 1 ∨ ∃ u v : V, G.Adj u v ∧ pauliSupport P = {u, v}

@[simp]
lemma isTwoLocalOnGraph_iff [Fintype V] {G : SimpleGraph V} {P : V → SinglePauli} :
    IsTwoLocalOnGraph G P ↔
      pauliWeight P = 1 ∨ ∃ u v : V, G.Adj u v ∧ pauliSupport P = {u, v} := by rfl

/-- Every two-local Pauli string on `G` has weight `1` or `2`. -/
theorem IsTwoLocalOnGraph.pauliWeight_mem [Fintype V] {G : SimpleGraph V} {P : V → SinglePauli}
    (hP : IsTwoLocalOnGraph G P) : pauliWeight P = 1 ∨ pauliWeight P = 2 := by
  rcases hP with h1 | ⟨u, v, hadj, hsupp⟩
  · exact Or.inl h1
  · right
    rw [pauliWeight_eq_ncard_pauliSupport, hsupp, Set.ncard_pair hadj.ne]

end Locality

/-! ### `{X, Y, Z}^{⊗ 2}` edge-covering predicates on qubit-topology graphs -/

section EdgeCovering

variable {V W ι : Type*}

/-- The 9-element set `{X, Y, Z} × {X, Y, Z}` inside `SinglePauli × SinglePauli`. -/
def nonIdPauliPairs : Set (SinglePauli × SinglePauli) :=
  {q : SinglePauli × SinglePauli | q.1 ≠ .I ∧ q.2 ≠ .I}

@[simp]
lemma mem_nonIdPauliPairs_iff {q : SinglePauli × SinglePauli} :
    q ∈ nonIdPauliPairs ↔ q.1 ≠ .I ∧ q.2 ≠ .I := by rfl

@[simp]
lemma ncard_nonIdPauliPairs : nonIdPauliPairs.ncard = 9 := by
  have himg :
      nonIdPauliPairs =
        Set.range (fun p : NonIdPauli × NonIdPauli ↦ (p.1.toSinglePauli, p.2.toSinglePauli)) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨(nonIdPauliEquivSubtype.symm ⟨a, ha⟩, nonIdPauliEquivSubtype.symm ⟨b, hb⟩), by
        cases a <;> cases b <;> first | contradiction | rfl⟩
    · rintro ⟨⟨x, y⟩, hxy⟩
      rw [← hxy]
      exact ⟨x.toSinglePauli_ne_I, y.toSinglePauli_ne_I⟩
  rw [himg, Set.ncard_range_of_injective]
  · simp [Nat.card_eq_fintype_card]
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    exact Prod.ext (NonIdPauli.toSinglePauli_injective (congrArg Prod.fst h))
      (NonIdPauli.toSinglePauli_injective (congrArg Prod.snd h))

/-- An indexed arrangement `B : ι → V → NonIdPauli` of Pauli measurement bases *covers*
`{X, Y, Z}^{⊗ 2}` on every edge of `G` if for each adjacent pair `G.Adj u v`, every pair in
`NonIdPauli × NonIdPauli` occurs as `(B k u, B k v)` for some `k : ι`. -/
def CoversPauliPairsOnEdges (G : SimpleGraph V) (B : ι → V → NonIdPauli) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → Function.Surjective (fun k : ι ↦ (B k u, B k v))

@[simp]
lemma coversPauliPairsOnEdges_iff {G : SimpleGraph V} {B : ι → V → NonIdPauli} :
    CoversPauliPairsOnEdges G B ↔
      ∀ ⦃u v : V⦄, G.Adj u v → Function.Surjective (fun k : ι ↦ (B k u, B k v)) := by rfl

/-- Characterization of `CoversPauliPairsOnEdges` via `Set.range = Set.univ`. -/
theorem coversPauliPairsOnEdges_iff_range_eq_univ {G : SimpleGraph V} {B : ι → V → NonIdPauli} :
    CoversPauliPairsOnEdges G B ↔
      ∀ ⦃u v : V⦄, G.Adj u v → Set.range (fun k : ι ↦ (B k u, B k v)) = Set.univ := by
  simp [CoversPauliPairsOnEdges, Set.range_eq_univ]

/-- An indexed arrangement `B : ι → V → NonIdPauli` *exactly covers* `{X, Y, Z}^{⊗ 2}` on every
edge of `G` if for each adjacent pair `G.Adj u v`, the evaluation `k ↦ (B k u, B k v)` is a
bijection `ι → NonIdPauli × NonIdPauli`. -/
def ExactlyCoversPauliPairsOnEdges (G : SimpleGraph V) (B : ι → V → NonIdPauli) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → Function.Bijective (fun k : ι ↦ (B k u, B k v))

@[simp]
lemma exactlyCoversPauliPairsOnEdges_iff {G : SimpleGraph V} {B : ι → V → NonIdPauli} :
    ExactlyCoversPauliPairsOnEdges G B ↔
      ∀ ⦃u v : V⦄, G.Adj u v → Function.Bijective (fun k : ι ↦ (B k u, B k v)) := by rfl

/-- Exact edge covering implies edge covering. -/
theorem ExactlyCoversPauliPairsOnEdges.coversPauliPairsOnEdges {G : SimpleGraph V}
    {B : ι → V → NonIdPauli} (h : ExactlyCoversPauliPairsOnEdges G B) :
    CoversPauliPairsOnEdges G B :=
  fun _ _ hadj ↦ (h hadj).surjective

/-- On a 9-element index type (such as `Fin 9`), covering `{X, Y, Z}^{⊗ 2}` on every edge is
equivalent to bijectively covering `{X, Y, Z}^{⊗ 2}` on every edge. -/
theorem exactlyCoversPauliPairsOnEdges_iff_covers [Fintype ι] (hcard : Fintype.card ι = 9)
    {G : SimpleGraph V} {B : ι → V → NonIdPauli} :
    ExactlyCoversPauliPairsOnEdges G B ↔ CoversPauliPairsOnEdges G B := by
  refine ⟨ExactlyCoversPauliPairsOnEdges.coversPauliPairsOnEdges, fun h u v hadj ↦ ?_⟩
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨h hadj, by simp [hcard]⟩

/-- `SinglePauli`-valued edge-covering predicate: for each edge `(u, v)` of `G`, the pairs
`(B k u, B k v)` contain all 9 non-identity pairs `{X, Y, Z} × {X, Y, Z}`. -/
def SinglePauliCoversEdges (G : SimpleGraph V) (B : ι → V → SinglePauli) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → nonIdPauliPairs ⊆ Set.range (fun k : ι ↦ (B k u, B k v))

@[simp]
lemma singlePauliCoversEdges_iff {G : SimpleGraph V} {B : ι → V → SinglePauli} :
    SinglePauliCoversEdges G B ↔
      ∀ ⦃u v : V⦄, G.Adj u v → nonIdPauliPairs ⊆ Set.range (fun k : ι ↦ (B k u, B k v)) := by
  rfl

/-- `SinglePauli`-valued exact edge-covering predicate: for each edge `(u, v)` of `G`, the set
of pairs `(B k u, B k v)` equals `nonIdPauliPairs` and each pair occurs with multiplicity 1. -/
def SinglePauliExactlyCoversEdges (G : SimpleGraph V) (B : ι → V → SinglePauli) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v →
    Function.Injective (fun k : ι ↦ (B k u, B k v)) ∧
      Set.range (fun k : ι ↦ (B k u, B k v)) = nonIdPauliPairs

@[simp]
lemma singlePauliExactlyCoversEdges_iff {G : SimpleGraph V} {B : ι → V → SinglePauli} :
    SinglePauliExactlyCoversEdges G B ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        Function.Injective (fun k : ι ↦ (B k u, B k v)) ∧
          Set.range (fun k : ι ↦ (B k u, B k v)) = nonIdPauliPairs := by rfl

/-- Promoting a `NonIdPauli` arrangement `B` to `SinglePauli` preserves edge covering, and in
fact gives `Set.range = nonIdPauliPairs` on every edge. -/
theorem CoversPauliPairsOnEdges.singlePauliCoversEdges {G : SimpleGraph V}
    {B : ι → V → NonIdPauli} (hB : CoversPauliPairsOnEdges G B) :
    SinglePauliCoversEdges G (fun k v ↦ (B k v).toSinglePauli) := by
  intro u v hadj q hq
  rcases hq with ⟨hq1, hq2⟩
  obtain ⟨k, hk⟩ :=
    hB hadj (nonIdPauliEquivSubtype.symm ⟨q.1, hq1⟩, nonIdPauliEquivSubtype.symm ⟨q.2, hq2⟩)
  refine ⟨k, ?_⟩
  have hk1 := congrArg (fun p : NonIdPauli × NonIdPauli ↦ p.1.toSinglePauli) hk
  have hk2 := congrArg (fun p : NonIdPauli × NonIdPauli ↦ p.2.toSinglePauli) hk
  rcases q with ⟨a, b⟩
  have ha : (nonIdPauliEquivSubtype.symm ⟨a, hq1⟩).toSinglePauli = a :=
    congrArg Subtype.val (nonIdPauliEquivSubtype.apply_symm_apply ⟨a, hq1⟩)
  have hb : (nonIdPauliEquivSubtype.symm ⟨b, hq2⟩).toSinglePauli = b :=
    congrArg Subtype.val (nonIdPauliEquivSubtype.apply_symm_apply ⟨b, hq2⟩)
  exact Prod.ext (hk1.trans ha) (hk2.trans hb)

/-- Promoting a `NonIdPauli` exact covering to `SinglePauli` yields
`SinglePauliExactlyCoversEdges`. -/
theorem ExactlyCoversPauliPairsOnEdges.singlePauliExactlyCoversEdges {G : SimpleGraph V}
    {B : ι → V → NonIdPauli} (hB : ExactlyCoversPauliPairsOnEdges G B) :
    SinglePauliExactlyCoversEdges G (fun k v ↦ (B k v).toSinglePauli) := by
  intro u v hadj
  have hcov := hB.coversPauliPairsOnEdges.singlePauliCoversEdges hadj
  refine ⟨fun k₁ k₂ hk ↦ ?_, Set.Subset.antisymm ?_ hcov⟩
  · apply (hB hadj).injective
    exact Prod.ext (NonIdPauli.toSinglePauli_injective (congrArg Prod.fst hk))
      (NonIdPauli.toSinglePauli_injective (congrArg Prod.snd hk))
  · rintro _ ⟨k, rfl⟩
    exact ⟨(B k u).toSinglePauli_ne_I, (B k v).toSinglePauli_ne_I⟩

/-- Equivalence of `SinglePauli` covering, `SinglePauli` exact covering, `NonIdPauli` covering,
and `NonIdPauli` exact covering for 9 Pauli strings (`Fin 9`). -/
theorem exists_nine_singlePauliCoversEdges_iff (G : SimpleGraph V) :
    (∃ B : Fin 9 → V → SinglePauli, SinglePauliCoversEdges G B) ↔
      ∃ B : Fin 9 → V → NonIdPauli, ExactlyCoversPauliPairsOnEdges G B := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ⟨_, hB.coversPauliPairsOnEdges.singlePauliCoversEdges⟩⟩
  let lift : SinglePauli → NonIdPauli
    | .I => .X
    | .X => .X
    | .Y => .Y
    | .Z => .Z
  refine ⟨fun k v ↦ lift (B k v), (exactlyCoversPauliPairsOnEdges_iff_covers (by simp)).mpr ?_⟩
  intro u v hadj ⟨a, b⟩
  have hab : (a.toSinglePauli, b.toSinglePauli) ∈ nonIdPauliPairs :=
    ⟨a.toSinglePauli_ne_I, b.toSinglePauli_ne_I⟩
  obtain ⟨k, hk⟩ := hB hadj hab
  refine ⟨k, ?_⟩
  have h1 : B k u = a.toSinglePauli := congrArg Prod.fst hk
  have h2 : B k v = b.toSinglePauli := congrArg Prod.snd hk
  have hlift : ∀ p : NonIdPauli, lift p.toSinglePauli = p := fun p ↦ by cases p <;> rfl
  exact Prod.ext (by dsimp only; rw [h1, hlift]) (by dsimp only; rw [h2, hlift])

/-- Passing to a spanning subgraph preserves `CoversPauliPairsOnEdges`. -/
theorem CoversPauliPairsOnEdges.mono {G H : SimpleGraph V} {B : ι → V → NonIdPauli}
    (hB : CoversPauliPairsOnEdges G B) (hHG : H ≤ G) :
    CoversPauliPairsOnEdges H B :=
  fun _ _ hadj ↦ hB (hHG hadj)

/-- Pulling back a `CoversPauliPairsOnEdges` family along a graph homomorphism. -/
theorem CoversPauliPairsOnEdges.comap {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {B : ι → W → NonIdPauli} (hB : CoversPauliPairsOnEdges H B) :
    CoversPauliPairsOnEdges G (fun k v ↦ B k (f v)) :=
  fun _ _ hadj ↦ hB (f.map_rel hadj)

/-- Pulling back an `ExactlyCoversPauliPairsOnEdges` family along a graph homomorphism. -/
theorem ExactlyCoversPauliPairsOnEdges.comap {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {B : ι → W → NonIdPauli} (hB : ExactlyCoversPauliPairsOnEdges H B) :
    ExactlyCoversPauliPairsOnEdges G (fun k v ↦ B k (f v)) :=
  fun _ _ hadj ↦ hB (f.map_rel hadj)

/-- Cycle-benchmarking sufficiency of `{X, Y, Z}^{⊗ 2}` edge coverings (`sec:preliminaries`,
lines 87–90): if `B : ι → V → NonIdPauli` covers `{X, Y, Z}^{⊗ 2}` on every edge of `G`, and
every qubit in `G` has at least one incident edge, then every two-local Pauli string `P` on `G`
agrees on all of `pauliSupport P` with at least one measurement basis `B k`. -/
theorem CoversPauliPairsOnEdges.exists_basis_matching_twoLocal [Fintype V] {G : SimpleGraph V}
    {B : ι → V → NonIdPauli} (hB : CoversPauliPairsOnEdges G B)
    (hno_iso : ∀ u : V, ∃ v : V, G.Adj u v) {P : V → SinglePauli}
    (hP : IsTwoLocalOnGraph G P) :
    ∃ k : ι, ∀ w ∈ pauliSupport P, (B k w).toSinglePauli = P w := by
  rcases hP with h1 | ⟨u, v, hadj, hsupp⟩
  · rw [pauliWeight_eq_ncard_pauliSupport, Set.ncard_eq_one] at h1
    rcases h1 with ⟨u, hu⟩
    have hu_ne : P u ≠ .I := by
      have : u ∈ pauliSupport P := by simp [hu]
      exact this
    obtain ⟨v, hadj⟩ := hno_iso u
    obtain ⟨k, hk⟩ := hB hadj (nonIdPauliEquivSubtype.symm ⟨P u, hu_ne⟩, .X)
    refine ⟨k, fun w hw ↦ ?_⟩
    rw [hu, Set.mem_singleton_iff] at hw
    rw [hw]
    have hk1 := congrArg (fun p : NonIdPauli × NonIdPauli ↦ p.1.toSinglePauli) hk
    exact hk1.trans (congrArg Subtype.val (nonIdPauliEquivSubtype.apply_symm_apply ⟨P u, hu_ne⟩))
  · have hu_ne : P u ≠ .I := by
      have : u ∈ pauliSupport P := by simp [hsupp]
      exact this
    have hv_ne : P v ≠ .I := by
      have : v ∈ pauliSupport P := by simp [hsupp]
      exact this
    obtain ⟨k, hk⟩ := hB hadj
      (nonIdPauliEquivSubtype.symm ⟨P u, hu_ne⟩, nonIdPauliEquivSubtype.symm ⟨P v, hv_ne⟩)
    refine ⟨k, fun w hw ↦ ?_⟩
    rw [hsupp, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw
    · rw [hw]
      have hk1 := congrArg (fun p : NonIdPauli × NonIdPauli ↦ p.1.toSinglePauli) hk
      exact hk1.trans (congrArg Subtype.val (nonIdPauliEquivSubtype.apply_symm_apply ⟨P u, hu_ne⟩))
    · rw [hw]
      have hk2 := congrArg (fun p : NonIdPauli × NonIdPauli ↦ p.2.toSinglePauli) hk
      exact hk2.trans (congrArg Subtype.val (nonIdPauliEquivSubtype.apply_symm_apply ⟨P v, hv_ne⟩))

end EdgeCovering

end Papers.arxiv_2311_11639
