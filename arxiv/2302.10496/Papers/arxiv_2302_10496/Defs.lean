module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Vandermonde

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import Mathlib.Data.Set.Card

/-!
# Signed Simple Graphs, Spectra, and Squared-Eigenvalue Matrices

This module defines the shared signed-graph carriers and spectral objects for `arXiv:2302.10496`
on canonical `SimpleGraph` and `Matrix` types under standard Lean axioms:

1. **Edge signings and switching**: `EdgeSign G`, `posSign`, `negSign`, `oppSign`, `vertPairSign`,
   `switchSign`, `IsSwitchingEquiv`, `IsBalancedSign`, and `restrictSign`.
2. **Signed adjacency matrices and spectra**: `signedAdjMatrix`, `signedAdjEigenvalues`,
   `signedCharpoly`, `signedSpectralMoment`, and `signedSpectralRadius`.
3. **Squared nonzero eigenvalues of signed subgraphs**: `signedSubgraphSqEigenvalues` ($\Sigma$),
   `EigSqIdx`, `eigSqVal`, and the invertible Vandermonde-type matrix `eigSqMatrix` ($\mathrm{M}$).
-/

@[expose] public section

namespace Papers.arxiv_2302_10496

open scoped Finset Matrix Polynomial

/-! ### 1. Edge Signings and Vertex Switching -/

/-- An edge signing of a simple graph `G`, assigning a unit `±1` in `ℤˣ` to each edge of `G`. -/
abbrev EdgeSign {V : Type*} (G : SimpleGraph V) : Type _ := G.edgeSet → ℤˣ

/-- Finite edge-signing space on a finite vertex type. -/
noncomputable instance instFintypeEdgeSign {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (EdgeSign G) :=
  Fintype.ofFinite (EdgeSign G)

/-- The `Nat.card` of `G.edgeSet` equals `#G.edgeFinset` when adjacency is decidable. -/
private theorem natCard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Nat.card G.edgeSet = #G.edgeFinset := by
  simp [SimpleGraph.edgeFinset]

/-- The cardinality of the space of edge signings of `G` in terms of `Nat.card G.edgeSet`. -/
theorem fintypeCard_edgeSign_eq_pow_natCard {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card (EdgeSign G) = 2 ^ Nat.card G.edgeSet := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hcard : @Fintype.card (G.edgeSet → ℤˣ) Pi.instFintype =
      (Fintype.card ℤˣ) ^ (Fintype.card G.edgeSet) := Fintype.card_fun
  have hu : Fintype.card ℤˣ = 2 := by decide
  rw [Subsingleton.elim (instFintypeEdgeSign G) Pi.instFintype, hcard, hu,
    Nat.card_eq_fintype_card]

/-- The `Nat.card` of all edge signings on `G` equals `2 ^ #G.edgeFinset`. -/
theorem card_edgeSign {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (EdgeSign G) = 2 ^ #G.edgeFinset := by
  rw [Nat.card_eq_fintype_card, fintypeCard_edgeSign_eq_pow_natCard,
    natCard_edgeSet_eq_card_edgeFinset]

/-- The `Fintype.card` of all edge signings on `G` equals `2 ^ #G.edgeFinset`. -/
theorem fintypeCard_edgeSign {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (EdgeSign G) = 2 ^ #G.edgeFinset := by
  rw [fintypeCard_edgeSign_eq_pow_natCard, natCard_edgeSet_eq_card_edgeFinset]

/-- The `Fintype.card` of `EdgeSign G` when `[Fintype G.edgeSet]` is given. -/
theorem fintypeCard_edgeSign_of_fintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : Fintype.card (EdgeSign G) = 2 ^ Fintype.card G.edgeSet := by
  rw [fintypeCard_edgeSign_eq_pow_natCard, Nat.card_eq_fintype_card]

/-- Every element of `ℤˣ` squares to `1`. -/
theorem units_int_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- Cast of a unit in `ℤˣ` into any ring `R` squares to `1`. -/
@[simp]
theorem units_int_cast_mul_self {R : Type*} [Ring R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The all-positive signing `+1` on every edge of `G`. -/
def posSign {V : Type*} (G : SimpleGraph V) : EdgeSign G := fun _ ↦ 1

/-- Unapplied definition of `posSign`. -/
theorem posSign_def {V : Type*} (G : SimpleGraph V) : posSign G = fun _ ↦ 1 := by rfl

/-- Evaluation of `posSign` at an edge. -/
@[simp]
theorem posSign_apply {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) : posSign G e = 1 := by rfl

/-- The all-negative signing `-1` on every edge of `G`. -/
def negSign {V : Type*} (G : SimpleGraph V) : EdgeSign G := fun _ ↦ -1

/-- Unapplied definition of `negSign`. -/
theorem negSign_def {V : Type*} (G : SimpleGraph V) : negSign G = fun _ ↦ -1 := by rfl

/-- Evaluation of `negSign` at an edge. -/
@[simp]
theorem negSign_apply {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) : negSign G e = -1 := by rfl

/-- The opposite signing `-π` negating the sign of every edge. -/
def oppSign {V : Type*} {G : SimpleGraph V} (π : EdgeSign G) : EdgeSign G := fun e ↦ -π e

/-- Unapplied definition of `oppSign`. -/
theorem oppSign_def {V : Type*} {G : SimpleGraph V} (π : EdgeSign G) :
    oppSign π = fun e ↦ -π e := by rfl

/-- Evaluation of `oppSign` at an edge. -/
@[simp]
theorem oppSign_apply {V : Type*} {G : SimpleGraph V} (π : EdgeSign G) (e : G.edgeSet) :
    oppSign π e = -π e := by rfl

/-- Applying `oppSign` twice returns the original signing. -/
@[simp]
theorem oppSign_oppSign {V : Type*} {G : SimpleGraph V} (π : EdgeSign G) :
    oppSign (oppSign π) = π := by
  ext e; simp

/-- `oppSign` is an involution on `EdgeSign G`. -/
theorem oppSign_involutive {V : Type*} (G : SimpleGraph V) :
    Function.Involutive (oppSign (G := G)) :=
  oppSign_oppSign

/-- Negating `posSign` yields `negSign`. -/
@[simp]
theorem oppSign_posSign {V : Type*} (G : SimpleGraph V) : oppSign (posSign G) = negSign G := by
  ext e; simp

/-- Negating `negSign` yields `posSign`. -/
@[simp]
theorem oppSign_negSign {V : Type*} (G : SimpleGraph V) : oppSign (negSign G) = posSign G := by
  ext e; simp

/-- Product `s u * s v` of a vertex sign map `s : V → ℤˣ` across an unordered pair `e : Sym2 V`. -/
def vertPairSign {V : Type*} (s : V → ℤˣ) (e : Sym2 V) : ℤˣ :=
  Sym2.lift ⟨fun u v ↦ s u * s v, fun u v ↦ mul_comm (s u) (s v)⟩ e

/-- Unapplied definition of `vertPairSign`. -/
theorem vertPairSign_def {V : Type*} (s : V → ℤˣ) :
    vertPairSign s =
      fun e ↦ Sym2.lift ⟨fun u v ↦ s u * s v, fun u v ↦ mul_comm (s u) (s v)⟩ e := by rfl

/-- Evaluation of `vertPairSign` on `s(u, v)`. -/
@[simp]
theorem vertPairSign_mk {V : Type*} (s : V → ℤˣ) (u v : V) :
    vertPairSign s s(u, v) = s u * s v := by rfl

/-- `vertPairSign` of the constant `1` vertex map is `1`. -/
@[simp]
theorem vertPairSign_one {V : Type*} (e : Sym2 V) : vertPairSign (1 : V → ℤˣ) e = 1 := by
  induction e using Sym2.ind
  simp

/-- `vertPairSign` is multiplicative in the vertex sign map. -/
theorem vertPairSign_mul {V : Type*} (s₁ s₂ : V → ℤˣ) (e : Sym2 V) :
    vertPairSign (s₁ * s₂) e = vertPairSign s₁ e * vertPairSign s₂ e := by
  induction e using Sym2.ind
  simp [mul_mul_mul_comm]

/-- `vertPairSign s e` squares to `1`. -/
theorem vertPairSign_mul_self {V : Type*} (s : V → ℤˣ) (e : Sym2 V) :
    vertPairSign s e * vertPairSign s e = 1 :=
  units_int_mul_self _

/-- Switching an edge signing `π` by a vertex sign function `s : V → ℤˣ`. -/
def switchSign {V : Type*} {G : SimpleGraph V} (s : V → ℤˣ) (π : EdgeSign G) : EdgeSign G :=
  fun e ↦ vertPairSign s e.1 * π e

/-- Unapplied definition of `switchSign`. -/
theorem switchSign_def {V : Type*} {G : SimpleGraph V} (s : V → ℤˣ) (π : EdgeSign G) :
    switchSign s π = fun e ↦ vertPairSign s e.1 * π e := by rfl

/-- Evaluation of `switchSign` at an edge. -/
@[simp]
theorem switchSign_apply {V : Type*} {G : SimpleGraph V} (s : V → ℤˣ) (π : EdgeSign G)
    (e : G.edgeSet) : switchSign s π e = vertPairSign s e.1 * π e := by rfl

/-- Switching by the trivial `1` vertex map acts as the identity. -/
@[simp]
theorem switchSign_one {V : Type*} {G : SimpleGraph V} (π : EdgeSign G) :
    switchSign 1 π = π := by
  ext e; simp

/-- Composition of two vertex switchings equals switching by their pointwise product. -/
theorem switchSign_mul {V : Type*} {G : SimpleGraph V} (s₁ s₂ : V → ℤˣ) (π : EdgeSign G) :
    switchSign (s₁ * s₂) π = switchSign s₁ (switchSign s₂ π) := by
  ext e; simp [vertPairSign_mul, mul_assoc]

/-- Switching twice by the same vertex map returns the original signing. -/
@[simp]
theorem switchSign_self {V : Type*} {G : SimpleGraph V} (s : V → ℤˣ) (π : EdgeSign G) :
    switchSign s (switchSign s π) = π := by
  rw [← switchSign_mul]
  have hs : s * s = 1 := by
    funext v
    exact units_int_mul_self (s v)
  rw [hs, switchSign_one]

/-- Switching commutes with negating all edge signs. -/
@[simp]
theorem switchSign_oppSign {V : Type*} {G : SimpleGraph V} (s : V → ℤˣ) (π : EdgeSign G) :
    switchSign s (oppSign π) = oppSign (switchSign s π) := by
  ext e; simp [mul_neg]

/-- Two edge signings `π₁, π₂` on `G` are switching equivalent if `π₂ = switchSign s π₁` for some
vertex sign map `s : V → ℤˣ`. -/
def IsSwitchingEquiv {V : Type*} (G : SimpleGraph V) (π₁ π₂ : EdgeSign G) : Prop :=
  ∃ s : V → ℤˣ, π₂ = switchSign s π₁

/-- Unapplied definition of `IsSwitchingEquiv`. -/
theorem isSwitchingEquiv_def {V : Type*} (G : SimpleGraph V) (π₁ π₂ : EdgeSign G) :
    IsSwitchingEquiv G π₁ π₂ = (∃ s : V → ℤˣ, π₂ = switchSign s π₁) := by rfl

/-- Characterization of `IsSwitchingEquiv`. -/
@[simp]
theorem isSwitchingEquiv_iff {V : Type*} {G : SimpleGraph V} {π₁ π₂ : EdgeSign G} :
    IsSwitchingEquiv G π₁ π₂ ↔ ∃ s : V → ℤˣ, π₂ = switchSign s π₁ := by rfl

/-- Switching equivalence is reflexive. -/
theorem IsSwitchingEquiv.refl {V : Type*} {G : SimpleGraph V} (π : EdgeSign G) :
    IsSwitchingEquiv G π π :=
  ⟨1, (switchSign_one π).symm⟩

/-- Switching equivalence is symmetric. -/
theorem IsSwitchingEquiv.symm {V : Type*} {G : SimpleGraph V} {π₁ π₂ : EdgeSign G}
    (h : IsSwitchingEquiv G π₁ π₂) : IsSwitchingEquiv G π₂ π₁ := by
  rcases h with ⟨s, rfl⟩
  exact ⟨s, (switchSign_self s π₁).symm⟩

/-- Switching equivalence is transitive. -/
theorem IsSwitchingEquiv.trans {V : Type*} {G : SimpleGraph V} {π₁ π₂ π₃ : EdgeSign G}
    (h₁₂ : IsSwitchingEquiv G π₁ π₂) (h₂₃ : IsSwitchingEquiv G π₂ π₃) :
    IsSwitchingEquiv G π₁ π₃ := by
  rcases h₁₂ with ⟨s₁, rfl⟩
  rcases h₂₃ with ⟨s₂, rfl⟩
  exact ⟨s₂ * s₁, (switchSign_mul s₂ s₁ π₁).symm⟩

/-- Switching equivalence is preserved under `oppSign`. -/
theorem IsSwitchingEquiv.oppSign {V : Type*} {G : SimpleGraph V} {π₁ π₂ : EdgeSign G}
    (h : IsSwitchingEquiv G π₁ π₂) : IsSwitchingEquiv G (oppSign π₁) (oppSign π₂) := by
  rcases h with ⟨s, rfl⟩
  exact ⟨s, (switchSign_oppSign s π₁).symm⟩

/-- An edge signing `π` on `G` is balanced if it is switching equivalent to `posSign G`. -/
def IsBalancedSign {V : Type*} (G : SimpleGraph V) (π : EdgeSign G) : Prop :=
  IsSwitchingEquiv G (posSign G) π

/-- Unapplied definition of `IsBalancedSign`. -/
theorem isBalancedSign_def {V : Type*} (G : SimpleGraph V) (π : EdgeSign G) :
    IsBalancedSign G π = IsSwitchingEquiv G (posSign G) π := by rfl

/-- Characterization of `IsBalancedSign`. -/
@[simp]
theorem isBalancedSign_iff {V : Type*} {G : SimpleGraph V} {π : EdgeSign G} :
    IsBalancedSign G π ↔ ∃ s : V → ℤˣ, π = switchSign s (posSign G) := by rfl

/-- The all-positive signing is balanced. -/
theorem isBalancedSign_posSign {V : Type*} (G : SimpleGraph V) :
    IsBalancedSign G (posSign G) :=
  IsSwitchingEquiv.refl (posSign G)

/-- Restriction of an edge signing `π` from `G` to a spanning subgraph `H ≤ G`. -/
def restrictSign {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) (π : EdgeSign G) : EdgeSign H :=
  fun e ↦ π ⟨e.1, SimpleGraph.edgeSet_mono hHG e.2⟩

/-- Unapplied definition of `restrictSign`. -/
theorem restrictSign_def {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) (π : EdgeSign G) :
    restrictSign hHG π = fun e ↦ π ⟨e.1, SimpleGraph.edgeSet_mono hHG e.2⟩ := by rfl

/-- Evaluation of `restrictSign` at an edge of `H`. -/
@[simp]
theorem restrictSign_apply {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) (π : EdgeSign G)
    (e : H.edgeSet) :
    restrictSign hHG π e = π ⟨e.1, SimpleGraph.edgeSet_mono hHG e.2⟩ := by rfl

/-- Restricting `posSign G` yields `posSign H`. -/
@[simp]
theorem restrictSign_posSign {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) :
    restrictSign hHG (posSign G) = posSign H := by
  ext e; simp

/-- Restricting `negSign G` yields `negSign H`. -/
@[simp]
theorem restrictSign_negSign {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) :
    restrictSign hHG (negSign G) = negSign H := by
  ext e; simp

/-- Restricting a switched signing equals switching the restricted signing. -/
theorem restrictSign_switchSign {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) (s : V → ℤˣ)
    (π : EdgeSign G) :
    restrictSign hHG (switchSign s π) = switchSign s (restrictSign hHG π) := by
  ext e; simp

/-! ### 2. Signed Adjacency Matrices and Spectra -/

/-- The signed adjacency matrix `A(G_π)` over a ring `R`, with `(u, v)` entry `π({u, v})` when
`G.Adj u v` and `0` otherwise. -/
noncomputable def signedAdjMatrix (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    (π : EdgeSign G) : Matrix V V R :=
  Matrix.of fun u v ↦ by
    classical exact if h : G.Adj u v then ((π ⟨s(u, v), G.mem_edgeSet.mpr h⟩ : ℤ) : R) else 0

/-- Unapplied definition of `signedAdjMatrix`. -/
theorem signedAdjMatrix_def (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    (π : EdgeSign G) :
    signedAdjMatrix R G π = Matrix.of fun u v ↦ by
      classical exact if h : G.Adj u v then ((π ⟨s(u, v), G.mem_edgeSet.mpr h⟩ : ℤ) : R) else 0 :=
  by rfl

/-- Entry formula for `signedAdjMatrix` when `G.Adj u v`. -/
@[simp]
theorem signedAdjMatrix_apply_of_adj (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    (π : EdgeSign G) {u v : V} (h : G.Adj u v) :
    signedAdjMatrix R G π u v = ((π ⟨s(u, v), G.mem_edgeSet.mpr h⟩ : ℤ) : R) := by
  classical simp [signedAdjMatrix_def, h]

/-- Entry formula for `signedAdjMatrix` when `¬ G.Adj u v`. -/
@[simp]
theorem signedAdjMatrix_apply_of_not_adj (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    (π : EdgeSign G) {u v : V} (h : ¬ G.Adj u v) :
    signedAdjMatrix R G π u v = 0 := by
  classical simp [signedAdjMatrix_def, h]

/-- Diagonal entries of `signedAdjMatrix` vanish. -/
theorem signedAdjMatrix_diag (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    (π : EdgeSign G) (v : V) :
    signedAdjMatrix R G π v v = 0 :=
  signedAdjMatrix_apply_of_not_adj R G π (G.loopless.irrefl v)

/-- The signed adjacency matrix is symmetric. -/
theorem isSymm_signedAdjMatrix (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    (π : EdgeSign G) : (signedAdjMatrix R G π).IsSymm := by
  ext u v
  by_cases h : G.Adj v u
  · rw [Matrix.transpose_apply, signedAdjMatrix_apply_of_adj R G π h,
      signedAdjMatrix_apply_of_adj R G π h.symm]
    have he : (⟨s(v, u), G.mem_edgeSet.mpr h⟩ : G.edgeSet) =
        ⟨s(u, v), G.mem_edgeSet.mpr h.symm⟩ := Subtype.ext Sym2.eq_swap
    rw [he]
  · have h' : ¬ G.Adj u v := fun huv ↦ h huv.symm
    rw [Matrix.transpose_apply, signedAdjMatrix_apply_of_not_adj R G π h,
      signedAdjMatrix_apply_of_not_adj R G π h']

/-- Over `ℝ`, the signed adjacency matrix is Hermitian. -/
theorem isHermitian_signedAdjMatrix_real {V : Type*} (G : SimpleGraph V) (π : EdgeSign G) :
    (signedAdjMatrix ℝ G π).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_signedAdjMatrix ℝ G π)

/-- For the all-positive signing `posSign G`, `signedAdjMatrix` equals `G.adjMatrix R`. -/
@[simp]
theorem signedAdjMatrix_posSign (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : signedAdjMatrix R G (posSign G) = G.adjMatrix R := by
  ext u v
  by_cases h : G.Adj u v <;> simp [h]

/-- Negating the edge signing negates the signed adjacency matrix. -/
@[simp]
theorem signedAdjMatrix_oppSign (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    (π : EdgeSign G) : signedAdjMatrix R G (oppSign π) = -signedAdjMatrix R G π := by
  ext u v
  by_cases h : G.Adj u v <;> simp [h]

/-- For the all-negative signing `negSign G`, `signedAdjMatrix` equals `-G.adjMatrix R`. -/
@[simp]
theorem signedAdjMatrix_negSign (R : Type*) [Ring R] {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : signedAdjMatrix R G (negSign G) = -G.adjMatrix R := by
  rw [← oppSign_posSign, signedAdjMatrix_oppSign, signedAdjMatrix_posSign]

/-- Ring homomorphisms commute with `signedAdjMatrix`. -/
theorem signedAdjMatrix_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {V : Type*}
    (G : SimpleGraph V) (π : EdgeSign G) :
    (signedAdjMatrix R G π).map f = signedAdjMatrix S G π := by
  ext u v
  by_cases h : G.Adj u v <;> simp [h]

/-- Vertex switching conjugates `signedAdjMatrix` by the `±1` diagonal matrix of `s`. -/
theorem signedAdjMatrix_switchSign (R : Type*) [Ring R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → ℤˣ) (π : EdgeSign G) :
    signedAdjMatrix R G (switchSign s π) =
      Matrix.diagonal (fun v ↦ ((s v : ℤ) : R)) * signedAdjMatrix R G π *
        Matrix.diagonal (fun v ↦ ((s v : ℤ) : R)) := by
  ext u v
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : G.Adj u v
  · rw [signedAdjMatrix_apply_of_adj R G (switchSign s π) h,
      signedAdjMatrix_apply_of_adj R G π h, switchSign_apply, vertPairSign_mk]
    push_cast
    rw [mul_assoc, (Int.cast_commute (s v : ℤ) _).eq]
  · simp [h]

/-- Eigenvalues of `A(G_π)` in non-increasing order. -/
noncomputable def signedAdjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : EdgeSign G) : Fin (Fintype.card V) → ℝ :=
  (isHermitian_signedAdjMatrix_real G π).eigenvalues₀

/-- Unapplied definition of `signedAdjEigenvalues`. -/
theorem signedAdjEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) :
    signedAdjEigenvalues G π = (isHermitian_signedAdjMatrix_real G π).eigenvalues₀ := by rfl

/-- `signedAdjEigenvalues G π` is antitone. -/
theorem signedAdjEigenvalues_antitone {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) : Antitone (signedAdjEigenvalues G π) :=
  (isHermitian_signedAdjMatrix_real G π).eigenvalues₀_antitone

/-- For `posSign G`, `signedAdjEigenvalues` coincides with `G.adjEigenvalues`. -/
theorem signedAdjEigenvalues_posSign {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : signedAdjEigenvalues G (posSign G) = G.adjEigenvalues := by
  rw [signedAdjEigenvalues_def, SimpleGraph.adjEigenvalues_def]
  congr 1
  exact signedAdjMatrix_posSign ℝ G

/-- Switching leaves `signedAdjEigenvalues` invariant. -/
theorem signedAdjEigenvalues_switchSign {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → ℤˣ) (π : EdgeSign G) :
    signedAdjEigenvalues G (switchSign s π) = signedAdjEigenvalues G π := by
  ext i
  have hmat := signedAdjMatrix_switchSign ℝ G s π
  have hs : ∀ v : V, ((s v : ℤ) : ℝ) = 1 ∨ ((s v : ℤ) : ℝ) = -1 := fun v ↦ by
    rcases Int.units_eq_one_or (s v) with h1 | h1 <;> simp [h1]
  have hcongr : (isHermitian_signedAdjMatrix_real G (switchSign s π)).eigenvalues₀ i =
      ((isHermitian_signedAdjMatrix_real G π).conj_diagonal
        (fun v ↦ ((s v : ℤ) : ℝ))).eigenvalues₀ i := by
    congr 1
  rw [signedAdjEigenvalues_def, signedAdjEigenvalues_def, hcongr,
    Matrix.IsHermitian.eigenvalues₀_conj_diagonal_sign _ hs]

/-- Negating the signing negates and reverses the ordered eigenvalues. -/
theorem signedAdjEigenvalues_oppSign {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) (i : Fin (Fintype.card V)) :
    signedAdjEigenvalues G (oppSign π) i = -signedAdjEigenvalues G π (Fin.rev i) := by
  have hcongr : (isHermitian_signedAdjMatrix_real G (oppSign π)).eigenvalues₀ i =
      (isHermitian_signedAdjMatrix_real G π).neg.eigenvalues₀ i := by
    congr 1
    exact signedAdjMatrix_oppSign ℝ G π
  rw [signedAdjEigenvalues_def, signedAdjEigenvalues_def, hcongr,
    Matrix.IsHermitian.eigenvalues₀_neg]

/-- The characteristic polynomial `φ_π(λ) = det(λI - A(G_π))` of a signed graph over `R`. -/
noncomputable def signedCharpoly (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : EdgeSign G) : R[X] :=
  (signedAdjMatrix R G π).charpoly

/-- Unapplied definition of `signedCharpoly`. -/
theorem signedCharpoly_def (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : EdgeSign G) :
    signedCharpoly R G π = (signedAdjMatrix R G π).charpoly := by rfl

/-- `signedCharpoly` is monic. -/
theorem monic_signedCharpoly (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : EdgeSign G) : (signedCharpoly R G π).Monic :=
  Matrix.charpoly_monic _

/-- The degree of `signedCharpoly` equals `Fintype.card V`. -/
theorem natDegree_signedCharpoly (R : Type*) [CommRing R] [Nontrivial R] {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (π : EdgeSign G) :
    (signedCharpoly R G π).natDegree = Fintype.card V :=
  Matrix.charpoly_natDegree_eq_dim _

/-- For `posSign G`, `signedCharpoly` equals `(G.adjMatrix R).charpoly`. -/
@[simp]
theorem signedCharpoly_posSign (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    signedCharpoly R G (posSign G) = (G.adjMatrix R).charpoly := by
  rw [signedCharpoly_def, signedAdjMatrix_posSign]

/-- Ring homomorphisms commute with `signedCharpoly`. -/
theorem signedCharpoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (π : EdgeSign G) :
    (signedCharpoly R G π).map f = signedCharpoly S G π := by
  rw [signedCharpoly_def, signedCharpoly_def, ← signedAdjMatrix_map f, Matrix.charpoly_map]

/-- Vertex switching preserves `signedCharpoly`. -/
theorem signedCharpoly_switchSign (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → ℤˣ) (π : EdgeSign G) :
    signedCharpoly R G (switchSign s π) = signedCharpoly R G π := by
  rw [signedCharpoly_def, signedCharpoly_def, signedAdjMatrix_switchSign]
  set D : Matrix V V R := Matrix.diagonal (fun v ↦ ((s v : ℤ) : R))
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hDD, Matrix.mul_one]

/-- Switching-equivalent signings have identical characteristic polynomials. -/
theorem signedCharpoly_isSwitchingEquiv (R : Type*) [CommRing R] {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {π₁ π₂ : EdgeSign G} (h : IsSwitchingEquiv G π₁ π₂) :
    signedCharpoly R G π₁ = signedCharpoly R G π₂ := by
  rcases h with ⟨s, rfl⟩
  exact (signedCharpoly_switchSign R G s π₁).symm

/-- Factorization of `signedCharpoly ℝ G π` into linear factors over `signedAdjEigenvalues`. -/
theorem signedCharpoly_real_eq_prod {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) :
    signedCharpoly ℝ G π =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (signedAdjEigenvalues G π i)) := by
  rw [signedCharpoly_def, signedAdjEigenvalues_def]
  have hH := isHermitian_signedAdjMatrix_real G π
  rw [hH.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun i ↦ by
    simp [Matrix.IsHermitian.eigenvalues]

/-- The multiset of real roots of `signedCharpoly ℝ G π` is the image of `signedAdjEigenvalues`. -/
theorem roots_signedCharpoly_real {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) :
    (signedCharpoly ℝ G π).roots =
      Multiset.map (signedAdjEigenvalues G π) Finset.univ.val := by
  rw [signedCharpoly_real_eq_prod, Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _

/-- Evaluating `signedCharpoly` of `oppSign π` at `x` gives `(-1)^|V| * φ_π(-x)`. -/
theorem signedCharpoly_oppSign_eval {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) (x : ℝ) :
    (signedCharpoly ℝ G (oppSign π)).eval x =
      (-1 : ℝ) ^ Fintype.card V * (signedCharpoly ℝ G π).eval (-x) := by
  rw [signedCharpoly_real_eq_prod, signedCharpoly_real_eq_prod,
    Polynomial.eval_prod, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    signedAdjEigenvalues_oppSign]
  have hrev : ∏ i : Fin (Fintype.card V), (x - -signedAdjEigenvalues G π (Fin.rev i)) =
      ∏ i : Fin (Fintype.card V), (x + signedAdjEigenvalues G π i) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    simp [sub_neg_eq_add]
  rw [hrev]
  calc
    ∏ i : Fin (Fintype.card V), (x + signedAdjEigenvalues G π i)
        = ∏ i : Fin (Fintype.card V), ((-1 : ℝ) * (-x - signedAdjEigenvalues G π i)) := by
            refine Finset.prod_congr rfl fun i _ ↦ by ring
    _ = (∏ _i : Fin (Fintype.card V), (-1 : ℝ)) *
          ∏ i : Fin (Fintype.card V), (-x - signedAdjEigenvalues G π i) := Finset.prod_mul_distrib
    _ = (-1 : ℝ) ^ Fintype.card V *
          ∏ i : Fin (Fintype.card V), (-x - signedAdjEigenvalues G π i) := by simp

/-- The `d`-th spectral moment `S_d(G_π) = tr(A(G_π)^d)` over `ℂ`. -/
noncomputable def signedSpectralMoment {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) (d : ℕ) : ℂ :=
  ((signedAdjMatrix ℂ G π) ^ d).trace

/-- Unapplied definition of `signedSpectralMoment`. -/
theorem signedSpectralMoment_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) (d : ℕ) :
    signedSpectralMoment G π d = ((signedAdjMatrix ℂ G π) ^ d).trace := by rfl

/-- For `posSign G`, `signedSpectralMoment` is `tr((G.adjMatrix ℂ)^d)`. -/
@[simp]
theorem signedSpectralMoment_posSign {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    signedSpectralMoment G (posSign G) d = ((G.adjMatrix ℂ) ^ d).trace := by
  rw [signedSpectralMoment_def, signedAdjMatrix_posSign]

/-- Vertex switching preserves `signedSpectralMoment`. -/
theorem signedSpectralMoment_switchSign {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : V → ℤˣ) (π : EdgeSign G) (d : ℕ) :
    signedSpectralMoment G (switchSign s π) d = signedSpectralMoment G π d := by
  rw [signedSpectralMoment_def, signedSpectralMoment_def, signedAdjMatrix_switchSign]
  set D : Matrix V V ℂ := Matrix.diagonal (fun v ↦ ((s v : ℤ) : ℂ))
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  have hpow : ∀ n : ℕ, (D * signedAdjMatrix ℂ G π * D) ^ n =
      D * (signedAdjMatrix ℂ G π) ^ n * D := by
    intro n
    induction n with
    | zero => simp [hDD]
    | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        calc
          D * signedAdjMatrix ℂ G π ^ n * D * (D * signedAdjMatrix ℂ G π * D)
              = D * signedAdjMatrix ℂ G π ^ n * (D * D) * signedAdjMatrix ℂ G π * D := by
                  simp only [Matrix.mul_assoc]
          _ = D * (signedAdjMatrix ℂ G π ^ n * signedAdjMatrix ℂ G π) * D := by
                  rw [hDD, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
  rw [hpow, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hDD, Matrix.mul_one]

/-- Negating the signing multiplies `signedSpectralMoment` by `(-1)^d`. -/
theorem signedSpectralMoment_oppSign {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : EdgeSign G) (d : ℕ) :
    signedSpectralMoment G (oppSign π) d = (-1 : ℂ) ^ d * signedSpectralMoment G π d := by
  rw [signedSpectralMoment_def, signedSpectralMoment_def, signedAdjMatrix_oppSign]
  have hneg : (-signedAdjMatrix ℂ G π) ^ d = ((-1 : ℂ) ^ d) • (signedAdjMatrix ℂ G π) ^ d := by
    rw [← neg_one_smul ℂ, smul_pow]
  rw [hneg, Matrix.trace_smul, smul_eq_mul]

/-- The `d`-th spectral moment equals the sum of `d`-th powers of `signedAdjEigenvalues`. -/
theorem signedSpectralMoment_eq_sum_eigenvalues_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : EdgeSign G) (d : ℕ) :
    signedSpectralMoment G π d =
      ∑ i : Fin (Fintype.card V), ((signedAdjEigenvalues G π i : ℂ)) ^ d := by
  have hH := isHermitian_signedAdjMatrix_real G π
  set U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  set lam : V → ℝ := hH.eigenvalues
  have hspec : signedAdjMatrix ℝ G π =
      U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hpow : ∀ n : ℕ, (signedAdjMatrix ℝ G π) ^ n =
      U * Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ (lam i) ^ n) * star U := by
    intro n
    induction n with
    | zero =>
        simp only [pow_zero, Function.comp_def, RCLike.ofReal_one, Matrix.diagonal_one,
          Matrix.mul_one]
        exact (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop).symm
    | succ n ih =>
        rw [pow_succ, ih, hspec]
        calc
          U * Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ lam i ^ n) * star U *
              (U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U)
              = U * Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ lam i ^ n) *
                  (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
                    simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ lam i ^ n) *
                  Matrix.diagonal (RCLike.ofReal ∘ lam)) * star U := by
                    rw [hUU, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (RCLike.ofReal ∘ fun i ↦ lam i ^ (n + 1)) *
                  star U := by
                    rw [Matrix.diagonal_mul_diagonal]
                    have hdiag : (fun i ↦ (RCLike.ofReal (K := ℝ) ∘ fun j ↦ lam j ^ n) i *
                        (RCLike.ofReal (K := ℝ) ∘ lam) i) =
                        (RCLike.ofReal (K := ℝ) ∘ fun j ↦ lam j ^ (n + 1)) := by
                      ext i
                      simp [pow_succ]
                    rw [hdiag]
  have htrR : ((signedAdjMatrix ℝ G π) ^ d).trace =
      ∑ i : Fin (Fintype.card V), (signedAdjEigenvalues G π i) ^ d := by
    rw [hpow d, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one,
      Matrix.trace_diagonal]
    simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, lam, signedAdjEigenvalues_def,
      Matrix.IsHermitian.eigenvalues]
    exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl
  have hmap : RingHom.mapMatrix Complex.ofRealHom ((signedAdjMatrix ℝ G π) ^ d) =
      (signedAdjMatrix ℂ G π) ^ d := by
    rw [map_pow]
    congr 1
    exact signedAdjMatrix_map Complex.ofRealHom G π
  rw [signedSpectralMoment_def, ← hmap]
  change (∑ v : V, Complex.ofReal (((signedAdjMatrix ℝ G π) ^ d) v v)) = _
  rw [← Complex.ofReal_sum]
  change Complex.ofReal ((signedAdjMatrix ℝ G π) ^ d).trace = _
  rw [htrR]
  simp

/-- The real spectral radius `ρ(G_π)` of a signed graph. -/
noncomputable def signedSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : EdgeSign G) : ℝ :=
  (signedAdjMatrix ℝ G π).realSpectralRadius

/-- Unapplied definition of `signedSpectralRadius`. -/
theorem signedSpectralRadius_def {V : Type*} [Fintype V] (G : SimpleGraph V) (π : EdgeSign G) :
    signedSpectralRadius G π = (signedAdjMatrix ℝ G π).realSpectralRadius := by rfl

/-- `signedSpectralRadius` is nonnegative. -/
theorem signedSpectralRadius_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : EdgeSign G) : 0 ≤ signedSpectralRadius G π :=
  Matrix.realSpectralRadius_nonneg _

/-- For `posSign G`, `signedSpectralRadius` equals `G.adjSpectralRadius`. -/
@[simp]
theorem signedSpectralRadius_posSign {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : signedSpectralRadius G (posSign G) = G.adjSpectralRadius := by
  rw [signedSpectralRadius_def, SimpleGraph.adjSpectralRadius_def, signedAdjMatrix_posSign]

/-- Every signed eigenvalue has absolute value at most `signedSpectralRadius`. -/
theorem abs_signedAdjEigenvalues_le_signedSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : EdgeSign G) (i : Fin (Fintype.card V)) :
    |signedAdjEigenvalues G π i| ≤ signedSpectralRadius G π := by
  have hsym := isSymm_signedAdjMatrix ℝ G π
  have h := hsym.abs_eigenvalue_le_realSpectralRadius
    ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)
  simpa [signedSpectralRadius_def, signedAdjEigenvalues_def, Matrix.IsHermitian.eigenvalues] using h

/-- For a nonempty graph, `ρ(G_π) = max(λ_max(G_π), λ_max(G_{-π}))`. -/
theorem signedSpectralRadius_eq_max_maxEigenvalue_opp {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (π : EdgeSign G) :
    signedSpectralRadius G π =
      max (isSymm_signedAdjMatrix ℝ G π).maxEigenvalue
        (isSymm_signedAdjMatrix ℝ G (oppSign π)).maxEigenvalue := by
  classical
  have hsym := isSymm_signedAdjMatrix ℝ G π
  have hopp := isSymm_signedAdjMatrix ℝ G (oppSign π)
  have hle : signedSpectralRadius G π ≤ max hsym.maxEigenvalue hopp.maxEigenvalue := by
    rw [signedSpectralRadius_def, hsym.realSpectralRadius_eq_max_abs_eigenvalues]
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    set i : Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm v
    have hev : (Matrix.isHermitian_iff_isSymm.mpr hsym).eigenvalues v =
        signedAdjEigenvalues G π i := by
      simp [signedAdjEigenvalues_def, Matrix.IsHermitian.eigenvalues, i]
    rw [hev, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : signedAdjEigenvalues G (oppSign π) (Fin.rev i) ≤
          signedAdjEigenvalues G (oppSign π) ⟨0, Fintype.card_pos⟩ :=
        signedAdjEigenvalues_antitone G (oppSign π) (Fin.zero_le _)
      rw [signedAdjEigenvalues_oppSign, Fin.rev_rev] at h1
      have h2 : signedAdjEigenvalues G (oppSign π) ⟨0, Fintype.card_pos⟩ = hopp.maxEigenvalue := by
        rw [hopp.maxEigenvalue_eq_eigenvalues₀_zero]
        rfl
      linarith [le_max_right hsym.maxEigenvalue hopp.maxEigenvalue]
    · have h1 : signedAdjEigenvalues G π i ≤ signedAdjEigenvalues G π ⟨0, Fintype.card_pos⟩ :=
        signedAdjEigenvalues_antitone G π (Fin.zero_le _)
      have h2 : signedAdjEigenvalues G π ⟨0, Fintype.card_pos⟩ = hsym.maxEigenvalue := by
        rw [hsym.maxEigenvalue_eq_eigenvalues₀_zero]
        rfl
      linarith [le_max_left hsym.maxEigenvalue hopp.maxEigenvalue]
  have hge : max hsym.maxEigenvalue hopp.maxEigenvalue ≤ signedSpectralRadius G π := by
    refine max_le (hsym.maxEigenvalue_le_realSpectralRadius) ?_
    rw [hopp.maxEigenvalue_eq_eigenvalues₀_zero]
    have h1 : (Matrix.isHermitian_iff_isSymm.mpr hopp).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        -signedAdjEigenvalues G π (Fin.rev ⟨0, Fintype.card_pos⟩) := by
      simpa [signedAdjEigenvalues_def] using
        signedAdjEigenvalues_oppSign G π ⟨0, Fintype.card_pos⟩
    rw [h1]
    exact (neg_le_abs _).trans (abs_signedAdjEigenvalues_le_signedSpectralRadius G π _)
  exact le_antisymm hle hge

/-- Negating the signing preserves `signedSpectralRadius`. -/
@[simp]
theorem signedSpectralRadius_oppSign {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : EdgeSign G) : signedSpectralRadius G (oppSign π) = signedSpectralRadius G π := by
  by_cases hV : Nonempty V
  · rw [signedSpectralRadius_eq_max_maxEigenvalue_opp,
      signedSpectralRadius_eq_max_maxEigenvalue_opp, oppSign_oppSign, max_comm]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [signedSpectralRadius_def, signedSpectralRadius_def,
      Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty]

/-- Vertex switching preserves `signedSpectralRadius`. -/
theorem signedSpectralRadius_switchSign {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : V → ℤˣ) (π : EdgeSign G) :
    signedSpectralRadius G (switchSign s π) = signedSpectralRadius G π := by
  by_cases hV : Nonempty V
  · classical
    have h1 :=
      (isSymm_signedAdjMatrix ℝ G (switchSign s π)).realSpectralRadius_eq_max_abs_eigenvalues
    have h2 := (isSymm_signedAdjMatrix ℝ G π).realSpectralRadius_eq_max_abs_eigenvalues
    rw [signedSpectralRadius_def, signedSpectralRadius_def, h1, h2]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun v _ ↦ ?_
    have hev := congrFun (signedAdjEigenvalues_switchSign G s π)
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm v)
    change |(isHermitian_signedAdjMatrix_real G (switchSign s π)).eigenvalues v| =
      |(isHermitian_signedAdjMatrix_real G π).eigenvalues v|
    simpa [signedAdjEigenvalues_def, Matrix.IsHermitian.eigenvalues] using congrArg abs hev
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [signedSpectralRadius_def, signedSpectralRadius_def,
      Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty]

/-! ### 3. Squared Nonzero Eigenvalues of Signed Subgraphs (`Σ` and `M`) -/

/-- The finite set `Σ` of squares of nonzero eigenvalues of all signed subgraphs of `G`. -/
noncomputable def signedSubgraphSqEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset ℝ := by
  classical
  exact Finset.univ.biUnion fun H : G.Subgraph ↦
    Finset.univ.biUnion fun π : EdgeSign H.coe ↦
      (Finset.univ.filter fun i : Fin (Fintype.card H.verts) ↦
        signedAdjEigenvalues H.coe π i ≠ 0).image fun i ↦ (signedAdjEigenvalues H.coe π i) ^ 2

/-- Membership characterization for `signedSubgraphSqEigenvalues`. -/
theorem mem_signedSubgraphSqEigenvalues_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : ℝ) :
    s ∈ signedSubgraphSqEigenvalues G ↔
      ∃ (H : G.Subgraph) (_ : Fintype H.verts) (π : EdgeSign H.coe)
        (i : Fin (Fintype.card H.verts)),
        signedAdjEigenvalues H.coe π i ≠ 0 ∧ (signedAdjEigenvalues H.coe π i) ^ 2 = s := by
  classical
  constructor
  · intro hs
    rw [signedSubgraphSqEigenvalues] at hs
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter] at hs
    rcases hs with ⟨H, π, i, hne, rfl⟩
    exact ⟨H, Subtype.fintype (Membership.mem H.verts), π, i, hne, rfl⟩
  · rintro ⟨H, instH, π, i, hne, rfl⟩
    rw [signedSubgraphSqEigenvalues]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    have heq : instH = Subtype.fintype (Membership.mem H.verts) := Subsingleton.elim _ _
    subst heq
    exact ⟨H, π, i, hne, rfl⟩

/-- Every element of `signedSubgraphSqEigenvalues G` is strictly positive. -/
theorem pos_of_mem_signedSubgraphSqEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℝ} (hs : s ∈ signedSubgraphSqEigenvalues G) : 0 < s := by
  rcases (mem_signedSubgraphSqEigenvalues_iff G s).mp hs with ⟨H, _, π, i, hne, rfl⟩
  exact sq_pos_of_ne_zero hne

/-- `0` is not a member of `signedSubgraphSqEigenvalues G`. -/
theorem zero_notMem_signedSubgraphSqEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (0 : ℝ) ∉ signedSubgraphSqEigenvalues G := fun h0 ↦
  (lt_irrefl (0 : ℝ)) (pos_of_mem_signedSubgraphSqEigenvalues h0)

/-- Index type `Fin ς` enumerating `signedSubgraphSqEigenvalues G` in increasing order. -/
abbrev EigSqIdx {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Type :=
  Fin #(signedSubgraphSqEigenvalues G)

/-- The `i`-th distinct squared nonzero signed-subgraph eigenvalue `σ_i^2`. -/
noncomputable def eigSqVal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    EigSqIdx G → ℝ :=
  (signedSubgraphSqEigenvalues G).orderEmbOfFin rfl

/-- Unapplied definition of `eigSqVal`. -/
theorem eigSqVal_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    eigSqVal G = (signedSubgraphSqEigenvalues G).orderEmbOfFin rfl := by rfl

/-- Each `eigSqVal G i` belongs to `signedSubgraphSqEigenvalues G`. -/
theorem eigSqVal_mem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (i : EigSqIdx G) :
    eigSqVal G i ∈ signedSubgraphSqEigenvalues G :=
  Finset.orderEmbOfFin_mem _ rfl i

/-- Each `eigSqVal G i` is strictly positive. -/
theorem eigSqVal_pos {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (i : EigSqIdx G) :
    0 < eigSqVal G i :=
  pos_of_mem_signedSubgraphSqEigenvalues (eigSqVal_mem G i)

/-- Each `eigSqVal G i` is nonzero. -/
theorem eigSqVal_ne_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i : EigSqIdx G) : eigSqVal G i ≠ 0 :=
  (eigSqVal_pos G i).ne'

/-- `eigSqVal G` is injective. -/
theorem eigSqVal_injective {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Function.Injective (eigSqVal G) :=
  ((signedSubgraphSqEigenvalues G).orderEmbOfFin rfl).injective

/-- The `ς × ς` squared-eigenvalue Vandermonde-type matrix `M` with `(r, j) = (σ_j^2)^(r+1)`. -/
noncomputable def eigSqMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix (EigSqIdx G) (EigSqIdx G) ℝ :=
  Matrix.of fun r j ↦ (eigSqVal G j) ^ ((r : ℕ) + 1)

/-- Unapplied definition of `eigSqMatrix`. -/
theorem eigSqMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    eigSqMatrix G = Matrix.of (fun (r j : EigSqIdx G) ↦ (eigSqVal G j) ^ ((r : ℕ) + 1)) := by rfl

/-- Entry evaluation of `eigSqMatrix`. -/
@[simp]
theorem eigSqMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r j : EigSqIdx G) :
    eigSqMatrix G r j = (eigSqVal G j) ^ ((r : ℕ) + 1) := by rfl

/-- `eigSqMatrix G` factors as `(vandermonde (eigSqVal G))ᵀ * diagonal (eigSqVal G)`. -/
theorem eigSqMatrix_eq_vandermonde_transpose_mul_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    eigSqMatrix G =
      (Matrix.vandermonde (eigSqVal G))ᵀ * Matrix.diagonal (eigSqVal G) := by
  ext r j
  rw [eigSqMatrix_apply, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
    pow_succ]

/-- The determinant of `eigSqMatrix G` is nonzero. -/
theorem det_eigSqMatrix_ne_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (eigSqMatrix G).det ≠ 0 := by
  rw [eigSqMatrix_eq_vandermonde_transpose_mul_diagonal, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ eigSqVal_ne_zero G j)
  rw [Matrix.det_vandermonde_ne_zero_iff]
  exact eigSqVal_injective G

/-- The determinant of `eigSqMatrix G` is a unit in `ℝ`. -/
theorem isUnit_det_eigSqMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsUnit (eigSqMatrix G).det :=
  (det_eigSqMatrix_ne_zero G).isUnit

end Papers.arxiv_2302_10496
