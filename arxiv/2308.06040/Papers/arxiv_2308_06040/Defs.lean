module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianKernel
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic

import PaperLib.Analysis.Matrix.AscendingWeyl
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Core Definitions for Algebraic Connectivity of Kronecker Products of Line Graphs

This module defines the graph families, generalized signless Laplacian spectral quantities,
block-structure trees, and graph classes studied in `arXiv:2308.06040` by Shivani Chauhan and
A. Satyanarayana Reddy.

## Main declarations

- **Graph families**: `doubleStarPathGraph` ($T(k,s,t)$), `extendedWindmillGraph` ($W'(\eta,\mu)$),
  and `diameterFourTree` ($T(n,k;x_1,\dots,x_k)$) (using canonical `SimpleGraph.doubleStar`,
  `SimpleGraph.generalizedCompleteGraph`, and `SimpleGraph.squareBookGraph` from `PaperLib`).
- **Generalized signless Laplacian and products**: `genSignlessLapMatrix` ($Q_r(G)$),
  `minGenSignlessLapEigenvalue` ($q_{\min}^r(G)$), `IsLaplacianIntegral` (via
  `Matrix.HasIntegralSpectrum`), `betaProd` ($\beta_m(G) = L(G) \times K_m$), and `classS`
  ($\mathfrak{S}_m$).
- **Restricted graphs and de Lima family**: `IsRestrictedGraph`, `BlockStructureVertex`,
  `blockStructureGraph`, and `InDeLimaFamily` ($P(\delta)$ with sharp $k$-sum bound
  $2k \le 2r - \delta - 1$).

## Source correspondence

Corresponds to `main.tex` (Sections 1--3):
- `main.tex:108-120`: `genSignlessLapMatrix`, `minGenSignlessLapEigenvalue`, `betaProd`, `classS`.
- `main.tex:282`: `doubleStarPathGraph`.
- `main.tex:492-496`: `IsLaplacianIntegral`.
- `main.tex:543-550`: `IsRestrictedGraph`, `blockStructureGraph`, `InDeLimaFamily`.
- `main.tex:570-572`: `extendedWindmillGraph`, `diameterFourTree` (alongside upstream
  `SimpleGraph.generalizedCompleteGraph` for $W(\eta,\mu)$ and `SimpleGraph.squareBookGraph` for
  $\mathbb{B}_k$).

## Formalization notes

In Definition 8 (`main.tex:548`), the definition of $P(\delta)$ specifies the $k$-sum bound
$0 \le k \le r - 2$. We formalize the sharp repaired condition $2k \le 2r - \delta - 1$ (with
$k \le r$) in `InDeLimaFamily`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph
open scoped Matrix

/-! ### 1. Generalized Signless Laplacian, Line-Graph Kronecker Products, and Integrality -/

section SignlessAndBeta

variable {V : Type*}

/-- The generalized signless Laplacian matrix `Q_r(G) = A(G) + r • D(G)` of a finite simple graph
`G` with weight `r : ℕ` over a semiring `R`. For `r = 1`, this equals `G.signlessLapMatrix R`. -/
def genSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (R : Type*) [Semiring R] : Matrix V V R :=
  G.adjMatrix R + (r : R) • G.degMatrix R

/-- Definitional unfolding of `genSignlessLapMatrix`. -/
theorem genSignlessLapMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (R : Type*) [Semiring R] :
    genSignlessLapMatrix G r R = G.adjMatrix R + (r : R) • G.degMatrix R :=
  rfl

@[simp]
theorem genSignlessLapMatrix_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    genSignlessLapMatrix G 1 R = G.signlessLapMatrix R := by
  rw [genSignlessLapMatrix_def, signlessLapMatrix_def]
  simp [add_comm]

theorem genSignlessLapMatrix_eq_signlessLapMatrix_add [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (R : Type*) [Semiring R] :
    genSignlessLapMatrix G r R =
      G.signlessLapMatrix R + ((r - 1 : ℕ) : R) • G.degMatrix R := by
  have hcast : (r : R) = 1 + ((r - 1 : ℕ) : R) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hr]
  rw [genSignlessLapMatrix_def, hcast, add_smul, one_smul, signlessLapMatrix_def]
  abel

theorem isSymm_genSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (R : Type*) [CommSemiring R] :
    (genSignlessLapMatrix G r R).IsSymm := by
  rw [genSignlessLapMatrix_def]
  exact G.isSymm_adjMatrix.add ((G.isSymm_degMatrix R).smul (r : R))

theorem isHermitian_genSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (R : Type*) [CommSemiring R] [StarRing R]
    [TrivialStar R] :
    (genSignlessLapMatrix G r R).IsHermitian := by
  simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
    (isSymm_genSignlessLapMatrix G r R).eq]

theorem genSignlessLapMatrix_mulVec_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) {R : Type*} [CommSemiring R] (x : V → R) (v : V) :
    (genSignlessLapMatrix G r R *ᵥ x) v =
      (∑ u ∈ G.neighborFinset v, x u) + (r : R) * (G.degree v : R) * x v := by
  rw [genSignlessLapMatrix_def, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    adjMatrix_mulVec_apply, degMatrix_mulVec_apply, smul_eq_mul, mul_assoc]

theorem dotProduct_genSignlessLapMatrix_mulVec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (x : V → ℝ) :
    x ⬝ᵥ (genSignlessLapMatrix G r ℝ *ᵥ x) =
      x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) +
        ((r - 1 : ℕ) : ℝ) * ∑ v : V, (G.degree v : ℝ) * x v * x v := by
  rw [genSignlessLapMatrix_eq_signlessLapMatrix_add G hr ℝ, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_mulVec_degMatrix, smul_eq_mul]

theorem posSemidef_genSignlessLapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    (genSignlessLapMatrix G r ℝ).PosSemidef := by
  rw [genSignlessLapMatrix_eq_signlessLapMatrix_add G hr ℝ]
  refine G.posSemidef_signlessLapMatrix.add ?_
  have hdeg : (((r - 1 : ℕ) : ℝ) • G.degMatrix ℝ) =
      Matrix.diagonal (fun v : V ↦ ((r - 1 : ℕ) : ℝ) * (G.degree v : ℝ)) := by
    ext u v
    by_cases huv : u = v <;> simp [degMatrix, huv]
  rw [hdeg, Matrix.posSemidef_diagonal_iff]
  intro v
  positivity

/-- The smallest eigenvalue `q_min^r(G)` of `Q_r(G) = A(G) + r • D(G)` on a finite graph `G`
(evaluating to `0` when `V` is empty). -/
noncomputable def minGenSignlessLapEigenvalue [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  if h : 0 < Fintype.card V then
    (isHermitian_genSignlessLapMatrix G r ℝ).eigenvaluesInc ⟨0, h⟩
  else 0

theorem minGenSignlessLapEigenvalue_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    minGenSignlessLapEigenvalue G r =
      if h : 0 < Fintype.card V then
        (isHermitian_genSignlessLapMatrix G r ℝ).eigenvaluesInc ⟨0, h⟩
      else 0 := by
  unfold minGenSignlessLapEigenvalue
  congr!

@[simp]
theorem minGenSignlessLapEigenvalue_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (r : ℕ) : minGenSignlessLapEigenvalue G r = 0 := by
  classical
  rw [minGenSignlessLapEigenvalue_def]
  simp [Fintype.card_eq_zero]

@[simp]
theorem minGenSignlessLapEigenvalue_one [Fintype V] (G : SimpleGraph V) :
    minGenSignlessLapEigenvalue G 1 = G.minSignlessLapEigenvalue := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [minGenSignlessLapEigenvalue_def, minSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    have hcongr := IsHermitian.eigenvaluesInc_congr (genSignlessLapMatrix_one G ℝ)
      (isHermitian_genSignlessLapMatrix G 1 ℝ) (G.isHermitian_signlessLapMatrix ℝ)
    have h0 := congrFun hcongr ⟨0, Fintype.card_pos⟩
    rw [h0, IsHermitian.eigenvaluesInc_def]
    rfl

theorem minGenSignlessLapEigenvalue_nonneg [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) : 0 ≤ minGenSignlessLapEigenvalue G r := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [minGenSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    exact (posSemidef_genSignlessLapMatrix G hr).eigenvaluesInc_nonneg _

theorem minGenSignlessLapEigenvalue_le_of_eigenvector [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {μ : ℝ} {x : V → ℝ} (hx : x ≠ 0)
    (heig : genSignlessLapMatrix G r ℝ *ᵥ x = μ • x) :
    minGenSignlessLapEigenvalue G r ≤ μ := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx (funext fun v ↦ isEmptyElim v)
  rw [minGenSignlessLapEigenvalue_def]
  simp only [Fintype.card_pos, ↓reduceDIte]
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx
  have hdot_pos : 0 < x ⬝ᵥ x := by
    change 0 < ∑ v : V, x v * x v
    exact Finset.sum_pos' (fun v _ ↦ mul_self_nonneg (x v))
      ⟨v₀, Finset.mem_univ _, mul_self_pos.mpr hv₀⟩
  have hray : rayleighQuotient (genSignlessLapMatrix G r ℝ) x = μ := by
    rw [rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ hdot_pos.ne']
  rw [← hray]
  exact (isHermitian_genSignlessLapMatrix G r ℝ).eigenvaluesInc_zero_le_rayleighQuotient hx

theorem minGenSignlessLapEigenvalue_mul_dotProduct_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (x : V → ℝ) :
    minGenSignlessLapEigenvalue G r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (genSignlessLapMatrix G r ℝ *ᵥ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hne : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hx (funext fun v ↦ isEmptyElim v)
    rw [minGenSignlessLapEigenvalue_def]
    simp only [Fintype.card_pos, ↓reduceDIte]
    exact (Matrix.le_rayleighQuotient_iff hx).mp
      ((isHermitian_genSignlessLapMatrix G r ℝ).eigenvaluesInc_zero_le_rayleighQuotient hx)

theorem le_minGenSignlessLapEigenvalue_of_dotProduct_mulVec [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {c : ℝ}
    (hc : ∀ x : V → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (genSignlessLapMatrix G r ℝ *ᵥ x)) :
    c ≤ minGenSignlessLapEigenvalue G r := by
  rw [minGenSignlessLapEigenvalue_def]
  simp only [Fintype.card_pos, ↓reduceDIte]
  have hHerm := isHermitian_genSignlessLapMatrix G r ℝ
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hHerm.eigenvectorBasis
  let v0 : V → ℝ := (b (e i0.rev) : EuclideanSpace ℝ V).ofLp
  have hv0_norm : v0 ⬝ᵥ v0 = 1 := by
    have hn : ‖b (e i0.rev)‖ = 1 := b.orthonormal.1 (e i0.rev)
    have hsq : ‖b (e i0.rev)‖ ^ 2 = v0 ⬝ᵥ v0 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [v0, Real.norm_eq_abs, sq]
    nlinarith
  have hv0_eig : genSignlessLapMatrix G r ℝ *ᵥ v0 = hHerm.eigenvaluesInc i0 • v0 := by
    rw [IsHermitian.eigenvaluesInc_def, ← hHerm.eigenvalues_apply_equivOfCardEq i0.rev]
    exact hHerm.mulVec_eigenvectorBasis (e i0.rev)
  have h := hc v0
  rw [hv0_eig, dotProduct_smul, smul_eq_mul, hv0_norm, mul_one] at h
  simpa [i0] using h

/-- A finite simple graph `G` is *Laplacian integral* if its real Laplacian matrix
`G.lapMatrix ℝ` has integral spectrum (`Matrix.HasIntegralSpectrum`). -/
def IsLaplacianIntegral [Fintype V] (G : SimpleGraph V) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  (G.lapMatrix ℝ).HasIntegralSpectrum

theorem isLaplacianIntegral_def [Fintype V] [instEq : DecidableEq V] (G : SimpleGraph V)
    [instAdj : DecidableRel G.Adj] :
    IsLaplacianIntegral G ↔ (G.lapMatrix ℝ).HasIntegralSpectrum := by
  unfold IsLaplacianIntegral
  dsimp only
  rw [Subsingleton.elim (Classical.decEq V) instEq,
    Subsingleton.elim (Classical.decRel G.Adj) instAdj]

theorem isLaplacianIntegral_iff_forall_eigenvalues [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLaplacianIntegral G ↔
      ∀ i : V, ∃ k : ℤ, (G.isHermitian_lapMatrix ℝ).eigenvalues i = k := by
  rw [isLaplacianIntegral_def,
    (G.isHermitian_lapMatrix ℝ).hasIntegralSpectrum_iff_hasIntegralEigenvalues,
    Matrix.IsHermitian.hasIntegralEigenvalues_iff]

/-- The Kronecker product `β_m(G) = L(G) × K_m` of the line graph of `G` with the complete graph
`K_m` on `Fin m`. -/
def betaProd (m : ℕ) (G : SimpleGraph V) : SimpleGraph (G.edgeSet × Fin m) :=
  G.lineGraph.tensorProd (⊤ : SimpleGraph (Fin m))

theorem betaProd_def (m : ℕ) (G : SimpleGraph V) :
    betaProd m G = G.lineGraph.tensorProd (⊤ : SimpleGraph (Fin m)) :=
  rfl

@[simp]
theorem betaProd_adj (m : ℕ) (G : SimpleGraph V) {x y : G.edgeSet × Fin m} :
    (betaProd m G).Adj x y ↔ G.lineGraph.Adj x.1 y.1 ∧ x.2 ≠ y.2 := by
  simp [betaProd, SimpleGraph.tensorProd_adj]

/-- The class `𝔖_m` of finite trees `G` satisfying `0 < a(β_m(G)) ≤ m - 1`. -/
def classS (m : ℕ) [Fintype V] (G : SimpleGraph V) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  G.IsTree ∧ 0 < (betaProd m G).algebraicConnectivity ∧
    (betaProd m G).algebraicConnectivity ≤ (m : ℝ) - 1

theorem classS_def (m : ℕ) [Fintype V] (G : SimpleGraph V) [instE : Fintype G.edgeSet] :
    classS m G ↔ G.IsTree ∧ 0 < (betaProd m G).algebraicConnectivity ∧
      (betaProd m G).algebraicConnectivity ≤ (m : ℝ) - 1 := by
  unfold classS
  have h : (let _ := Classical.decEq V; let _ := Classical.decRel G.Adj;
      (inferInstance : Fintype G.edgeSet)) = instE := Subsingleton.elim _ _
  congr!

end SignlessAndBeta

/-! ### 2. Explicit Graph Families -/

section GraphFamilies

/-- The tree `T(k, s, t)` on `k + 1 + s + t` vertices formed from a path of length `k`
(`Fin (k + 1)`) by attaching `s` pendant vertices to endpoint `0` and `t` pendant vertices to
endpoint `Fin.last k`. -/
def doubleStarPathGraph (k s t : ℕ) : SimpleGraph (Fin (k + 1) ⊕ Fin s ⊕ Fin t) where
  Adj u v := match u, v with
    | .inl i, .inl j => (pathGraph (k + 1)).Adj i j
    | .inl i, .inr (.inl _) => i = 0
    | .inr (.inl _), .inl j => j = 0
    | .inl i, .inr (.inr _) => i = Fin.last k
    | .inr (.inr _), .inl j => j = Fin.last k
    | _, _ => False
  symm := ⟨by
    rintro (i | a | b) (j | c | d) h <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    rintro (i | a | b) h <;> simp_all [SimpleGraph.irrefl]⟩

@[simp]
theorem doubleStarPathGraph_adj_inl_inl {k s t : ℕ} {i j : Fin (k + 1)} :
    (doubleStarPathGraph k s t).Adj (.inl i) (.inl j) ↔ (pathGraph (k + 1)).Adj i j :=
  Iff.rfl

@[simp]
theorem doubleStarPathGraph_adj_inl_inr_inl {k s t : ℕ} {i : Fin (k + 1)} {a : Fin s} :
    (doubleStarPathGraph k s t).Adj (.inl i) (.inr (.inl a)) ↔ i = 0 :=
  Iff.rfl

@[simp]
theorem doubleStarPathGraph_adj_inr_inl_inl {k s t : ℕ} {a : Fin s} {j : Fin (k + 1)} :
    (doubleStarPathGraph k s t).Adj (.inr (.inl a)) (.inl j) ↔ j = 0 :=
  Iff.rfl

@[simp]
theorem doubleStarPathGraph_adj_inl_inr_inr {k s t : ℕ} {i : Fin (k + 1)} {b : Fin t} :
    (doubleStarPathGraph k s t).Adj (.inl i) (.inr (.inr b)) ↔ i = Fin.last k :=
  Iff.rfl

@[simp]
theorem doubleStarPathGraph_adj_inr_inr_inl {k s t : ℕ} {b : Fin t} {j : Fin (k + 1)} :
    (doubleStarPathGraph k s t).Adj (.inr (.inr b)) (.inl j) ↔ j = Fin.last k :=
  Iff.rfl

@[simp]
theorem doubleStarPathGraph_adj_inr_inr {k s t : ℕ} {x y : Fin s ⊕ Fin t} :
    ¬ (doubleStarPathGraph k s t).Adj (.inr x) (.inr y) := by
  rcases x with a | b <;> rcases y with c | d <;> simp [doubleStarPathGraph]

instance instDecidableRelDoubleStarPathGraphAdj (k s t : ℕ) :
    DecidableRel (doubleStarPathGraph k s t).Adj := fun u v ↦ by
  rcases u with i | a | b <;> rcases v with j | c | d <;>
    dsimp [doubleStarPathGraph] <;> infer_instance

/-- The extended windmill graph `W'(η, μ)` on `Fin η × Fin μ` obtained by attaching a copy of `K_μ`
at index `0` to each vertex of a central `K_η`. -/
def extendedWindmillGraph (η μ : ℕ) : SimpleGraph (Fin η × Fin μ) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2.val = 0 ∧ y.2.val = 0)
  symm := ⟨by
    rintro x y (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨by
    rintro x (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact h2 rfl
    · exact h1 rfl⟩

@[simp]
theorem extendedWindmillGraph_adj {η μ : ℕ} {x y : Fin η × Fin μ} :
    (extendedWindmillGraph η μ).Adj x y ↔
      (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2.val = 0 ∧ y.2.val = 0) :=
  Iff.rfl

instance instDecidableRelExtendedWindmillGraphAdj (η μ : ℕ) :
    DecidableRel (extendedWindmillGraph η μ).Adj := fun x y ↦ by
  dsimp [extendedWindmillGraph]
  infer_instance

/-- The tree `T(n, k; x_0, ..., x_{k-1})` of diameter at most `4` obtained from a root star
`K_{1,k}` by attaching `x_i` pendant vertices to child `i`. -/
def diameterFourTree (k : ℕ) (x : Fin k → ℕ) :
    SimpleGraph (Unit ⊕ Fin k ⊕ (Σ i : Fin k, Fin (x i))) where
  Adj u v := match u, v with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inr (.inl i), .inr (.inr p) => i = p.1
    | .inr (.inr p), .inr (.inl j) => p.1 = j
    | _, _ => False
  symm := ⟨by
    rintro (_ | i | p) (_ | j | q) h <;> simp_all⟩
  loopless := ⟨by
    rintro (_ | i | p) h <;> simp_all⟩

@[simp]
theorem diameterFourTree_adj_inl_inr_inl {k : ℕ} {x : Fin k → ℕ} {u : Unit} {i : Fin k} :
    (diameterFourTree k x).Adj (.inl u) (.inr (.inl i)) :=
  trivial

@[simp]
theorem diameterFourTree_adj_inr_inl_inl {k : ℕ} {x : Fin k → ℕ} {i : Fin k} {u : Unit} :
    (diameterFourTree k x).Adj (.inr (.inl i)) (.inl u) :=
  trivial

@[simp]
theorem diameterFourTree_adj_inr_inl_inr_inr {k : ℕ} {x : Fin k → ℕ} {i : Fin k}
    {p : Σ j : Fin k, Fin (x j)} :
    (diameterFourTree k x).Adj (.inr (.inl i)) (.inr (.inr p)) ↔ i = p.1 :=
  Iff.rfl

@[simp]
theorem diameterFourTree_adj_inr_inr_inr_inl {k : ℕ} {x : Fin k → ℕ}
    {p : Σ j : Fin k, Fin (x j)} {i : Fin k} :
    (diameterFourTree k x).Adj (.inr (.inr p)) (.inr (.inl i)) ↔ p.1 = i :=
  Iff.rfl

theorem diameterFourTree_adj_inl_inl {k : ℕ} {x : Fin k → ℕ} {u v : Unit} :
    ¬ (diameterFourTree k x).Adj (.inl u) (.inl v) :=
  id

@[simp]
theorem diameterFourTree_adj_inl_inr_inr {k : ℕ} {x : Fin k → ℕ} {u : Unit}
    {p : Σ j : Fin k, Fin (x j)} :
    ¬ (diameterFourTree k x).Adj (.inl u) (.inr (.inr p)) :=
  id

@[simp]
theorem diameterFourTree_adj_inr_inr_inl {k : ℕ} {x : Fin k → ℕ}
    {p : Σ j : Fin k, Fin (x j)} {u : Unit} :
    ¬ (diameterFourTree k x).Adj (.inr (.inr p)) (.inl u) :=
  id

@[simp]
theorem diameterFourTree_adj_inr_inl_inr_inl {k : ℕ} {x : Fin k → ℕ} {i j : Fin k} :
    ¬ (diameterFourTree k x).Adj (.inr (.inl i)) (.inr (.inl j)) :=
  id

@[simp]
theorem diameterFourTree_adj_inr_inr_inr_inr {k : ℕ} {x : Fin k → ℕ}
    {p q : Σ j : Fin k, Fin (x j)} :
    ¬ (diameterFourTree k x).Adj (.inr (.inr p)) (.inr (.inr q)) :=
  id

instance instDecidableRelDiameterFourTreeAdj (k : ℕ) (x : Fin k → ℕ) :
    DecidableRel (diameterFourTree k x).Adj := fun u v ↦ by
  rcases u with _ | i | p <;> rcases v with _ | j | q <;>
    dsimp [diameterFourTree] <;> infer_instance

end GraphFamilies

/-! ### 3. Restricted Graphs, Block Structure Tree, and De Lima Family -/

section RestrictedAndDeLima

/-- A simple graph `G` is a *block graph* if it is connected and every block of `G` is a clique. -/
def IsBlockGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B : Set V, G.IsBlock B → G.IsClique B

theorem IsBlockGraph.connected {V : Type*} {G : SimpleGraph V} (h : IsBlockGraph G) :
    G.Connected :=
  h.1

theorem IsBlockGraph.isClique_of_isBlock {V : Type*} {G : SimpleGraph V} (h : IsBlockGraph G)
    {B : Set V} (hB : G.IsBlock B) : G.IsClique B :=
  h.2 B hB

/-- A simple graph `G` is *restricted* (with complete blocks) if it is a block graph and every
block of `G` contains at most two cut vertices of `G`. -/
def IsRestrictedGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsBlockGraph G ∧ ∀ B : Set V, G.IsBlock B → ({v : V | G.IsCutVertex v ∧ v ∈ B}).encard ≤ 2

theorem isRestrictedGraph_def {V : Type*} (G : SimpleGraph V) :
    IsRestrictedGraph G ↔
      IsBlockGraph G ∧ ∀ B : Set V, G.IsBlock B → ({v : V | G.IsCutVertex v ∧ v ∈ B}).encard ≤ 2 :=
  Iff.rfl

/-- Vertex type of the block structure tree of `G`, consisting of cut vertices, leaf/isolated blocks
(containing at most one cut vertex), and second endpoints for `0`-cut-vertex blocks. -/
abbrev BlockStructureVertex {V : Type*} (G : SimpleGraph V) : Type _ :=
  G.CutVertex ⊕
    {B : G.BlockVertex // ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard ≤ 1} ⊕
    {B : G.BlockVertex // ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard = 0}

/-- The block structure graph of `G` obtained by replacing every block `B` by a single edge `P_B`:
between its two cut vertices if `B` has two cut vertices, between its unique cut vertex and a
pendant block vertex if `B` has one cut vertex, or between two dedicated endpoints if `B` has zero
cut vertices. -/
def blockStructureGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (BlockStructureVertex G) where
  Adj x y := match x, y with
    | .inl c₁, .inl c₂ => c₁ ≠ c₂ ∧ ∃ B : G.BlockVertex, (c₁ : V) ∈ B.1 ∧ (c₂ : V) ∈ B.1
    | .inl c, .inr (.inl B) => (c : V) ∈ B.1.1
    | .inr (.inl B), .inl c => (c : V) ∈ B.1.1
    | .inr (.inl B₁), .inr (.inr B₂) => B₁.1 = B₂.1
    | .inr (.inr B₁), .inr (.inl B₂) => B₁.1 = B₂.1
    | _, _ => False
  symm := ⟨by
    rintro (c₁ | B₁ | B₁) (c₂ | B₂ | B₂) h
    · exact ⟨Ne.symm h.1, h.2.elim fun B hB ↦ ⟨B, hB.2, hB.1⟩⟩
    · exact h
    · exact False.elim h
    · exact h
    · exact False.elim h
    · exact h.symm
    · exact False.elim h
    · exact h.symm
    · exact False.elim h⟩
  loopless := ⟨by
    rintro (c | B | B) h <;> simp_all⟩

@[simp]
theorem blockStructureGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V)
    {c₁ c₂ : G.CutVertex} :
    (blockStructureGraph G).Adj (.inl c₁) (.inl c₂) ↔
      c₁ ≠ c₂ ∧ ∃ B : G.BlockVertex, (c₁ : V) ∈ B.1 ∧ (c₂ : V) ∈ B.1 :=
  Iff.rfl

@[simp]
theorem blockStructureGraph_adj_inl_inr_inl {V : Type*} (G : SimpleGraph V)
    {c : G.CutVertex}
    {B : {B : G.BlockVertex // ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard ≤ 1}} :
    (blockStructureGraph G).Adj (.inl c) (.inr (.inl B)) ↔ (c : V) ∈ B.1.1 :=
  Iff.rfl

@[simp]
theorem blockStructureGraph_adj_inr_inl_inl {V : Type*} (G : SimpleGraph V)
    {B : {B : G.BlockVertex // ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard ≤ 1}}
    {c : G.CutVertex} :
    (blockStructureGraph G).Adj (.inr (.inl B)) (.inl c) ↔ (c : V) ∈ B.1.1 :=
  Iff.rfl

@[simp]
theorem blockStructureGraph_adj_inr_inl_inr_inr {V : Type*} (G : SimpleGraph V)
    {B₁ : {B : G.BlockVertex // ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard ≤ 1}}
    {B₂ : {B : G.BlockVertex // ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard = 0}} :
    (blockStructureGraph G).Adj (.inr (.inl B₁)) (.inr (.inr B₂)) ↔ B₁.1 = B₂.1 :=
  Iff.rfl

@[simp]
theorem blockStructureGraph_adj_inr_inr_inr_inl {V : Type*} (G : SimpleGraph V)
    {B₁ : {B : G.BlockVertex // ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard = 0}}
    {B₂ : {B : G.BlockVertex // ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard ≤ 1}} :
    (blockStructureGraph G).Adj (.inr (.inr B₁)) (.inr (.inl B₂)) ↔ B₁.1 = B₂.1 :=
  Iff.rfl

/-- `IsKSumDecomposition G H r S₁ S₂ k` expresses that `G` is a `k`-sum of `H` (on `S₁`) and `K_r`
(on `S₂`), meaning `S₁` and `S₂` cover `V`, `|S₁ ∩ S₂| = k`, `G[S₁] ≃g H`, `G[S₂] = ⊤` with
`|S₂| = r`, and all edges of `G` lie inside `S₁` or `S₂`. -/
def IsKSumDecomposition {V W : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : ℕ) (S₁ S₂ : Finset V) (k : ℕ) : Prop :=
  S₁ ∪ S₂ = Finset.univ ∧ (S₁ ∩ S₂).card = k ∧ S₂.card = r ∧
    Nonempty (G.induce (S₁ : Set V) ≃g H) ∧ G.induce (S₂ : Set V) = ⊤ ∧
    ∀ u v : V, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂)

/-- The minimal family `P(δ)` of finite graphs (`δ ≥ 2`) generated from complete graphs `K_r`
(`r > δ`) by taking `k`-sums with `K_r` under the sharp bound `2k ≤ 2r - δ - 1`. -/
inductive InDeLimaFamily.{u} (δ : ℕ) : ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop where
  | complete {V : Type u} [Fintype V] (hr : δ < Fintype.card V) :
      InDeLimaFamily δ (⊤ : SimpleGraph V)
  | iso {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
      (hH : InDeLimaFamily δ H) (e : H ≃g G) : InDeLimaFamily δ G
  | ksum {V W : Type u} [Fintype V] [Fintype W] [DecidableEq V]
      {G : SimpleGraph V} {H : SimpleGraph W} (hH : InDeLimaFamily δ H)
      (S₁ S₂ : Finset V) (r k : ℕ) (hr : δ < r) (hk : 2 * k ≤ 2 * r - δ - 1) (hkr : k ≤ r)
      (hdecomp : IsKSumDecomposition G H r S₁ S₂ k) :
      InDeLimaFamily δ G

end RestrictedAndDeLima

end Papers.arxiv_2308_06040
