module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Ba, Chao Zheng, "Combinatorial curvature
   flows for generalized hyperbolic circle packings", arXiv:2309.08901,
   https://arxiv.org/abs/2309.08901. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08901.VariationalExistence
public import Papers.arxiv_2309_08901.LyapunovFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.PosDef

/-!
# Combinatorial Calabi Flow and Fractional Combinatorial Calabi Flow

Formalizes the discrete Laplace operator $\Delta = -\Lambda$, the fractional discrete Laplace
operator $\Delta^s = -\Lambda^s$, the combinatorial Calabi flow, the fractional combinatorial Calabi
flow (including its $s = 0$ combinatorial Ricci flow and $s = 1$ combinatorial Calabi flow
specializations), the combinatorial Calabi energy $\mathcal{C}(K) = \|L(K) - \widehat{L}\|^2$,
equilibrium linearization negative definiteness, and global existence, uniqueness, and exponential
convergence in both log-curvature $K$ and curvature $k = \exp \circ K$ for Te Ba and Chao Zheng,
*Combinatorial curvature flows for generalized hyperbolic circle packings* (`arXiv:2309.08901v1`),
proved under standard Lean axioms.

## Main declarations

* `discreteLaplace`, `discreteLaplace_apply`, `discreteLaplace_eq_sum_neighbor_add_vertWeightA`,
  `dotProduct_discreteLaplace_neg`, `discreteLaplace_eq_zero_iff`, `calabiFlowField`,
  `IsCalabiFlowSol`, `contDiff_calabiFlowField`: discrete Laplace operator $\Delta = -\Lambda$,
  neighbor-weight expansion $\Delta f_i = \sum_{j \sim i} (-B_{ij})(f_j - f_i) + A_i f_i$, negative
  definiteness, and the combinatorial Calabi flow.
* `fractionalDiscreteLaplace`, `exists_orthogonal_diag_fractionalDiscreteLaplace`,
  `dotProduct_fractionalDiscreteLaplace_neg`, `fractionalDiscreteLaplace_eq_zero_iff`,
  `fractionalDiscreteLaplace_zero`, `fractionalDiscreteLaplace_one`, `fractionalCalabiFlowField`,
  `IsFractionalCalabiFlowSol`, `ricciFlowField`, `IsRicciFlowSol`,
  `fractionalCalabiFlowField_zero`, `fractionalCalabiFlowField_one`,
  `isFractionalCalabiFlowSol_zero_iff`, `isFractionalCalabiFlowSol_one_iff`,
  `contDiff_fractionalCalabiFlowField`: fractional discrete Laplace operator $\Delta^s = -\Lambda^s$
  with orthogonal spectral diagonalization, negative definiteness, $s = 0$ and $s = 1$
  specializations, and $C^\infty$ smoothness.
* `calabiEnergy`, `hasDerivWithinAt_calabiEnergy_fractionalCalabiFlow`,
  `hasDerivWithinAt_calabiEnergy_calabiFlow`, `fderiv_fractionalCalabiFlowField_at_equilibrium`,
  `dotProduct_fderiv_fractionalCalabiFlowField_at_equilibrium_neg`: combinatorial Calabi energy
  $\mathcal{C}(K)$, its time derivative $-2 (L - \widehat{L})^T \Lambda^{1+s} (L - \widehat{L})$
  along fractional and standard Calabi flows, and negative definiteness of the equilibrium
  linearization $-\Lambda^{s+1}$.
* `mem_curvaturePolytope_of_fractionalCalabiFlow_tendsto`,
  `mem_curvaturePolytope_of_forall_fractionalCalabiFlow_converges`,
  `fractionalCalabiFlow_global_exponential_convergence`, `fractionalCalabiFlow_main_theorem`,
  `mem_curvaturePolytope_of_calabiFlow_tendsto`,
  `mem_curvaturePolytope_of_forall_calabiFlow_converges`,
  `calabiFlow_global_exponential_convergence`, `calabiFlow_main_theorem`,
  `ricciFlow_global_exponential_convergence`: global existence, trajectory uniqueness, packing
  energy monotonicity, and exponential convergence if and only if $\widehat{L} \in \Omega$.

## Source correspondence

Read against `paper_0915.tex`:
* Section 1.3 (lines 219–278, Definition 1.2 `\label{Eq: CF}`, Definition 1.3 `\label{Def: FCF}`,
  Remark 1.4, and line 277): $\Delta$, $\Delta^s$, orthogonal diagonalization, combinatorial Calabi
  flow, fractional combinatorial Calabi flow, $s = 0, 1$ specializations, and neighbor expansion.
* Section 3 (lines 452–572,
  Remark 3.3): necessity of $\widehat{L} \in \Omega$ from convergence, global existence via
  $\mathcal{E}(K)$, exponential convergence via $\mathcal{C}(K)$ and equilibrium linearization, and
  unique generalized hyperbolic circle packing metric realization.

## Formalization Notes

None in the flow equations or convergence arguments formalized in this module; see
`Papers.arxiv_2309_08901.SurfacePacking` regarding the summation index $i \in I$ in the
polytope $\Omega$ (`\label{Eq: key}`, line 196 of `arXiv:2309.08901v1`).
-/

@[expose] public section

open Filter Function Matrix Metric Real Set
open DiscreteConformal (TriangulatedSurface tetrahedronSurface)
open scoped ContDiff MatrixOrder Topology

namespace Papers.arxiv_2309_08901

/-! ### 1. Discrete Laplace Operator, Neighbor Expansion, and Combinatorial Calabi Flow -/

section DiscreteLaplaceAndCalabiFlow

/-- Discrete Laplace operator $\Delta f = -\Lambda f$ associated with a log-curvature vector
`K : V → ℝ` on a closed connected triangulated surface `T`. -/
noncomputable def discreteLaplace {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K f : V → ℝ) : V → ℝ :=
  -(curvatureJacobian T K *ᵥ f)

/-- Definitional unfolding of `discreteLaplace`. -/
lemma discreteLaplace_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K f : V → ℝ) :
    discreteLaplace T K f = -(curvatureJacobian T K *ᵥ f) := rfl

/-- Coordinatewise formula $\Delta f_i = -\sum_{j \in V} \frac{\partial L_i}{\partial K_j} f_j$
for the discrete Laplace operator. -/
theorem discreteLaplace_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K f : V → ℝ) (i : V) :
    discreteLaplace T K f i = -∑ j : V, curvatureJacobian T K i j * f j := by
  simp [discreteLaplace, Matrix.mulVec, dotProduct]

/-- Graph-neighbor expansion $\Delta f_i = \sum_{j \sim i} (-B_{ij})(f_j - f_i) + A_i f_i$
deduced from the Jacobian splitting $\Lambda = -\Lambda_A + \Lambda_B$. -/
theorem discreteLaplace_eq_sum_neighbor_add_vertWeightA {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K f : V → ℝ) (i : V) :
    discreteLaplace T K f i =
      (∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j) * (f j - f i)) +
        vertWeightA T K i * f i := by
  have hsplit : discreteLaplace T K f i =
      (matrixLambdaA T K *ᵥ f) i - (matrixLambdaB T K *ᵥ f) i := by
    rw [discreteLaplace_def, curvatureJacobian_eq_neg_lambdaA_add_lambdaB, Matrix.add_mulVec,
      Matrix.neg_mulVec, Pi.neg_apply, Pi.add_apply, Pi.neg_apply]
    ring
  have hA : (matrixLambdaA T K *ᵥ f) i = vertWeightA T K i * f i := by
    rw [matrixLambdaA_def, Matrix.mulVec_diagonal]
  have hB : (matrixLambdaB T K *ᵥ f) i =
      ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (f j - f i) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hdiag : matrixLambdaB T K i i =
        -∑ k ∈ T.graph.neighborFinset i, edgeWeightB T K i k := by
      simp [matrixLambdaB_apply]
    have hsub : T.graph.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr
        ⟨(T.graph.ne_of_adj ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj)).symm,
          Finset.mem_univ j⟩
    have herase : (∑ j ∈ Finset.univ.erase i, matrixLambdaB T K i j * f j) =
        ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * f j := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hadj : T.graph.Adj i j := (SimpleGraph.mem_neighborFinset T.graph i j).mp hj
        have hji : j ≠ i := (T.graph.ne_of_adj hadj).symm
        rw [matrixLambdaB_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h)),
          ite_eq_left hadj]
      · intro j hj hnot
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hna : ¬ T.graph.Adj i j :=
          fun ha ↦ hnot ((SimpleGraph.mem_neighborFinset T.graph i j).mpr ha)
        rw [matrixLambdaB_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h)),
          ite_eq_right hna, zero_mul]
    rw [herase, hdiag, neg_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hA, hB]
  have hneg : -(∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * (f j - f i)) =
      ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j) * (f j - f i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Strict negative definiteness of `discreteLaplace T K`: `f ⬝ᵥ discreteLaplace T K f < 0` for
every nonzero `f : V → ℝ`. -/
theorem dotProduct_discreteLaplace_neg {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K : V → ℝ) {f : V → ℝ} (hf : f ≠ 0) :
    f ⬝ᵥ discreteLaplace T K f < 0 := by
  rw [discreteLaplace_def, dotProduct_neg, neg_lt_zero]
  simpa using (posDef_curvatureJacobian T K).dotProduct_mulVec_pos hf

/-- Nonpositivity `f ⬝ᵥ discreteLaplace T K f ≤ 0` for every `f : V → ℝ`. -/
theorem dotProduct_discreteLaplace_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K f : V → ℝ) :
    f ⬝ᵥ discreteLaplace T K f ≤ 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (dotProduct_discreteLaplace_neg T K hf).le

/-- Trivial kernel of `discreteLaplace T K`: `discreteLaplace T K f = 0 ↔ f = 0`. -/
@[simp, grind =]
theorem discreteLaplace_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {K f : V → ℝ} :
    discreteLaplace T K f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    by_contra hf
    have hneg := dotProduct_discreteLaplace_neg T K hf
    rw [h0, dotProduct_zero] at hneg
    exact lt_irrefl 0 hneg
  · rintro rfl
    simp [discreteLaplace_def]

/-- Vector field $\Delta(L(K) - \widehat{L})$ of the combinatorial Calabi flow for generalized
hyperbolic circle packing metrics on `T`. -/
noncomputable def calabiFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) : V → ℝ :=
  discreteLaplace T K (totalGeodesicCurvature T K - Lhat)

/-- Definitional unfolding of `calabiFlowField`. -/
lemma calabiFlowField_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    calabiFlowField T Lhat K = discreteLaplace T K (totalGeodesicCurvature T K - Lhat) := rfl

/-- Coordinatewise evaluation of `calabiFlowField`. -/
theorem calabiFlowField_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) (i : V) :
    calabiFlowField T Lhat K i =
      -∑ j : V, curvatureJacobian T K i j * (totalGeodesicCurvature T K j - Lhat j) :=
  discreteLaplace_apply T K (totalGeodesicCurvature T K - Lhat) i

/-- Global forward solution predicate on $[0, \infty)$ for the combinatorial Calabi flow
$K'(t) = \Delta(L(K(t)) - \widehat{L})$ with initial value $K(0) = K_0$. -/
def IsCalabiFlowSol {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K₀ : V → ℝ) (K : ℝ → V → ℝ) : Prop :=
  IsGlobalFlowSol (calabiFlowField T Lhat) K₀ K

/-- Definitional unfolding of `IsCalabiFlowSol`. -/
lemma isCalabiFlowSol_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K₀ : V → ℝ) (K : ℝ → V → ℝ) :
    IsCalabiFlowSol T Lhat K₀ K = IsGlobalFlowSol (calabiFlowField T Lhat) K₀ K := rfl

/-- Equivalence characterization of `IsCalabiFlowSol`. -/
theorem isCalabiFlowSol_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat K₀ : V → ℝ} {K : ℝ → V → ℝ} :
    IsCalabiFlowSol T Lhat K₀ K ↔ IsGlobalFlowSol (calabiFlowField T Lhat) K₀ K := Iff.rfl

end DiscreteLaplaceAndCalabiFlow

/-! ### 2. Fractional Discrete Laplace Operator and Fractional Combinatorial Calabi Flow -/

section FractionalCalabiFlow

/-- Fractional discrete Laplace operator $\Delta^s f = -\Lambda^s f$ of order $2s$
($s \in \mathbb{R}$) for generalized hyperbolic circle packing metrics on `T`. -/
noncomputable def fractionalDiscreteLaplace {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (K f : V → ℝ) : V → ℝ :=
  -((curvatureJacobian T K ^ s) *ᵥ f)

/-- Definitional unfolding of `fractionalDiscreteLaplace`. -/
lemma fractionalDiscreteLaplace_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (K f : V → ℝ) :
    fractionalDiscreteLaplace T s K f = -((curvatureJacobian T K ^ s) *ᵥ f) := rfl

/-- Coordinatewise formula for `fractionalDiscreteLaplace`. -/
theorem fractionalDiscreteLaplace_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (K f : V → ℝ) (i : V) :
    fractionalDiscreteLaplace T s K f i = -∑ j : V, (curvatureJacobian T K ^ s) i j * f j := by
  simp [fractionalDiscreteLaplace, Matrix.mulVec, dotProduct]

/-- Orthogonal spectral representation of `curvatureJacobian T K` and `fractionalDiscreteLaplace`:
there exist an orthogonal matrix `Q` and strictly positive eigenvalues `lam` such that
$\Lambda = Q^T \mathrm{diag}(\lambda) Q$ and
$\Delta^s f = -(Q^T \mathrm{diag}(\lambda^s) Q) f$. -/
theorem exists_orthogonal_diag_fractionalDiscreteLaplace {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (K : V → ℝ) :
    ∃ Q : Matrix V V ℝ, ∃ lam : V → ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ (∀ i, 0 < lam i) ∧
      curvatureJacobian T K = Qᵀ * Matrix.diagonal lam * Q ∧
      ∀ f : V → ℝ, fractionalDiscreteLaplace T s K f =
        -((Qᵀ * Matrix.diagonal (fun i ↦ lam i ^ s) * Q) *ᵥ f) := by
  obtain ⟨Q, lam, hQtQ, hQQt, hlam, hJ, hJs⟩ :=
    exists_orthogonal_diag_rpow (posDef_curvatureJacobian T K) s
  exact ⟨Q, lam, hQtQ, hQQt, hlam, hJ, fun f ↦ by rw [fractionalDiscreteLaplace_def, hJs]⟩

/-- Strict negative definiteness of `fractionalDiscreteLaplace T s K` on `V → ℝ` for every real
exponent `s : ℝ`. -/
theorem dotProduct_fractionalDiscreteLaplace_neg {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (K : V → ℝ) {f : V → ℝ} (hf : f ≠ 0) :
    f ⬝ᵥ fractionalDiscreteLaplace T s K f < 0 := by
  rw [fractionalDiscreteLaplace_def, dotProduct_neg, neg_lt_zero]
  simpa using (posDef_rpow (posDef_curvatureJacobian T K) s).dotProduct_mulVec_pos hf

/-- Nonpositivity `f ⬝ᵥ fractionalDiscreteLaplace T s K f ≤ 0` for every `f : V → ℝ`. -/
theorem dotProduct_fractionalDiscreteLaplace_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (K f : V → ℝ) :
    f ⬝ᵥ fractionalDiscreteLaplace T s K f ≤ 0 := by
  rcases eq_or_ne f 0 with rfl | hf <;>
    [simp; exact (dotProduct_fractionalDiscreteLaplace_neg T s K hf).le]

/-- Trivial kernel of `fractionalDiscreteLaplace T s K`:
`fractionalDiscreteLaplace T s K f = 0 ↔ f = 0`. -/
@[simp, grind =]
theorem fractionalDiscreteLaplace_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {s : ℝ} {K f : V → ℝ} :
    fractionalDiscreteLaplace T s K f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, fractionalDiscreteLaplace_def]⟩
  by_contra hf
  have hneg := dotProduct_fractionalDiscreteLaplace_neg T s K hf
  rw [h0, dotProduct_zero] at hneg
  exact lt_irrefl 0 hneg

/-- At `s = 0`, `fractionalDiscreteLaplace` reduces to the minus identity operator `f ↦ -f`. -/
@[simp, grind =]
theorem fractionalDiscreteLaplace_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K f : V → ℝ) :
    fractionalDiscreteLaplace T 0 K f = -f := by
  simp [fractionalDiscreteLaplace_def, rpow_zero_of_posDef (posDef_curvatureJacobian T K)]

/-- At `s = 1`, `fractionalDiscreteLaplace` reduces to `discreteLaplace`. -/
@[simp, grind =]
theorem fractionalDiscreteLaplace_one {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (K f : V → ℝ) :
    fractionalDiscreteLaplace T 1 K f = discreteLaplace T K f := by
  simp [fractionalDiscreteLaplace_def, discreteLaplace_def,
    rpow_one_of_posDef (posDef_curvatureJacobian T K)]

/-- Vector field $\Delta^s(L(K) - \widehat{L})$ of the fractional combinatorial Calabi flow for
generalized hyperbolic circle packing metrics on `T`. -/
noncomputable def fractionalCalabiFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (Lhat K : V → ℝ) : V → ℝ :=
  fractionalDiscreteLaplace T s K (totalGeodesicCurvature T K - Lhat)

/-- Definitional unfolding of `fractionalCalabiFlowField`. -/
lemma fractionalCalabiFlowField_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (Lhat K : V → ℝ) :
    fractionalCalabiFlowField T s Lhat K =
      fractionalDiscreteLaplace T s K (totalGeodesicCurvature T K - Lhat) := rfl

/-- Global forward solution predicate on $[0, \infty)$ for the fractional combinatorial Calabi flow
$K'(t) = \Delta^s(L(K(t)) - \widehat{L})$ with initial value $K(0) = K_0$. -/
def IsFractionalCalabiFlowSol {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (Lhat K₀ : V → ℝ) (K : ℝ → V → ℝ) : Prop :=
  IsGlobalFlowSol (fractionalCalabiFlowField T s Lhat) K₀ K

/-- Definitional unfolding of `IsFractionalCalabiFlowSol`. -/
lemma isFractionalCalabiFlowSol_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (Lhat K₀ : V → ℝ) (K : ℝ → V → ℝ) :
    IsFractionalCalabiFlowSol T s Lhat K₀ K =
      IsGlobalFlowSol (fractionalCalabiFlowField T s Lhat) K₀ K := rfl

/-- Equivalence characterization of `IsFractionalCalabiFlowSol`. -/
theorem isFractionalCalabiFlowSol_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {s : ℝ} {Lhat K₀ : V → ℝ} {K : ℝ → V → ℝ} :
    IsFractionalCalabiFlowSol T s Lhat K₀ K ↔
      IsGlobalFlowSol (fractionalCalabiFlowField T s Lhat) K₀ K := Iff.rfl

/-- Vector field $\widehat{L} - L(K)$ of the Ba–Hu–Sun combinatorial Ricci flow for generalized
hyperbolic circle packing metrics on `T`. -/
noncomputable def ricciFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) : V → ℝ :=
  Lhat - totalGeodesicCurvature T K

/-- Definitional unfolding of `ricciFlowField`. -/
lemma ricciFlowField_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    ricciFlowField T Lhat K = Lhat - totalGeodesicCurvature T K := rfl

/-- Global forward solution predicate on $[0, \infty)$ for the Ba–Hu–Sun combinatorial Ricci flow
$K'(t) = \widehat{L} - L(K(t))$ with initial value $K(0) = K_0$. -/
def IsRicciFlowSol {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K₀ : V → ℝ) (K : ℝ → V → ℝ) : Prop :=
  IsGlobalFlowSol (ricciFlowField T Lhat) K₀ K

/-- Definitional unfolding of `IsRicciFlowSol`. -/
lemma isRicciFlowSol_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K₀ : V → ℝ) (K : ℝ → V → ℝ) :
    IsRicciFlowSol T Lhat K₀ K = IsGlobalFlowSol (ricciFlowField T Lhat) K₀ K := rfl

/-- At `s = 0`, `fractionalCalabiFlowField` reduces to the combinatorial Ricci flow vector field
`ricciFlowField`. -/
@[simp, grind =]
theorem fractionalCalabiFlowField_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    fractionalCalabiFlowField T 0 Lhat K = ricciFlowField T Lhat K := by
  simp [fractionalCalabiFlowField, ricciFlowField, neg_sub]

/-- At `s = 1`, `fractionalCalabiFlowField` reduces to the combinatorial Calabi flow vector field
`calabiFlowField`. -/
@[simp, grind =]
theorem fractionalCalabiFlowField_one {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    fractionalCalabiFlowField T 1 Lhat K = calabiFlowField T Lhat K := by
  simp [fractionalCalabiFlowField, calabiFlowField]

/-- At `s = 0`, `IsFractionalCalabiFlowSol` is equivalent to `IsRicciFlowSol`. -/
@[simp, grind =]
theorem isFractionalCalabiFlowSol_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat K₀ : V → ℝ} {K : ℝ → V → ℝ} :
    IsFractionalCalabiFlowSol T 0 Lhat K₀ K ↔ IsRicciFlowSol T Lhat K₀ K := by
  rw [IsFractionalCalabiFlowSol, IsRicciFlowSol, funext (fractionalCalabiFlowField_zero T Lhat)]

/-- At `s = 1`, `IsFractionalCalabiFlowSol` is equivalent to `IsCalabiFlowSol`. -/
@[simp, grind =]
theorem isFractionalCalabiFlowSol_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat K₀ : V → ℝ} {K : ℝ → V → ℝ} :
    IsFractionalCalabiFlowSol T 1 Lhat K₀ K ↔ IsCalabiFlowSol T Lhat K₀ K := by
  rw [IsFractionalCalabiFlowSol, IsCalabiFlowSol, funext (fractionalCalabiFlowField_one T Lhat)]

private lemma contDiff_curvatureJacobian_rpow_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (i j : V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun K ↦ (curvatureJacobian T K ^ s) i j) := by
  open scoped Matrix.Norms.L2Operator in
  have hrpow : ContDiff ℝ (⊤ : ℕ∞) (fun K ↦ curvatureJacobian T K ^ s) :=
    (Matrix.contDiffOn_rpow (𝕜 := ℝ) (n := V) s (k := (⊤ : ℕ∞))).comp_contDiff
      (contDiff_curvatureJacobian T) (posDef_curvatureJacobian T)
  let evalCLM : Matrix V V ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
      fun A ↦ by
        change ‖A i j‖ ≤ 1 * ‖A‖
        simpa only [one_mul] using Matrix.norm_apply_le_l2_opNorm A i j
  exact evalCLM.contDiff.comp hrpow

/-- Smoothness ($C^\infty$) of `fractionalCalabiFlowField T s Lhat` on `V → ℝ`. -/
theorem contDiff_fractionalCalabiFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (Lhat : V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fractionalCalabiFlowField T s Lhat) := by
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun K ↦ -∑ j : V, (curvatureJacobian T K ^ s) i j * (totalGeodesicCurvature T K j - Lhat j))
  exact (ContDiff.sum fun j _ ↦ (contDiff_curvatureJacobian_rpow_apply T s i j).mul
    ((contDiff_totalGeodesicCurvature_apply T j).sub contDiff_const)).neg

/-- Smoothness ($C^\infty$) of `calabiFlowField T Lhat` on `V → ℝ`. -/
theorem contDiff_calabiFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (calabiFlowField T Lhat) := by
  rw [← funext (fractionalCalabiFlowField_one T Lhat)]
  exact contDiff_fractionalCalabiFlowField T 1 Lhat

/-- Smoothness ($C^\infty$) of `ricciFlowField T Lhat` on `V → ℝ`. -/
theorem contDiff_ricciFlowField {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ricciFlowField T Lhat) :=
  contDiff_const.sub (contDiff_totalGeodesicCurvature T)

end FractionalCalabiFlow

/-! ### 3. Combinatorial Calabi Energy, Equilibrium Linearization, and Flow Evolution -/

section CalabiEnergyAndLinearization

/-- Combinatorial Calabi energy $\mathcal{C}(K) = \sum_{i \in V} (L_i(K) - \widehat{L}_i)^2$ for
prescribed total geodesic curvature `Lhat : V → ℝ`. -/
noncomputable def calabiEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) : ℝ :=
  ∑ i : V, (totalGeodesicCurvature T K i - Lhat i) ^ 2

/-- Definitional unfolding of `calabiEnergy`. -/
lemma calabiEnergy_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    calabiEnergy T Lhat K = ∑ i : V, (totalGeodesicCurvature T K i - Lhat i) ^ 2 := rfl

/-- Nonnegativity `0 ≤ calabiEnergy T Lhat K`. -/
theorem calabiEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat K : V → ℝ) :
    0 ≤ calabiEnergy T Lhat K :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (totalGeodesicCurvature T K i - Lhat i)

/-- Vanishing characterization `calabiEnergy T Lhat K = 0 ↔ totalGeodesicCurvature T K = Lhat`. -/
@[simp, grind =]
theorem calabiEnergy_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat K : V → ℝ} :
    calabiEnergy T Lhat K = 0 ↔ totalGeodesicCurvature T K = Lhat := by
  rw [calabiEnergy_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _
    rw [h, sub_self, sq]
    ring

/-- Smoothness ($C^\infty$) of `calabiEnergy T Lhat` on `V → ℝ`. -/
theorem contDiff_calabiEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (calabiEnergy T Lhat) :=
  ContDiff.sum fun i _ ↦ ((contDiff_totalGeodesicCurvature_apply T i).sub contDiff_const).pow 2

private lemma sum_curvatureJacobian_fractionalCalabiFlowField
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (Lhat x : V → ℝ) :
    (∑ i : V, (totalGeodesicCurvature T x i - Lhat i) *
      (∑ j : V, curvatureJacobian T x i j * fractionalCalabiFlowField T s Lhat x j)) =
      -((totalGeodesicCurvature T x - Lhat) ⬝ᵥ
        ((curvatureJacobian T x ^ (1 + s)) *ᵥ (totalGeodesicCurvature T x - Lhat))) := by
  let u : V → ℝ := totalGeodesicCurvature T x - Lhat
  change u ⬝ᵥ (curvatureJacobian T x *ᵥ fractionalCalabiFlowField T s Lhat x) =
    -(u ⬝ᵥ ((curvatureJacobian T x ^ (1 + s)) *ᵥ u))
  have hmul : curvatureJacobian T x *ᵥ fractionalCalabiFlowField T s Lhat x =
      -((curvatureJacobian T x ^ (1 + s)) *ᵥ u) := by
    change curvatureJacobian T x *ᵥ (-((curvatureJacobian T x ^ s) *ᵥ u)) = _
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      mul_rpow_eq_rpow_add_one (posDef_curvatureJacobian T x) s]
  rw [hmul, dotProduct_neg]

/-- Time derivative of the packing energy $\mathcal{E}(K(t))$ along any global solution of the
fractional combinatorial Calabi flow when $L(\widehat{K}) = \widehat{L}$:
$\frac{d}{dt}\mathcal{E}(K(t)) = -(L - \widehat{L})^T \Lambda^s (L - \widehat{L})$. -/
theorem hasDerivWithinAt_packingEnergy_fractionalCalabiFlow
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {s : ℝ} {Lhat Khat K₀ : V → ℝ} {K : ℝ → V → ℝ}
    (hKhat : totalGeodesicCurvature T Khat = Lhat)
    (hsol : IsFractionalCalabiFlowSol T s Lhat K₀ K) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ packingEnergy T Khat (K τ))
      (-((totalGeodesicCurvature T (K t) - Lhat) ⬝ᵥ
        ((curvatureJacobian T (K t) ^ s) *ᵥ (totalGeodesicCurvature T (K t) - Lhat))))
      (Set.Ici 0) t := by
  have hcomp := (hasFDerivAt_packingEnergy T Khat (K t)).comp_hasDerivWithinAt t
    (hsol.hasDerivWithinAt ht)
  refine hcomp.congr_deriv ?_
  simp only [hKhat, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, fractionalCalabiFlowField_def,
    fractionalDiscreteLaplace_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rfl

/-- Time derivative of `calabiEnergy` along any global solution of the fractional combinatorial
Calabi flow:
$\frac{d}{dt}\mathcal{C}(K(t)) = -2 (L - \widehat{L})^T \Lambda^{1+s} (L - \widehat{L})$. -/
theorem hasDerivWithinAt_calabiEnergy_fractionalCalabiFlow {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {s : ℝ} {Lhat K₀ : V → ℝ} {K : ℝ → V → ℝ}
    (hsol : IsFractionalCalabiFlowSol T s Lhat K₀ K) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ calabiEnergy T Lhat (K τ))
      (-2 * ((totalGeodesicCurvature T (K t) - Lhat) ⬝ᵥ
        ((curvatureJacobian T (K t) ^ (1 + s)) *ᵥ (totalGeodesicCurvature T (K t) - Lhat))))
      (Set.Ici 0) t := by
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ i : V, (totalGeodesicCurvature T (K τ) i - Lhat i) ^ 2)
      (∑ i : V, 2 * (totalGeodesicCurvature T (K t) i - Lhat i) *
        (∑ j : V, curvatureJacobian T (K t) i j * fractionalCalabiFlowField T s Lhat (K t) j))
      (Set.Ici 0) t := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    have hLi : HasDerivWithinAt (fun τ ↦ totalGeodesicCurvature T (K τ) i)
        (∑ j : V, curvatureJacobian T (K t) i j * fractionalCalabiFlowField T s Lhat (K t) j)
        (Set.Ici 0) t :=
      ((hasFDerivAt_totalGeodesicCurvature T (K t) i).comp_hasDerivWithinAt t
        (hsol.hasDerivWithinAt ht)).congr_deriv (by simp [smul_eq_mul])
    exact ((hLi.sub_const (Lhat i)).pow 2).congr_deriv (by norm_num)
  refine hsum.congr_deriv ?_
  have hfactor :
      (∑ i : V, 2 * (totalGeodesicCurvature T (K t) i - Lhat i) *
        (∑ j : V, curvatureJacobian T (K t) i j * fractionalCalabiFlowField T s Lhat (K t) j)) =
      2 * ∑ i : V, (totalGeodesicCurvature T (K t) i - Lhat i) *
        (∑ j : V, curvatureJacobian T (K t) i j * fractionalCalabiFlowField T s Lhat (K t) j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfactor, sum_curvatureJacobian_fractionalCalabiFlowField]; ring

/-- Time derivative of `calabiEnergy` along any global solution of the combinatorial Calabi flow
($s = 1$): $\frac{d}{dt}\mathcal{C}(K(t)) = -2 (L - \widehat{L})^T \Lambda^2 (L - \widehat{L})$. -/
theorem hasDerivWithinAt_calabiEnergy_calabiFlow {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat K₀ : V → ℝ} {K : ℝ → V → ℝ}
    (hsol : IsCalabiFlowSol T Lhat K₀ K) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ calabiEnergy T Lhat (K τ))
      (-2 * ((totalGeodesicCurvature T (K t) - Lhat) ⬝ᵥ
        ((curvatureJacobian T (K t) ^ 2) *ᵥ (totalGeodesicCurvature T (K t) - Lhat))))
      (Set.Ici 0) t := by
  have h1 := hasDerivWithinAt_calabiEnergy_fractionalCalabiFlow
    (isFractionalCalabiFlowSol_one_iff.mpr hsol) ht
  have hsq : curvatureJacobian T (K t) ^ ((1 : ℝ) + 1) = curvatureJacobian T (K t) ^ 2 := by
    have hpos := posDef_curvatureJacobian T (K t)
    rw [← mul_rpow_eq_rpow_add_one hpos 1, rpow_one_of_posDef hpos, sq]
  rwa [hsq] at h1

/-- Linearization of `fractionalCalabiFlowField T s Lhat` at an equilibrium `Khat` satisfying
`totalGeodesicCurvature T Khat = Lhat`:
$D(\Delta^s(L - \widehat{L}))|_{K = \widehat{K}}(v) = -\Lambda(\widehat{K})^{s+1} v$. -/
theorem fderiv_fractionalCalabiFlowField_at_equilibrium {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) {Lhat Khat : V → ℝ}
    (hKhat : totalGeodesicCurvature T Khat = Lhat) (v : V → ℝ) :
    fderiv ℝ (fractionalCalabiFlowField T s Lhat) Khat v =
      -((curvatureJacobian T Khat ^ (s + 1)) *ᵥ v) := by
  let L_clm : (V → ℝ) →L[ℝ] (V → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      -(∑ j : V, (curvatureJacobian T Khat ^ s) i j •
        (∑ m : V, curvatureJacobian T Khat j m •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) m))
  have hcoord : ∀ i : V,
      HasFDerivAt (fun K ↦ fractionalCalabiFlowField T s Lhat K i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp L_clm) Khat := by
    intro i
    have hterm : ∀ j : V,
        HasFDerivAt
          (fun K ↦ (curvatureJacobian T K ^ s) i j * (totalGeodesicCurvature T K j - Lhat j))
          ((curvatureJacobian T Khat ^ s) i j •
            (∑ m : V, curvatureJacobian T Khat j m •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) m)) Khat := fun j ↦ by
      have ha : DifferentiableAt ℝ (fun K ↦ (curvatureJacobian T K ^ s) i j) Khat :=
        ((contDiff_curvatureJacobian_rpow_apply T s i j).differentiable (by simp)).differentiableAt
      have hb : HasFDerivAt (fun K ↦ totalGeodesicCurvature T K j - Lhat j)
          (∑ m : V, curvatureJacobian T Khat j m •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) m) Khat :=
        (hasFDerivAt_totalGeodesicCurvature T Khat j).sub_const (Lhat j)
      have hb0 : totalGeodesicCurvature T Khat j - Lhat j = 0 := by rw [hKhat, sub_self]
      exact (ha.hasFDerivAt.mul hb).congr_fderiv (by ext w; simp [hb0, smul_eq_mul])
    have hsum := (HasFDerivAt.sum (u := (Finset.univ : Finset V)) fun j _ ↦ hterm j).neg
    have hfn : (-(∑ j : V, fun K : V → ℝ ↦
        (curvatureJacobian T K ^ s) i j * (totalGeodesicCurvature T K j - Lhat j))) =
        fun K ↦ fractionalCalabiFlowField T s Lhat K i := by
      ext K; simp [fractionalCalabiFlowField_def, fractionalDiscreteLaplace_apply]
    rw [hfn] at hsum
    exact hsum.congr_fderiv (by ext w; simp [L_clm])
  have hfd : HasFDerivAt (fractionalCalabiFlowField T s Lhat) L_clm Khat :=
    hasFDerivAt_pi.mpr hcoord
  rw [hfd.fderiv]
  have hmul : L_clm v = -((curvatureJacobian T Khat ^ s) *ᵥ (curvatureJacobian T Khat *ᵥ v)) := by
    ext i
    simp only [L_clm, ContinuousLinearMap.pi_apply, neg_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.neg_apply]
    rfl
  rw [hmul, Matrix.mulVec_mulVec, rpow_mul_eq_rpow_add_one (posDef_curvatureJacobian T Khat) s]

/-- Strict negative definiteness of the equilibrium linearization of `fractionalCalabiFlowField`
at `Khat` (`totalGeodesicCurvature T Khat = Lhat`). -/
theorem dotProduct_fderiv_fractionalCalabiFlowField_at_equilibrium_neg
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) {Lhat Khat : V → ℝ}
    (hKhat : totalGeodesicCurvature T Khat = Lhat) {v : V → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ fderiv ℝ (fractionalCalabiFlowField T s Lhat) Khat v < 0 := by
  rw [fderiv_fractionalCalabiFlowField_at_equilibrium T s hKhat v, dotProduct_neg, neg_lt_zero]
  simpa using (posDef_rpow (posDef_curvatureJacobian T Khat) (s + 1)).dotProduct_mulVec_pos hv

end CalabiEnergyAndLinearization

/-! ### 4. Global Existence, Uniqueness, and Exponential Convergence of Fractional & Calabi Flows -/

section GlobalExistenceAndConvergence

private lemma exp_sub_exp_le_of_le {a b R : ℝ} (hab : a ≤ b) (hb : b ≤ R) :
    Real.exp b - Real.exp a ≤ Real.exp R * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have heq : Real.exp b - Real.exp a = Real.exp ξ * (b - a) :=
      ((eq_div_iff hba_pos.ne').mp hslope).symm
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hξ.2.le.trans hb)) hba_pos.le

private lemma abs_exp_sub_exp_le {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |Real.exp a - Real.exp b| ≤ Real.exp R * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact exp_sub_exp_le_of_le hab ((le_abs_self b).trans hb)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact exp_sub_exp_le_of_le hba ((le_abs_self a).trans ha)

private lemma convergesExponentially_exp_of_mem_compact {V : Type*} [Fintype V]
    {S : Set (V → ℝ)} {K : ℝ → V → ℝ} {Khat : V → ℝ}
    (hS : IsCompact S) (hK_mem : ∀ t ≥ 0, K t ∈ S) (hKhat_mem : Khat ∈ S)
    (hconv : ConvergesExponentially K Khat) :
    ConvergesExponentially (fun t i ↦ Real.exp (K t i)) (fun i ↦ Real.exp (Khat i)) := by
  obtain ⟨R₀, hR₀⟩ := hS.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hcoord_le : ∀ x ∈ S, ∀ i : V, |x i| ≤ R := fun x hx i ↦ by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans ((hR₀ x hx).trans (le_max_left R₀ 0))
  obtain ⟨C, hC_pos, c, hc_pos, hbd⟩ := hconv
  refine ⟨Real.exp R ^ 2 * C, mul_pos (sq_pos_of_pos (Real.exp_pos R)) hC_pos, c, hc_pos,
    fun t ht ↦ ?_⟩
  have hsum_le : (∑ i : V, (Real.exp (K t i) - Real.exp (Khat i)) ^ 2) ≤
      Real.exp R ^ 2 * ∑ i : V, (K t i - Khat i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs := abs_exp_sub_exp_le (hcoord_le (K t) (hK_mem t ht) i) (hcoord_le Khat hKhat_mem i)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    calc (Real.exp (K t i) - Real.exp (Khat i)) ^ 2
        ≤ (Real.exp R * |K t i - Khat i|) ^ 2 := hsq
      _ = Real.exp R ^ 2 * |K t i - Khat i| ^ 2 := by ring
      _ = Real.exp R ^ 2 * (K t i - Khat i) ^ 2 := by rw [sq_abs]
  calc (∑ i : V, (Real.exp (K t i) - Real.exp (Khat i)) ^ 2)
      ≤ Real.exp R ^ 2 * ∑ i : V, (K t i - Khat i) ^ 2 := hsum_le
    _ ≤ Real.exp R ^ 2 * (C * Real.exp (-c * t)) :=
        mul_le_mul_of_nonneg_left (hbd t ht) (sq_nonneg _)
    _ = Real.exp R ^ 2 * C * Real.exp (-c * t) := by ring

/-- If a global trajectory `K` of the fractional combinatorial Calabi flow converges to `K_lim` as
$t \to +\infty$, then $L(K_{\mathrm{lim}}) = \widehat{L}$ and $\widehat{L} \in \Omega$. -/
theorem mem_curvaturePolytope_of_fractionalCalabiFlow_tendsto
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {s : ℝ} {Lhat K₀ K_lim : V → ℝ} {K : ℝ → V → ℝ}
    (hsol : IsFractionalCalabiFlowSol T s Lhat K₀ K)
    (hlim : Tendsto K atTop (𝓝 K_lim)) :
    totalGeodesicCurvature T K_lim = Lhat ∧ Lhat ∈ curvaturePolytope T := by
  have hzero := apply_limit_eq_zero_of_isGlobalFlowSol_tendsto
    (contDiff_fractionalCalabiFlowField T s Lhat).continuous hsol hlim
  rw [fractionalCalabiFlowField_def, fractionalDiscreteLaplace_eq_zero_iff, sub_eq_zero] at hzero
  exact ⟨hzero, hzero ▸ totalGeodesicCurvature_mem_curvaturePolytope T K_lim⟩

/-- Necessity of $\widehat{L} \in \Omega$ when the fractional combinatorial Calabi flow converges
for every initial log-curvature `K₀ : V → ℝ`. -/
theorem mem_curvaturePolytope_of_forall_fractionalCalabiFlow_converges
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {s : ℝ} {Lhat : V → ℝ}
    (hconv : ∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
      IsFractionalCalabiFlowSol T s Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) :
    Lhat ∈ curvaturePolytope T := by
  obtain ⟨K, K_lim, hsol, hlim⟩ := hconv 0
  exact (mem_curvaturePolytope_of_fractionalCalabiFlow_tendsto hsol hlim).2

/-- Global existence, ODE uniqueness, packing-energy monotonicity, and exponential convergence in
both log-curvature `K` and generalized circle packing curvature `exp ∘ K` for the fractional
combinatorial Calabi flow centered at an equilibrium `Khat` (`totalGeodesicCurvature T Khat =
Lhat`). -/
theorem fractionalCalabiFlow_global_of_equilibrium
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat Khat : V → ℝ}
    (hKhat : totalGeodesicCurvature T Khat = Lhat) (s : ℝ) (K₀ : V → ℝ) :
    ∃ K : ℝ → V → ℝ,
      IsFractionalCalabiFlowSol T s Lhat K₀ K ∧
      (∀ K' : ℝ → V → ℝ, IsFractionalCalabiFlowSol T s Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
      (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
      ConvergesExponentially K Khat ∧
      ConvergesExponentially (fun t i ↦ Real.exp (K t i)) (fun i ↦ Real.exp (Khat i)) := by
  let S : Set (V → ℝ) := {x : V → ℝ | packingEnergy T Khat x ≤ packingEnergy T Khat K₀}
  have hS_compact : IsCompact S :=
    isCompact_sublevel_packingEnergy T Khat (packingEnergy T Khat K₀)
  have hE_fderiv : ∀ x : V → ℝ, HasFDerivAt (packingEnergy T Khat)
      (∑ i : V, (totalGeodesicCurvature T x i - Lhat i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x :=
    fun x ↦ hKhat ▸ hasFDerivAt_packingEnergy T Khat x
  have hdiss : ∀ x : V → ℝ,
      (∑ i : V, (totalGeodesicCurvature T x i - Lhat i) *
        fractionalCalabiFlowField T s Lhat x i) ≤ 0 :=
    fun x ↦ dotProduct_fractionalDiscreteLaplace_nonpos T s x (totalGeodesicCurvature T x - Lhat)
  obtain ⟨K, hsol, hE_le, huniq⟩ := existsUnique_isGlobalFlowSol_of_contDiff_lyapunov
    ((contDiff_fractionalCalabiFlowField T s Lhat).of_le (by simp)) hE_fderiv hS_compact hdiss
  have hKhat_mem : Khat ∈ S := by
    change packingEnergy T Khat Khat ≤ packingEnergy T Khat K₀
    rw [packingEnergy_self]
    exact packingEnergy_nonneg T Khat K₀
  have hpow_cont : Continuous (fun x i j ↦ (curvatureJacobian T x ^ (1 + s)) i j) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (contDiff_curvatureJacobian_rpow_apply T (1 + s) i j).continuous
  obtain ⟨lam₀, hlam₀_pos, hlam₀_lb⟩ := exists_pos_dotProduct_mulVec_ge_on_compact hS_compact
    hpow_cont (fun x _ ↦ posDef_rpow (posDef_curvatureJacobian T x) (1 + s))
  have hcalabi_decay : ∃ μ > 0, ∀ x ∈ S,
      (∑ i : V, (totalGeodesicCurvature T x i - Lhat i) *
        (∑ j : V, curvatureJacobian T x i j * fractionalCalabiFlowField T s Lhat x j)) ≤
        -μ * ∑ i : V, (totalGeodesicCurvature T x i - Lhat i) ^ 2 := by
    refine ⟨lam₀, hlam₀_pos, fun x hx ↦ ?_⟩
    rw [sum_curvatureJacobian_fractionalCalabiFlowField]
    have hlb := hlam₀_lb x hx (totalGeodesicCurvature T x - Lhat)
    have hdot_sq : (totalGeodesicCurvature T x - Lhat) ⬝ᵥ (totalGeodesicCurvature T x - Lhat) =
        ∑ i : V, (totalGeodesicCurvature T x i - Lhat i) ^ 2 := by
      simp [dotProduct, sq]
    rw [hdot_sq] at hlb
    linarith
  have hconv_K : ConvergesExponentially K Khat :=
    convergesExponentially_of_calabiEnergy_decay hsol hS_compact hE_le hKhat_mem
      (hasFDerivAt_totalGeodesicCurvature T) (contDiff_curvatureJacobian_entries T).continuous
      (posDef_curvatureJacobian T) hKhat hcalabi_decay
  have hconv_exp :
      ConvergesExponentially (fun t i ↦ Real.exp (K t i)) (fun i ↦ Real.exp (Khat i)) :=
    convergesExponentially_exp_of_mem_compact hS_compact hE_le hKhat_mem hconv_K
  exact ⟨K, hsol, huniq, hE_le, hconv_K, hconv_exp⟩

/-- Global existence, trajectory uniqueness, packing-energy monotonicity, and exponential
convergence of the fractional combinatorial Calabi flow for any prescribed curvature vector
`Lhat ∈ curvaturePolytope T`, real exponent `s : ℝ`, and initial log-curvature `K₀ : V → ℝ`. -/
theorem fractionalCalabiFlow_global_exponential_convergence
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ} (hL : Lhat ∈ curvaturePolytope T)
    (s : ℝ) (K₀ : V → ℝ) :
    ∃ Khat : V → ℝ,
      totalGeodesicCurvature T Khat = Lhat ∧
      (∀ K_eq : V → ℝ, totalGeodesicCurvature T K_eq = Lhat → K_eq = Khat) ∧
      ∃ K : ℝ → V → ℝ,
        IsFractionalCalabiFlowSol T s Lhat K₀ K ∧
        (∀ K' : ℝ → V → ℝ, IsFractionalCalabiFlowSol T s Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
        (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
        ConvergesExponentially K Khat ∧
        ConvergesExponentially (fun t i ↦ Real.exp (K t i)) (fun i ↦ Real.exp (Khat i)) := by
  obtain ⟨Khat, hKhat, hKhat_uniq⟩ :=
    existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope hL
  exact ⟨Khat, hKhat, hKhat_uniq, fractionalCalabiFlow_global_of_equilibrium hKhat s K₀⟩

/-- Complete longtime behavior of the fractional combinatorial Calabi flow for any real exponent
`s : ℝ`: universal convergence implies $\widehat{L} \in \Omega$, and conversely $\widehat{L} \in
\Omega$ yields a unique generalized hyperbolic circle packing metric `(I₁, I₂, khat)` realizing
$\widehat{L}$ to which the unique global fractional Calabi flow trajectory converges exponentially
fast from every initial datum `K₀`. -/
theorem fractionalCalabiFlow_main_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (s : ℝ) (Lhat : V → ℝ) :
    ((∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
        IsFractionalCalabiFlowSol T s Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) →
      Lhat ∈ curvaturePolytope T) ∧
    (Lhat ∈ curvaturePolytope T →
      ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
        IsGenHypCirclePackingMetric I₁ I₂ khat ∧
        totalGeodesicCurvatureOfCurv T khat = Lhat ∧
        (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
          IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
          I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
        (fun i : V ↦ Real.exp (Khat i)) = khat ∧
        totalGeodesicCurvature T Khat = Lhat ∧
        (∀ K_eq : V → ℝ, totalGeodesicCurvature T K_eq = Lhat → K_eq = Khat) ∧
        ∀ K₀ : V → ℝ, ∃ K : ℝ → V → ℝ,
          IsFractionalCalabiFlowSol T s Lhat K₀ K ∧
          (∀ K' : ℝ → V → ℝ, IsFractionalCalabiFlowSol T s Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
          (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
          ConvergesExponentially K Khat ∧
          ConvergesExponentially (fun t i ↦ Real.exp (K t i)) khat) := by
  refine ⟨mem_curvaturePolytope_of_forall_fractionalCalabiFlow_converges, fun hL ↦ ?_⟩
  obtain ⟨Khat, hKhat, hKhat_uniq⟩ :=
    existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope hL
  obtain ⟨I₁, I₂, khat, ⟨hkhat_metric, hkhat_curv⟩, hkhat_uniq⟩ :=
    existsUnique_genHypCirclePackingMetric_of_mem_curvaturePolytope hL
  have hexp_eq : (fun i : V ↦ Real.exp (Khat i)) = khat := by
    have hexp_metric : IsGenHypCirclePackingMetric
        (hypercycleVerts fun i ↦ Real.exp (Khat i))
        (horocycleVerts fun i ↦ Real.exp (Khat i))
        (fun i ↦ Real.exp (Khat i)) :=
      isGenHypCirclePackingMetric_canonical fun i ↦ Real.exp_pos (Khat i)
    exact (hkhat_uniq _ _ _ ⟨hexp_metric, hKhat⟩).2.2
  refine ⟨I₁, I₂, khat, Khat, hkhat_metric, hkhat_curv, hkhat_uniq, hexp_eq, hKhat, hKhat_uniq,
    fun K₀ ↦ ?_⟩
  rw [← hexp_eq]
  exact fractionalCalabiFlow_global_of_equilibrium hKhat s K₀

/-- Characterization of `curvaturePolytope T` via universal convergence of the fractional
combinatorial Calabi flow. -/
theorem mem_curvaturePolytope_iff_forall_fractionalCalabiFlow_converges
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} (s : ℝ) {Lhat : V → ℝ} :
    Lhat ∈ curvaturePolytope T ↔
      ∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
        IsFractionalCalabiFlowSol T s Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim) := by
  refine ⟨fun hL K₀ ↦ ?_, mem_curvaturePolytope_of_forall_fractionalCalabiFlow_converges⟩
  obtain ⟨Khat, _, _, K, hsol, _, _, hconv, -⟩ :=
    fractionalCalabiFlow_global_exponential_convergence hL s K₀
  exact ⟨K, Khat, hsol, hconv.tendsto⟩

/-- If a global trajectory `K` of the combinatorial Calabi flow ($s = 1$) converges to `K_lim` as
$t \to +\infty$, then $L(K_{\mathrm{lim}}) = \widehat{L}$ and $\widehat{L} \in \Omega$. -/
theorem mem_curvaturePolytope_of_calabiFlow_tendsto {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat K₀ K_lim : V → ℝ} {K : ℝ → V → ℝ}
    (hsol : IsCalabiFlowSol T Lhat K₀ K) (hlim : Tendsto K atTop (𝓝 K_lim)) :
    totalGeodesicCurvature T K_lim = Lhat ∧ Lhat ∈ curvaturePolytope T :=
  mem_curvaturePolytope_of_fractionalCalabiFlow_tendsto
    (isFractionalCalabiFlowSol_one_iff.mpr hsol) hlim

/-- Necessity of $\widehat{L} \in \Omega$ when the combinatorial Calabi flow converges for every
initial log-curvature `K₀ : V → ℝ`. -/
theorem mem_curvaturePolytope_of_forall_calabiFlow_converges {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ}
    (hconv : ∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
      IsCalabiFlowSol T Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) :
    Lhat ∈ curvaturePolytope T :=
  mem_curvaturePolytope_of_forall_fractionalCalabiFlow_converges (s := 1) fun K₀ ↦ by
    obtain ⟨K, K_lim, hsol, hlim⟩ := hconv K₀
    exact ⟨K, K_lim, isFractionalCalabiFlowSol_one_iff.mpr hsol, hlim⟩

/-- Global existence, trajectory uniqueness, packing-energy monotonicity, and exponential
convergence of the combinatorial Calabi flow ($s = 1$) for any `Lhat ∈ curvaturePolytope T` and
initial log-curvature `K₀ : V → ℝ`. -/
theorem calabiFlow_global_exponential_convergence {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ} (hL : Lhat ∈ curvaturePolytope T) (K₀ : V → ℝ) :
    ∃ Khat : V → ℝ,
      totalGeodesicCurvature T Khat = Lhat ∧
      (∀ K_eq : V → ℝ, totalGeodesicCurvature T K_eq = Lhat → K_eq = Khat) ∧
      ∃ K : ℝ → V → ℝ,
        IsCalabiFlowSol T Lhat K₀ K ∧
        (∀ K' : ℝ → V → ℝ, IsCalabiFlowSol T Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
        (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
        ConvergesExponentially K Khat ∧
        ConvergesExponentially (fun t i ↦ Real.exp (K t i)) (fun i ↦ Real.exp (Khat i)) := by
  obtain ⟨Khat, hKhat, hKhat_uniq, K, hsol, huniq, hE_le, hconv_K, hconv_exp⟩ :=
    fractionalCalabiFlow_global_exponential_convergence hL 1 K₀
  exact ⟨Khat, hKhat, hKhat_uniq, K, isFractionalCalabiFlowSol_one_iff.mp hsol,
    fun K' hK' ↦ huniq K' (isFractionalCalabiFlowSol_one_iff.mpr hK'), hE_le, hconv_K, hconv_exp⟩

/-- Complete longtime behavior of the combinatorial Calabi flow ($s = 1$): universal convergence
implies $\widehat{L} \in \Omega$, and conversely $\widehat{L} \in \Omega$ yields a unique
generalized hyperbolic circle packing metric `(I₁, I₂, khat)` realizing $\widehat{L}$ to which the
unique global Calabi flow trajectory converges exponentially fast from every initial datum `K₀`. -/
theorem calabiFlow_main_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Lhat : V → ℝ) :
    ((∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
        IsCalabiFlowSol T Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) →
      Lhat ∈ curvaturePolytope T) ∧
    (Lhat ∈ curvaturePolytope T →
      ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
        IsGenHypCirclePackingMetric I₁ I₂ khat ∧
        totalGeodesicCurvatureOfCurv T khat = Lhat ∧
        (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
          IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
          I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
        (fun i : V ↦ Real.exp (Khat i)) = khat ∧
        totalGeodesicCurvature T Khat = Lhat ∧
        (∀ K_eq : V → ℝ, totalGeodesicCurvature T K_eq = Lhat → K_eq = Khat) ∧
        ∀ K₀ : V → ℝ, ∃ K : ℝ → V → ℝ,
          IsCalabiFlowSol T Lhat K₀ K ∧
          (∀ K' : ℝ → V → ℝ, IsCalabiFlowSol T Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
          (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
          ConvergesExponentially K Khat ∧
          ConvergesExponentially (fun t i ↦ Real.exp (K t i)) khat) := by
  refine ⟨mem_curvaturePolytope_of_forall_calabiFlow_converges, fun hL ↦ ?_⟩
  obtain ⟨I₁, I₂, khat, Khat, hk_m, hk_c, hk_u, hexp, hKhat, hKhat_u, hflow⟩ :=
    (fractionalCalabiFlow_main_theorem T 1 Lhat).2 hL
  refine ⟨I₁, I₂, khat, Khat, hk_m, hk_c, hk_u, hexp, hKhat, hKhat_u, fun K₀ ↦ ?_⟩
  obtain ⟨K, hsol, huniq, hE_le, hconv_K, hconv_exp⟩ := hflow K₀
  exact ⟨K, isFractionalCalabiFlowSol_one_iff.mp hsol,
    fun K' hK' ↦ huniq K' (isFractionalCalabiFlowSol_one_iff.mpr hK'), hE_le, hconv_K, hconv_exp⟩

/-- Characterization of `curvaturePolytope T` via universal convergence of the combinatorial Calabi
flow ($s = 1$). -/
theorem mem_curvaturePolytope_iff_forall_calabiFlow_converges
    {V : Type*} [Fintype V] [DecidableEq V] {T : TriangulatedSurface V} {Lhat : V → ℝ} :
    Lhat ∈ curvaturePolytope T ↔
      ∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
        IsCalabiFlowSol T Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim) := by
  simpa only [isFractionalCalabiFlowSol_one_iff] using
    mem_curvaturePolytope_iff_forall_fractionalCalabiFlow_converges (T := T) 1 (Lhat := Lhat)

/-- Global existence, trajectory uniqueness, packing-energy monotonicity, and exponential
convergence of the Ba–Hu–Sun combinatorial Ricci flow ($s = 0$ specialization) for any
`Lhat ∈ curvaturePolytope T` and initial log-curvature `K₀ : V → ℝ`. -/
theorem ricciFlow_global_exponential_convergence {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Lhat : V → ℝ} (hL : Lhat ∈ curvaturePolytope T) (K₀ : V → ℝ) :
    ∃ Khat : V → ℝ,
      totalGeodesicCurvature T Khat = Lhat ∧
      (∀ K_eq : V → ℝ, totalGeodesicCurvature T K_eq = Lhat → K_eq = Khat) ∧
      ∃ K : ℝ → V → ℝ,
        IsRicciFlowSol T Lhat K₀ K ∧
        (∀ K' : ℝ → V → ℝ, IsRicciFlowSol T Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
        (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
        ConvergesExponentially K Khat ∧
        ConvergesExponentially (fun t i ↦ Real.exp (K t i)) (fun i ↦ Real.exp (Khat i)) := by
  obtain ⟨Khat, hKhat, hKhat_uniq, K, hsol, huniq, hE_le, hconv_K, hconv_exp⟩ :=
    fractionalCalabiFlow_global_exponential_convergence hL 0 K₀
  exact ⟨Khat, hKhat, hKhat_uniq, K, isFractionalCalabiFlowSol_zero_iff.mp hsol,
    fun K' hK' ↦ huniq K' (isFractionalCalabiFlowSol_zero_iff.mpr hK'), hE_le, hconv_K, hconv_exp⟩

/-- Concrete non-vacuity benchmark on `tetrahedronSurface`: for the admissible horocycle curvature
profile $\widehat{L} \equiv 3 \in \Omega$, every fractional combinatorial Calabi flow ($s \in
\mathbb{R}$) from any initial log-curvature `K₀ : Fin 4 → ℝ` exists globally and converges
exponentially to the horocycle equilibrium `Khat = 0` (`khat = 1`). -/
theorem tetrahedron_fractionalCalabiFlow_horocycle_convergence (s : ℝ) (K₀ : Fin 4 → ℝ) :
    ∃ K : ℝ → Fin 4 → ℝ,
      IsFractionalCalabiFlowSol tetrahedronSurface s (fun _ ↦ 3) K₀ K ∧
      ConvergesExponentially K 0 ∧
      ConvergesExponentially (fun t i ↦ Real.exp (K t i)) (fun _ ↦ 1) := by
  obtain ⟨K, hsol, _, _, hconv_K, hconv_exp⟩ :=
    fractionalCalabiFlow_global_of_equilibrium totalGeodesicCurvature_tetrahedron_zero s K₀
  have h1 : (fun i : Fin 4 ↦ Real.exp ((0 : Fin 4 → ℝ) i)) = fun _ ↦ 1 := by ext i; simp
  rw [h1] at hconv_exp
  exact ⟨K, hsol, hconv_K, hconv_exp⟩

end GlobalExistenceAndConvergence

end Papers.arxiv_2309_08901
