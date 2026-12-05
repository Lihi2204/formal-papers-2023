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

/-!
# Combinatorial $p$-th Calabi Flow for Generalized Hyperbolic Circle Packings

Formalizes the discrete $p$-th Laplace operator $\Delta_p$, the shifted discrete $p$-th Calabi
operator $\Delta_p + A_i$, the combinatorial $p$-th Calabi flow, the $p = 2$ specialization and
constant-function discrepancy analysis, Lin–Zhang summation by parts, and global existence and
convergence on closed connected triangulated surfaces for Te Ba and Chao Zheng, *Combinatorial
curvature flows for generalized hyperbolic circle packings* (`arXiv:2309.08901v1`), proved under
standard Lean axioms.

## Main declarations

* `discretePLaplace`, `discretePLaplace_apply_eq`, `pCalabiOperator`, `pCalabiFlowField`,
  `IsPCalabiFlowSol`: the discrete $p$-th Laplace operator
  $(\Delta_p f)_i = \sum_{j \sim i} (-B_{ij}) |f_j - f_i|^{p - 2} (f_j - f_i)$, the shifted
  operator $(\Delta_p + A_i) f_i$, and global forward solutions on $[0, \infty)$ of the
  combinatorial $p$-th Calabi flow $K_i' = (\Delta_p + A_i)(L(K) - \widehat{L})_i$.
* `discretePLaplace_two`, `discretePLaplace_two_apply`, `discretePLaplace_const`,
  `pCalabiOperator_two_eq_neg_curvatureJacobian_mulVec`,
  `pCalabiFlowField_two_eq_neg_curvatureJacobian_mulVec`, `discretePLaplace_two_const_one_ne`,
  `tetrahedron_remark_1_6_counterexample`: at $p = 2$, $\Delta_2 = -\Lambda_B$ and
  $\Delta_2 + A = -\Lambda$, so the combinatorial $p$-th Calabi flow reduces to the combinatorial
  Calabi flow, while $\Delta_2 \mathbf{1} = 0 \ne A = -\Lambda \mathbf{1}$ on every triangulated
  surface (witnessed concretely on `tetrahedronSurface` at $K = 0$).
* `sum_mul_discretePLaplace`, `sum_mul_discretePLaplace_nonpos`, `discretePLaplace_eq_zero_iff`,
  `sum_mul_pCalabiOperator_eq`, `sum_mul_pCalabiOperator_nonpos`,
  `eq_zero_of_sum_mul_pCalabiOperator_eq_zero`, `pCalabiOperator_eq_zero_iff`: Lin–Zhang summation
  by parts $\sum_i f_i \Delta_p f_i = \frac{1}{2} \sum_i \sum_{j \sim i} B_{ij} |f_j - f_i|^p$ and
  strict dissipativity of $\Delta_p + A_i$ for $p > 1$.
* `continuous_pCalabiFlowField`, `contDiff_pCalabiFlowField_of_two_le`,
  `mem_curvaturePolytope_of_pCalabiFlow_tendsto`,
  `mem_curvaturePolytope_of_forall_pCalabiFlow_converges`, `tendsto_of_isPCalabiFlowSol`,
  `pCalabiFlow_global_convergence`, `pCalabiFlow_global_unique_convergence_of_two_le`,
  `pCalabiFlow_converges_iff_mem_curvaturePolytope`, `pCalabiFlow_main_theorem`: $C^0$ regularity
  for $p > 1$, $C^1$ regularity and trajectory uniqueness for $p \ge 2$, and equivalence between
  $\widehat{L} \in \Omega$ and longtime existence and convergence of the combinatorial $p$-th
  Calabi flow to the unique generalized hyperbolic circle packing metric realizing $\widehat{L}$.

## Source correspondence

Read against `paper_0915.tex`:
* Section 1.3 (lines 273–303, Definition 1.5 `\label{Def: PCF}`, Remark 1.6): $\Delta_p$,
  $(\Delta_p + A_i)(L - \widehat{L})_i$, and the
  $p = 2$ specialization.
* Section 1.3 (lines 308–316, `\label{Thm: main 1}` item (4)) and Section 3 (lines 575–672,
  Theorem 3.4 `\label{Thm: main 4}`, `\label{Eq: 6}`–`\label{Eq: 8}`): Lin–Zhang summation by
  parts, Lyapunov decay of $\mathcal{E}(K(t))$, and longtime existence and convergence for $p > 1$.

## Formalization Notes

* Remark 1.6 (lines 301–303 of `arXiv:2309.08901v1`) states that for $p = 2$, the discrete $p$-th
  Laplace operator reduces to the discrete Laplace operator
  $\Delta = -\Lambda$, and hence the combinatorial $p$-th Calabi flow
  reduces to the combinatorial Calabi flow. Because $\Lambda = -\Lambda_A + \Lambda_B$ with
  $A_i < 0$, at $p = 2$ one has $\Delta_2 = -\Lambda_B$, so $\Delta_2 \mathbf{1} = 0$ whereas
  $-\Lambda \mathbf{1} = A < 0$ (`discretePLaplace_two_const_one_ne`,
  `tetrahedron_remark_1_6_counterexample`). Instead, it is the shifted operator $\Delta_2 + A_i$
  appearing in Definition 1.5 that equals $-\Lambda$
  (`pCalabiOperator_two_eq_neg_curvatureJacobian_mulVec`), so the conclusion of Remark 1.6 that the
  combinatorial $2$-nd Calabi flow equals the combinatorial Calabi flow holds verbatim
  (`pCalabiFlowField_two_eq_neg_curvatureJacobian_mulVec`).
-/

@[expose] public section

open Filter Function Matrix Real Set
open DiscreteConformal (TriangulatedSurface tetrahedronSurface)
open scoped ContDiff Topology

namespace Papers.arxiv_2309_08901

/-! ### 1. Discrete $p$-th Laplace Operator and Combinatorial $p$-th Calabi Flow -/

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discrete $p$-th Laplace operator $\Delta_p$ associated to log-curvature coordinates `K` on a
triangulated surface `T`, mapping `f : V → ℝ` to
`i ↦ ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j) * signedPow p (f j - f i)`. -/
noncomputable def discretePLaplace (T : TriangulatedSurface V) (p : ℝ) (K f : V → ℝ) : V → ℝ :=
  fun i ↦ ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j) * signedPow p (f j - f i)

/-- Definitional unfolding of `discretePLaplace`. -/
lemma discretePLaplace_def (T : TriangulatedSurface V) (p : ℝ) (K f : V → ℝ) :
    discretePLaplace T p K f =
      fun i ↦ ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j) * signedPow p (f j - f i) :=
  rfl

/-- Coordinate evaluation of `discretePLaplace` in terms of `signedPow`. -/
lemma discretePLaplace_apply (T : TriangulatedSurface V) (p : ℝ) (K f : V → ℝ) (i : V) :
    discretePLaplace T p K f i =
      ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j) * signedPow p (f j - f i) :=
  rfl

/-- Explicit neighbor-sum formula
$(\Delta_p f)_i = \sum_{j \sim i} (-B_{ij}) |f_j - f_i|^{p - 2} (f_j - f_i)$ for the discrete
$p$-th Laplace operator. -/
theorem discretePLaplace_apply_eq (T : TriangulatedSurface V) (p : ℝ) (K f : V → ℝ) (i : V) :
    discretePLaplace T p K f i =
      ∑ j ∈ T.graph.neighborFinset i,
        (-edgeWeightB T K i j) * |f j - f i| ^ (p - 2) * (f j - f i) := by
  rw [discretePLaplace_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [signedPow_def, mul_assoc]

/-- Shifted discrete $p$-th Calabi operator $(\Delta_p + A_i) f_i = \Delta_p f_i + A_i(K) f_i$ on a
triangulated surface `T`. -/
noncomputable def pCalabiOperator (T : TriangulatedSurface V) (p : ℝ) (K f : V → ℝ) : V → ℝ :=
  fun i ↦ discretePLaplace T p K f i + vertWeightA T K i * f i

/-- Definitional unfolding of `pCalabiOperator`. -/
lemma pCalabiOperator_def (T : TriangulatedSurface V) (p : ℝ) (K f : V → ℝ) :
    pCalabiOperator T p K f = fun i ↦ discretePLaplace T p K f i + vertWeightA T K i * f i :=
  rfl

/-- Coordinate evaluation of `pCalabiOperator`. -/
lemma pCalabiOperator_apply (T : TriangulatedSurface V) (p : ℝ) (K f : V → ℝ) (i : V) :
    pCalabiOperator T p K f i = discretePLaplace T p K f i + vertWeightA T K i * f i :=
  rfl

/-- Vector field $K \mapsto (\Delta_p + A)(L(K) - \widehat{L})$ of the combinatorial $p$-th Calabi
flow for generalized hyperbolic circle packing metrics on `T`. -/
noncomputable def pCalabiFlowField (T : TriangulatedSurface V) (p : ℝ) (Lhat K : V → ℝ) : V → ℝ :=
  pCalabiOperator T p K (totalGeodesicCurvature T K - Lhat)

/-- Definitional unfolding of `pCalabiFlowField`. -/
lemma pCalabiFlowField_def (T : TriangulatedSurface V) (p : ℝ) (Lhat K : V → ℝ) :
    pCalabiFlowField T p Lhat K = pCalabiOperator T p K (totalGeodesicCurvature T K - Lhat) :=
  rfl

/-- Coordinate evaluation of `pCalabiFlowField`. -/
lemma pCalabiFlowField_apply (T : TriangulatedSurface V) (p : ℝ) (Lhat K : V → ℝ) (i : V) :
    pCalabiFlowField T p Lhat K i =
      discretePLaplace T p K (totalGeodesicCurvature T K - Lhat) i +
        vertWeightA T K i * (totalGeodesicCurvature T K i - Lhat i) :=
  rfl

/-- A curve `K : ℝ → V → ℝ` is a global forward solution on `[0, ∞)` of the combinatorial $p$-th
Calabi flow on `T` with prescribed total geodesic curvature `Lhat` and initial data `K₀`. -/
def IsPCalabiFlowSol (T : TriangulatedSurface V) (p : ℝ) (Lhat K₀ : V → ℝ)
    (K : ℝ → V → ℝ) : Prop :=
  IsGlobalFlowSol (pCalabiFlowField T p Lhat) K₀ K

/-- Definitional equality of `IsPCalabiFlowSol`. -/
lemma isPCalabiFlowSol_def (T : TriangulatedSurface V) (p : ℝ) (Lhat K₀ : V → ℝ)
    (K : ℝ → V → ℝ) :
    IsPCalabiFlowSol T p Lhat K₀ K = IsGlobalFlowSol (pCalabiFlowField T p Lhat) K₀ K :=
  rfl

/-- Equivalence between `IsPCalabiFlowSol` and `IsGlobalFlowSol (pCalabiFlowField T p Lhat)`. -/
@[simp, grind =]
theorem isPCalabiFlowSol_iff {T : TriangulatedSurface V} {p : ℝ} {Lhat K₀ : V → ℝ}
    {K : ℝ → V → ℝ} :
    IsPCalabiFlowSol T p Lhat K₀ K ↔ IsGlobalFlowSol (pCalabiFlowField T p Lhat) K₀ K :=
  Iff.rfl

end Definitions

/-! ### 2. Specialization at $p = 2$ and Constant-Function Discrepancy Analysis -/

section SpecializationTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every constant function lies in the kernel of `discretePLaplace T p K`. -/
@[simp]
theorem discretePLaplace_const (T : TriangulatedSurface V) (p : ℝ) (K : V → ℝ) (c : ℝ) :
    discretePLaplace T p K (fun _ ↦ c) = 0 := by
  ext i
  simp [discretePLaplace_apply]

/-- Evaluation of `discretePLaplace` on `0 : V → ℝ` is `0`. -/
@[simp, grind =]
theorem discretePLaplace_zero (T : TriangulatedSurface V) (p : ℝ) (K : V → ℝ) :
    discretePLaplace T p K 0 = 0 :=
  discretePLaplace_const T p K 0

/-- Evaluation of `pCalabiOperator` on `0 : V → ℝ` is `0`. -/
@[simp, grind =]
theorem pCalabiOperator_zero (T : TriangulatedSurface V) (p : ℝ) (K : V → ℝ) :
    pCalabiOperator T p K 0 = 0 := by
  ext i
  simp [pCalabiOperator_apply]

/-- At $p = 2$, the coordinate formula of `discretePLaplace` simplifies to the linear graph
difference sum $\sum_{j \sim i} (-B_{ij}) (f_j - f_i)$. -/
theorem discretePLaplace_two_apply (T : TriangulatedSurface V) (K f : V → ℝ) (i : V) :
    discretePLaplace T 2 K f i =
      ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j) * (f j - f i) := by
  simp [discretePLaplace_apply]

/-- At $p = 2$, the discrete $p$-th Laplace operator equals $-\Lambda_B$, i.e.
`discretePLaplace T 2 K f = -(matrixLambdaB T K *ᵥ f)`. -/
@[simp, grind =]
theorem discretePLaplace_two (T : TriangulatedSurface V) (K f : V → ℝ) :
    discretePLaplace T 2 K f = -(matrixLambdaB T K *ᵥ f) := by
  ext i
  rw [discretePLaplace_two_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), matrixLambdaB_apply, ite_eq_left rfl]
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
      rw [matrixLambdaB_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hji h), ite_eq_left hadj]
    · intro j hj hnot
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hna : ¬ T.graph.Adj i j := fun ha ↦ hnot ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha)
      rw [matrixLambdaB_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hji h),
        ite_eq_right_iff.mpr fun ha ↦ False.elim (hna ha), zero_mul]
  rw [herase, neg_mul, Finset.sum_mul]
  have hterm : ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j) * (f j - f i) =
      (∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * f i) -
        ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm]
  ring

/-- Repaired $p = 2$ operator identity: the shifted operator $\Delta_2 + A_i$ equals the discrete
Laplace operator $-\Lambda$, i.e. `pCalabiOperator T 2 K f = -(curvatureJacobian T K *ᵥ f)`. -/
theorem pCalabiOperator_two_eq_neg_curvatureJacobian_mulVec (T : TriangulatedSurface V)
    (K f : V → ℝ) :
    pCalabiOperator T 2 K f = -(curvatureJacobian T K *ᵥ f) := by
  ext i
  rw [pCalabiOperator_apply, discretePLaplace_two, curvatureJacobian_eq_neg_lambdaA_add_lambdaB,
    Matrix.add_mulVec, Matrix.neg_mulVec]
  simp only [Pi.neg_apply, Pi.add_apply, matrixLambdaA_def, Matrix.mulVec_diagonal]
  ring

/-- Relation $(\Delta_2 f)_i = -(\Lambda f)_i - A_i f_i$ between $\Delta_2$ and $-\Lambda$. -/
theorem discretePLaplace_two_apply_eq_neg_curvatureJacobian_sub (T : TriangulatedSurface V)
    (K f : V → ℝ) (i : V) :
    discretePLaplace T 2 K f i = -(curvatureJacobian T K *ᵥ f) i - vertWeightA T K i * f i := by
  have hi := congrFun (pCalabiOperator_two_eq_neg_curvatureJacobian_mulVec T K f) i
  rw [pCalabiOperator_apply, Pi.neg_apply] at hi
  linarith

/-- At $p = 2$, the combinatorial $p$-th Calabi flow vector field reduces to
`-(curvatureJacobian T K *ᵥ (totalGeodesicCurvature T K - Lhat))`. -/
theorem pCalabiFlowField_two_eq_neg_curvatureJacobian_mulVec (T : TriangulatedSurface V)
    (Lhat K : V → ℝ) :
    pCalabiFlowField T 2 Lhat K =
      -(curvatureJacobian T K *ᵥ (totalGeodesicCurvature T K - Lhat)) :=
  pCalabiOperator_two_eq_neg_curvatureJacobian_mulVec T K (totalGeodesicCurvature T K - Lhat)

/-- Action of $-\Lambda$ on the constant function `1` equals the vertex area-variation vector
`vertWeightA T K`. -/
theorem neg_curvatureJacobian_mulVec_const_one (T : TriangulatedSurface V) (K : V → ℝ) :
    -(curvatureJacobian T K *ᵥ (fun _ ↦ (1 : ℝ))) = vertWeightA T K := by
  rw [← pCalabiOperator_two_eq_neg_curvatureJacobian_mulVec]
  ext i
  rw [pCalabiOperator_apply, discretePLaplace_const, Pi.zero_apply, zero_add, mul_one]

/-- Coordinatewise strict negativity of `-(curvatureJacobian T K *ᵥ (fun _ ↦ 1))` at every vertex
`i : V`: while `discretePLaplace T 2 K (fun _ ↦ 1) i = 0`, one has
`(-(curvatureJacobian T K *ᵥ (fun _ ↦ 1))) i = vertWeightA T K i < 0`. -/
theorem neg_curvatureJacobian_mulVec_const_one_neg (T : TriangulatedSurface V) (K : V → ℝ) (i : V) :
    (-(curvatureJacobian T K *ᵥ (fun _ ↦ (1 : ℝ)))) i < 0 := by
  rw [neg_curvatureJacobian_mulVec_const_one]
  exact vertWeightA_neg T K i

/-- On every closed connected triangulated surface `T` and at every log-curvature configuration `K`,
the unshifted operator $\Delta_2$ differs from $-\Lambda$ on the constant function `fun _ ↦ 1`. -/
theorem discretePLaplace_two_const_one_ne (T : TriangulatedSurface V) (K : V → ℝ) :
    discretePLaplace T 2 K (fun _ ↦ (1 : ℝ)) ≠
      -(curvatureJacobian T K *ᵥ (fun _ ↦ (1 : ℝ))) := by
  obtain ⟨i⟩ := T.nonempty
  intro h
  have hi := congrFun h i
  rw [discretePLaplace_const, Pi.zero_apply, neg_curvatureJacobian_mulVec_const_one] at hi
  exact (vertWeightA_neg T K i).ne hi.symm

end SpecializationTwo

section TetrahedronCounterexample

/-- Concrete witness on `tetrahedronSurface` at $K = 0$ and $f \equiv 1$ showing that the unshifted
operator $\Delta_2$ does not coincide with $-\Lambda$. -/
theorem tetrahedron_remark_1_6_counterexample :
    discretePLaplace tetrahedronSurface 2 0 (fun _ ↦ (1 : ℝ)) ≠
      -(curvatureJacobian tetrahedronSurface 0 *ᵥ (fun _ ↦ (1 : ℝ))) :=
  discretePLaplace_two_const_one_ne tetrahedronSurface 0

end TetrahedronCounterexample

/-! ### 3. Lin–Zhang Summation by Parts and Strict Dissipativity -/

section SummationByParts

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_neighborFinset_eq_sum_univ_ite (T : TriangulatedSurface V) (g : V → V → ℝ) :
    (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, g i j) =
      ∑ i : V, ∑ j : V, if T.graph.Adj i j then g i j else 0 :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [SimpleGraph.mem_neighborFinset]

/-- Lin–Zhang summation-by-parts identity for the discrete $p$-th Laplace operator ($p > 1$):
$\sum_{i \in V} f_i \Delta_p f_i = \frac{1}{2} \sum_{i \in V} \sum_{j \sim i} B_{ij}
|f_j - f_i|^p$. -/
theorem sum_mul_discretePLaplace (T : TriangulatedSurface V) {p : ℝ} (hp : 1 < p) (K f : V → ℝ) :
    (∑ i : V, f i * discretePLaplace T p K f i) =
      (1 / 2) * ∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * |f j - f i| ^ p := by
  have h1 : (∑ i : V, f i * discretePLaplace T p K f i) =
      ∑ i : V, ∑ j ∈ T.graph.neighborFinset i,
        f i * ((-edgeWeightB T K i j) * signedPow p (f j - f i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [discretePLaplace_apply, Finset.mul_sum]
  have hswap :
      (∑ i : V, ∑ j ∈ T.graph.neighborFinset i,
        f i * ((-edgeWeightB T K i j) * signedPow p (f j - f i))) =
      ∑ i : V, ∑ j ∈ T.graph.neighborFinset i,
        (-f j) * ((-edgeWeightB T K i j) * signedPow p (f j - f i)) := by
    rw [sum_neighborFinset_eq_sum_univ_ite, sum_neighborFinset_eq_sum_univ_ite]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg_diff : f i - f j = -(f j - f i) := by ring
    by_cases hadj : T.graph.Adj i j
    · rw [ite_eq_left hadj.symm, ite_eq_left hadj, edgeWeightB_symm T K j i, hneg_diff,
        signedPow_neg]
      ring
    · have hadj' : ¬ T.graph.Adj j i := fun h ↦ hadj h.symm
      rw [ite_eq_right hadj', ite_eq_right hadj]
  have h2 : 2 * (∑ i : V, f i * discretePLaplace T p K f i) =
      ∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * |f j - f i| ^ p := by
    calc
      2 * (∑ i : V, f i * discretePLaplace T p K f i)
          = (∑ i : V, ∑ j ∈ T.graph.neighborFinset i,
              f i * ((-edgeWeightB T K i j) * signedPow p (f j - f i))) +
            (∑ i : V, ∑ j ∈ T.graph.neighborFinset i,
              (-f j) * ((-edgeWeightB T K i j) * signedPow p (f j - f i))) := by
                linarith [h1, hswap]
      _ = ∑ i : V, ∑ j ∈ T.graph.neighborFinset i,
            edgeWeightB T K i j * ((f j - f i) * signedPow p (f j - f i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * |f j - f i| ^ p := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_signedPow_eq_abs_rpow hp]
  linarith

/-- Nonpositivity $\sum_{i \in V} f_i \Delta_p f_i \le 0$ for every $p > 1$ and $f : V \to
\mathbb{R}$. -/
theorem sum_mul_discretePLaplace_nonpos (T : TriangulatedSurface V) {p : ℝ} (hp : 1 < p)
    (K f : V → ℝ) :
    (∑ i : V, f i * discretePLaplace T p K f i) ≤ 0 := by
  rw [sum_mul_discretePLaplace T hp K f]
  have hsum :
      (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * |f j - f i| ^ p) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦
      mul_nonpos_of_nonpos_of_nonneg
        (edgeWeightB_neg_of_mem_edges T K
          ((T.graph_adj_iff i j).mp ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj))).le
        (Real.rpow_nonneg (abs_nonneg _) p)
  linarith

/-- Kernel characterization for `discretePLaplace` ($p > 1$): if
$\sum_{i \in V} f_i \Delta_p f_i = 0$, then `f` is constant on `V`. -/
theorem exists_const_of_sum_mul_discretePLaplace_eq_zero (T : TriangulatedSurface V) {p : ℝ}
    (hp : 1 < p) {K f : V → ℝ}
    (h0 : (∑ i : V, f i * discretePLaplace T p K f i) = 0) :
    ∃ c : ℝ, f = fun _ ↦ c := by
  rw [sum_mul_discretePLaplace T hp K f] at h0
  have hsum0 :
      (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, (-edgeWeightB T K i j * |f j - f i| ^ p)) = 0 := by
    have hneg : (∑ i : V, ∑ j ∈ T.graph.neighborFinset i,
        (-edgeWeightB T K i j * |f j - f i| ^ p)) =
        -(∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * |f j - f i| ^ p) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    linarith
  have hterm_nn : ∀ (i : V), ∀ j ∈ T.graph.neighborFinset i,
      0 ≤ -edgeWeightB T K i j * |f j - f i| ^ p := fun i j hj ↦
    mul_nonneg (neg_nonneg.mpr (edgeWeightB_neg_of_mem_edges T K
      ((T.graph_adj_iff i j).mp ((SimpleGraph.mem_neighborFinset T.graph i j).mp hj))).le)
      (Real.rpow_nonneg (abs_nonneg _) p)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg (hterm_nn i)).mp hsum0
  have hedge_eq : ∀ i j : V, s(i, j) ∈ T.edges → f i = f j := fun i j he ↦ by
    have hj : j ∈ T.graph.neighborFinset i :=
      (SimpleGraph.mem_neighborFinset T.graph i j).mpr ((T.graph_adj_iff i j).mpr he)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg (hterm_nn i)).mp (hall i (Finset.mem_univ i)) j
      hj
    have hB_pos : 0 < -edgeWeightB T K i j := neg_pos.mpr (edgeWeightB_neg_of_mem_edges T K he)
    have hrpow0 : |f j - f i| ^ p = 0 :=
      (mul_eq_zero.mp hij0).resolve_left hB_pos.ne'
    by_contra hne
    have habs_pos : 0 < |f j - f i| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    exact (Real.rpow_pos_of_pos habs_pos p).ne' hrpow0
  obtain ⟨c, hc⟩ := T.exists_const_of_eq_on_edges f hedge_eq
  exact ⟨c, funext hc⟩

/-- For $p > 1$, `discretePLaplace T p K f = 0` holds if and only if `f` is constant on `V`. -/
theorem discretePLaplace_eq_zero_iff (T : TriangulatedSurface V) {p : ℝ} (hp : 1 < p)
    (K f : V → ℝ) :
    discretePLaplace T p K f = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  constructor
  · intro h
    refine exists_const_of_sum_mul_discretePLaplace_eq_zero T hp (K := K) ?_
    simp [h]
  · rintro ⟨c, rfl⟩
    exact discretePLaplace_const T p K c

private lemma sum_mul_pCalabiOperator_split (T : TriangulatedSurface V) (p : ℝ) (K f : V → ℝ) :
    (∑ i : V, f i * pCalabiOperator T p K f i) =
      (∑ i : V, f i * discretePLaplace T p K f i) + ∑ i : V, vertWeightA T K i * f i ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pCalabiOperator_apply]
  ring

/-- Energy-pairing identity for the shifted discrete $p$-th Calabi operator ($p > 1$):
$\sum_{i \in V} f_i (\Delta_p + A_i) f_i = \frac{1}{2} \sum_{i \in V} \sum_{j \sim i} B_{ij}
|f_j - f_i|^p + \sum_{i \in V} A_i f_i^2$. -/
theorem sum_mul_pCalabiOperator_eq (T : TriangulatedSurface V) {p : ℝ} (hp : 1 < p)
    (K f : V → ℝ) :
    (∑ i : V, f i * pCalabiOperator T p K f i) =
      (1 / 2) * (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * |f j - f i| ^ p) +
        ∑ i : V, vertWeightA T K i * f i ^ 2 := by
  rw [sum_mul_pCalabiOperator_split, sum_mul_discretePLaplace T hp K f]

/-- Matrix-form energy-pairing identity ($p > 1$):
$\sum_{i \in V} f_i (\Delta_p + A_i) f_i = \frac{1}{2} \sum_{i \in V} \sum_{j \sim i} B_{ij}
|f_j - f_i|^p + f^T \Lambda_A f$. -/
theorem sum_mul_pCalabiOperator_eq_dotProduct_matrixLambdaA (T : TriangulatedSurface V) {p : ℝ}
    (hp : 1 < p) (K f : V → ℝ) :
    (∑ i : V, f i * pCalabiOperator T p K f i) =
      (1 / 2) * (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T K i j * |f j - f i| ^ p) +
        f ⬝ᵥ (matrixLambdaA T K *ᵥ f) := by
  rw [sum_mul_pCalabiOperator_eq T hp K f]
  congr 1
  simp only [matrixLambdaA_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Dissipativity $\sum_{i \in V} f_i (\Delta_p + A_i) f_i \le 0$ for every $p > 1$ and
$f : V \to \mathbb{R}$. -/
theorem sum_mul_pCalabiOperator_nonpos (T : TriangulatedSurface V) {p : ℝ} (hp : 1 < p)
    (K f : V → ℝ) :
    (∑ i : V, f i * pCalabiOperator T p K f i) ≤ 0 := by
  rw [sum_mul_pCalabiOperator_split]
  have hA : (∑ i : V, vertWeightA T K i * f i ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonpos_of_nonneg (vertWeightA_neg T K i).le (sq_nonneg _)
  linarith [sum_mul_discretePLaplace_nonpos T hp K f]

/-- Strict dissipativity: for $p > 1$, $\sum_{i \in V} f_i (\Delta_p + A_i) f_i = 0$ implies
`f = 0`. -/
theorem eq_zero_of_sum_mul_pCalabiOperator_eq_zero (T : TriangulatedSurface V) {p : ℝ}
    (hp : 1 < p) {K f : V → ℝ}
    (h0 : (∑ i : V, f i * pCalabiOperator T p K f i) = 0) :
    f = 0 := by
  rw [sum_mul_pCalabiOperator_split] at h0
  have hA_le : (∑ i : V, vertWeightA T K i * f i ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonpos_of_nonneg (vertWeightA_neg T K i).le (sq_nonneg _)
  have hA_zero : (∑ i : V, (-vertWeightA T K i * f i ^ 2)) = 0 := by
    have hneg : (∑ i : V, (-vertWeightA T K i * f i ^ 2)) =
        -(∑ i : V, vertWeightA T K i * f i ^ 2) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    linarith [sum_mul_discretePLaplace_nonpos T hp K f]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (neg_nonneg.mpr (vertWeightA_neg T K i).le) (sq_nonneg _)).mp hA_zero
  ext i
  have hi := hall i (Finset.mem_univ i)
  have hpos : 0 < -vertWeightA T K i := neg_pos.mpr (vertWeightA_neg T K i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left hpos.ne')

/-- Trivial kernel of `pCalabiOperator` for $p > 1$: `pCalabiOperator T p K f = 0 ↔ f = 0`. -/
theorem pCalabiOperator_eq_zero_iff (T : TriangulatedSurface V) {p : ℝ} (hp : 1 < p)
    (K f : V → ℝ) :
    pCalabiOperator T p K f = 0 ↔ f = 0 := by
  constructor
  · intro h
    refine eq_zero_of_sum_mul_pCalabiOperator_eq_zero T hp (K := K) ?_
    simp [h]
  · rintro rfl
    exact pCalabiOperator_zero T p K

/-- Equilibrium characterization of `pCalabiFlowField` for $p > 1$:
`pCalabiFlowField T p Lhat K = 0 ↔ totalGeodesicCurvature T K = Lhat`. -/
theorem pCalabiFlowField_eq_zero_iff (T : TriangulatedSurface V) {p : ℝ} (hp : 1 < p)
    (Lhat K : V → ℝ) :
    pCalabiFlowField T p Lhat K = 0 ↔ totalGeodesicCurvature T K = Lhat := by
  rw [pCalabiFlowField_def, pCalabiOperator_eq_zero_iff T hp, sub_eq_zero]

end SummationByParts

/-! ### 4. Regularity, $p \ge 2$ Uniqueness, and Global Existence and Convergence -/

section FlowConvergence

private lemma continuous_sum_finset {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {g : α → X → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous (fun x ↦ ∑ a ∈ s, g a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a₀ s' ha₀ ih =>
    simp_rw [Finset.sum_insert ha₀]
    exact (hg a₀ (Finset.mem_insert_self a₀ s')).add
      (ih fun a ha ↦ hg a (Finset.mem_insert_of_mem ha))

private lemma tendsto_exp_of_tendsto {V : Type*} {K : ℝ → V → ℝ} {Khat : V → ℝ}
    (hlim : Tendsto K atTop (𝓝 Khat)) :
    Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 (fun i ↦ Real.exp (Khat i))) :=
  tendsto_pi_nhds.mpr fun i ↦
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hlim i)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Continuity of `pCalabiFlowField T p Lhat` on `V → ℝ` for every $p > 1$. -/
theorem continuous_pCalabiFlowField (T : TriangulatedSurface V) (Lhat : V → ℝ) {p : ℝ}
    (hp : 1 < p) :
    Continuous (pCalabiFlowField T p Lhat) := by
  rw [continuous_pi_iff]
  intro i
  simp only [pCalabiFlowField_apply, discretePLaplace_apply, Pi.sub_apply]
  refine (continuous_sum_finset _ fun j _ ↦ ?_).add ?_
  · refine (contDiff_edgeWeightB T i j).continuous.neg.mul ((continuous_signedPow hp).comp ?_)
    exact ((contDiff_totalGeodesicCurvature_apply T j).continuous.sub continuous_const).sub
      ((contDiff_totalGeodesicCurvature_apply T i).continuous.sub continuous_const)
  · exact (contDiff_vertWeightA_apply T i).continuous.mul
      ((contDiff_totalGeodesicCurvature_apply T i).continuous.sub continuous_const)

/-- Continuous differentiability ($C^1$) of `pCalabiFlowField T p Lhat` on `V → ℝ` for every
$p \ge 2$. -/
theorem contDiff_pCalabiFlowField_of_two_le (T : TriangulatedSurface V) (Lhat : V → ℝ) {p : ℝ}
    (hp : 2 ≤ p) :
    ContDiff ℝ 1 (pCalabiFlowField T p Lhat) := by
  rw [contDiff_pi]
  intro i
  simp only [pCalabiFlowField_apply, discretePLaplace_apply, Pi.sub_apply]
  refine (ContDiff.sum fun j _ ↦ ?_).add ?_
  · refine ((contDiff_edgeWeightB T i j).of_le (by simp)).neg.mul
      ((contDiff_signedPow_of_two_le hp).comp ?_)
    exact (((contDiff_totalGeodesicCurvature_apply T j).of_le (by simp)).sub contDiff_const).sub
      (((contDiff_totalGeodesicCurvature_apply T i).of_le (by simp)).sub contDiff_const)
  · exact ((contDiff_vertWeightA_apply T i).of_le (by simp)).mul
      (((contDiff_totalGeodesicCurvature_apply T i).of_le (by simp)).sub contDiff_const)

/-- If a global forward solution `K` of the combinatorial $p$-th Calabi flow ($p > 1$) converges to
`K_lim` as $t \to +\infty$, then `K_lim` realizes the prescribed total geodesic curvature `Lhat`
and `Lhat ∈ curvaturePolytope T`. -/
theorem mem_curvaturePolytope_of_pCalabiFlow_tendsto {T : TriangulatedSurface V} {p : ℝ}
    {Lhat K₀ K_lim : V → ℝ} {K : ℝ → V → ℝ} (hp : 1 < p)
    (hsol : IsPCalabiFlowSol T p Lhat K₀ K) (hlim : Tendsto K atTop (𝓝 K_lim)) :
    totalGeodesicCurvature T K_lim = Lhat ∧ Lhat ∈ curvaturePolytope T := by
  have hzero :=
    apply_limit_eq_zero_of_isGlobalFlowSol_tendsto (continuous_pCalabiFlowField T Lhat hp) hsol hlim
  have hcurv : totalGeodesicCurvature T K_lim = Lhat :=
    (pCalabiFlowField_eq_zero_iff T hp Lhat K_lim).mp hzero
  exact ⟨hcurv, hcurv ▸ totalGeodesicCurvature_mem_curvaturePolytope T K_lim⟩

/-- Necessity of the admissible polytope condition $\widehat{L} \in \Omega$: if for every initial
datum `K₀ : V → ℝ` there exists a convergent global forward solution of the combinatorial $p$-th
Calabi flow ($p > 1$), then `Lhat ∈ curvaturePolytope T`. -/
theorem mem_curvaturePolytope_of_forall_pCalabiFlow_converges {T : TriangulatedSurface V} {p : ℝ}
    {Lhat : V → ℝ} (hp : 1 < p)
    (hconv : ∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
      IsPCalabiFlowSol T p Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) :
    Lhat ∈ curvaturePolytope T := by
  obtain ⟨K, K_lim, hsol, hlim⟩ := hconv 0
  exact (mem_curvaturePolytope_of_pCalabiFlow_tendsto hp hsol hlim).2

private lemma hasFDerivAt_packingEnergy_of_eq (T : TriangulatedSurface V) {Khat Lhat : V → ℝ}
    (hKhat : totalGeodesicCurvature T Khat = Lhat) (K : V → ℝ) :
    HasFDerivAt (packingEnergy T Khat)
      (∑ i : V, (totalGeodesicCurvature T K i - Lhat i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) K := by
  simpa only [hKhat] using hasFDerivAt_packingEnergy T Khat K

/-- Explicit Lyapunov derivative and monotonicity of the shifted packing energy $\mathcal{E}(K(t))$
along any global forward solution of the combinatorial $p$-th Calabi flow ($p > 1$). -/
theorem lyapunov_packingEnergy_of_isPCalabiFlowSol {T : TriangulatedSurface V} {p : ℝ}
    {Lhat Khat K₀ : V → ℝ} {K : ℝ → V → ℝ} (hp : 1 < p)
    (hKhat : totalGeodesicCurvature T Khat = Lhat) (hsol : IsPCalabiFlowSol T p Lhat K₀ K) :
    (∀ t ≥ 0, HasDerivWithinAt (packingEnergy T Khat ∘ K)
      ((1 / 2) * (∑ i : V, ∑ j ∈ T.graph.neighborFinset i, edgeWeightB T (K t) i j *
          |((totalGeodesicCurvature T (K t) j - Lhat j) -
            (totalGeodesicCurvature T (K t) i - Lhat i))| ^ p) +
        ∑ i : V, vertWeightA T (K t) i * (totalGeodesicCurvature T (K t) i - Lhat i) ^ 2)
      (Set.Ici 0) t) ∧
      AntitoneOn (packingEnergy T Khat ∘ K) (Set.Ici 0) ∧
      ∀ t ≥ 0, 0 ≤ packingEnergy T Khat (K t) ∧
        packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀ := by
  obtain ⟨hderiv, hanti, hle⟩ := lyapunov_antitoneOn_of_isGlobalFlowSol hsol
    (hasFDerivAt_packingEnergy_of_eq T hKhat)
    (fun x ↦ sum_mul_pCalabiOperator_nonpos T hp x (totalGeodesicCurvature T x - Lhat))
  refine ⟨fun t ht ↦ ?_, hanti, fun t ht ↦ ⟨packingEnergy_nonneg T Khat (K t), hle t ht⟩⟩
  refine (hderiv t ht).congr_deriv ?_
  simpa only [pCalabiFlowField_def, Pi.sub_apply] using
    sum_mul_pCalabiOperator_eq T hp (K t) (totalGeodesicCurvature T (K t) - Lhat)

/-- Universal convergence of every global forward solution of the combinatorial $p$-th Calabi flow
($p > 1$): whenever `totalGeodesicCurvature T Khat = Lhat`, any solution `K` starting at `K₀`
satisfies `K t → Khat` and `exp (K t ·) → exp (Khat ·)` as $t \to +\infty$. -/
theorem tendsto_of_isPCalabiFlowSol {T : TriangulatedSurface V} {p : ℝ} {Lhat Khat K₀ : V → ℝ}
    {K : ℝ → V → ℝ} (hp : 1 < p) (hKhat : totalGeodesicCurvature T Khat = Lhat)
    (hsol : IsPCalabiFlowSol T p Lhat K₀ K) :
    Tendsto K atTop (𝓝 Khat) ∧
      Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 (fun i ↦ Real.exp (Khat i))) := by
  have hlim : Tendsto K atTop (𝓝 Khat) :=
    tendsto_of_isGlobalFlowSol_strict_lyapunov hsol
      (continuous_pCalabiFlowField T Lhat hp)
      (hasFDerivAt_packingEnergy_of_eq T hKhat)
      ((contDiff_totalGeodesicCurvature T).continuous.sub continuous_const)
      (packingEnergy_self T Khat)
      (fun _ hx ↦ packingEnergy_pos_of_ne T hx)
      (isCompact_sublevel_packingEnergy T Khat (packingEnergy T Khat K₀))
      (fun x ↦ sum_mul_pCalabiOperator_nonpos T hp x (totalGeodesicCurvature T x - Lhat))
      fun x hx0 ↦ by
        have hsub0 := eq_zero_of_sum_mul_pCalabiOperator_eq_zero T hp hx0
        exact totalGeodesicCurvature_injective T ((sub_eq_zero.mp hsub0).trans hKhat.symm)
  exact ⟨hlim, tendsto_exp_of_tendsto hlim⟩

/-- Global existence and convergence on `[0, ∞)` of the combinatorial $p$-th Calabi flow for every
$p > 1$ and initial datum `K₀ : V → ℝ` when `Lhat ∈ curvaturePolytope T`. -/
theorem pCalabiFlow_global_convergence {T : TriangulatedSurface V} {p : ℝ} {Lhat : V → ℝ}
    (hp : 1 < p) (hL : Lhat ∈ curvaturePolytope T) (K₀ : V → ℝ) :
    ∃ Khat : V → ℝ, totalGeodesicCurvature T Khat = Lhat ∧
      (∀ K_eq : V → ℝ, totalGeodesicCurvature T K_eq = Lhat → K_eq = Khat) ∧
      ∃ K : ℝ → V → ℝ, IsPCalabiFlowSol T p Lhat K₀ K ∧
        (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
        Tendsto K atTop (𝓝 Khat) ∧
        Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 (fun i ↦ Real.exp (Khat i))) := by
  obtain ⟨Khat, hKhat_eq, hKhat_uniq⟩ :=
    existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope hL
  obtain ⟨K, hsol, henergy⟩ := exists_isGlobalFlowSol_of_continuous_lyapunov
    (continuous_pCalabiFlowField T Lhat hp)
    (hasFDerivAt_packingEnergy_of_eq T hKhat_eq)
    (isCompact_sublevel_packingEnergy T Khat (packingEnergy T Khat K₀))
    fun x ↦ sum_mul_pCalabiOperator_nonpos T hp x (totalGeodesicCurvature T x - Lhat)
  rcases tendsto_of_isPCalabiFlowSol hp hKhat_eq hsol with ⟨hlim, hexp⟩
  exact ⟨Khat, hKhat_eq, hKhat_uniq, K, hsol, henergy, hlim, hexp⟩

/-- Global existence, ODE trajectory uniqueness on `[0, ∞)`, and convergence of the combinatorial
$p$-th Calabi flow in the $C^1$ regime $p \ge 2$ when `Lhat ∈ curvaturePolytope T`. -/
theorem pCalabiFlow_global_unique_convergence_of_two_le {T : TriangulatedSurface V} {p : ℝ}
    {Lhat : V → ℝ} (hp : 2 ≤ p) (hL : Lhat ∈ curvaturePolytope T) (K₀ : V → ℝ) :
    ∃ Khat : V → ℝ, totalGeodesicCurvature T Khat = Lhat ∧
      (∀ K_eq : V → ℝ, totalGeodesicCurvature T K_eq = Lhat → K_eq = Khat) ∧
      ∃ K : ℝ → V → ℝ, IsPCalabiFlowSol T p Lhat K₀ K ∧
        (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
        (∀ K' : ℝ → V → ℝ, IsPCalabiFlowSol T p Lhat K₀ K' → ∀ t ≥ 0, K' t = K t) ∧
        Tendsto K atTop (𝓝 Khat) ∧
        Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 (fun i ↦ Real.exp (Khat i))) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨Khat, hKhat_eq, hKhat_uniq⟩ :=
    existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope hL
  obtain ⟨K, hsol, henergy, huniq⟩ := existsUnique_isGlobalFlowSol_of_contDiff_lyapunov
    (contDiff_pCalabiFlowField_of_two_le T Lhat hp)
    (hasFDerivAt_packingEnergy_of_eq T hKhat_eq)
    (isCompact_sublevel_packingEnergy T Khat (packingEnergy T Khat K₀))
    fun x ↦ sum_mul_pCalabiOperator_nonpos T hp1 x (totalGeodesicCurvature T x - Lhat)
  rcases tendsto_of_isPCalabiFlowSol hp1 hKhat_eq hsol with ⟨hlim, hexp⟩
  exact ⟨Khat, hKhat_eq, hKhat_uniq, K, hsol, henergy, huniq, hlim, hexp⟩

/-- Equivalence between `Lhat ∈ curvaturePolytope T` and universal-initial-data convergence of the
combinatorial $p$-th Calabi flow ($p > 1$). -/
theorem pCalabiFlow_converges_iff_mem_curvaturePolytope (T : TriangulatedSurface V)
    (Lhat : V → ℝ) {p : ℝ} (hp : 1 < p) :
    (∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
      IsPCalabiFlowSol T p Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) ↔
    Lhat ∈ curvaturePolytope T := by
  refine ⟨mem_curvaturePolytope_of_forall_pCalabiFlow_converges hp, fun hL K₀ ↦ ?_⟩
  obtain ⟨Khat, -, -, K, hsol, -, hlim, -⟩ := pCalabiFlow_global_convergence hp hL K₀
  exact ⟨K, Khat, hsol, hlim⟩

/-- Complete longtime existence, convergence, and rigidity theorem for the combinatorial $p$-th
Calabi flow ($p > 1$):
1. If for every initial datum `K₀` there exists a convergent global forward solution, then
   `Lhat ∈ curvaturePolytope T`.
2. Conversely, if `Lhat ∈ curvaturePolytope T`, then there exists a unique generalized hyperbolic
   circle packing metric `(I₁, I₂, khat)` (with log-curvatures `Khat` satisfying
   `khat i = exp (Khat i)`) realizing total geodesic curvature `Lhat`, and for every initial datum
   `K₀ : V → ℝ`, a global forward solution exists on `[0, ∞)` and every global forward solution
   converges to `Khat` (with curvatures `exp (K t ·)` converging to `khat`). -/
theorem pCalabiFlow_main_theorem (T : TriangulatedSurface V) (Lhat : V → ℝ) {p : ℝ}
    (hp : 1 < p) :
    ((∀ K₀ : V → ℝ, ∃ (K : ℝ → V → ℝ) (K_lim : V → ℝ),
        IsPCalabiFlowSol T p Lhat K₀ K ∧ Tendsto K atTop (𝓝 K_lim)) →
      Lhat ∈ curvaturePolytope T) ∧
    (Lhat ∈ curvaturePolytope T →
      ∃ (I₁ I₂ : Finset V) (khat Khat : V → ℝ),
        IsGenHypCirclePackingMetric I₁ I₂ khat ∧
        (∀ i : V, khat i = Real.exp (Khat i)) ∧
        totalGeodesicCurvature T Khat = Lhat ∧
        totalGeodesicCurvatureOfCurv T khat = Lhat ∧
        (∀ (I₁' I₂' : Finset V) (k' : V → ℝ),
          IsGenHypCirclePackingMetric I₁' I₂' k' ∧ totalGeodesicCurvatureOfCurv T k' = Lhat →
            I₁' = I₁ ∧ I₂' = I₂ ∧ k' = khat) ∧
        (∀ K₀ : V → ℝ,
          (∃ K : ℝ → V → ℝ, IsPCalabiFlowSol T p Lhat K₀ K ∧
            (∀ t ≥ 0, packingEnergy T Khat (K t) ≤ packingEnergy T Khat K₀) ∧
            Tendsto K atTop (𝓝 Khat) ∧
            Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 khat)) ∧
          (∀ K : ℝ → V → ℝ, IsPCalabiFlowSol T p Lhat K₀ K →
            Tendsto K atTop (𝓝 Khat) ∧
            Tendsto (fun t i ↦ Real.exp (K t i)) atTop (𝓝 khat)))) := by
  refine ⟨mem_curvaturePolytope_of_forall_pCalabiFlow_converges hp, fun hL ↦ ?_⟩
  obtain ⟨Khat, hKhat_eq, hKhat_uniq⟩ :=
    existsUnique_totalGeodesicCurvature_of_mem_curvaturePolytope hL
  let khat : V → ℝ := fun i ↦ Real.exp (Khat i)
  have hkhat_metric : IsGenHypCirclePackingMetric (hypercycleVerts khat) (horocycleVerts khat)
      khat :=
    isGenHypCirclePackingMetric_canonical fun i ↦ Real.exp_pos (Khat i)
  refine ⟨hypercycleVerts khat, horocycleVerts khat, khat, Khat, hkhat_metric, fun _ ↦ rfl,
    hKhat_eq, hKhat_eq, fun I₁' I₂' k' ⟨hk'_metric, hk'_eq⟩ ↦ ?_, fun K₀ ↦ ?_⟩
  · let K' : V → ℝ := fun i ↦ Real.log (k' i)
    have hexp_K' : (fun i : V ↦ Real.exp (K' i)) = k' :=
      funext fun i ↦ Real.exp_log (hk'_metric.2.1 i)
    have hK'_curv : totalGeodesicCurvature T K' = Lhat := by
      rw [totalGeodesicCurvature_def, hexp_K']
      exact hk'_eq
    have hKK' : K' = Khat := hKhat_uniq K' hK'_curv
    have hkk' : k' = khat := by rw [← hexp_K', hKK']
    rcases hk'_metric.eq_canonical with ⟨rfl, rfl, -⟩
    rw [hkk']
    exact ⟨rfl, rfl, rfl⟩
  · constructor
    · obtain ⟨Khat', hKhat'_eq, -, K, hsol, henergy, hlim, hexp⟩ :=
        pCalabiFlow_global_convergence hp hL K₀
      have hEq : Khat' = Khat := hKhat_uniq Khat' hKhat'_eq
      subst hEq
      exact ⟨K, hsol, henergy, hlim, hexp⟩
    · intro K hsol
      exact tendsto_of_isPCalabiFlowSol hp hKhat_eq hsol

end FlowConvergence

end Papers.arxiv_2309_08901
