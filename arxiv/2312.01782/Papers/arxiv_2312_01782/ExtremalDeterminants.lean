module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.ResolventCriterion
public import Papers.arxiv_2312_01782.StronglySymmetricResolvent

/-!
# Stationary Spectral Determinants of Cotangent Laplacians at Equilateral Metrics

Formalization of the main variational theorems from Hafemann and Vertman, *Extremals of
determinants for Laplacians on discrete surfaces* (`arXiv:2312.01782`). General
resolvent-constancy stationary-point criteria live in
`Papers.arxiv_2312_01782.ResolventCriterion`; concrete surface instantiations, Cayley--Menger
local realizability, and source discrepancy counterexamples live in
`Papers.arxiv_2312_01782.CompleteSurfaces`, `Papers.arxiv_2312_01782.SymmetricSurfaces`,
`Papers.arxiv_2312_01782.CayleyMengerRealizability`, and
`Papers.arxiv_2312_01782.SourceErrata`.

## Main declarations

* `discreteGaussianCurvature_eq_combinatorialCurvature`,
  `discreteGaussianCurvature_const_of_regular`, `discreteGaussianCurvature_const_of_complete`,
  `discreteGaussianCurvature_const_of_isStronglySymmetric`: bridge to
  `DiscreteConformal.TriangulatedSurface.combinatorialCurvature` and constancy of discrete
  Gaussian curvature at equilateral metrics on regular, complete, and strongly symmetric
  triangulations (Theorem 1.2, footnote 1).
* `stationary_log_det_cotanLaplacian_complete`, `stationary_det_cotanLaplacian_complete`,
  `stationary_log_det_normCotanLaplacian_complete`, `stationary_det_normCotanLaplacian_complete`:
  Theorems 1.2 / 5.1 — equilateral metrics are critical points of
  $\log \det' \Delta_{\mathrm{cot}}$, $\det' \Delta_{\mathrm{cot}}$,
  $\log \det' \Delta'_{\mathrm{cot}}$, and $\det' \Delta'_{\mathrm{cot}}$ on closed triangulations
  with complete 1-skeletons.
* `stationary_log_det_cotanLaplacian_stronglySymmetric`,
  `stationary_det_cotanLaplacian_stronglySymmetric`,
  `stationary_log_det_normCotanLaplacian_stronglySymmetric`,
  `stationary_det_normCotanLaplacian_stronglySymmetric`: Theorems 1.3 / 6.1 — extension to closed
  triangulations with strongly symmetric 1-skeletons.

## Source correspondence (`HafVer-final.tex`)

* Section 1 (Theorem 1.2, footnote 1) & Section 5 (Theorem `\ref{main1}` / `\ref{sphth}`):
  `discreteGaussianCurvature_const_of_complete`, `stationary_log_det_cotanLaplacian_complete`,
  `stationary_det_cotanLaplacian_complete`, `stationary_log_det_normCotanLaplacian_complete`,
  `stationary_det_normCotanLaplacian_complete`.
* Section 1 (Theorem 1.3) & Section 6 (Theorem `\ref{main2}` / `\ref{incomplete-th}`):
  `discreteGaussianCurvature_const_of_isStronglySymmetric`,
  `stationary_log_det_cotanLaplacian_stronglySymmetric`,
  `stationary_det_cotanLaplacian_stronglySymmetric`,
  `stationary_log_det_normCotanLaplacian_stronglySymmetric`,
  `stationary_det_normCotanLaplacian_stronglySymmetric`.

## Formalization Notes

None in the theorem statements of this module (see `SourceErrata` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2312_01782

open Filter Set Topology
open scoped Matrix

/-! ### Resolvent Constancy and Degree Regularity Helpers -/

section ResolventHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eventually_resolventConst_of_isStronglySymmetric
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsStronglySymmetric G) (a b : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, ((a + δ) • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ)⁻¹ i i = x₀) ∧
        (∀ i j : V, G.Adj i j →
          ((a + δ) • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ)⁻¹ i j = x₁) := by
  obtain ⟨S, hS, hinv⟩ := exists_functions_inv_eq_real hG b
  exact (eventually_notMem_finite_add hS a).mono fun δ hδ ↦
    let ⟨_, x₀, x₁, hx₀, hx₁⟩ := hinv (a + δ) hδ
    ⟨x₀, x₁, hx₀, hx₁⟩

private lemma eventually_resolventConst_of_complete
    (G : SimpleGraph V) [DecidableRel G.Adj] (hK : ∀ i j : V, i ≠ j → G.Adj i j) (a b : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, ((a + δ) • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ)⁻¹ i i = x₀) ∧
        (∀ i j : V, G.Adj i j →
          ((a + δ) • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ)⁻¹ i j = x₁) := by
  let S : Set ℝ := {b, -(↑(Fintype.card V) - 1) * b}
  have hS : S.Finite := (Set.finite_singleton _).insert b
  refine (eventually_notMem_finite_add hS a).mono fun δ hδ ↦ ?_
  let B : Matrix V V ℝ := (a + δ) • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ
  have hdiag : ∀ i : V, B i i = a + δ := fun i ↦ by simp [B]
  have hoff : ∀ i j : V, i ≠ j → B i j = b := fun i j hij ↦ by
    have hadj := hK i j hij
    simp [B, hij, hadj]
  have hd : ((a + δ) - b) * ((a + δ) + (↑(Fintype.card V) - 1) * b) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ hδ (h ▸ Or.inl rfl)) fun h ↦ hδ ?_
    have heq : a + δ = -(↑(Fintype.card V) - 1) * b := by linarith
    rw [heq]; simp [S]
  obtain ⟨hinv0, hinv1⟩ := inv_eq_of_const_diag_offDiag B (a + δ) b hdiag hoff hd
  exact ⟨_, _, hinv0, fun i j hadj ↦ hinv1 i j (G.ne_of_adj hadj)⟩

private lemma regular_of_complete (T : DiscreteConformal.TriangulatedSurface V)
    (hK : ∀ i j : V, i ≠ j → T.graph.Adj i j) :
    ∀ i : V, T.graph.degree i = Fintype.card V - 1 := fun i ↦ by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    show T.graph.neighborFinset i = Finset.univ.erase i from by
      ext j; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact ⟨fun hadj ↦ (T.graph.ne_of_adj hadj).symm, fun hij ↦ hK i j hij.symm⟩,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

omit [DecidableEq V] in
private lemma regular_of_isStronglySymmetric (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsStronglySymmetric G) : ∃ d : ℕ, ∀ i : V, G.degree i = d := by
  classical
  have := isRegularOfDegree_alphaParam hG
  exact ⟨alphaParam G 1 0, fun i ↦ by convert this i⟩

private lemma eventually_resolventConst_cotanLaplacian_of_const
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {d : ℕ} (hdeg : ∀ i : V, T.graph.degree i = d)
    (hres : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, (((d : ℝ) * (2 / Real.sqrt 3) + δ) • (1 : Matrix V V ℝ) +
          (-(2 / Real.sqrt 3)) • T.graph.adjMatrix ℝ)⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (((d : ℝ) * (2 / Real.sqrt 3) + δ) • (1 : Matrix V V ℝ) +
            (-(2 / Real.sqrt 3)) • T.graph.adjMatrix ℝ)⁻¹ i j = x₁)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, (cotanLaplacian T l + δ • (1 : Matrix V V ℝ))⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (cotanLaplacian T l + δ • (1 : Matrix V V ℝ))⁻¹ i j = x₁) := by
  have hL0 := cotanLaplacian_eq_smul_add_smul_adjMatrix T l hang hdeg
  refine hres.mono fun δ ⟨x₀, x₁, hx₀, hx₁⟩ ↦ ?_
  have hB : ((d : ℝ) * (2 / Real.sqrt 3) + δ) • (1 : Matrix V V ℝ) +
      (-(2 / Real.sqrt 3)) • T.graph.adjMatrix ℝ = cotanLaplacian T l + δ • 1 := by
    rw [hL0]; module
  rw [hB] at hx₀ hx₁
  exact ⟨x₀, x₁, hx₀, hx₁⟩

end ResolventHelpers

/-! ### Main Theorems: Criticality of Equilateral Metrics on Complete & Strongly Symmetric -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bridge between `discreteGaussianCurvature` and
`DiscreteConformal.TriangulatedSurface.combinatorialCurvature` applied to `faceAngleAt`. -/
theorem discreteGaussianCurvature_eq_combinatorialCurvature
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) (i : V) :
    discreteGaussianCurvature T l i =
      T.combinatorialCurvature (fun f _ v _ ↦ faceAngleAt T l f v) i := by
  rw [discreteGaussianCurvature_def,
    DiscreteConformal.TriangulatedSurface.combinatorialCurvature_def,
    DiscreteConformal.TriangulatedSurface.coneAngle_def, T.facesAt_def, Finset.sum_filter,
    ← Finset.sum_attach]
  refine congrArg (2 * Real.pi - ·) (Finset.sum_congr rfl fun f _ ↦ ?_)
  split_ifs <;> rfl

/-- At any edge-length assignment inducing angle $\pi / 3$ at every triangle corner on a
`d`-regular closed triangulated surface, the discrete Gaussian curvature is constant at all
vertices and equals $2\pi - d \cdot \pi / 3$. -/
theorem discreteGaussianCurvature_const_of_regular
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {d : ℕ} (hdeg : ∀ i : V, T.graph.degree i = d) (i : V) :
    discreteGaussianCurvature T l i = 2 * Real.pi - (d : ℝ) * (Real.pi / 3) := by
  rw [discreteGaussianCurvature_def,
    Finset.sum_congr rfl fun f hf ↦ hang f ((T.mem_facesAt_iff i f).mp hf).1
      i ((T.mem_facesAt_iff i f).mp hf).2,
    Finset.sum_const, nsmul_eq_mul, T.facesAt_card_eq_degree i, hdeg i]

/-- At any edge-length assignment inducing angle $\pi / 3$ at every triangle corner on a closed
triangulated surface with complete 1-skeleton, the discrete Gaussian curvature is constant at all
vertices and equals $2\pi - (|V| - 1) \cdot \pi / 3$. -/
theorem discreteGaussianCurvature_const_of_complete
    (T : DiscreteConformal.TriangulatedSurface V)
    (hK : ∀ i j : V, i ≠ j → T.graph.Adj i j)
    (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3) (i : V) :
    discreteGaussianCurvature T l i =
      2 * Real.pi - ((Fintype.card V : ℝ) - 1) * (Real.pi / 3) := by
  obtain ⟨u⟩ := T.nonempty
  have hcard : 1 ≤ Fintype.card V := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨u⟩)
  rw [discreteGaussianCurvature_const_of_regular T l hang (regular_of_complete T hK) i,
    Nat.cast_sub hcard, Nat.cast_one]

/-- At any edge-length assignment inducing angle $\pi / 3$ at every triangle corner on a closed
triangulated surface with strongly symmetric 1-skeleton, the discrete Gaussian curvature is constant
at all vertices and equals $2\pi - \alpha_1(0) \cdot \pi / 3$. -/
theorem discreteGaussianCurvature_const_of_isStronglySymmetric
    (T : DiscreteConformal.TriangulatedSurface V)
    (hG : IsStronglySymmetric T.graph)
    (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3) (i : V) :
    discreteGaussianCurvature T l i =
      2 * Real.pi - (alphaParam T.graph 1 0 : ℝ) * (Real.pi / 3) := by
  classical
  exact discreteGaussianCurvature_const_of_regular T l hang
    (fun v ↦ by convert degree_eq_alphaParam hG v) i

/-- **Stationarity of the unnormalized cotangent Laplacian log-determinant on complete graphs**:
let `T` be a closed triangulated surface whose 1-skeleton is complete (`∀ i ≠ j, T.graph.Adj i j`),
and let `l : ℝ → Sym2 V → ℝ` be a family of edge-length assignments differentiable at `0` such that
`l 0` is a discrete metric inducing angle `Real.pi / 3` at every triangle corner. Then
`ε ↦ Real.log (pseudoDet (cotanLaplacian T (l ε)))` has derivative `0` at `ε = 0`. -/
theorem stationary_log_det_cotanLaplacian_complete
    (T : DiscreteConformal.TriangulatedSurface V)
    (hK : ∀ i j : V, i ≠ j → T.graph.Adj i j)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (cotanLaplacian T (l ε)))) 0 0 :=
  hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst T l hl_diff hl0 hang
    ((eventually_resolventConst_cotanLaplacian_of_const T (l 0) hang (regular_of_complete T hK)
      (eventually_resolventConst_of_complete T.graph hK _ _)).frequently)

/-- Direct determinant form of `stationary_log_det_cotanLaplacian_complete`:
the derivative of $\det' \Delta_{\mathrm{cot}}(l(\varepsilon))$ at $\varepsilon = 0$ is $0$. -/
theorem stationary_det_cotanLaplacian_complete
    (T : DiscreteConformal.TriangulatedSurface V)
    (hK : ∀ i j : V, i ≠ j → T.graph.Adj i j)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3) :
    HasDerivAt (fun ε ↦ pseudoDet (cotanLaplacian T (l ε))) 0 0 :=
  hasDerivAt_pseudoDet_cotanLaplacian_of_resolventConst T l hl_diff hl0 hang
    ((eventually_resolventConst_cotanLaplacian_of_const T (l 0) hang (regular_of_complete T hK)
      (eventually_resolventConst_of_complete T.graph hK _ _)).frequently)

/-- **Stationarity of the area-normalized cotangent Laplacian log-determinant on complete graphs**:
under the hypotheses of `stationary_log_det_cotanLaplacian_complete` together with first-order
total-area preservation `deriv (fun ε ↦ totalArea T (l ε)) 0 = 0`, the area-normalized
log-determinant `ε ↦ Real.log (pseudoDet (normCotanLaplacian T (l ε)))` has derivative `0` at
`ε = 0`. -/
theorem stationary_log_det_normCotanLaplacian_complete
    (T : DiscreteConformal.TriangulatedSurface V)
    (hK : ∀ i j : V, i ≠ j → T.graph.Adj i j)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (normCotanLaplacian T (l ε)))) 0 0 :=
  hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst T l hl_diff hl0 hang harea
    ((eventually_resolventConst_cotanLaplacian_of_const T (l 0) hang (regular_of_complete T hK)
      (eventually_resolventConst_of_complete T.graph hK _ _)).frequently)

/-- Direct determinant form of `stationary_log_det_normCotanLaplacian_complete`:
the derivative of $\det' \Delta'_{\mathrm{cot}}(l(\varepsilon))$ at $\varepsilon = 0$ is $0$. -/
theorem stationary_det_normCotanLaplacian_complete
    (T : DiscreteConformal.TriangulatedSurface V)
    (hK : ∀ i j : V, i ≠ j → T.graph.Adj i j)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ pseudoDet (normCotanLaplacian T (l ε))) 0 0 :=
  hasDerivAt_pseudoDet_normCotanLaplacian_of_resolventConst T l hl_diff hl0 hang harea
    ((eventually_resolventConst_cotanLaplacian_of_const T (l 0) hang (regular_of_complete T hK)
      (eventually_resolventConst_of_complete T.graph hK _ _)).frequently)

/-- **Stationarity of the unnormalized cotangent Laplacian log-determinant on strongly symmetric
graphs**: let `T` be a closed triangulated surface whose 1-skeleton is strongly symmetric
(`IsStronglySymmetric T.graph`), and let `l : ℝ → Sym2 V → ℝ` be a family of edge-length
assignments differentiable at `0` such that `l 0` is a discrete metric inducing angle
`Real.pi / 3` at every triangle corner. Then `ε ↦ Real.log (pseudoDet (cotanLaplacian T (l ε)))`
has derivative `0` at `ε = 0`. -/
theorem stationary_log_det_cotanLaplacian_stronglySymmetric
    (T : DiscreteConformal.TriangulatedSurface V)
    (hG : IsStronglySymmetric T.graph)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (cotanLaplacian T (l ε)))) 0 0 := by
  obtain ⟨d, hdeg⟩ := regular_of_isStronglySymmetric T.graph hG
  exact hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst T l hl_diff hl0 hang
    ((eventually_resolventConst_cotanLaplacian_of_const T (l 0) hang hdeg
      (eventually_resolventConst_of_isStronglySymmetric T.graph hG _ _)).frequently)

/-- Direct determinant form of `stationary_log_det_cotanLaplacian_stronglySymmetric`:
the derivative of $\det' \Delta_{\mathrm{cot}}(l(\varepsilon))$ at $\varepsilon = 0$ is $0$. -/
theorem stationary_det_cotanLaplacian_stronglySymmetric
    (T : DiscreteConformal.TriangulatedSurface V)
    (hG : IsStronglySymmetric T.graph)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3) :
    HasDerivAt (fun ε ↦ pseudoDet (cotanLaplacian T (l ε))) 0 0 := by
  obtain ⟨d, hdeg⟩ := regular_of_isStronglySymmetric T.graph hG
  exact hasDerivAt_pseudoDet_cotanLaplacian_of_resolventConst T l hl_diff hl0 hang
    ((eventually_resolventConst_cotanLaplacian_of_const T (l 0) hang hdeg
      (eventually_resolventConst_of_isStronglySymmetric T.graph hG _ _)).frequently)

/-- **Stationarity of the area-normalized cotangent Laplacian log-determinant on strongly symmetric
graphs**: under the hypotheses of `stationary_log_det_cotanLaplacian_stronglySymmetric` together
with first-order total-area preservation `deriv (fun ε ↦ totalArea T (l ε)) 0 = 0`, the
area-normalized log-determinant `ε ↦ Real.log (pseudoDet (normCotanLaplacian T (l ε)))` has
derivative `0` at `ε = 0`. -/
theorem stationary_log_det_normCotanLaplacian_stronglySymmetric
    (T : DiscreteConformal.TriangulatedSurface V)
    (hG : IsStronglySymmetric T.graph)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (normCotanLaplacian T (l ε)))) 0 0 := by
  obtain ⟨d, hdeg⟩ := regular_of_isStronglySymmetric T.graph hG
  exact hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst
    T l hl_diff hl0 hang harea
    ((eventually_resolventConst_cotanLaplacian_of_const T (l 0) hang hdeg
      (eventually_resolventConst_of_isStronglySymmetric T.graph hG _ _)).frequently)

/-- Direct determinant form of `stationary_log_det_normCotanLaplacian_stronglySymmetric`:
the derivative of $\det' \Delta'_{\mathrm{cot}}(l(\varepsilon))$ at $\varepsilon = 0$ is $0$. -/
theorem stationary_det_normCotanLaplacian_stronglySymmetric
    (T : DiscreteConformal.TriangulatedSurface V)
    (hG : IsStronglySymmetric T.graph)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ pseudoDet (normCotanLaplacian T (l ε))) 0 0 := by
  obtain ⟨d, hdeg⟩ := regular_of_isStronglySymmetric T.graph hG
  exact hasDerivAt_pseudoDet_normCotanLaplacian_of_resolventConst
    T l hl_diff hl0 hang harea
    ((eventually_resolventConst_cotanLaplacian_of_const T (l 0) hang hdeg
      (eventually_resolventConst_of_isStronglySymmetric T.graph hG _ _)).frequently)

end MainTheorems

end Papers.arxiv_2312_01782
