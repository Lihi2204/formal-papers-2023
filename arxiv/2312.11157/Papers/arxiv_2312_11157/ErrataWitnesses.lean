module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "A low-rank non-convex norm method for multiview graph clustering", arXiv:2312.11157
   (v1), https://arxiv.org/abs/2312.11157. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2312_11157.Model

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Statement Discrepancies and Repaired Bounds for CGMVC-NC

Counterexamples on genuine mathematical carriers and sharp repaired equivalences for four statement
discrepancies in Alaeddine Zahir, Khalide Jbilou, and Ahmed Ratnani, *"A low-rank non-convex norm
method for multiview graph clustering"* (`arXiv:2312.11157v1`):

1. **Laplacian zero-eigenvalue sum vs. rank (`erratum_rank_vs_eigenvalue_sum_counterexample`,
   `repaired_sum_smallestEigenvalue_eq_zero_iff`, `repaired_rank_eq_sub_iff`)**:
   On the `3`-vertex simple graph with a single edge `0 ~ 1` (`2` connected components), the
   positive-semidefinite combinatorial Laplacian `L` has smallest eigenvalue `0` (`c = 1`), yet
   `L.rank = 1 ≠ 3 - 1`. In general for `L.PosSemidef` and `c ≤ n`, vanishing of the sum of the
   `c` smallest eigenvalues is equivalent to `L.rank ≤ n - c`, and `L.rank = n - c` additionally
   requires `n - c ≤ L.rank`.
2. **Asymptotic limits of the t-Gamma quasi-norm (`erratum_tGammaNorm_limits_counterexample`,
   `repaired_tGammaNorm_limits`)**:
   On the nonzero `1 × 1 × 2` real tensor `X` with all entries `1`, `tGammaNorm X γ` converges to
   `tAvgRank X = 1 / 2 ≠ 1 = tTubalRank X` as `γ → 0⁺`, and converges to
   `(1 / 2) * tNuclearNorm X = 1 ≠ 2 = tNuclearNorm X` as `γ → ∞`.
3. **Asymmetry of the printed affinity `D⁻¹/² S D¹/²`
   (`erratum_cglPrintedAffinity_not_symm_counterexample`,
   `repaired_isSymm_spectralSubproblemMatrix`)**:
   On the `2 × 2` symmetric positive-degree adjacency matrix of `K₂` with a self-loop at `0`,
   `cglPrintedAffinity S` has distinct `(0, 1)` and `(1, 0)` entries `1 / √2 ≠ √2`, causing the
   spectral-embedding update matrix `H` to fail symmetry, whereas `normalizedAffinity S`
   (`D⁻¹/² S D⁻¹/²`) yields a symmetric update matrix `H` for every symmetric `S`.
4. **Linear vs. quadratic simplex penalty and regularization factor mismatch in graph updates
   (`erratum_linear_vs_quadratic_simplex_counterexample`, `isUniqueMinOn_sq_add_div_two_mul`,
   `erratum_step3_factor_counterexample`, `repaired_step3_dirichlet_row_optimality`)**:
   - On the probability simplex `∑ j, s j = 1`, the water-filling update
     `adaptiveNeighborRow d γ η` uniquely minimizes the quadratic objective
     `∑ j, (d j * s j + γ * s j ^ 2)` (`![3 / 4, 1 / 4]` when `d = ![0, 1], γ = 1`), whereas on
     the literal linear objective `∑ j, (d j * s j + γ * s j)` (`= 5 / 4`) it is strictly
     suboptimal compared to `![1, 0]` (`= 1`).
   - In the `V`-view consensus graph row subproblem, `adaptiveNeighborRow d γ η` minimizes
     `∑ j, (s j + d j / (2 * γ)) ^ 2` rather than `∑ j, (s j + d j / (2 * V * γ)) ^ 2`
     (yielding distinct minimizers `![3 / 4, 1 / 4]` vs. `![5 / 8, 3 / 8]` when
     `V = 2, γ = 1, λ = 1`), and `(Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace`
     contributes `(1 / 2) * λ * ‖q_i - q_j‖_2^2` rather than `λ * ‖q_i - q_j‖_2^2`.

## Main declarations

- `erratum_rank_vs_eigenvalue_sum_counterexample`
- `repaired_sum_smallestEigenvalue_eq_zero_iff`
- `repaired_rank_eq_sub_iff`
- `erratum_tGammaNorm_limits_counterexample`
- `repaired_tGammaNorm_limits`
- `erratum_cglPrintedAffinity_not_symm_counterexample`
- `repaired_isSymm_spectralSubproblemMatrix`
- `erratum_linear_vs_quadratic_simplex_counterexample`
- `isUniqueMinOn_sq_add_div_two_mul`
- `erratum_step3_factor_counterexample`
- `repaired_step3_dirichlet_row_optimality`

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2312.11157v1`):

- Section 4.4 (line 258): `erratum_rank_vs_eigenvalue_sum_counterexample`,
  `repaired_sum_smallestEigenvalue_eq_zero_iff`, `repaired_rank_eq_sub_iff`.
- Section 4.3 (lines 159–160): `erratum_tGammaNorm_limits_counterexample`,
  `repaired_tGammaNorm_limits`.
- Section 3 Eq. (`\label{eq:A}`, line 133) and Section 4.4 (lines 229–232):
  `erratum_cglPrintedAffinity_not_symm_counterexample`, `repaired_isSymm_spectralSubproblemMatrix`.
- Section 3 Eq. (`\label{eq: CGL_step1}`, line 116) and Section 4.4 Eqs. (`\label{sol:first_step}`,
  line 181), (`\label{step_3}`, line 261), (19) (lines 271–275), and (`\label{sol:third_step_S}`,
  line 278): `erratum_linear_vs_quadratic_simplex_counterexample`,
  `isUniqueMinOn_sq_add_div_two_mul`, `erratum_step3_factor_counterexample`,
  `repaired_step3_dirichlet_row_optimality`.

## Formalization Notes

- **Discrepancy 1 (Section 4.4, line 258)**: For positive-semidefinite `L ∈ ℝ^{n × n}` and
  `c ≤ n`, `∑_{i=1}^c ν_i(L) = 0` is equivalent to `rank(L) ≤ n - c`, not `rank(L) = n - c`;
  equality `rank(L) = n - c` holds iff `∑_{i=1}^c ν_i(L) = 0 ∧ n - c ≤ rank(L)`.
- **Discrepancy 2 (Section 4.3, lines 159–160)**: As `γ → 0⁺`, `‖X‖_{t-γ}` converges to
  `rank_a(X) = (1 / N₃) ∑_k rank(fft3 X k)` (which differs from `rank_t(X)` when Fourier slice
  ranks vary), and as `γ → ∞`, `‖X‖_{t-γ}` converges to `(1 / N₃) ‖X‖_*` rather than `‖X‖_*`.
- **Discrepancy 3 (Section 3 Eq., line 133 & Section 4.4, line 232)**:
  `A^{(v)} = D^{(v)^{-0.5}} S^{(v)} D^{(v)^{0.5}}` is asymmetric in general, making `H^{(v)}`
  asymmetric; replacing `D^{(v)^{0.5}}` by `D^{(v)^{-0.5}}` (`normalizedAffinity`) restores
  symmetry of both `A^{(v)}` and `H^{(v)}`.
- **Discrepancy 4 (Section 3 Eq., line 116 & Section 4.4 Eqs.–, lines 261–278)**: Both Eq. and
  Eq. print a linear term `γ s_{ij}` on the
  simplex `∑_j s_{ij} = 1` instead of the quadratic term `γ s_{ij}^2` solved by water-filling;
  Eq. (19) scales the distance vector by `1 / (2 * V * γ)` whereas Eq. uses `1 / (2 * γ)`
  (omitting `V`); and `d_{i,j}` omits the factor
  `1 / 2` from `Tr(Qᵀ L_{\overline{S}} Q)`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2312_11157

/-! ### 1. Laplacian Smallest-Eigenvalue Sum vs. Rank -/

section LaplacianRankVsEigenvalueSum

/-- Counterexample on the `3`-vertex simple graph with a single edge `0 ~ 1`: its combinatorial
Laplacian `L` is positive semidefinite and coincides with `S.outLaplacian` for the symmetric
nonnegative adjacency matrix `S`, and its smallest eigenvalue vanishes (`c = 1`), yet
`L.rank = 1 ≠ 3 - 1` because the graph has `2` connected components. -/
theorem erratum_rank_vs_eigenvalue_sum_counterexample :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3))}
    let S : Matrix (Fin 3) (Fin 3) ℝ := G.adjMatrix ℝ
    let L : Matrix (Fin 3) (Fin 3) ℝ := G.lapMatrix ℝ
    ∃ hL : L.PosSemidef,
      S.IsNonnegWeightMatrix ∧
      S.IsSymm ∧
      S.outLaplacian = L ∧
      (∑ j : Fin 1, Matrix.smallestEigenvalue L hL.isHermitian ⟨j.1, by omega⟩ = 0) ∧
      L.rank = 1 ∧
      L.rank ≠ 3 - 1 := by
  dsimp only
  set G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3))}
  set S : Matrix (Fin 3) (Fin 3) ℝ := G.adjMatrix ℝ
  set L : Matrix (Fin 3) (Fin 3) ℝ := G.lapMatrix ℝ
  have hL : L.PosSemidef := SimpleGraph.posSemidef_lapMatrix ℝ G
  have hS_nn : S.IsNonnegWeightMatrix :=
    (Matrix.isNonnegWeightMatrix_iff).mpr fun i j ↦ by
      simp only [S, SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
  have hS_symm : S.IsSymm := SimpleGraph.isSymm_adjMatrix G
  have hOut : S.outLaplacian = L := by
    ext i j
    rw [Matrix.outLaplacian_apply, Matrix.outWeight_def]
    simp only [L, S, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, SimpleGraph.degree_eq_sum_if_adj, SimpleGraph.adjMatrix_apply]
  have hadj_iff : ∀ u v : Fin 3,
      S.supportDigraph.toSimpleGraphInclusive.Adj u v ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v
    change (u ≠ v ∧ (0 < S u v ∨ 0 < S v u)) ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
    fin_cases u <;> fin_cases v <;> simp [S, G, SimpleGraph.adjMatrix_apply]
  have hreach_walk : ∀ {u v : Fin 3},
      S.supportDigraph.toSimpleGraphInclusive.Walk u v → (u = 2 ↔ v = 2) := by
    intro u v w
    induction w with
    | nil => rfl
    | cons hab _ ih =>
      rcases (hadj_iff _ _).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [Fin.reduceEq] at ih ⊢
          exact ih
  have hreach_iff : ∀ u v : Fin 3,
      S.supportDigraph.toSimpleGraphInclusive.Reachable u v → (u = 2 ↔ v = 2) :=
    fun _ _ ⟨w⟩ ↦ hreach_walk w
  have h01 :
      S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk 0 =
        S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk 1 :=
    SimpleGraph.ConnectedComponent.sound ((hadj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)).reachable
  let e :
      S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent ≃ Fin 2 :=
    { toFun := Quot.lift (fun v : Fin 3 ↦ if v = 2 then (1 : Fin 2) else 0) (fun u v h ↦ by
        simp only [hreach_iff u v h])
      invFun :=
        ![S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk 0,
          S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk 2]
      left_inv := fun c ↦ by
        refine Quot.inductionOn c fun v ↦ ?_
        fin_cases v
        · rfl
        · exact h01
        · rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hcomp : Fintype.card
      S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent = 2 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hrank : L.rank = 1 := by
    rw [← hOut, Matrix.rank_outLaplacian_eq_sub_card_connectedComponent hS_nn hS_symm,
      Fintype.card_fin, hcomp]
  have heig :
      (∑ j : Fin 1, Matrix.smallestEigenvalue L hL.isHermitian ⟨j.1, by omega⟩) = 0 :=
    (Matrix.sum_smallestEigenvalue_eq_zero_iff_rank_le hL (by omega : 1 ≤ 3)).mpr (by omega)
  exact ⟨hL, hS_nn, hS_symm, hOut, heig, hrank, by omega⟩

/-- Sharp equivalence for the vanishing of the sum of the `c` smallest eigenvalues of a
positive-semidefinite matrix `L`: the sum vanishes if and only if `L.rank ≤ n - c`. -/
theorem repaired_sum_smallestEigenvalue_eq_zero_iff {n c : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) (hc : c ≤ n) :
    (∑ j : Fin c, Matrix.smallestEigenvalue L hL.isHermitian ⟨j.1, lt_of_lt_of_le j.2 hc⟩ = 0) ↔
      L.rank ≤ n - c :=
  Matrix.sum_smallestEigenvalue_eq_zero_iff_rank_le hL hc

/-- Sharp rank equality characterization for a positive-semidefinite matrix `L` and `c ≤ n`:
`L.rank = n - c` holds if and only if the `c` smallest eigenvalues sum to `0` and
`n - c ≤ L.rank`. -/
theorem repaired_rank_eq_sub_iff {n c : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) (hc : c ≤ n) :
    L.rank = n - c ↔
      (∑ j : Fin c, Matrix.smallestEigenvalue L hL.isHermitian ⟨j.1, lt_of_lt_of_le j.2 hc⟩ = 0 ∧
        n - c ≤ L.rank) :=
  Matrix.rank_eq_sub_iff_sum_smallestEigenvalue_eq_zero hL hc

end LaplacianRankVsEigenvalueSum

/-! ### 2. Asymptotic Limits of the t-Gamma Quasi-Norm -/

section TGammaNormLimits

private lemma witnessAvgNeTubal_entry (i j : Fin 1) (k : Fin 2) :
    Matrix.TProduct.witnessAvgNeTubal i j k = 1 :=
  rfl

/-- Counterexample on the nonzero `1 × 1 × 2` real tensor `X` with all entries equal to `1`:
as `γ → 0⁺`, `tGammaNorm X γ` converges to `tAvgRank X = 1 / 2 ≠ 1 = tTubalRank X`, and as
`γ → ∞`, `tGammaNorm X γ` converges to `(1 / 2) * tNuclearNorm X = 1 ≠ 2 = tNuclearNorm X`. -/
theorem erratum_tGammaNorm_limits_counterexample :
    let X : Matrix.TProduct.Tensor3 1 1 2 ℝ := Matrix.TProduct.witnessAvgNeTubal
    X ≠ 0 ∧
      Matrix.TProduct.tTubalRank X = 1 ∧
      Matrix.TProduct.tAvgRank X = (1 / 2 : ℝ) ∧
      Filter.Tendsto (fun γ ↦ Matrix.TProduct.tGammaNorm X γ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) ∧
      (1 / 2 : ℝ) ≠ (Matrix.TProduct.tTubalRank X : ℝ) ∧
      Matrix.TProduct.tNuclearNorm X = 2 ∧
      Filter.Tendsto (fun γ ↦ Matrix.TProduct.tGammaNorm X γ)
        Filter.atTop (nhds (1 : ℝ)) ∧
      (1 : ℝ) ≠ Matrix.TProduct.tNuclearNorm X ∧
      (1 : ℝ) = (1 / (2 : ℝ)) * Matrix.TProduct.tNuclearNorm X := by
  dsimp only
  set X : Matrix.TProduct.Tensor3 1 1 2 ℝ := Matrix.TProduct.witnessAvgNeTubal
  have hX : ∀ i j k, X i j k = 1 := witnessAvgNeTubal_entry
  have hne : X ≠ 0 := by
    intro h0
    have h00 : X 0 0 0 = (0 : Matrix.TProduct.Tensor3 1 1 2 ℝ) 0 0 0 :=
      congrFun (congrFun (congrFun h0 0) 0) 0
    rw [hX] at h00
    norm_num at h00
  obtain ⟨havg, htub_cast, havg_ne⟩ := Matrix.TProduct.witnessAvgNeTubal_tAvgRank_ne_tTubalRank
  have havg' : Matrix.TProduct.tAvgRank X = 1 / 2 := havg
  have htub : Matrix.TProduct.tTubalRank X = 1 := Nat.cast_eq_one.mp htub_cast
  have htend0 : Filter.Tendsto (fun γ ↦ Matrix.TProduct.tGammaNorm X γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) := by
    simpa only [havg'] using Matrix.TProduct.tendsto_tGammaNorm_nhdsWithin_zero X
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hfft0 : Matrix.TProduct.fft3 X 0 = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.TProduct.fft3_apply, huniv2, Finset.sum_pair h01]
    simp [hX]
    norm_num
  have hfft1 : Matrix.TProduct.fft3 X 1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.TProduct.fft3_apply, huniv2, Finset.sum_pair h01]
    have h10 : (ZMod.finEquiv 2) 1 = (1 : ZMod 2) := by decide
    have hneg1 : -(1 : ZMod 2) = 1 := by decide
    simp only [hX, Complex.ofReal_one, mul_one, neg_zero, AddChar.map_zero_eq_one, h10, hneg1]
    set z : ℂ := ZMod.stdAddChar (1 : ZMod 2)
    have hz_sq : z * z = 1 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← AddChar.map_add_eq_mul, h11, AddChar.map_zero_eq_one]
    have hz_ne : z ≠ 1 := by
      intro h1
      have hinj := ZMod.injective_stdAddChar (N := 2)
      have h10' : (1 : ZMod 2) = 0 := hinj (h1.trans (AddChar.map_zero_eq_one _).symm)
      exact absurd h10' (by decide)
    have hfac : (z - 1) * (z + 1) = 0 := by
      linear_combination hz_sq
    rw [add_comm]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz_ne)
  have hsv0 : (Matrix.toEuclideanLin (Matrix.TProduct.fft3 X 0)).singularValues 0 = 2 := by
    refine Matrix.TProduct.singularValues_toEuclideanLin_of_unitary_mul_rectDiag_mul_unitary
      (Matrix.TProduct.fft3 X 0) (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun a b _ ↦ by rw [Subsingleton.elim a b]) (fun _ hj ↦ absurd hj (by omega)) 1 1 ?_ 0
    simp only [hfft0]
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hsv1 : (Matrix.toEuclideanLin (Matrix.TProduct.fft3 X 1)).singularValues 0 = 0 := by
    simp [hfft1]
  have hnuc : Matrix.TProduct.tNuclearNorm X = 2 := by
    rw [Matrix.TProduct.tNuclearNorm_def, show min 1 1 = 1 from rfl]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, hsv0, hsv1, add_zero]
  have htend_inf : Filter.Tendsto (fun γ ↦ Matrix.TProduct.tGammaNorm X γ)
      Filter.atTop (nhds (1 : ℝ)) := by
    have ht := Matrix.TProduct.tendsto_tGammaNorm_atTop X
    rw [hnuc] at ht
    norm_num at ht
    exact ht
  refine ⟨hne, htub, havg, htend0, havg ▸ havg_ne, hnuc, htend_inf, ?_, ?_⟩
  · rw [hnuc]
    norm_num
  · rw [hnuc]
    norm_num

/-- Sharp asymptotic limits of the tensor `t`-Gamma quasi-norm for any real third-order tensor
`X`: as `γ → 0⁺`, `tGammaNorm X γ` converges to `tAvgRank X`, and as `γ → ∞`, `tGammaNorm X γ`
converges to `(1 / N₃) * tNuclearNorm X`. -/
theorem repaired_tGammaNorm_limits {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (X : Matrix.TProduct.Tensor3 N₁ N₂ N₃ ℝ) :
    Filter.Tendsto (fun γ ↦ Matrix.TProduct.tGammaNorm X γ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Matrix.TProduct.tAvgRank X)) ∧
      Filter.Tendsto (fun γ ↦ Matrix.TProduct.tGammaNorm X γ)
        Filter.atTop (nhds ((1 / (N₃ : ℝ)) * Matrix.TProduct.tNuclearNorm X)) :=
  ⟨Matrix.TProduct.tendsto_tGammaNorm_nhdsWithin_zero X,
    Matrix.TProduct.tendsto_tGammaNorm_atTop X⟩

end TGammaNormLimits

/-! ### 3. Asymmetry of Printed Affinity `D⁻¹/² S D¹/²` -/

section PrintedAffinityAsymmetry

/-- Symmetry of the spectral-embedding update matrix `H` when formed with the symmetric
normalized affinity `normalizedAffinity S` (`D⁻¹/² S D⁻¹/²`) for any symmetric matrix `S`. -/
theorem repaired_isSymm_spectralSubproblemMatrix {n c : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (lam : ℝ)
    (F : Matrix (Fin n) (Fin c) ℝ) (T_lat : Matrix (Fin n) (Fin n) ℝ) :
    let P : Matrix (Fin n) (Fin n) ℝ := rowNormInvDiag F
    let Fbar : Matrix (Fin n) (Fin c) ℝ := normalizeEmbeddingRows F
    (lam • normalizedAffinity S +
      (1 / 2 : ℝ) • (P * (T_lat + T_latᵀ) * P) -
      (1 / 2 : ℝ) • (P * (Fbar * Fbarᵀ) * P)).IsSymm := by
  dsimp only
  set P : Matrix (Fin n) (Fin n) ℝ := rowNormInvDiag F
  set Fbar : Matrix (Fin n) (Fin c) ℝ := normalizeEmbeddingRows F
  have hP : P.IsSymm := isSymm_rowNormInvDiag F
  have hT : (T_lat + T_latᵀ).IsSymm := by
    ext i j
    simp [add_comm]
  have hFF : (Fbar * Fbarᵀ).IsSymm := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  have hconj : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → (P * M * P).IsSymm := by
    intro M hM
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hP.eq, hM.eq, Matrix.mul_assoc]
  exact ((isSymm_normalizedAffinity hS).smul lam |>.add ((hconj _ hT).smul _)).sub
    ((hconj _ hFF).smul _)

/-- Counterexample on the `2 × 2` symmetric nonnegative positive-degree matrix
`S = ![![1, 1], ![1, 0]]`: `cglPrintedAffinity S` (`D⁻¹/² S D¹/²`) has unequal off-diagonal
entries `1 / √2 ≠ √2` and is not symmetric, causing the spectral-embedding update matrix `H`
formed with `cglPrintedAffinity S` to fail symmetry even for `F = I₂` and `T_lat = 0`, whereas
replacing `cglPrintedAffinity S` with `normalizedAffinity S` restores symmetry of `H`. -/
theorem erratum_cglPrintedAffinity_not_symm_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T_lat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let lam : ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := rowNormInvDiag F
    let Fbar : Matrix (Fin 2) (Fin 2) ℝ := normalizeEmbeddingRows F
    let H_printed : Matrix (Fin 2) (Fin 2) ℝ :=
      lam • cglPrintedAffinity S +
        (1 / 2 : ℝ) • (P * (T_lat + T_latᵀ) * P) -
        (1 / 2 : ℝ) • (P * (Fbar * Fbarᵀ) * P)
    let H_repaired : Matrix (Fin 2) (Fin 2) ℝ :=
      lam • normalizedAffinity S +
        (1 / 2 : ℝ) • (P * (T_lat + T_latᵀ) * P) -
        (1 / 2 : ℝ) • (P * (Fbar * Fbarᵀ) * P)
    S.IsNonnegWeightMatrix ∧
      S.IsSymm ∧
      (∀ i : Fin 2, 0 < S.outWeight i) ∧
      cglPrintedAffinity S 0 1 = 1 / Real.sqrt 2 ∧
      cglPrintedAffinity S 1 0 = Real.sqrt 2 ∧
      cglPrintedAffinity S 0 1 ≠ cglPrintedAffinity S 1 0 ∧
      ¬ (cglPrintedAffinity S).IsSymm ∧
      F.IsOrthonormalCols ∧
      ¬ H_printed.IsSymm ∧
      H_repaired.IsSymm := by
  dsimp only
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 0]]
  set F : Matrix (Fin 2) (Fin 2) ℝ := 1
  set T_lat : Matrix (Fin 2) (Fin 2) ℝ := 0
  set lam : ℝ := 1
  set P : Matrix (Fin 2) (Fin 2) ℝ := rowNormInvDiag F
  set Fbar : Matrix (Fin 2) (Fin 2) ℝ := normalizeEmbeddingRows F
  have hS_nn : S.IsNonnegWeightMatrix :=
    (Matrix.isNonnegWeightMatrix_iff).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [S]
  have hS_symm : S.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hw0 : S.outWeight 0 = 2 := by
    rw [Matrix.outWeight_def, Fin.sum_univ_two]
    simp [S]
    norm_num
  have hw1 : S.outWeight 1 = 1 := by
    rw [Matrix.outWeight_def, Fin.sum_univ_two]
    simp [S]
  have hS_pos : ∀ i : Fin 2, 0 < S.outWeight i := fun i ↦ by
    fin_cases i
    · rw [Fin.zero_eta, hw0]; norm_num
    · rw [Fin.mk_one, hw1]; norm_num
  have h01 : cglPrintedAffinity S 0 1 = 1 / Real.sqrt 2 := by
    rw [cglPrintedAffinity_apply, hw0, hw1]
    have hS01 : S 0 1 = 1 := by simp [S]
    rw [hS01, Real.sqrt_one, mul_one, mul_one, one_div]
  have h10 : cglPrintedAffinity S 1 0 = Real.sqrt 2 := by
    rw [cglPrintedAffinity_apply, hw0, hw1]
    have hS10 : S 1 0 = 1 := by simp [S]
    rw [hS10, Real.sqrt_one, inv_one, one_mul, one_mul]
  have hne : cglPrintedAffinity S 0 1 ≠ cglPrintedAffinity S 1 0 := by
    rw [h01, h10]
    intro heq
    have hmul := congrArg (fun x ↦ x * Real.sqrt 2) heq
    have hne0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [one_div_mul_cancel hne0, hsq] at hmul
    norm_num at hmul
  have hnot_symm_A : ¬ (cglPrintedAffinity S).IsSymm := fun h ↦ hne (h.apply 0 1).symm
  have hF_orth : F.IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have hrow_norm : ∀ i : Fin 2, rowNormSq F i = 1 := fun i ↦ by
    rw [rowNormSq_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [F]
  have hP_diag : ∀ i j : Fin 2, P i j = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [P]
    rw [rowNormInvDiag_apply, hrow_norm i, Real.sqrt_one, inv_one]
  have hFbar_eq : ∀ i j : Fin 2, Fbar i j = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [Fbar]
    rw [normalizeEmbeddingRows_apply, hrow_norm i, Real.sqrt_one, div_one]
    fin_cases i <;> fin_cases j <;> simp [F]
  have hnot_symm_H :
      ¬ (lam • cglPrintedAffinity S +
          (1 / 2 : ℝ) • (P * (T_lat + T_latᵀ) * P) -
          (1 / 2 : ℝ) • (P * (Fbar * Fbarᵀ) * P)).IsSymm := by
    intro hsymm
    have hentry := (hsymm.apply 0 1).symm
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two, hP_diag, hFbar_eq, T_lat, lam] at hentry
    norm_num at hentry
    exact hne hentry
  have hsymm_H :
      (lam • normalizedAffinity S +
        (1 / 2 : ℝ) • (P * (T_lat + T_latᵀ) * P) -
        (1 / 2 : ℝ) • (P * (Fbar * Fbarᵀ) * P)).IsSymm :=
    repaired_isSymm_spectralSubproblemMatrix hS_symm lam F T_lat
  exact ⟨hS_nn, hS_symm, hS_pos, h01, h10, hne, hnot_symm_A, hF_orth, hnot_symm_H, hsymm_H⟩

end PrintedAffinityAsymmetry

/-! ### 4. Simplex Penalty Exponent and Consensus Graph Row Subproblem Scaling -/

section ConsensusStep3Factor

/-- Counterexample on `n = 2`, squared-distance vector `e = ![0, 1]`, and `γ = 1` separating the
quadratic simplex objective `∑ j, (e j * s j + γ * s j ^ 2)` from the literal linear simplex
objective `∑ j, (e j * s j + γ * s j)`: the water-filling simplex vector
`sQuad := adaptiveNeighborRow e 1 (3 / 4) = ![3 / 4, 1 / 4]` uniquely minimizes the quadratic
objective over `ProbabilityTheory.IsProbDist`, whereas on the linear simplex objective `sQuad`
attains `5 / 4 > 1`, strictly worse than the vertex simplex distribution `sVertex := ![1, 0]`. -/
theorem erratum_linear_vs_quadratic_simplex_counterexample :
    let e : Fin 2 → ℝ := ![0, 1]
    let sQuad : Fin 2 → ℝ := adaptiveNeighborRow e 1 (3 / 4)
    let sVertex : Fin 2 → ℝ := ![1, 0]
    sQuad = ![3 / 4, 1 / 4] ∧
      ProbabilityTheory.IsProbDist sQuad ∧
      ProbabilityTheory.IsProbDist sVertex ∧
      (∀ s : Fin 2 → ℝ, ProbabilityTheory.IsProbDist s →
        (∑ j : Fin 2, (e j * sQuad j + 1 * sQuad j ^ 2)) ≤
          (∑ j : Fin 2, (e j * s j + 1 * s j ^ 2)) ∧
        ((∑ j : Fin 2, (e j * sQuad j + 1 * sQuad j ^ 2)) =
          (∑ j : Fin 2, (e j * s j + 1 * s j ^ 2)) ↔ s = sQuad)) ∧
      (∑ j : Fin 2, (e j * sVertex j + 1 * sVertex j)) <
        (∑ j : Fin 2, (e j * sQuad j + 1 * sQuad j)) := by
  dsimp only
  set e : Fin 2 → ℝ := ![0, 1]
  set sQuad : Fin 2 → ℝ := adaptiveNeighborRow e 1 (3 / 4)
  set sVertex : Fin 2 → ℝ := ![1, 0]
  have hsQuad_eq : sQuad = ![3 / 4, 1 / 4] := by
    ext j
    fin_cases j <;> norm_num [sQuad, adaptiveNeighborRow_apply, e]
  have hsum : ∑ j : Fin 2, sQuad j = 1 := by
    rw [hsQuad_eq, Fin.sum_univ_two]
    norm_num
  obtain ⟨hmem_quad, hmin_quad⟩ := isUniqueMinOn_adaptiveNeighborRow e zero_lt_one (3 / 4) hsum
  have hmem_vert : ProbabilityTheory.IsProbDist sVertex := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num [sVertex]
    · rw [Fin.sum_univ_two]
      norm_num [sVertex]
  have hlin_lt :
      (∑ j : Fin 2, (e j * sVertex j + 1 * sVertex j)) <
        (∑ j : Fin 2, (e j * sQuad j + 1 * sQuad j)) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hsQuad_eq]
    norm_num [e, sVertex]
  exact ⟨hsQuad_eq, hmem_quad, hmem_vert, hmin_quad, hlin_lt⟩

/-- Equivalence between the quadratic water-filling objective `∑ j, (d j * s j + γ * s j ^ 2)`
and the squared-distance simplex projection objective `∑ j, (s j + d j / (2 * γ)) ^ 2`: for
`0 < γ` and `η : ℝ` with unit simplex sum, `adaptiveNeighborRow d γ η` is the unique global
minimizer of `fun s ↦ ∑ j, (s j + d j / (2 * γ)) ^ 2` over `ProbabilityTheory.IsProbDist`. -/
theorem isUniqueMinOn_sq_add_div_two_mul {n : ℕ} (d : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (η : ℝ) (hsum : ∑ j : Fin n, adaptiveNeighborRow d γ η j = 1) :
    ProbabilityTheory.IsProbDist (adaptiveNeighborRow d γ η) ∧
      ∀ s : Fin n → ℝ, ProbabilityTheory.IsProbDist s →
        ∑ j : Fin n, (adaptiveNeighborRow d γ η j + d j / (2 * γ)) ^ 2 ≤
          ∑ j : Fin n, (s j + d j / (2 * γ)) ^ 2 ∧
        (∑ j : Fin n, (adaptiveNeighborRow d γ η j + d j / (2 * γ)) ^ 2 =
          ∑ j : Fin n, (s j + d j / (2 * γ)) ^ 2 ↔
          s = adaptiveNeighborRow d γ η) := by
  obtain ⟨hmem, hmin⟩ := isUniqueMinOn_adaptiveNeighborRow d hγ η hsum
  set sStar : Fin n → ℝ := adaptiveNeighborRow d γ η
  have hquad : ∀ s : Fin n → ℝ,
      γ * ∑ j : Fin n, (s j + d j / (2 * γ)) ^ 2 =
        (∑ j : Fin n, (d j * s j + γ * s j ^ 2)) + ∑ j : Fin n, d j ^ 2 / (4 * γ) := by
    intro s
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp
    ring
  refine ⟨hmem, fun s hs ↦ ?_⟩
  obtain ⟨hle_lin, heq_lin⟩ := hmin s hs
  have hle_mul :
      γ * ∑ j : Fin n, (sStar j + d j / (2 * γ)) ^ 2 ≤
        γ * ∑ j : Fin n, (s j + d j / (2 * γ)) ^ 2 := by
    rw [hquad sStar, hquad s]
    linarith
  have hle :
      ∑ j : Fin n, (sStar j + d j / (2 * γ)) ^ 2 ≤
        ∑ j : Fin n, (s j + d j / (2 * γ)) ^ 2 :=
    le_of_mul_le_mul_left hle_mul hγ
  refine ⟨hle, ?_⟩
  rw [← mul_left_cancel_iff_of_pos hγ, hquad sStar, hquad s, add_right_cancel_iff]
  exact heq_lin

/-- Counterexample on `n = 2, V = 2, c = 1, λ = 1, γ = 1` separating the consensus graph row
subproblem objectives: for `Q = ![![1], ![0]]` (`Q.IsOrthonormalCols`), `F = 0`, and
`dPrinted j = ‖q₀ - q_j‖_2^2 + ∑_v ‖f̄₀^{(v)} - f̄_j^{(v)}‖_2^2` (`dPrinted 0 = 0`,
`dPrinted 1 = 1`), the closed-form weight vector
`sUnscaled := adaptiveNeighborRow dPrinted 1 (3 / 4)` equals `![3 / 4, 1 / 4]` and uniquely
minimizes `∑ j, (s j + dPrinted j / (2 * 1)) ^ 2` over `ProbabilityTheory.IsProbDist`, whereas
the `V`-rescaled objective `∑ j, (s j + dPrinted j / (2 * 2 * 1)) ^ 2` is uniquely minimized on
`ProbabilityTheory.IsProbDist` by `sRescaled := adaptiveNeighborRow dPrinted (2 * 1) (5 / 8) =
![5 / 8, 3 / 8]`, and `sUnscaled ≠ sRescaled`. -/
theorem erratum_step3_factor_counterexample :
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let F : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := 0
    let dPrinted : Fin 2 → ℝ := fun j ↦
      1 * ∑ r : Fin 1, (Q 0 r - Q j r) ^ 2 +
        ∑ v : Fin 2, ∑ r : Fin 1,
          (normalizeEmbeddingRows (F v) 0 r - normalizeEmbeddingRows (F v) j r) ^ 2
    let sUnscaled : Fin 2 → ℝ := adaptiveNeighborRow dPrinted 1 (3 / 4)
    let sRescaled : Fin 2 → ℝ := adaptiveNeighborRow dPrinted (2 * 1) (5 / 8)
    Q.IsOrthonormalCols ∧
      dPrinted 0 = 0 ∧
      dPrinted 1 = 1 ∧
      sUnscaled = ![3 / 4, 1 / 4] ∧
      ProbabilityTheory.IsProbDist sUnscaled ∧
      (∀ s : Fin 2 → ℝ, ProbabilityTheory.IsProbDist s →
        ∑ j : Fin 2, (sUnscaled j + dPrinted j / (2 * 1)) ^ 2 ≤
          ∑ j : Fin 2, (s j + dPrinted j / (2 * 1)) ^ 2 ∧
        (∑ j : Fin 2, (sUnscaled j + dPrinted j / (2 * 1)) ^ 2 =
          ∑ j : Fin 2, (s j + dPrinted j / (2 * 1)) ^ 2 ↔
          s = sUnscaled)) ∧
      sRescaled = ![5 / 8, 3 / 8] ∧
      ProbabilityTheory.IsProbDist sRescaled ∧
      (∀ s : Fin 2 → ℝ, ProbabilityTheory.IsProbDist s →
        ∑ j : Fin 2, (sRescaled j + dPrinted j / (2 * 2 * 1)) ^ 2 ≤
          ∑ j : Fin 2, (s j + dPrinted j / (2 * 2 * 1)) ^ 2 ∧
        (∑ j : Fin 2, (sRescaled j + dPrinted j / (2 * 2 * 1)) ^ 2 =
          ∑ j : Fin 2, (s j + dPrinted j / (2 * 2 * 1)) ^ 2 ↔
          s = sRescaled)) ∧
      sUnscaled ≠ sRescaled := by
  dsimp only
  set Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set F : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := 0
  set dPrinted : Fin 2 → ℝ := fun j ↦
    1 * ∑ r : Fin 1, (Q 0 r - Q j r) ^ 2 +
      ∑ v : Fin 2, ∑ r : Fin 1,
        (normalizeEmbeddingRows (F v) 0 r - normalizeEmbeddingRows (F v) j r) ^ 2
  set sUnscaled : Fin 2 → ℝ := adaptiveNeighborRow dPrinted 1 (3 / 4)
  set sRescaled : Fin 2 → ℝ := adaptiveNeighborRow dPrinted (2 * 1) (5 / 8)
  have hQ : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i
    fin_cases j
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hF0 : ∀ (v : Fin 2) (i : Fin 2) (r : Fin 1), normalizeEmbeddingRows (F v) i r = 0 :=
    fun v i r ↦ by
      rw [normalizeEmbeddingRows_apply]
      simp [F]
  have hd0 : dPrinted 0 = 0 := by
    simp only [dPrinted, Fin.sum_univ_one, Fin.sum_univ_two, hF0, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
  have hd1 : dPrinted 1 = 1 := by
    simp only [dPrinted, Fin.sum_univ_one, Fin.sum_univ_two, hF0, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    norm_num [Q]
  have hs20_eq : sUnscaled = ![3 / 4, 1 / 4] := by
    ext j
    fin_cases j <;> norm_num [sUnscaled, adaptiveNeighborRow_apply, hd0, hd1]
  have hsum20 : ∑ j : Fin 2, sUnscaled j = 1 := by
    rw [hs20_eq, Fin.sum_univ_two]
    norm_num
  obtain ⟨hmem20, hmin20⟩ := isUniqueMinOn_sq_add_div_two_mul dPrinted zero_lt_one (3 / 4) hsum20
  have hs19_eq : sRescaled = ![5 / 8, 3 / 8] := by
    ext j
    fin_cases j <;> norm_num [sRescaled, adaptiveNeighborRow_apply, hd0, hd1]
  have hsum19 : ∑ j : Fin 2, sRescaled j = 1 := by
    rw [hs19_eq, Fin.sum_univ_two]
    norm_num
  obtain ⟨hmem19, hmin19⟩ :=
    isUniqueMinOn_sq_add_div_two_mul dPrinted (by norm_num : (0 : ℝ) < 2 * 1) (5 / 8) hsum19
  have hmin19' :
      ∀ s : Fin 2 → ℝ, ProbabilityTheory.IsProbDist s →
        ∑ j : Fin 2, (sRescaled j + dPrinted j / (2 * 2 * 1)) ^ 2 ≤
          ∑ j : Fin 2, (s j + dPrinted j / (2 * 2 * 1)) ^ 2 ∧
        (∑ j : Fin 2, (sRescaled j + dPrinted j / (2 * 2 * 1)) ^ 2 =
          ∑ j : Fin 2, (s j + dPrinted j / (2 * 2 * 1)) ^ 2 ↔
          s = sRescaled) := by
    intro s hs
    have h := hmin19 s hs
    rwa [show (2 : ℝ) * (2 * 1) = 2 * 2 * 1 by ring] at h
  have hne : sUnscaled ≠ sRescaled := by
    intro heq
    have h0 := congrFun heq 0
    rw [hs20_eq, hs19_eq] at h0
    norm_num at h0
  exact ⟨hQ, hd0, hd1, hs20_eq, hmem20, hmin20, hs19_eq, hmem19, hmin19', hne⟩

/-- Repaired consensus graph row optimality with consistent Dirichlet and multi-view scaling:
for every matrix `S`, `(Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace` equals
`(1 / 2) * ∑ i, ∑ j, S i j * ∑ r, (Q i r - Q j r) ^ 2`, and for any effective quadratic weight
`0 < γ_eff` and Dirichlet-adjusted distance vector
`d j = (lam / 2) * ∑ r, (Q i r - Q j r) ^ 2 + ∑ v, ∑ r, (F̄ v i r - F̄ v j r) ^ 2`, there exists
a unique dual multiplier `η` for which `adaptiveNeighborRow d γ_eff η` satisfies
`ProbabilityTheory.IsProbDist` and uniquely minimizes `∑ j, (s j + d j / (2 * γ_eff)) ^ 2`. -/
theorem repaired_step3_dirichlet_row_optimality {n V c : ℕ} [NeZero n]
    (S : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin c) ℝ) (F : Fin V → Matrix (Fin n) (Fin c) ℝ)
    (lam : ℝ) {γ_eff : ℝ} (hγ : 0 < γ_eff) (i : Fin n) :
    let d : Fin n → ℝ := fun j ↦
      (lam / 2) * ∑ r : Fin c, (Q i r - Q j r) ^ 2 +
        ∑ v : Fin V, ∑ r : Fin c,
          (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2
    (Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace =
        (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, S a b * ∑ r : Fin c, (Q a r - Q b r) ^ 2 ∧
      ∃! eta : ℝ,
        ProbabilityTheory.IsProbDist (adaptiveNeighborRow d γ_eff eta) ∧
        ∀ s : Fin n → ℝ, ProbabilityTheory.IsProbDist s →
          ∑ j : Fin n, (adaptiveNeighborRow d γ_eff eta j + d j / (2 * γ_eff)) ^ 2 ≤
            ∑ j : Fin n, (s j + d j / (2 * γ_eff)) ^ 2 ∧
          (∑ j : Fin n, (adaptiveNeighborRow d γ_eff eta j + d j / (2 * γ_eff)) ^ 2 =
            ∑ j : Fin n, (s j + d j / (2 * γ_eff)) ^ 2 ↔
            s = adaptiveNeighborRow d γ_eff eta) := by
  dsimp only
  set d : Fin n → ℝ := fun j ↦
    (lam / 2) * ∑ r : Fin c, (Q i r - Q j r) ^ 2 +
      ∑ v : Fin V, ∑ r : Fin c,
        (normalizeEmbeddingRows (F v) i r - normalizeEmbeddingRows (F v) j r) ^ 2
  have htr :
      (Qᵀ * (symmetrizeAffinity S).outLaplacian * Q).trace =
        (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, S a b * ∑ r : Fin c, (Q a r - Q b r) ^ 2 := by
    rw [Matrix.trace_transpose_mul_outLaplacian_mul (V := Fin n) (isSymm_symmetrizeAffinity S) Q]
    congr 1
    have hentry : ∀ a b : Fin n,
        symmetrizeAffinity S a b * ∑ r : Fin c, (Q a r - Q b r) ^ 2 =
          (1 / 2 : ℝ) * (S a b * ∑ r : Fin c, (Q a r - Q b r) ^ 2 +
            S b a * ∑ r : Fin c, (Q a r - Q b r) ^ 2) := fun a b ↦ by
      rw [symmetrizeAffinity_apply]
      ring
    simp_rw [hentry, ← Finset.mul_sum]
    have hsplit :
        (∑ a : Fin n, ∑ b : Fin n,
          (S a b * ∑ r : Fin c, (Q a r - Q b r) ^ 2 + S b a * ∑ r : Fin c, (Q a r - Q b r) ^ 2)) =
        (∑ a : Fin n, ∑ b : Fin n, S a b * ∑ r : Fin c, (Q a r - Q b r) ^ 2) +
          (∑ a : Fin n, ∑ b : Fin n, S b a * ∑ r : Fin c, (Q a r - Q b r) ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ a : Fin n, ∑ b : Fin n, S b a * ∑ r : Fin c, (Q a r - Q b r) ^ 2) =
          ∑ a : Fin n, ∑ b : Fin n, S a b * ∑ r : Fin c, (Q a r - Q b r) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit, hswap]
    ring
  refine ⟨htr, ?_⟩
  obtain ⟨eta, hsum, huniq⟩ :=
    Optimization.BoxProjection.existsUnique_simplexWaterfill_sum_eq_one d hγ
  have hsum' : ∑ j : Fin n, adaptiveNeighborRow d γ_eff eta j = 1 := by
    simpa only [adaptiveNeighborRow_def] using hsum
  refine ⟨eta, isUniqueMinOn_sq_add_div_two_mul d hγ eta hsum', fun eta' ⟨hmem', _⟩ ↦ ?_⟩
  have hsum'' : ∑ j : Fin n, Optimization.BoxProjection.simplexWaterfill d γ_eff eta' j = 1 := by
    simpa only [adaptiveNeighborRow_def] using (ProbabilityTheory.isProbDist_iff.mp hmem').2
  exact huniq eta' hsum''

end ConsensusStep3Factor

end Papers.arxiv_2312_11157

end
