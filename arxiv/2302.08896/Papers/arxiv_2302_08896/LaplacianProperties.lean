module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohan Wang, Zhiyong Sun, "Modelling and
   Kron reduction of power flow networks in directed graphs", arXiv:2302.08896 (v1),
   https://arxiv.org/abs/2302.08896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Papers.arxiv_2302_08896.Defs

import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Properties of Weighted Laplacians of Directed Power Flow Networks

Formalization of the incidence-based power-flow formulation and spectral/invertibility properties
of weighted directed Laplacian matrices from Sections 3.3 and 4.1–4.2 of Wang and Sun
(`arXiv:2302.08896v1`):

1. **Incidence decomposition and power-flow law (Section 3.3 & Section 4.1, eqs. `(6)`–`(13)`)**:
   decomposition `H = H_o + H_i` (`incidenceMatrix_eq_out_add_in`) and the vertex power-angle law
   `L *ᵥ θ = H_o *ᵥ (B *ᵥ (Hᵀ *ᵥ θ))` (`weightedLaplacian_mulVec_eq_power_law`).
2. **Equivalence with the conventional directed Laplacian (Section 4.2, eqs. `(14)`–`(15)`)**:
   entrywise formulas `weightedLaplacian_apply_of_ne` and `weightedLaplacian_apply_diag`, proving
   `L = L_conv = D - A = A.outLaplacian` (`weightedLaplacian_eq_convLaplacian`,
   `weightedLaplacian_eq_outLaplacian`).
3. **Spectral and sign properties (Theorem 4.1)**: all complex eigenvalues of
   `L` have non-negative real part via Gershgorin's disc theorem
   (`weightedLaplacian_eigenvalue_re_nonneg`), non-negative diagonal entries, non-positive
   off-diagonal entries, zero row sums, `L *ᵥ 1 = 0`, exact symmetry characterization
   (`weightedLaplacian_transpose_eq_iff`), asymmetry and orientation dependence for nonempty
   oriented digraphs (`weightedLaplacian_ne_transpose_of_oriented`,
   `weightedLaplacian_ne_of_reverse_of_oriented`), and a `Fin 2` witness
   (`exists_orientation_dependent_weightedLaplacian`).
4. **Walk products (Remark 2)**: positivity of `walkProduct G.adjMatrix w`
   characterizes directed walks and implies `Relation.ReflTransGen G.digraph.Adj` reachability.
5. **Existence of Schur complements via reachable subsets (Lemma 4.2,
   Sugiyama–Sato 2022)**: `IsUnit (eliminatedBlock G.weightedLaplacian α) ↔ IsReachableSubset
   G.digraph α` (`isUnit_eliminatedBlock_iff_isReachableSubset`), proved via Taussky's irreducible
   diagonal dominance theorem in the backward direction and a closed-component left nullvector in
   the forward direction.
6. **Strongly connected graphs (Lemma 4.3)**: strict positivity of all
   diagonal entries and invertibility of every proper principal eliminated block for `|V| ≥ 2`
   (`stronglyConnected_weightedLaplacian_properties`).
7. **Sink characterization and sink-reachable graphs (Lemma 4.4)**:
   vanishing of `L_{v,v}` iff `v` is a sink, necessity of retaining all sinks for invertibility of
   `eliminatedBlock L α` (`sink_mem_of_isUnit_eliminatedBlock`), and the exact equivalence when
   every eliminated vertex can reach a sink
   (`isUnit_eliminatedBlock_iff_sink_subset_of_sink_reachable`).

## Main declarations

- `incidenceMatrix_eq_out_add_in`, `weightedLaplacian_mulVec_eq_power_law`
- `weightedLaplacian_apply_of_ne`, `weightedLaplacian_apply_diag`,
  `weightedLaplacian_eq_convLaplacian`, `weightedLaplacian_eq_outLaplacian`
- `weightedLaplacian_eigenvalue_re_nonneg`, `weightedLaplacian_diag_nonneg`,
  `weightedLaplacian_offDiag_nonpos`, `weightedLaplacian_rowSum_zero`,
  `weightedLaplacian_mulVec_one`, `exists_orientation_dependent_weightedLaplacian`,
  `weightedLaplacian_transpose_eq_iff`, `weightedLaplacian_ne_transpose_of_oriented`,
  `weightedLaplacian_ne_of_reverse_of_oriented`
- `walkProduct_adjMatrix_pos_iff`, `reflTransGen_of_walkProduct_pos`
- `isUnit_eliminatedBlock_iff_isReachableSubset`,
  `stronglyConnected_weightedLaplacian_properties`
- `weightedLaplacian_diag_eq_zero_iff_isSink`, `weightedLaplacian_diag_pos_of_not_isSink`,
  `sink_mem_of_isUnit_eliminatedBlock`, `isUnit_eliminatedBlock_iff_sink_subset_of_sink_reachable`

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.08896v1`):
  - Section 3.3, Remark 2:
    `incidenceMatrix_eq_out_add_in`, `walkProduct_adjMatrix_pos_iff`,
    `reflTransGen_of_walkProduct_pos`.
  - Section 4.1, eqs. `(10)`–`(13)`:
    `weightedLaplacian_mulVec_eq_power_law`.
  - Section 4.2, eqs. `(14)`–`(15)`: `weightedLaplacian_apply_of_ne`,
    `weightedLaplacian_apply_diag`, `weightedLaplacian_eq_convLaplacian`,
    `weightedLaplacian_eq_outLaplacian`.
  - Theorem 4.1:
    `weightedLaplacian_eigenvalue_re_nonneg`, `weightedLaplacian_diag_nonneg`,
    `weightedLaplacian_offDiag_nonpos`, `weightedLaplacian_rowSum_zero`,
    `weightedLaplacian_mulVec_one`, `exists_orientation_dependent_weightedLaplacian`,
    `weightedLaplacian_transpose_eq_iff`, `weightedLaplacian_ne_transpose_of_oriented`,
    `weightedLaplacian_ne_of_reverse_of_oriented`.
  - Lemma 4.2: `isUnit_eliminatedBlock_iff_isReachableSubset`.
  - Lemma 4.3: `stronglyConnected_weightedLaplacian_properties`.
  - Lemma 4.4: `weightedLaplacian_diag_eq_zero_iff_isSink`,
    `weightedLaplacian_diag_pos_of_not_isSink`, `sink_mem_of_isUnit_eliminatedBlock`,
    `isUnit_eliminatedBlock_iff_sink_subset_of_sink_reachable`.

## Formalization Notes

- Theorem 4.1(1) in `arXiv:2302.08896v1` states that `L` is asymmetric and orientation-dependent;
  a symmetric weighted digraph has a symmetric weighted Laplacian
  (`weightedLaplacian_transpose_eq_iff`, witnessed by `symmetric_weightedLaplacian_witness`), while
  every nonempty oriented digraph has an asymmetric, orientation-dependent weighted Laplacian
  (`weightedLaplacian_ne_transpose_of_oriented`, `weightedLaplacian_ne_of_reverse_of_oriented`).
- Lemma 4.4(2) in `arXiv:2302.08896v1` claims that for a quasi-strongly-connected digraph with
  sinks, `eliminatedBlock L α` is invertible iff `α` contains all sinks; however, a
  quasi-strongly-connected digraph may contain a directed cycle among eliminated vertices with no
  path to any sink. `isUnit_eliminatedBlock_iff_sink_subset_of_sink_reachable` formalizes the
  sharp sufficient and necessary hypothesis that every vertex outside `α` can reach a sink; see
  `README.md#formalization-notes`.
-/

public section

open scoped Matrix
open Finset Relation

namespace Papers.arxiv_2302_08896

/-! ### 1. Incidence decomposition and power-flow laws -/

section IncidenceAndPowerFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The incidence matrix decomposes as the sum of its outgoing and incoming variations,
`H = H_o + H_i` (`Section 3.3`), because `G.digraph` has no self-loops. -/
theorem incidenceMatrix_eq_out_add_in (G : FiniteWeightedDigraph V) :
    G.incidenceMatrix = G.outIncidenceMatrix + G.inIncidenceMatrix := by
  ext i e
  simp only [Matrix.add_apply, FiniteWeightedDigraph.incidenceMatrix_apply,
    FiniteWeightedDigraph.outIncidenceMatrix_apply,
    FiniteWeightedDigraph.inIncidenceMatrix_apply]
  split_ifs with h1 h2
  · have hadj : G.digraph.Adj i i := by
      have h := e.2
      rwa [← h1, ← h2] at h
    exact False.elim (G.loopless.not_adj_self i hadj)
  · ring
  · ring
  · ring

/-- The weighted Laplacian action `L *ᵥ θ` factors through the angle-difference law `φ = Hᵀ *ᵥ θ`,
branch power law `P_edge = -B *ᵥ φ`, and vertex power balance `-P_v = H_o *ᵥ P_edge`
(`Section 4.1`, eqs. `(10)`–`(13)`). -/
theorem weightedLaplacian_mulVec_eq_power_law (G : FiniteWeightedDigraph V) (θ : V → ℝ) :
    G.weightedLaplacian *ᵥ θ =
      G.outIncidenceMatrix *ᵥ (G.weightDiagonal *ᵥ (G.incidenceMatrixᵀ *ᵥ θ)) := by
  rw [FiniteWeightedDigraph.weightedLaplacian_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end IncidenceAndPowerFlow

/-! ### 2. Equivalence of novel and conventional weighted Laplacians -/

section ConventionalEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma weightedLaplacian_apply_eq (G : FiniteWeightedDigraph V) (i j : V) :
    G.weightedLaplacian i j =
      ∑ e : G.Edge, if i = e.1.1 then G.weight e * G.incidenceMatrix j e else 0 := by
  rw [FiniteWeightedDigraph.weightedLaplacian_def, FiniteWeightedDigraph.weightDiagonal_def,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, FiniteWeightedDigraph.outIncidenceMatrix_apply]
  split_ifs <;> ring

private lemma sum_edge_eq_sum_prod (G : FiniteWeightedDigraph V) (f : V × V → ℝ)
    (hf : ∀ p : V × V, ¬ G.digraph.Adj p.1 p.2 → f p = 0) :
    ∑ e : G.Edge, f e.1 = ∑ p : V × V, f p := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : V × V ↦ G.digraph.Adj p.1 p.2)]
  have hzero :
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ ¬ G.digraph.Adj p.1 p.2), f p) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ hf p (Finset.mem_filter.mp hp).2
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
  · exact fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
  · intro p hp
    exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩

/-- Off-diagonal entries (`i ≠ j`) of `G.weightedLaplacian` equal `-G.adjMatrix i j`
(`Section 4.2`, eq. `(14)`). -/
theorem weightedLaplacian_apply_of_ne (G : FiniteWeightedDigraph V) {i j : V} (hij : i ≠ j) :
    G.weightedLaplacian i j = -G.adjMatrix i j := by
  rw [weightedLaplacian_apply_eq]
  have hterm : ∀ e : G.Edge,
      (if i = e.1.1 then G.weight e * G.incidenceMatrix j e else 0) =
        if e.1 = (i, j) then -G.adjMatrix i j else 0 := by
    intro e
    by_cases he : e.1 = (i, j)
    · have hi : i = e.1.1 := (Prod.ext_iff.mp he).1.symm
      have hj : j = e.1.2 := (Prod.ext_iff.mp he).2.symm
      have hji : j ≠ e.1.1 := hi ▸ hij.symm
      have hadj : G.digraph.Adj i j := by
        have h := e.2
        rwa [(Prod.ext_iff.mp he).1, (Prod.ext_iff.mp he).2] at h
      have he_eq : e = ⟨(i, j), hadj⟩ := Subtype.ext he
      calc
        (if i = e.1.1 then G.weight e * G.incidenceMatrix j e else 0) =
            G.weight e * (if j = e.1.1 then 1 else if j = e.1.2 then -1 else 0) := by
          rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, FiniteWeightedDigraph.incidenceMatrix_apply]
        _ = G.weight e * (-1) := by
          rw [ite_eq_right_iff.mpr fun h ↦ (hji h).elim, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
        _ = -(if h : G.digraph.Adj i j then G.weight ⟨(i, j), h⟩ else 0) := by
          simp only [hadj, ↓reduceDIte, he_eq]
          ring
        _ = if e.1 = (i, j) then -G.adjMatrix i j else 0 := by
          rw [ite_eq_left_iff.mpr fun h ↦ (h he).elim, FiniteWeightedDigraph.adjMatrix_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ (he h).elim]
      split_ifs with hi
      · have hj2 : j ≠ e.1.2 := fun h2 ↦ he (Prod.ext hi.symm h2.symm)
        have hj1 : j ≠ e.1.1 := fun h1 ↦ hij (hi.trans h1.symm)
        rw [FiniteWeightedDigraph.incidenceMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ (hj1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hj2 h).elim, mul_zero]
      · rfl
  simp_rw [hterm]
  rw [sum_edge_eq_sum_prod G (fun p ↦ if p = (i, j) then -G.adjMatrix i j else 0) fun p hp ↦ by
    split_ifs with he
    · subst he
      simp [hp]
    · rfl]
  simp

/-- Diagonal entries of `G.weightedLaplacian` equal the weighted out-degree
`G.adjMatrix.outWeight i` (`Section 4.2`, eqs. `(14)`–`(15)`). -/
theorem weightedLaplacian_apply_diag (G : FiniteWeightedDigraph V) (i : V) :
    G.weightedLaplacian i i = G.adjMatrix.outWeight i := by
  rw [weightedLaplacian_apply_eq, Matrix.outWeight_def]
  have hterm : ∀ e : G.Edge,
      (if i = e.1.1 then G.weight e * G.incidenceMatrix i e else 0) =
        if i = e.1.1 then G.adjMatrix e.1.1 e.1.2 else 0 := by
    intro e
    split_ifs with hi
    · rw [FiniteWeightedDigraph.incidenceMatrix_apply, ite_eq_left_iff.mpr fun h ↦ (h hi).elim,
        FiniteWeightedDigraph.adjMatrix_apply]
      simp only [e.2, ↓reduceDIte, mul_one]
    · rfl
  simp_rw [hterm]
  rw [sum_edge_eq_sum_prod G (fun p ↦ if i = p.1 then G.adjMatrix p.1 p.2 else 0) fun p hp ↦ by
    split_ifs <;> simp [hp], Fintype.sum_prod_type]
  simp

/-- The incidence-based weighted Laplacian coincides with `Matrix.outLaplacian G.adjMatrix`. -/
theorem weightedLaplacian_eq_outLaplacian (G : FiniteWeightedDigraph V) :
    G.weightedLaplacian = G.adjMatrix.outLaplacian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [weightedLaplacian_apply_diag, Matrix.outLaplacian_diag,
      FiniteWeightedDigraph.adjMatrix_diag, sub_zero]
  · rw [weightedLaplacian_apply_of_ne G hij, Matrix.outLaplacian_apply_of_ne G.adjMatrix hij]

/-- The incidence-based weighted Laplacian equals the conventional directed Laplacian
`L_conv = D - A` (`Section 4.2`, eq. `(15)`). -/
theorem weightedLaplacian_eq_convLaplacian (G : FiniteWeightedDigraph V) :
    G.weightedLaplacian = G.convLaplacian := by
  rw [weightedLaplacian_eq_outLaplacian, FiniteWeightedDigraph.convLaplacian_eq_outLaplacian]

end ConventionalEquivalence

/-! ### 3. Spectral, sign, and row-sum properties (Theorem 4.1) -/

section Theorem41

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every diagonal entry of `G.weightedLaplacian` is non-negative (`Theorem 4.1(2)`). -/
theorem weightedLaplacian_diag_nonneg (G : FiniteWeightedDigraph V) (i : V) :
    0 ≤ G.weightedLaplacian i i := by
  rw [weightedLaplacian_apply_diag]
  exact Matrix.outWeight_nonneg G.adjMatrix_nonneg i

/-- Every off-diagonal entry (`i ≠ j`) of `G.weightedLaplacian` is non-positive
(`Theorem 4.1(2)`). -/
theorem weightedLaplacian_offDiag_nonpos (G : FiniteWeightedDigraph V) {i j : V} (hij : i ≠ j) :
    G.weightedLaplacian i j ≤ 0 := by
  rw [weightedLaplacian_apply_of_ne G hij]
  exact neg_nonpos.mpr (G.adjMatrix_nonneg i j)

/-- The all-ones vector lies in the right nullspace of `G.weightedLaplacian`
(`Theorem 4.1(3)`). -/
theorem weightedLaplacian_mulVec_one (G : FiniteWeightedDigraph V) :
    G.weightedLaplacian *ᵥ (fun _ ↦ 1) = 0 := by
  rw [weightedLaplacian_eq_outLaplacian]
  exact Matrix.outLaplacian_mulVec_const G.adjMatrix 1

/-- Every row of `G.weightedLaplacian` sums to zero (`Theorem 4.1(3)`). -/
theorem weightedLaplacian_rowSum_zero (G : FiniteWeightedDigraph V) (i : V) :
    ∑ j : V, G.weightedLaplacian i j = 0 := by
  have h := congr_fun (weightedLaplacian_mulVec_one G) i
  simpa [Matrix.mulVec, dotProduct] using h

private lemma offDiagRowSum_weightedLaplacian_map_complex (G : FiniteWeightedDigraph V) (i : V) :
    (G.weightedLaplacian.map Complex.ofReal).offDiagRowSum i = G.weightedLaplacian i i := by
  rw [Matrix.offDiagRowSum_def]
  have hrow := weightedLaplacian_rowSum_zero G i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ G.weightedLaplacian i j)
    (Finset.mem_univ i)] at hrow
  have hsum :
      (∑ j ∈ Finset.univ.erase i, ‖(G.weightedLaplacian.map Complex.ofReal) i j‖) =
        ∑ j ∈ Finset.univ.erase i, -G.weightedLaplacian i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonpos (weightedLaplacian_offDiag_nonpos G hij)
  rw [hsum, Finset.sum_neg_distrib]
  linarith

/-- Every complex eigenvalue `μ` of `G.weightedLaplacian` has non-negative real part
(`Theorem 4.1(1)`), as each Gershgorin disc has center and radius equal to `L_{i,i} ≥ 0`. -/
theorem weightedLaplacian_eigenvalue_re_nonneg (G : FiniteWeightedDigraph V) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' (G.weightedLaplacian.map Complex.ofReal)) μ) :
    0 ≤ μ.re := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue hμ
  rw [Matrix.mem_gershgorinDisc_iff, offDiagRowSum_weightedLaplacian_map_complex,
    Matrix.map_apply] at hi
  have hre : G.weightedLaplacian i i - μ.re ≤ ‖(G.weightedLaplacian i i : ℂ) - μ‖ := by
    simpa using Complex.re_le_norm ((G.weightedLaplacian i i : ℂ) - μ)
  rw [norm_sub_rev] at hre
  linarith

/-- Orientation dependence and asymmetry of the weighted Laplacian on `Fin 2`: reversing the
single directed edge `(0, 1)` to `(1, 0)` changes the weighted Laplacian (`G₁.weightedLaplacian ≠
G₂.weightedLaplacian`), and `G₁.weightedLaplacian` is asymmetric (`Theorem 4.1(1)`). -/
theorem exists_orientation_dependent_weightedLaplacian :
    ∃ G₁ G₂ : FiniteWeightedDigraph (Fin 2),
      G₂.digraph = G₁.digraph.reverse ∧
      G₁.weightedLaplacian ≠ G₂.weightedLaplacian ∧
      G₁.weightedLaplacian ≠ G₁.weightedLaplacianᵀ := by
  let D₁ : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  let G₁ : FiniteWeightedDigraph (Fin 2) :=
    { digraph := D₁
      decAdj := fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))
      loopless := fun u h ↦ by fin_cases u <;> simp [D₁] at h
      weight := fun _ ↦ 1
      weight_pos := fun _ ↦ zero_lt_one }
  let G₂ : FiniteWeightedDigraph (Fin 2) :=
    { digraph := D₁.reverse
      decAdj := fun u v ↦ inferInstanceAs (Decidable (v = 0 ∧ u = 1))
      loopless := fun u h ↦ by fin_cases u <;> simp [D₁] at h
      weight := fun _ ↦ 1
      weight_pos := fun _ ↦ zero_lt_one }
  refine ⟨G₁, G₂, rfl, ?_, ?_⟩
  · intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    rw [weightedLaplacian_apply_of_ne G₁ (by decide),
      weightedLaplacian_apply_of_ne G₂ (by decide)] at h01
    have h1 : G₁.adjMatrix 0 1 = 1 := by simp [G₁, D₁]
    have h2 : G₂.adjMatrix 0 1 = 0 := by simp [G₂, D₁]
    linarith
  · intro hsym
    have h01 := congr_fun (congr_fun hsym 0) 1
    rw [Matrix.transpose_apply, weightedLaplacian_apply_of_ne G₁ (by decide),
      weightedLaplacian_apply_of_ne G₁ (by decide)] at h01
    have h1 : G₁.adjMatrix 0 1 = 1 := by simp [G₁, D₁]
    have h10 : G₁.adjMatrix 1 0 = 0 := by simp [G₁, D₁]
    linarith

/-- The weighted Laplacian `G.weightedLaplacian` is symmetric if and only if the weighted adjacency
matrix `G.adjMatrix` is symmetric (`Theorem 4.1(1)`). -/
theorem weightedLaplacian_transpose_eq_iff (G : FiniteWeightedDigraph V) :
    G.weightedLaplacianᵀ = G.weightedLaplacian ↔ G.adjMatrixᵀ = G.adjMatrix := by
  constructor
  · intro hsym
    ext i j
    rw [Matrix.transpose_apply]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have h := congrFun (congrFun hsym i) j
      rw [Matrix.transpose_apply, weightedLaplacian_apply_of_ne G hij.symm,
        weightedLaplacian_apply_of_ne G hij] at h
      linarith
  · intro hsym
    ext i j
    rw [Matrix.transpose_apply]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have h := congrFun (congrFun hsym i) j
      rw [Matrix.transpose_apply] at h
      rw [weightedLaplacian_apply_of_ne G hij.symm, weightedLaplacian_apply_of_ne G hij, h]

/-- Every nonempty oriented weighted digraph (no antiparallel edges) has an asymmetric weighted
Laplacian (`Theorem 4.1(1)`). -/
theorem weightedLaplacian_ne_transpose_of_oriented (G : FiniteWeightedDigraph V)
    (hori : ∀ u v : V, G.digraph.Adj u v → ¬ G.digraph.Adj v u)
    (hedge : ∃ u v : V, G.digraph.Adj u v) :
    G.weightedLaplacian ≠ G.weightedLaplacianᵀ := by
  obtain ⟨u, v, huv⟩ := hedge
  have huv_ne : u ≠ v := fun h ↦ G.loopless.not_adj_self u (h ▸ huv)
  intro heq
  have h0 := congrFun (congrFun heq u) v
  rw [Matrix.transpose_apply, weightedLaplacian_apply_of_ne G huv_ne,
    weightedLaplacian_apply_of_ne G huv_ne.symm] at h0
  have hpos : 0 < G.adjMatrix u v := (G.adjMatrix_pos_iff u v).mpr huv
  have hzero : G.adjMatrix v u = 0 := by simp [hori u v huv]
  linarith

/-- Reversing the orientation of a nonempty oriented weighted digraph strictly changes its weighted
Laplacian (`Theorem 4.1(1)`). -/
theorem weightedLaplacian_ne_of_reverse_of_oriented (G₁ G₂ : FiniteWeightedDigraph V)
    (hori : ∀ u v : V, G₁.digraph.Adj u v → ¬ G₁.digraph.Adj v u)
    (hedge : ∃ u v : V, G₁.digraph.Adj u v)
    (hrev : G₂.digraph = G₁.digraph.reverse) :
    G₁.weightedLaplacian ≠ G₂.weightedLaplacian := by
  obtain ⟨u, v, huv⟩ := hedge
  have huv_ne : u ≠ v := fun h ↦ G₁.loopless.not_adj_self u (h ▸ huv)
  intro heq
  have h0 := congrFun (congrFun heq u) v
  rw [weightedLaplacian_apply_of_ne G₁ huv_ne, weightedLaplacian_apply_of_ne G₂ huv_ne] at h0
  have hpos : 0 < G₁.adjMatrix u v := (G₁.adjMatrix_pos_iff u v).mpr huv
  have hnot : ¬ G₂.digraph.Adj u v := by
    rw [hrev]; exact hori u v huv
  have hzero : G₂.adjMatrix u v = 0 := by simp [hnot]
  linarith

end Theorem41

/-! ### 4. Walk products (Remark 2) -/

section WalkProduct

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A walk product `walkProduct G.adjMatrix w` is strictly positive if and only if every step
`(w j.castSucc, w j.succ)` is a directed edge of `G.digraph` (`Remark 2`). -/
theorem walkProduct_adjMatrix_pos_iff (G : FiniteWeightedDigraph V) {k : ℕ}
    (w : Fin (k + 1) → V) :
    0 < walkProduct G.adjMatrix w ↔
      ∀ j : Fin k, G.digraph.Adj (w j.castSucc) (w j.succ) := by
  rw [walkProduct_def]
  simp_rw [← G.adjMatrix_pos_iff]
  refine ⟨fun hpos j ↦ ?_, fun hall ↦ Finset.prod_pos fun j _ ↦ hall j⟩
  by_contra hle
  have hzero : G.adjMatrix (w j.castSucc) (w j.succ) = 0 :=
    le_antisymm (not_lt.mp hle) (G.adjMatrix_nonneg _ _)
  have hprod0 : (∏ i : Fin k, G.adjMatrix (w i.castSucc) (w i.succ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero
  linarith

/-- Positivity of the walk product along `w` implies directed reachability from `w 0` to
`w (Fin.last k)` (`Remark 2`). -/
theorem reflTransGen_of_walkProduct_pos (G : FiniteWeightedDigraph V) {k : ℕ}
    (w : Fin (k + 1) → V) (hw : 0 < walkProduct G.adjMatrix w) :
    ReflTransGen G.digraph.Adj (w 0) (w (Fin.last k)) := by
  have hadj := (walkProduct_adjMatrix_pos_iff G w).mp hw
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k),
      ReflTransGen G.digraph.Adj (w 0) (w ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ReflTransGen.refl
    | succ m ih =>
      intro hm
      have hstep := hadj ⟨m, hm⟩
      exact (ih (Nat.le_of_succ_le hm)).tail hstep
  simpa [Fin.last] using hprefix k le_rfl

end WalkProduct

/-! ### 5. Existence of Schur complements via reachable subsets (Lemma 4.2) -/

section Lemma42

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eliminatedBlock_norm_diag_eq (G : FiniteWeightedDigraph V) (α : Finset V)
    (x : {v : V // v ∉ α}) :
    ‖eliminatedBlock G.weightedLaplacian α x x‖ =
      (eliminatedBlock G.weightedLaplacian α).offDiagRowSum x +
        ∑ w ∈ α, G.adjMatrix x.1 w := by
  rw [eliminatedBlock_def, Matrix.submatrix_apply,
    Real.norm_of_nonneg (weightedLaplacian_diag_nonneg G x.1),
    Matrix.offDiagRowSum_def]
  have hrow := weightedLaplacian_rowSum_zero G x.1
  rw [← Finset.add_sum_erase Finset.univ (fun w ↦ G.weightedLaplacian x.1 w)
    (Finset.mem_univ x.1)] at hrow
  have hdiag : G.weightedLaplacian x.1 x.1 =
      ∑ w ∈ Finset.univ.erase x.1, -G.weightedLaplacian x.1 w := by
    rw [Finset.sum_neg_distrib]
    linarith
  have hoff :
      (∑ y ∈ Finset.univ.erase x, ‖(G.weightedLaplacian.submatrix Subtype.val Subtype.val) x y‖) =
        ∑ w ∈ (Finset.univ.erase x.1).filter (· ∉ α), -G.weightedLaplacian x.1 w := by
    refine Finset.sum_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨Subtype.ext_iff.not.mp (Finset.mem_erase.mp hy).1, y.2⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hw
      refine ⟨⟨w, hw.2⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      exact Subtype.ext_iff.not.mpr hw.1
    · intro y hy
      have hne : x.1 ≠ y.1 := Subtype.ext_iff.not.mp (Finset.mem_erase.mp hy).1.symm
      simp only [Matrix.submatrix_apply, Real.norm_eq_abs]
      exact abs_of_nonpos (weightedLaplacian_offDiag_nonpos G hne)
  have hα :
      (∑ w ∈ (Finset.univ.erase x.1).filter (fun w ↦ ¬ w ∉ α), -G.weightedLaplacian x.1 w) =
        ∑ w ∈ α, G.adjMatrix x.1 w := by
    have hfilt : (Finset.univ.erase x.1).filter (fun w ↦ ¬ w ∉ α) = α := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Classical.not_not]
      exact ⟨fun h ↦ h.2, fun hw ↦ ⟨fun hwx ↦ x.2 (hwx ▸ hw), hw⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hxw : x.1 ≠ w := fun hwx ↦ x.2 (hwx ▸ hw)
    rw [weightedLaplacian_apply_of_ne G hxw, neg_neg]
  rw [hdiag, hoff, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase x.1) (· ∉ α), hα]

private lemma eliminatedBlock_isRowDiagDominant (G : FiniteWeightedDigraph V) (α : Finset V) :
    (eliminatedBlock G.weightedLaplacian α).IsRowDiagDominant := by
  intro x
  have heq := eliminatedBlock_norm_diag_eq G α x
  have hnonneg : 0 ≤ ∑ w ∈ α, G.adjMatrix x.1 w :=
    Finset.sum_nonneg fun w _ ↦ G.adjMatrix_nonneg x.1 w
  linarith

private lemma eliminatedBlock_offDiagAdj_iff (G : FiniteWeightedDigraph V) (α : Finset V)
    (x y : {v : V // v ∉ α}) :
    (eliminatedBlock G.weightedLaplacian α).OffDiagAdj x y ↔ G.digraph.Adj x.1 y.1 := by
  rw [Matrix.offDiagAdj_iff, eliminatedBlock_def, Matrix.submatrix_apply]
  refine ⟨fun ⟨hne, hval⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · have hxy : x.1 ≠ y.1 := Subtype.ext_iff.not.mp hne
    rw [weightedLaplacian_apply_of_ne G hxy, neg_ne_zero] at hval
    exact (G.adjMatrix_pos_iff x.1 y.1).mp
      (lt_of_le_of_ne (G.adjMatrix_nonneg x.1 y.1) hval.symm)
  · have hxy : x.1 ≠ y.1 := fun h ↦ G.loopless.not_adj_self x.1 (h ▸ hadj)
    refine ⟨Subtype.ext_iff.not.mpr hxy, ?_⟩
    rw [weightedLaplacian_apply_of_ne G hxy, neg_ne_zero]
    exact ((G.adjMatrix_pos_iff x.1 y.1).mpr hadj).ne'

private lemma reachable_strict_row_of_reflTransGen (G : FiniteWeightedDigraph V) (α : Finset V)
    {u v : V} (hv : v ∈ α) (hp : ReflTransGen G.digraph.Adj u v) (hu : u ∉ α) :
    ∃ z : {w : V // w ∉ α},
      ReflTransGen (eliminatedBlock G.weightedLaplacian α).OffDiagAdj ⟨u, hu⟩ z ∧
        (eliminatedBlock G.weightedLaplacian α).offDiagRowSum z <
          ‖eliminatedBlock G.weightedLaplacian α z z‖ := by
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact False.elim (hu hv)
  | @head a b hab hbp ih =>
    by_cases hb : b ∈ α
    · refine ⟨⟨a, hu⟩, ReflTransGen.refl, ?_⟩
      rw [eliminatedBlock_norm_diag_eq]
      have hpos : 0 < ∑ w ∈ α, G.adjMatrix a w :=
        Finset.sum_pos' (fun w _ ↦ G.adjMatrix_nonneg a w)
          ⟨b, hb, (G.adjMatrix_pos_iff a b).mpr hab⟩
      linarith
    · obtain ⟨z, hz_path, hz_strict⟩ := ih hb
      have hadj_ab : (eliminatedBlock G.weightedLaplacian α).OffDiagAdj ⟨a, hu⟩ ⟨b, hb⟩ :=
        (eliminatedBlock_offDiagAdj_iff G α ⟨a, hu⟩ ⟨b, hb⟩).mpr hab
      exact ⟨z, hz_path.head hadj_ab, hz_strict⟩

private lemma not_isUnit_eliminatedBlock_of_not_reachable (G : FiniteWeightedDigraph V)
    (α : Finset V) {u₀ : V} (hu₀ : u₀ ∉ α)
    (hno : ∀ v ∈ α, ¬ ReflTransGen G.digraph.Adj u₀ v) :
    ¬ IsUnit (eliminatedBlock G.weightedLaplacian α) := by
  classical
  let E := {v : V // v ∉ α}
  let S : Finset E := Finset.univ.filter fun y : E ↦ ReflTransGen G.digraph.Adj u₀ y.1
  have hu₀S : (⟨u₀, hu₀⟩ : E) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
  have hclosed_alpha : ∀ x ∈ S, ∀ w ∈ α, ¬ G.digraph.Adj x.1 w := by
    intro x hx w hw hadj
    have hreach_x : ReflTransGen G.digraph.Adj u₀ x.1 := (Finset.mem_filter.mp hx).2
    exact hno w hw (hreach_x.tail hadj)
  have hclosed_S : ∀ x ∈ S, ∀ y : E, y ∉ S → ¬ G.digraph.Adj x.1 y.1 := by
    intro x hx y hy hadj
    have hreach_x : ReflTransGen G.digraph.Adj u₀ x.1 := (Finset.mem_filter.mp hx).2
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hreach_x.tail hadj⟩)
  have hM_zero : ∀ x ∈ S, ∀ y : E, y ∉ S →
      eliminatedBlock G.weightedLaplacian α x y = 0 := by
    intro x hx y hy
    have hne : x.1 ≠ y.1 := fun hxy ↦ hy (Subtype.ext hxy ▸ hx)
    rw [eliminatedBlock_def, Matrix.submatrix_apply,
      weightedLaplacian_apply_of_ne G hne, neg_eq_zero]
    by_cases hadj : G.digraph.Adj x.1 y.1
    · exact False.elim (hclosed_S x hx y hy hadj)
    · simp [hadj]
  have hrowS : ∀ x ∈ S, ∑ y ∈ S, eliminatedBlock G.weightedLaplacian α x y = 0 := by
    intro x hx
    have hdiag_S : ‖eliminatedBlock G.weightedLaplacian α x x‖ =
        (eliminatedBlock G.weightedLaplacian α).offDiagRowSum x := by
      have heq := eliminatedBlock_norm_diag_eq G α x
      have hsum0 : ∑ w ∈ α, G.adjMatrix x.1 w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by simp [hclosed_alpha x hx w hw]
      linarith
    have hM_diag_nonneg : 0 ≤ eliminatedBlock G.weightedLaplacian α x x := by
      rw [eliminatedBlock_def, Matrix.submatrix_apply]
      exact weightedLaplacian_diag_nonneg G x.1
    have hsumE : ∑ y : E, eliminatedBlock G.weightedLaplacian α x y = 0 := by
      have hoff_neg :
          (∑ y ∈ Finset.univ.erase x, eliminatedBlock G.weightedLaplacian α x y) =
            -(eliminatedBlock G.weightedLaplacian α).offDiagRowSum x := by
        rw [Matrix.offDiagRowSum_def, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hxy : x.1 ≠ y.1 := Subtype.ext_iff.not.mp (Finset.mem_erase.mp hy).1.symm
        have hle : eliminatedBlock G.weightedLaplacian α x y ≤ 0 := by
          rw [eliminatedBlock_def, Matrix.submatrix_apply]
          exact weightedLaplacian_offDiag_nonpos G hxy
        rw [Real.norm_of_nonpos hle, neg_neg]
      rw [← Finset.add_sum_erase Finset.univ
        (fun y ↦ eliminatedBlock G.weightedLaplacian α x y) (Finset.mem_univ x), hoff_neg]
      rw [Real.norm_of_nonneg hM_diag_nonneg] at hdiag_S
      linarith
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)
      (fun y ↦ eliminatedBlock G.weightedLaplacian α x y)
    have hcomp0 :
        (∑ y ∈ Finset.univ.filter (· ∉ S), eliminatedBlock G.weightedLaplacian α x y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ hM_zero x hx y (Finset.mem_filter.mp hy).2
    have hfiltS : Finset.univ.filter (· ∈ S) = S := Finset.filter_univ_mem S
    rw [hfiltS, hcomp0, add_zero] at hsplit
    linarith
  let A : Matrix S S ℝ :=
    (eliminatedBlock G.weightedLaplacian α).submatrix Subtype.val Subtype.val
  have hA_one : A *ᵥ (fun _ : S ↦ (1 : ℝ)) = 0 := by
    ext i
    simp only [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_one, Pi.zero_apply]
    rw [Finset.sum_coe_sort S (fun y ↦ eliminatedBlock G.weightedLaplacian α i.1 y)]
    exact hrowS i.1 i.2
  have hA_not_unit : ¬ IsUnit A := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro hinj
    have h10 : (fun _ : S ↦ (1 : ℝ)) = 0 := hinj (hA_one.trans (Matrix.mulVec_zero A).symm)
    have hval := congr_fun h10 ⟨⟨u₀, hu₀⟩, hu₀S⟩
    norm_num at hval
  have hAT_not_unit : ¬ IsUnit Aᵀ := fun hT ↦ hA_not_unit (A.isUnit_iff_isUnit_det.mpr
    (by simpa [Matrix.det_transpose] using Aᵀ.isUnit_iff_isUnit_det.mp hT))
  rw [← Matrix.mulVec_injective_iff_isUnit, Function.Injective] at hAT_not_unit
  push Not at hAT_not_unit
  obtain ⟨w₁, w₂, hw_eq, hw_ne⟩ := hAT_not_unit
  let w : S → ℝ := w₁ - w₂
  have hw0 : Aᵀ *ᵥ w = 0 := by simp [w, Matrix.mulVec_sub, hw_eq]
  have hw_ne0 : w ≠ 0 := sub_ne_zero.mpr hw_ne
  let v : E → ℝ := fun x ↦ if hx : x ∈ S then w ⟨x, hx⟩ else 0
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    apply hw_ne0
    ext i
    simpa [v, i.2] using congr_fun hv0 i.1
  have hMT_v : (eliminatedBlock G.weightedLaplacian α)ᵀ *ᵥ v = 0 := by
    ext y
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    have hsum_v :
        (∑ x : E, eliminatedBlock G.weightedLaplacian α x y * v x) =
          ∑ x ∈ S, eliminatedBlock G.weightedLaplacian α x y *
            (if hx : x ∈ S then w ⟨x, hx⟩ else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro x _ hxS
      simp [v, hxS]
    rw [hsum_v]
    by_cases hy : y ∈ S
    · have hrow_w := congr_fun hw0 ⟨y, hy⟩
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply, Pi.zero_apply] at hrow_w
      rw [← Finset.sum_coe_sort S (fun x ↦ eliminatedBlock G.weightedLaplacian α x y *
        (if hx : x ∈ S then w ⟨x, hx⟩ else 0))]
      simpa using hrow_w
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [hM_zero x hx y hy, zero_mul]
  intro hM_unit
  have hMT_unit : IsUnit (eliminatedBlock G.weightedLaplacian α)ᵀ :=
    (eliminatedBlock G.weightedLaplacian α)ᵀ.isUnit_iff_isUnit_det.mpr
      (by simpa [Matrix.det_transpose] using
        (eliminatedBlock G.weightedLaplacian α).isUnit_iff_isUnit_det.mp hM_unit)
  have hMT_inj := Matrix.mulVec_injective_iff_isUnit.mpr hMT_unit
  exact hv_ne0 (hMT_inj (hMT_v.trans
    (Matrix.mulVec_zero (eliminatedBlock G.weightedLaplacian α)ᵀ).symm))

/-- **Existence of Schur complement (Lemma 4.2, Sugiyama–Sato 2022)**:
for a proper vertex subset `α` with `2 ≤ α.card`, the eliminated diagonal block
`eliminatedBlock G.weightedLaplacian α` is invertible if and only if `α` is a reachable subset of
`G.digraph`. -/
theorem isUnit_eliminatedBlock_iff_isReachableSubset (G : FiniteWeightedDigraph V)
    {α : Finset V} (hα2 : 2 ≤ α.card) (hαu : α ≠ Finset.univ) :
    IsUnit (eliminatedBlock G.weightedLaplacian α) ↔ IsReachableSubset G.digraph α := by
  refine ⟨fun hunit ↦ ?_, fun hreach ↦ ?_⟩
  · rw [isReachableSubset_def]
    refine ⟨hα2, hαu, fun u hu ↦ ?_⟩
    by_contra hno
    push Not at hno
    exact not_isUnit_eliminatedBlock_of_not_reachable G α hu hno hunit
  · rw [isReachableSubset_def] at hreach
    refine Matrix.isUnit_of_isRowDiagDominant_of_reachable
      (eliminatedBlock_isRowDiagDominant G α) fun x ↦ ?_
    obtain ⟨v, hv, hp⟩ := hreach.2.2 x.1 x.2
    exact reachable_strict_row_of_reflTransGen G α hv hp x.2

end Lemma42

/-! ### 6. Strongly connected weighted Laplacians (Lemma 4.3) -/

section Lemma43

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `G.digraph` is strongly connected on `2 ≤ Fintype.card V` vertices, then every diagonal
entry of `G.weightedLaplacian` is strictly positive and every proper eliminated block with
`2 ≤ α.card` is invertible (`Lemma 4.3`). -/
theorem stronglyConnected_weightedLaplacian_properties (G : FiniteWeightedDigraph V)
    (hsc : G.digraph.IsStronglyConnected) (hcard : 2 ≤ Fintype.card V) :
    (∀ i : V, 0 < G.weightedLaplacian i i) ∧
      (∀ α : Finset V, 2 ≤ α.card → α ≠ Finset.univ →
        IsUnit (eliminatedBlock G.weightedLaplacian α)) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun i ↦ ?_, fun α hα2 hαu ↦ ?_⟩
  · obtain ⟨j, hji⟩ := exists_ne i
    have hp : ReflTransGen G.digraph.Adj i j := hsc.reflTransGen i j
    have hout : ∃ k : V, G.digraph.Adj i k := by
      induction hp using ReflTransGen.head_induction_on with
      | refl => exact False.elim (hji rfl)
      | @head a b hab _ _ => exact ⟨b, hab⟩
    obtain ⟨k, hik⟩ := hout
    rw [weightedLaplacian_apply_diag, Matrix.outWeight_def]
    exact Finset.sum_pos' (fun w _ ↦ G.adjMatrix_nonneg i w)
      ⟨k, Finset.mem_univ k, (G.adjMatrix_pos_iff i k).mpr hik⟩
  · rw [isUnit_eliminatedBlock_iff_isReachableSubset G hα2 hαu, isReachableSubset_def]
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < α.card)
    exact ⟨hα2, hαu, fun u _ ↦ ⟨v, hv, hsc.reflTransGen u v⟩⟩

end Lemma43

/-! ### 7. Sink vertices and sink-reachable digraphs (Lemma 4.4) -/

section Lemma44

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `v`-th diagonal entry of `G.weightedLaplacian` vanishes if and only if `v` is a sink of
`G.digraph` (`Lemma 4.4(1)`). -/
theorem weightedLaplacian_diag_eq_zero_iff_isSink (G : FiniteWeightedDigraph V) (v : V) :
    G.weightedLaplacian v v = 0 ↔ isSink G.digraph v := by
  rw [weightedLaplacian_apply_diag, Matrix.outWeight_def,
    Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ G.adjMatrix_nonneg v w, isSink_iff]
  refine ⟨fun h w hadj ↦ ?_, fun h w _ ↦ ?_⟩
  · have hpos := (G.adjMatrix_pos_iff v w).mpr hadj
    linarith [h w (Finset.mem_univ w)]
  · simp [h w]

/-- If `v` is not a sink of `G.digraph`, then `G.weightedLaplacian v v > 0`
(`Lemma 4.4(1)`). -/
theorem weightedLaplacian_diag_pos_of_not_isSink (G : FiniteWeightedDigraph V) {v : V}
    (hv : ¬ isSink G.digraph v) :
    0 < G.weightedLaplacian v v :=
  lt_of_le_of_ne (weightedLaplacian_diag_nonneg G v)
    (Ne.symm (mt (weightedLaplacian_diag_eq_zero_iff_isSink G v).mp hv))

/-- If `eliminatedBlock G.weightedLaplacian α` is invertible, then every sink vertex of `G.digraph`
must be retained in `α` (`Lemma 4.4(2)`). -/
theorem sink_mem_of_isUnit_eliminatedBlock (G : FiniteWeightedDigraph V) {α : Finset V}
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α)) :
    ∀ s : V, isSink G.digraph s → s ∈ α := by
  intro s hs
  by_contra hs_not
  let x : {v : V // v ∉ α} := ⟨s, hs_not⟩
  have hrow0 : ∀ y : {v : V // v ∉ α}, eliminatedBlock G.weightedLaplacian α x y = 0 := by
    intro y
    rw [eliminatedBlock_def, Matrix.submatrix_apply]
    rcases eq_or_ne s y.1 with hsy | hsy
    · rw [← hsy]
      exact (weightedLaplacian_diag_eq_zero_iff_isSink G s).mpr hs
    · rw [weightedLaplacian_apply_of_ne G hsy, neg_eq_zero]
      simp [isSink_iff.mp hs y.1]
  have hdet0 : (eliminatedBlock G.weightedLaplacian α).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero x hrow0
  have hdet_unit := (eliminatedBlock G.weightedLaplacian α).isUnit_iff_isUnit_det.mp hunit
  exact isUnit_iff_ne_zero.mp hdet_unit hdet0

/-- When every vertex outside `α` can reach at least one sink of `G.digraph`, the eliminated block
`eliminatedBlock G.weightedLaplacian α` is invertible if and only if `α` contains all sinks of
`G.digraph` (`Lemma 4.4(2)`). -/
theorem isUnit_eliminatedBlock_iff_sink_subset_of_sink_reachable (G : FiniteWeightedDigraph V)
    {α : Finset V} (hα2 : 2 ≤ α.card) (hαu : α ≠ Finset.univ)
    (hsink_reach : ∀ u ∉ α, ∃ s : V, isSink G.digraph s ∧ ReflTransGen G.digraph.Adj u s) :
    IsUnit (eliminatedBlock G.weightedLaplacian α) ↔ ∀ s : V, isSink G.digraph s → s ∈ α := by
  refine ⟨sink_mem_of_isUnit_eliminatedBlock G, fun hsinks ↦ ?_⟩
  rw [isUnit_eliminatedBlock_iff_isReachableSubset G hα2 hαu, isReachableSubset_def]
  refine ⟨hα2, hαu, fun u hu ↦ ?_⟩
  obtain ⟨s, hs, hp⟩ := hsink_reach u hu
  exact ⟨s, hsinks s hs, hp⟩

end Lemma44

end Papers.arxiv_2302_08896
