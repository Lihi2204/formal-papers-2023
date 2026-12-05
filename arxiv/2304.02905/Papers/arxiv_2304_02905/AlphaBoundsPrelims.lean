module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A, Naveen Palanivel, "A
   study on $A_\alpha$-spectrum and $A_\alpha$-energy of unitary addition Cayley graphs",
   arXiv:2304.02905, https://arxiv.org/abs/2304.02905. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02905.Defs
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SpectralGraph.ConvexAdjPositivity
import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacianSpec
import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SimpleGraph.Energetic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# General $A_\alpha$-Energy Bounds and Equality Characterizations (Preliminary Theorems)

Trace/Frobenius identities for $A_\alpha(G)$, **Theorem 2.8** (`\label{bou5}`, Shanmukha et al.
2021), and **Theorem 2.7** (`\label{bou1}`, Pirzada et al. 2021) parts (1)–(4) with
counterexamples and sharp repairs (`UACG.tex`, `arXiv:2304.02905`,
Section 2; see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2304_02905

/-! ### 1. Trace, Frobenius, and Shifted-Eigenvalue Identities -/

section TraceIdentities

variable {V : Type*} [Fintype V]

private lemma sum_sortedConvexAdjEigenvalue_pow_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (k : ℕ) :
    ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i ^ k =
      ((G.convexAdjMatrix α) ^ k).trace := by
  let hH := G.isHermitian_convexAdjMatrix α
  rw [Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _
    (fun v ↦ hH.eigenvalues v ^ k) fun i ↦ by
      rw [G.sortedConvexAdjEigenvalue_def, hH.eigenvalues_apply_equivOfCardEq]]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using (hH.trace_pow_eq_sum_eigenvalues_pow k).symm

/-- The sum of the sorted $A_\alpha$-eigenvalues of `G` equals `2 * α * #G.edgeFinset`. -/
theorem sum_sortedConvexAdjEigenvalue_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i =
      2 * α * (G.edgeFinset.card : ℝ) := by
  have h1 := sum_sortedConvexAdjEigenvalue_pow_eq G α 1; simp only [pow_one] at h1
  rw [h1, Matrix.trace]; simp_rw [Matrix.diag_apply, G.convexAdjMatrix_apply_self]
  rw [← Finset.mul_sum, show ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) from by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges]; ring

/-- The squared Frobenius norm of `G.adjMatrix ℝ` equals `2 * #G.edgeFinset`. -/
theorem sum_adjMatrix_sq_eq_two_mul_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, (G.adjMatrix ℝ u v) ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  have htr : ((G.adjMatrix ℝ) ^ 2).trace = ∑ u : V, ∑ v : V, (G.adjMatrix ℝ u v) ^ 2 := by
    rw [sq, Matrix.trace]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [G.adjMatrix_apply]; by_cases huv : G.Adj u v <;> simp [huv, G.adj_comm]
  rw [← htr, G.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset ℝ]

/-- The sum of squares of the sorted $A_\alpha$-eigenvalues of `G` equals
`α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * #G.edgeFinset)`. -/
theorem sum_sortedConvexAdjEigenvalue_sq_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i ^ 2 =
      α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (G.edgeFinset.card : ℝ)) := by
  have hD2 : ((G.degMatrix ℝ) * (G.degMatrix ℝ)).trace = G.firstZagrebIndex := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq, Matrix.trace]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [Matrix.diag_apply, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, sq]
  have hDA : ((G.degMatrix ℝ) * (G.adjMatrix ℝ)).trace = 0 := by
    rw [Matrix.trace]; exact Finset.sum_eq_zero fun v _ ↦ by
      rw [Matrix.diag_apply, SimpleGraph.degMatrix, Matrix.diagonal_mul, G.adjMatrix_apply]; simp
  rw [sum_sortedConvexAdjEigenvalue_pow_eq G α 2, sq, G.convexAdjMatrix_def, add_mul, mul_add,
    mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, hD2, hDA,
    Matrix.trace_mul_comm (G.adjMatrix ℝ)]
  rw [← sq, G.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset ℝ]; ring

/-- Shifted-eigenvalue identity: for $\theta_i = \lambda_i(A_\alpha(G)) - 2\alpha m / n$,
$\sum_i \theta_i^2 = \alpha^2 \zeta(G) + (1 - \alpha)^2 (2m) - 4\alpha^2 m^2 / n$. -/
theorem sum_shiftedEigenvalues_sq_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    ∑ i : Fin (Fintype.card V),
        (G.sortedConvexAdjEigenvalue α i -
          2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 2 =
      α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (G.edgeFinset.card : ℝ)) -
        4 * α ^ 2 * (G.edgeFinset.card : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero, G.firstZagrebIndex_eq_sum_degree_sq,
      Finset.eq_empty_of_forall_notMem fun e ↦ Sym2.ind (fun u _ ↦ isEmptyElim u) e]
  · set c : ℝ := 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hexp : ∑ i : Fin (Fintype.card V), (G.sortedConvexAdjEigenvalue α i - c) ^ 2 =
          (∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i ^ 2) -
            2 * c * (∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i) +
            (Fintype.card V : ℝ) * c ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hexp, sum_sortedConvexAdjEigenvalue_eq G α, sum_sortedConvexAdjEigenvalue_sq_eq G α]
    dsimp only [c]; field_simp [hn]; ring

end TraceIdentities

/-! ### 2. Internal Spectral, Shifted-Sum, and Graph-Family Helpers -/

section HelpersEq

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_shiftedEigenvalues_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    ∑ i : Fin (Fintype.card V), (G.sortedConvexAdjEigenvalue α i -
      2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact Finset.sum_eq_zero fun i _ ↦
      (Nat.not_lt_zero i.1 (Fintype.card_eq_zero (α := V) ▸ i.isLt)).elim
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, sum_sortedConvexAdjEigenvalue_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn]; ring

private lemma alphaEnergy_eq_two_mul_sum_pos (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    let θ : Fin (Fintype.card V) → ℝ := fun i ↦
      G.sortedConvexAdjEigenvalue α i - 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
    let P := Finset.univ.filter fun i ↦ 0 ≤ θ i
    let N := Finset.univ.filter fun i ↦ θ i < 0
    alphaEnergy G α = 2 * ∑ i ∈ P, θ i ∧ alphaEnergy G α = 2 * ∑ i ∈ N, (-θ i) := by
  intro θ P N
  have hpart : Disjoint P N ∧ P ∪ N = Finset.univ :=
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h2 h1,
      by ext i; simpa [P, N] using le_or_gt 0 (θ i)⟩
  have hsum0 : ∑ i ∈ P, θ i + ∑ i ∈ N, θ i = 0 := by
    rw [← Finset.sum_union hpart.1, hpart.2]; exact sum_shiftedEigenvalues_eq_zero G α
  have hPN : ∑ i ∈ P, θ i = ∑ i ∈ N, (-θ i) := by rw [Finset.sum_neg_distrib]; linarith
  have hE : alphaEnergy G α = ∑ i ∈ P, θ i + ∑ i ∈ N, (-θ i) := by
    rw [alphaEnergy_def]; change ∑ i : Fin (Fintype.card V), |θ i| = _
    rw [← hpart.2, Finset.sum_union hpart.1]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.mp hi).2)
      (Finset.sum_congr rfl fun i hi ↦ abs_of_neg (Finset.mem_filter.mp hi).2)
  exact ⟨by linarith, by linarith⟩

private lemma shifted_zero_nonneg [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    0 ≤ G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ -
      2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  let θ : Fin (Fintype.card V) → ℝ := fun i ↦
    G.sortedConvexAdjEigenvalue α i - 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  have hle : ∑ i, θ i ≤ (Fintype.card V : ℝ) * θ ⟨0, Fintype.card_pos⟩ :=
    (Finset.sum_le_sum fun i _ ↦ sub_le_sub_right
      (G.sortedConvexAdjEigenvalue_antitone α (Fin.zero_le i)) _).trans_eq (by simp [θ, mul_sub])
  rw [sum_shiftedEigenvalues_eq_zero] at hle
  nlinarith [show (0 : ℝ) < (Fintype.card V : ℝ) from Nat.cast_pos.mpr Fintype.card_pos]

private lemma two_mul_shifted_zero_le_alphaEnergy [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    2 * (G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ -
      2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ≤ alphaEnergy G α := by
  have hle := Finset.single_le_sum (s := Finset.univ.filter fun i ↦ 0 ≤
    G.sortedConvexAdjEigenvalue α i - 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ))
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, shifted_zero_nonneg G α⟩)
  linarith [(alphaEnergy_eq_two_mul_sum_pos G α).1]

private lemma two_mul_sub_two_mul_shift_le_alphaEnergy [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α r : ℝ)
    (hr : r ≤ G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩) :
    2 * r - 4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ alphaEnergy G α :=
  by linarith [two_mul_shifted_zero_le_alphaEnergy G α,
    show 4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) =
      2 * (2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) by ring]

private lemma sortedConvexAdjEigenvalue_zero_eq_of_alphaEnergy_eq [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α r : ℝ) (hr : r ≤ G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩)
    (heq : alphaEnergy G α = 2 * r - 4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) :
    G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ = r ∧
      alphaEnergy G α = 2 * (G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ -
        2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) := by
  have hE := two_mul_shifted_zero_le_alphaEnergy G α
  have h4 : 4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) =
      2 * (2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) := by ring
  exact ⟨by linarith, by linarith⟩

private lemma alphaEnergy_eq_two_mul_shifted_zero_iff (hcard : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    alphaEnergy G α = 2 * (G.sortedConvexAdjEigenvalue α ⟨0, by omega⟩ -
        2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ↔
      G.sortedConvexAdjEigenvalue α ⟨1, by omega⟩ ≤
        2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let θ : Fin (Fintype.card V) → ℝ := fun i ↦
    G.sortedConvexAdjEigenvalue α i - 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  let P := Finset.univ.filter fun i ↦ 0 ≤ θ i
  have hsplit : ∑ i ∈ P, θ i = θ ⟨0, by omega⟩ + ∑ i ∈ P.erase ⟨0, by omega⟩, θ i :=
    (Finset.add_sum_erase P θ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, shifted_zero_nonneg G α⟩)).symm
  rw [(alphaEnergy_eq_two_mul_sum_pos G α).1, hsplit]
  constructor
  · intro heq; have hrest : ∑ i ∈ P.erase ⟨0, by omega⟩, θ i = 0 := by linarith
    by_contra! hgt
    have hle1 := Finset.single_le_sum (s := P.erase ⟨0, by omega⟩)
      (fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2)
      (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp), Finset.mem_filter.mpr
        ⟨Finset.mem_univ (⟨1, by omega⟩ : Fin (Fintype.card V)), (sub_pos.mpr hgt).le⟩⟩)
    linarith [sub_pos.mpr hgt]
  · intro hle1
    rw [Finset.sum_eq_zero fun i hi ↦ by
      have hge1 : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ i := by
        change 1 ≤ i.1; have : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
      have hle_i := sub_le_sub_right (G.sortedConvexAdjEigenvalue_antitone α hge1)
        (2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ))
      have hge0 : 0 ≤ θ i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      linarith [sub_nonpos.mpr hle1], add_zero]

private lemma convexAdjMatrix_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (v : V) : (G.convexAdjMatrix α *ᵥ (1 : V → ℝ)) v = (G.degree v : ℝ) := by
  rw [G.convexAdjMatrix_mulVec_apply]; simp [G.card_neighborFinset_eq_degree]; ring

private lemma dotProduct_convexAdjMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (1 : V → ℝ) ⬝ᵥ (G.convexAdjMatrix α *ᵥ (1 : V → ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
  simp only [dotProduct, Pi.one_apply, one_mul, convexAdjMatrix_mulVec_one]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma two_mul_card_edgeFinset_le_sortedConvexAdjEigenvalue_zero [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ := by
  have hray := (G.isSymm_convexAdjMatrix α).dotProduct_mulVec_le_maxEigenvalue_mul (1 : V → ℝ)
  rw [dotProduct_convexAdjMatrix_one,
    (G.isSymm_convexAdjMatrix α).maxEigenvalue_eq_eigenvalues₀_zero,
    ← G.sortedConvexAdjEigenvalue_def,
    show (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) by simp] at hray
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)

private lemma dotProduct_convexAdjMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (u : V → ℝ) : u ⬝ᵥ (G.convexAdjMatrix α *ᵥ u) =
      u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) + α * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) := by
  have hmat : G.convexAdjMatrix α = G.adjMatrix ℝ + α • G.lapMatrix ℝ := by
    rw [G.convexAdjMatrix_def, SimpleGraph.lapMatrix, smul_sub, sub_smul, one_smul]; abel
  rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma adjSpectralRadius_le_sortedConvexAdjEigenvalue_zero [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα : 0 ≤ α) :
    G.adjSpectralRadius ≤ G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨u, _, hu_dot, hu_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hL : 0 ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
    simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
  have hquad := dotProduct_convexAdjMatrix_mulVec G α u
  rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one] at hquad
  have hle_max := (G.isSymm_convexAdjMatrix α).dotProduct_mulVec_le_maxEigenvalue_mul u
  rw [hu_dot, mul_one, (G.isSymm_convexAdjMatrix α).maxEigenvalue_eq_eigenvalues₀_zero,
    ← G.sortedConvexAdjEigenvalue_def] at hle_max; nlinarith

private lemma sortedConvexAdjEigenvalue_zero_eq_adjEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.sortedConvexAdjEigenvalue 0 i = G.adjEigenvalues i := by
  rw [G.sortedConvexAdjEigenvalue_def, G.adjEigenvalues_def]
  have hlist : List.ofFn (G.isHermitian_convexAdjMatrix 0).eigenvalues₀ =
      List.ofFn G.isHermitian_adjMatrix_real.eigenvalues₀ := by
    rw [← (G.isHermitian_convexAdjMatrix 0).sort_roots_charpoly_eq_eigenvalues₀,
      ← G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀, G.convexAdjMatrix_zero]
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget; exact hget

end HelpersEq

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [ih hfs, mul_nonneg (hf a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hfs)]

private lemma isRegularOfDegree_two_mul_edges {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) ∧
      2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = α * (r : ℝ) ∧
      G.firstZagrebIndex = (Fintype.card V : ℝ) * (r : ℝ) ^ 2 := by
  have htwo : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hd : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
      simp [hreg.degree_eq]
    linarith
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨htwo, ?_, ?_⟩
  · rw [mul_right_comm 2 α, htwo]; field_simp [hn]
  · rw [hreg.firstZagrebIndex_eq]; nlinarith [htwo]

private lemma regular_adjEigenvalues_one_le_zero_of_shifted_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) {r : ℕ} (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα : α < 1)
    (heq : alphaEnergy G α = 2 * (G.sortedConvexAdjEigenvalue α ⟨0, by omega⟩ -
      2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ))) :
    G.adjEigenvalues ⟨1, by omega⟩ ≤ 0 := by
  have hθ1 := (alphaEnergy_eq_two_mul_shifted_zero_iff hcard G α).mp heq
  rw [isRegularOfDegree_sortedConvexAdjEigenvalue_eq hreg hα.le ⟨1, by omega⟩,
    (isRegularOfDegree_two_mul_edges hreg α).2.1] at hθ1; nlinarith [sub_pos.mpr hα]

private lemma sqrt_firstZagrebIndex_div_card_le_adjSpectralRadius {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ)) ≤ G.adjSpectralRadius := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let x : EuclideanSpace ℝ V := (EuclideanSpace.equiv V ℝ).symm (1 : V → ℝ)
  have hx : ‖x‖ ^ 2 = (Fintype.card V : ℝ) := by rw [EuclideanSpace.real_norm_sq_eq]; simp [x]
  have hAx : ‖(EuclideanSpace.equiv V ℝ).symm (G.adjMatrix ℝ *ᵥ x)‖ ^ 2 = G.firstZagrebIndex := by
    rw [EuclideanSpace.real_norm_sq_eq, G.firstZagrebIndex_eq_sum_degree_sq]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [x, G.adjMatrix_mulVec_apply]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((G.adjMatrix ℝ).l2_opNorm_mulVec x) 2
  rw [hAx, mul_pow, hx, G.l2_opNorm_adjMatrix_eq_spectralRadius,
    G.spectralRadius_eq_adjSpectralRadius] at hsq
  exact (Real.sqrt_le_sqrt ((div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hsq)).trans_eq
    (Real.sqrt_sq G.adjSpectralRadius_nonneg)

private lemma iso_completeBipartite_sortedConvexAdjEigenvalue_eq {V U W : Type*}
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel (completeBipartiteGraph U W).Adj]
    (φ : G ≃g completeBipartiteGraph U W) (α : ℝ) (i : Fin (Fintype.card V))
    (hi : i.1 < Fintype.card (U ⊕ W)) :
    G.sortedConvexAdjEigenvalue α i =
      (completeBipartiteGraph U W).sortedConvexLapEigenvalue α ⟨i.1, hi⟩ := by
  let K := completeBipartiteGraph U W
  have hbip : K.IsBipartite := SimpleGraph.IsBipartite.completeBipartiteGraph U W
  have hlist : List.ofFn (G.isHermitian_convexAdjMatrix α).eigenvalues₀ =
      List.ofFn (K.isHermitian_convexLapMatrix α).eigenvalues₀ := by
    rw [← (G.isHermitian_convexAdjMatrix α).sort_roots_charpoly_eq_eigenvalues₀,
      ← (K.isHermitian_convexLapMatrix α).sort_roots_charpoly_eq_eigenvalues₀,
      ← G.convexAdjCharpoly_def, φ.convexAdjCharpoly_eq α, ← K.convexLapCharpoly_def,
      hbip.convexLapCharpoly_eq_convexAdjCharpoly α]
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  rw [G.sortedConvexAdjEigenvalue_def, K.sortedConvexLapEigenvalue_def]
  simp only [List.getElem?_ofFn, i.isLt, hi, ↓reduceDIte, Option.some.injEq] at hget; exact hget

private lemma degree_completeBipartiteGraph {U W : Type*} [Fintype U] [Fintype W]
    [DecidableRel (completeBipartiteGraph U W).Adj] :
    (∀ u : U, (completeBipartiteGraph U W).degree (Sum.inl u) = Fintype.card W) ∧
      (∀ w : W, (completeBipartiteGraph U W).degree (Sum.inr w) = Fintype.card U) :=
  ⟨fun u ↦ by rw [← SimpleGraph.card_neighborFinset_eq_degree, show (completeBipartiteGraph U W
    ).neighborFinset (Sum.inl u) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by
      ext x; cases x <;> simp, Finset.card_map, Finset.card_univ],
   fun w ↦ by rw [← SimpleGraph.card_neighborFinset_eq_degree, show (completeBipartiteGraph U W
    ).neighborFinset (Sum.inr w) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by
      ext x; cases x <;> simp, Finset.card_map, Finset.card_univ]⟩

private lemma card_edgeFinset_completeBipartiteGraph {U W : Type*} [Fintype U] [Fintype W]
    [DecidableRel (completeBipartiteGraph U W).Adj] :
    (completeBipartiteGraph U W).edgeFinset.card = Fintype.card U * Fintype.card W := by
  classical
  have hsum := (completeBipartiteGraph U W).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum; simp_rw [degree_completeBipartiteGraph.1,
    degree_completeBipartiteGraph.2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [mul_comm (Fintype.card W)] at hsum; linarith

private def completeBipartiteSwapIso (U W : Type*) :
    completeBipartiteGraph U W ≃g completeBipartiteGraph W U where
  toEquiv := Equiv.sumComm U W; map_rel_iff' {a b} := by cases a <;> cases b <;> simp

private def cycleGraphFourIsoK22 :
    SimpleGraph.cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  invFun | Sum.inl 0 => 0 | Sum.inr 0 => 1 | Sum.inl 1 => 2 | Sum.inr 1 => 3
  left_inv a := by fin_cases a <;> rfl
  right_inv b := by rcases b with a | a <;> fin_cases a <;> rfl
  map_rel_iff' {a b} := by
    have h : ∀ u v : Fin 2 ⊕ Fin 2,
        (completeBipartiteGraph (Fin 2) (Fin 2)).Adj u v ↔ u.isLeft ≠ v.isLeft :=
      fun u v ↦ by cases u <;> cases v <;> simp
    rw [h]; fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph_four_edges : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by
  classical
  rw [cycleGraphFourIsoK22.card_edgeFinset_eq, card_edgeFinset_completeBipartiteGraph]; decide

private lemma cycleGraph_four_adjEigenvalues (i : Fin (Fintype.card (Fin 4))) :
    (SimpleGraph.cycleGraph 4).adjEigenvalues i =
      if i.1 = 0 then 2 else if i.1 < 3 then 0 else -2 := by
  classical
  rw [← sortedConvexAdjEigenvalue_zero_eq_adjEigenvalues,
    iso_completeBipartite_sortedConvexAdjEigenvalue_eq cycleGraphFourIsoK22 0 i
      (by simpa using i.isLt)]
  fin_cases i
  · rw [SimpleGraph.sortedConvexLapEigenvalue_completeBipartiteGraph_zero (by simp) le_rfl]
    simp only [Fintype.card_fin, SimpleGraph.completeBipartiteLapRootPlus_apply]; norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [SimpleGraph.sortedConvexLapEigenvalue_completeBipartiteGraph_of_lt_card_right
      (by simp) le_rfl (by decide) (by decide)]; simp
  · rw [SimpleGraph.sortedConvexLapEigenvalue_completeBipartiteGraph_of_card_right_le
      (by simp) le_rfl (by decide) (by decide)]; simp
  · rw [show (⟨3, by simp⟩ : Fin (Fintype.card (Fin 2 ⊕ Fin 2))) =
        ⟨Fintype.card (Fin 2 ⊕ Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
        from Fin.ext (by simp),
      SimpleGraph.sortedConvexLapEigenvalue_completeBipartiteGraph_last (by simp) le_rfl]
    simp only [Fintype.card_fin, SimpleGraph.completeBipartiteLapRootMinus_apply]; norm_num
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma connected_of_two_le_card_maxDegree_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < G.maxDegree := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hG u v; cases w with
  | nil => exact absurd rfl huv
  | @cons _ x _ hadj _ =>
    exact (Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset u x).mpr hadj⟩).trans_le
      (by rw [G.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree u)

/-! ### 3. Upper and Lower Bounds on $\varepsilon_\alpha(G)$ -/

section Bounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper bound on the $A_\alpha$-energy of a finite simple graph `G`:
$\varepsilon_\alpha(G) \le \sqrt{n(\alpha^2 \zeta(G) + 2(1 - \alpha)^2 m) - 4\alpha^2 m^2}$. -/
theorem alphaEnergy_le_bou5 (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    alphaEnergy G α ≤
      Real.sqrt ((Fintype.card V : ℝ) *
        (α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (G.edgeFinset.card : ℝ))) -
        4 * α ^ 2 * (G.edgeFinset.card : ℝ) ^ 2) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [alphaEnergy_def, Fintype.card_eq_zero, Finset.eq_empty_of_forall_notMem fun e ↦
      Sym2.ind (fun u _ ↦ isEmptyElim u) e]
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (Fintype.card V))))
      (f := fun i ↦ |G.sortedConvexAdjEigenvalue α i -
        2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    rw [← alphaEnergy_def, sum_shiftedEigenvalues_sq_eq G α, mul_sub, mul_div_cancel₀ _ hn] at hcs
    exact (Real.sqrt_sq (alphaEnergy_nonneg G α)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- Counterexample showing that replacing `4(\alpha m)^2 / n` by `2(\alpha m)^2 / n` yields an
invalid lower bound for $\varepsilon_\alpha(G)$: on $K_3$ at $\alpha = 1/2$,
$\varepsilon_{1/2}(K_3) = 2 < \sqrt{6}$. -/
theorem bou1_part1_printed_counterexample :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧ 3 ≤ Fintype.card (Fin 3) ∧
      (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ alphaEnergy (⊤ : SimpleGraph (Fin 3)) (1 / 2) = 2 ∧
      Real.sqrt (2 * ((1 / 2 : ℝ) ^ 2 * (⊤ : SimpleGraph (Fin 3)).firstZagrebIndex +
        (1 - 1 / 2 : ℝ) ^ 2 *
          (∑ u : Fin 3, ∑ v : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ u v) ^ 2) -
        2 * ((1 / 2 : ℝ) * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ)) ^ 2 /
          (Fintype.card (Fin 3) : ℝ))) = Real.sqrt 6 ∧
      alphaEnergy (⊤ : SimpleGraph (Fin 3)) (1 / 2) <
        Real.sqrt (2 * ((1 / 2 : ℝ) ^ 2 * (⊤ : SimpleGraph (Fin 3)).firstZagrebIndex +
          (1 - 1 / 2 : ℝ) ^ 2 *
            (∑ u : Fin 3, ∑ v : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ u v) ^ 2) -
          2 * ((1 / 2 : ℝ) * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ)) ^ 2 /
            (Fintype.card (Fin 3) : ℝ))) := by
  have hE : alphaEnergy (⊤ : SimpleGraph (Fin 3)) (1 / 2) = 2 := by
    rw [alphaEnergy_top (by norm_num)]; norm_num
  have hrad : 2 * ((1 / 2 : ℝ) ^ 2 * (⊤ : SimpleGraph (Fin 3)).firstZagrebIndex +
        (1 - 1 / 2 : ℝ) ^ 2 *
          (∑ u : Fin 3, ∑ v : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ u v) ^ 2) -
        2 * ((1 / 2 : ℝ) * ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ)) ^ 2 /
          (Fintype.card (Fin 3) : ℝ)) = 6 := by
    rw [sum_adjMatrix_sq_eq_two_mul_card_edgeFinset, SimpleGraph.firstZagrebIndex_top_fin_three,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num
  refine ⟨SimpleGraph.connected_top, by decide, by norm_num, hE, by rw [hrad], ?_⟩
  rw [hE, hrad, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Sharp quadratic lower bound on the $A_\alpha$-energy:
$\sqrt{2(\alpha^2 \zeta(G) + 2(1-\alpha)^2 m - 4(\alpha m)^2 / n)} \le \varepsilon_\alpha(G)$
for every finite simple graph `G` and every `α : ℝ`. -/
theorem bou1_part1_repaired (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Real.sqrt (2 * (α ^ 2 * G.firstZagrebIndex +
        (1 - α) ^ 2 * (2 * (G.edgeFinset.card : ℝ)) -
        4 * (α * (G.edgeFinset.card : ℝ)) ^ 2 / (Fintype.card V : ℝ))) ≤
      alphaEnergy G α := by
  let θ : Fin (Fintype.card V) → ℝ := fun i ↦
    G.sortedConvexAdjEigenvalue α i - 2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  let P := Finset.univ.filter fun i ↦ 0 ≤ θ i; let N := Finset.univ.filter fun i ↦ θ i < 0
  have hpart : Disjoint P N ∧ P ∪ N = Finset.univ :=
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h2 h1,
      by ext i; simpa [P, N] using le_or_gt 0 (θ i)⟩
  obtain ⟨hEP, hEN⟩ := alphaEnergy_eq_two_mul_sum_pos G α
  have hP := sum_sq_le_sq_sum_of_nonneg P (f := θ) fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hN := sum_sq_le_sq_sum_of_nonneg N (f := fun i ↦ -θ i) fun i hi ↦
    neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le
  have hEP' : ∑ i ∈ P, θ i = alphaEnergy G α / 2 := by linarith
  have hEN' : ∑ i ∈ N, (-θ i) = alphaEnergy G α / 2 := by linarith
  have hsum_sq : 2 * ∑ i : Fin (Fintype.card V), θ i ^ 2 ≤ (alphaEnergy G α) ^ 2 := by
    rw [hEP'] at hP; rw [hEN'] at hN; rw [← hpart.2, Finset.sum_union hpart.1]
    have : ∑ i ∈ N, (-θ i) ^ 2 = ∑ i ∈ N, θ i ^ 2 := by simp
    linarith
  have hid : 2 * (α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (G.edgeFinset.card : ℝ)) -
      4 * (α * (G.edgeFinset.card : ℝ)) ^ 2 / (Fintype.card V : ℝ)) = 2 * ∑ i, θ i ^ 2 := by
    rw [show ∑ i, θ i ^ 2 = _ from sum_shiftedEigenvalues_sq_eq G α]; ring
  exact hid ▸ (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq (alphaEnergy_nonneg G α))

/-- Linear lower bound on the $A_\alpha$-energy:
$4(1 - \alpha)m / n \le \varepsilon_\alpha(G)$ for every finite simple graph `G` and `α : ℝ`. -/
theorem bou1_part2 (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    4 * (1 - α) * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ alphaEnergy G α := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero, alphaEnergy_nonneg]
  · calc 4 * (1 - α) * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
        = 2 * (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) -
          4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by ring
      _ ≤ alphaEnergy G α := two_mul_sub_two_mul_shift_le_alphaEnergy G α _
          (two_mul_card_edgeFinset_le_sortedConvexAdjEigenvalue_zero G α)

/-- Counterexample showing that $4(1 - \alpha)m / n = \varepsilon_\alpha(G)$ does not force all
subsequent adjacency eigenvalues to be strictly negative: $C_4$ is connected on $4 \ge 3$
vertices and attains equality for all $\alpha \in [0, 1)$, yet has zero as an adjacency
eigenvalue. -/
theorem bou1_part2_equality_counterexample :
    (SimpleGraph.cycleGraph 4).Connected ∧ 3 ≤ Fintype.card (Fin 4) ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1, alphaEnergy (SimpleGraph.cycleGraph 4) α =
        4 * (1 - α) * ((SimpleGraph.cycleGraph 4).edgeFinset.card : ℝ) /
          (Fintype.card (Fin 4) : ℝ)) ∧
      ¬ (∀ i : Fin (Fintype.card (Fin 4)), i ≠ 0 →
        (SimpleGraph.cycleGraph 4).adjEigenvalues i < 0) := by
  classical
  have hreg : (SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦
    SimpleGraph.cycleGraph_degree_three_le (n := 1)
  have hEn : (SimpleGraph.cycleGraph 4).energy = 4 := by
    rw [SimpleGraph.energy_def]; simp_rw [cycleGraph_four_adjEigenvalues]
    rw [Fintype.card_fin, Fin.sum_univ_four]; norm_num
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, by decide, fun α hα ↦ ?_, fun hneg ↦ ?_⟩
  · rw [isRegularOfDegree_alphaEnergy_eq hreg hα.2.le, hEn, cycleGraph_four_edges,
      Fintype.card_fin]; ring
  · have h1 := hneg ⟨1, by decide⟩ (by decide); rw [cycleGraph_four_adjEigenvalues] at h1
    norm_num at h1

/-- For `2 ≤ |V|` and `α < 1`, $\varepsilon_\alpha(G) = 4(1 - \alpha)m / n$ if and only if
`G` is regular and `G.adjEigenvalues 1 ≤ 0`. -/
theorem bou1_part2_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : α < 1) :
    alphaEnergy G α = 4 * (1 - α) * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ↔
      G.IsRegular ∧ G.adjEigenvalues ⟨1, by omega⟩ ≤ 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro heq
    obtain ⟨hlam_eq, hE_eq⟩ := sortedConvexAdjEigenvalue_zero_eq_of_alphaEnergy_eq G α _
      (two_mul_card_edgeFinset_le_sortedConvexAdjEigenvalue_zero G α) (by rw [heq]; ring)
    have hdot_eq : (1 : V → ℝ) ⬝ᵥ (G.convexAdjMatrix α *ᵥ (1 : V → ℝ)) =
        (G.isSymm_convexAdjMatrix α).maxEigenvalue * ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
      rw [dotProduct_convexAdjMatrix_one,
        (G.isSymm_convexAdjMatrix α).maxEigenvalue_eq_eigenvalues₀_zero,
        ← G.sortedConvexAdjEigenvalue_def, hlam_eq,
        show (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) by simp]; field_simp [hn]
    have heig := (G.isSymm_convexAdjMatrix α).mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot_eq
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hreg : G.IsRegularOfDegree (G.degree v₀) := fun v ↦ Nat.cast_injective (R := ℝ) (by
      have hv := congrFun heig v; have hv0 := congrFun heig v₀
      simp [convexAdjMatrix_mulVec_one] at hv hv0; exact hv.trans hv0.symm)
    exact ⟨hreg.isRegular, regular_adjEigenvalues_one_le_zero_of_shifted_eq G hcard hreg hα hE_eq⟩
  · rintro ⟨⟨r, hreg⟩, hlam1⟩
    obtain ⟨htwo, hshift, _⟩ := isRegularOfDegree_two_mul_edges hreg α
    have hE := (alphaEnergy_eq_two_mul_shifted_zero_iff hcard G α).mpr (by
      rw [isRegularOfDegree_sortedConvexAdjEigenvalue_eq hreg hα.le ⟨1, by omega⟩, hshift]
      nlinarith [sub_nonneg.mpr hα.le])
    rw [isRegularOfDegree_sortedConvexAdjEigenvalue_eq hreg hα.le ⟨0, Fintype.card_pos⟩,
      ← G.spectralRadius_eq_adjEigenvalues_zero, hreg.spectralRadius_eq, hshift] at hE
    rw [hE]; field_simp [hn]; nlinarith [htwo]

/-- Zagreb lower bound on the $A_\alpha$-energy:
$2\sqrt{\zeta(G) / n} - 4\alpha m / n \le \varepsilon_\alpha(G)$ for every finite simple graph
`G` and every `0 ≤ α`. -/
theorem bou1_part3 (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 ≤ α) :
    2 * Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ)) -
        4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      alphaEnergy G α := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero, G.firstZagrebIndex_eq_sum_degree_sq, alphaEnergy_nonneg]
  · exact two_mul_sub_two_mul_shift_le_alphaEnergy G α _
      ((sqrt_firstZagrebIndex_div_card_le_adjSpectralRadius G).trans
        (adjSpectralRadius_le_sortedConvexAdjEigenvalue_zero G hα))

/-- Counterexamples for the equality condition of the Zagreb lower bound: $C_4$ attains equality
for all $\alpha \in [0, 1)$ with a zero eigenvalue, and $K_{1,2}$ attains equality at $\alpha = 0$
without being regular. -/
theorem bou1_part3_equality_counterexample :
    ((SimpleGraph.cycleGraph 4).Connected ∧ 3 ≤ Fintype.card (Fin 4) ∧
      (∀ α ∈ Set.Ico (0 : ℝ) 1, alphaEnergy (SimpleGraph.cycleGraph 4) α =
        2 * Real.sqrt ((SimpleGraph.cycleGraph 4).firstZagrebIndex / (Fintype.card (Fin 4) : ℝ)) -
          4 * α * ((SimpleGraph.cycleGraph 4).edgeFinset.card : ℝ) /
            (Fintype.card (Fin 4) : ℝ)) ∧
      ¬ (∀ i : Fin (Fintype.card (Fin 4)), i ≠ 0 →
        (SimpleGraph.cycleGraph 4).adjEigenvalues i < 0)) ∧
    (∃ (_ : DecidableRel (completeBipartiteGraph Unit (Fin 2)).Adj),
      (completeBipartiteGraph Unit (Fin 2)).Connected ∧ 3 ≤ Fintype.card (Unit ⊕ Fin 2) ∧
      (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      alphaEnergy (completeBipartiteGraph Unit (Fin 2)) 0 =
        2 * Real.sqrt ((completeBipartiteGraph Unit (Fin 2)).firstZagrebIndex /
          (Fintype.card (Unit ⊕ Fin 2) : ℝ)) -
          4 * (0 : ℝ) * ((completeBipartiteGraph Unit (Fin 2)).edgeFinset.card : ℝ) /
            (Fintype.card (Unit ⊕ Fin 2) : ℝ) ∧
      ¬ (completeBipartiteGraph Unit (Fin 2)).IsRegular) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hconn, hcard, heq2, hnot⟩ := bou1_part2_equality_counterexample
    have hZ : (SimpleGraph.cycleGraph 4).firstZagrebIndex = 16 := by
      have hreg : (SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦
        SimpleGraph.cycleGraph_degree_three_le (n := 1)
      rw [hreg.firstZagrebIndex_eq, cycleGraph_four_edges]; norm_num
    refine ⟨hconn, hcard, fun α hα ↦ ?_, hnot⟩
    rw [heq2 α hα, hZ, cycleGraph_four_edges, Fintype.card_fin]; push_cast
    rw [show (16 : ℝ) / 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  · refine ⟨Classical.decRel _, ?_⟩
    classical
    let K := completeBipartiteGraph Unit (Fin 2)
    have hconn : K.Connected := ⟨fun u v ↦ by
      have hadj : ∀ j : Fin 2, K.Adj (Sum.inl ()) (Sum.inr j) := fun j ↦ by simp [K]
      rcases u with ⟨⟩ | i <;> rcases v with ⟨⟩ | j
      exacts [.refl _, (hadj j).reachable, (hadj i).symm.reachable,
        (hadj i).symm.reachable.trans (hadj j).reachable]⟩
    have hZ : K.firstZagrebIndex = 6 := by
      dsimp only [K]; rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type]
      simp_rw [degree_completeBipartiteGraph.1, degree_completeBipartiteGraph.2]; norm_num
    have hnotreg : ¬ K.IsRegular := fun ⟨d, hd⟩ ↦ by
      have h0 := (hd (Sum.inl ())).symm.trans (degree_completeBipartiteGraph.1 ())
      have h1 := (hd (Sum.inr 0)).symm.trans (degree_completeBipartiteGraph.2 0)
      simp at h0 h1; omega
    have hE0 : alphaEnergy K 0 = 2 * Real.sqrt 2 := by
      rw [alphaEnergy_eq_sum_convexAdjSpectrum, ← (SimpleGraph.IsBipartite.completeBipartiteGraph
        Unit (Fin 2)).convexLapSpectrum_eq_convexAdjSpectrum 0,
        SimpleGraph.convexLapSpectrum_completeBipartiteGraph 0]
      simp only [Fintype.card_unit, Fintype.card_fin, zero_mul, mul_zero, zero_div, sub_zero,
        Nat.add_one_sub_one, Nat.sub_self, Multiset.replicate_zero, Multiset.replicate_one,
        add_zero, Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton,
        SimpleGraph.completeBipartiteLapRootPlus_apply,
        SimpleGraph.completeBipartiteLapRootMinus_apply]
      have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      norm_num; rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    refine ⟨hconn, by simp, by norm_num, ?_, hnotreg⟩
    rw [hE0, hZ, show Fintype.card (Unit ⊕ Fin 2) = 3 by simp]; norm_num

/-- Equality characterization of the Zagreb lower bound for connected graphs `G` with
`2 ≤ |V|` and `α ∈ (0, 1)`: equality holds iff `G` is regular and `G.adjEigenvalues 1 ≤ 0`. -/
theorem bou1_part3_eq_iff_of_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    alphaEnergy G α =
        2 * Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ)) -
          4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ↔
      G.IsRegular ∧ G.adjEigenvalues ⟨1, by omega⟩ ≤ 0 := by
  have : Nonempty V := hG.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro heq
    have hlam := adjSpectralRadius_le_sortedConvexAdjEigenvalue_zero G hα.1.le
    have hsqrt := sqrt_firstZagrebIndex_div_card_le_adjSpectralRadius G
    obtain ⟨hlam_eq, hE_eq⟩ := sortedConvexAdjEigenvalue_zero_eq_of_alphaEnergy_eq G α _ hlam
      (by linarith [two_mul_sub_two_mul_shift_le_alphaEnergy G α _ hlam])
    obtain ⟨u, hu_pos, hu_dot, hu_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
    have hL : 0 ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
      simpa only [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
    have hquad := dotProduct_convexAdjMatrix_mulVec G α u
    rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one] at hquad
    have hle_max := (G.isSymm_convexAdjMatrix α).dotProduct_mulVec_le_maxEigenvalue_mul u
    rw [hu_dot, mul_one, (G.isSymm_convexAdjMatrix α).maxEigenvalue_eq_eigenvalues₀_zero,
      ← G.sortedConvexAdjEigenvalue_def, hlam_eq] at hle_max
    have hconst : ∀ i j : V, u i = u j := fun i j ↦
      (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ u).mp
        (by simpa [Matrix.toLinearMap₂'_apply'] using (by nlinarith [hα.1] :
          u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = 0)) i j (hG.preconnected i j)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hdeg_eq : ∀ v : V, (G.degree v : ℝ) = G.adjSpectralRadius := fun v ↦ by
      have hmul := hu_eig
      rw [show u = u v₀ • (1 : V → ℝ) from funext fun w ↦ by simp [hconst w v₀],
        Matrix.mulVec_smul, smul_comm] at hmul
      simpa [G.adjMatrix_mulVec_apply] using
        congrFun (smul_right_injective (V → ℝ) (hu_pos v₀).ne' hmul) v
    have hreg : G.IsRegularOfDegree (G.degree v₀) := fun v ↦
      Nat.cast_injective (R := ℝ) ((hdeg_eq v).trans (hdeg_eq v₀).symm)
    exact ⟨hreg.isRegular,
      regular_adjEigenvalues_one_le_zero_of_shifted_eq G hcard hreg hα.2 hE_eq⟩
  · rintro ⟨⟨r, hreg⟩, hlam1⟩
    obtain ⟨htwo, _, hZ⟩ := isRegularOfDegree_two_mul_edges hreg α
    rw [(bou1_part2_eq_iff G hcard hα.2).mpr ⟨⟨r, hreg⟩, hlam1⟩, hZ, mul_div_cancel_left₀ _ hn,
      Real.sqrt_sq (Nat.cast_nonneg r)]
    field_simp [hn]; nlinarith [htwo]

/-- Equality characterization of the Zagreb lower bound at `α = 0` (`2 ≤ |V|`):
$\varepsilon_0(G) = 2\sqrt{\zeta(G) / n}$ if and only if
$\rho(G) = \sqrt{\zeta(G) / n}$ and `G.adjEigenvalues 1 ≤ 0`. -/
theorem bou1_part3_eq_iff_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) :
    alphaEnergy G 0 = 2 * Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ)) ↔
      G.adjSpectralRadius = Real.sqrt (G.firstZagrebIndex / (Fintype.card V : ℝ)) ∧
        G.adjEigenvalues ⟨1, by omega⟩ ≤ 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsqrt := sqrt_firstZagrebIndex_div_card_le_adjSpectralRadius G
  have h0 : G.sortedConvexAdjEigenvalue 0 ⟨0, Fintype.card_pos⟩ = G.adjSpectralRadius := by
    rw [sortedConvexAdjEigenvalue_zero_eq_adjEigenvalues,
      G.adjSpectralRadius_eq_adjEigenvalues_zero]
  have h1 := sortedConvexAdjEigenvalue_zero_eq_adjEigenvalues G ⟨1, by omega⟩
  have hE := two_mul_shifted_zero_le_alphaEnergy G 0
  simp only [h0, zero_mul, mul_zero, zero_div, sub_zero] at hE
  constructor
  · intro heq; have hρ : G.adjSpectralRadius = Real.sqrt (G.firstZagrebIndex /
        (Fintype.card V : ℝ)) := by linarith
    have hθ1 := (alphaEnergy_eq_two_mul_shifted_zero_iff hcard G 0).mp
      (by simp only [zero_mul, mul_zero, zero_div, sub_zero, h0, heq, hρ])
    simp only [zero_mul, mul_zero, zero_div, h1] at hθ1; exact ⟨hρ, hθ1⟩
  · rintro ⟨hρ, hlam1⟩
    have hE_eq := (alphaEnergy_eq_two_mul_shifted_zero_iff hcard G 0).mpr
      (by simp only [zero_mul, mul_zero, zero_div, h1]; exact hlam1)
    simp only [zero_mul, mul_zero, zero_div, sub_zero, h0, hρ] at hE_eq; exact hE_eq

/-- Maximum-degree lower bound on the $A_\alpha$-energy for `0 < G.maxDegree` and `α ∈ [0, 1]`:
$\left(\alpha(\Delta + 1) + \sqrt{\alpha^2(\Delta + 1)^2 + 4\Delta(1 - 2\alpha)}\right) -
4\alpha m / n \le \varepsilon_\alpha(G)$. -/
theorem bou1_part4 (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (α * ((G.maxDegree : ℝ) + 1) +
        Real.sqrt (α ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 + 4 * (G.maxDegree : ℝ) * (1 - 2 * α))) -
        4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      alphaEnergy G α := by
  have : Nonempty V := by
    by_contra! hV; have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton; omega
  have hnik := G.convexAdjSpectralRadius_ge_nikiforovAlphaBound hΔ hα0 hα1
  rw [G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1] at hnik
  have hle := two_mul_sub_two_mul_shift_le_alphaEnergy G α _ hnik
  rw [SimpleGraph.nikiforovAlphaBound_def] at hle; linarith

/-- Equality characterization for the maximum-degree lower bound when `G` is connected,
`2 ≤ |V|`, and `α ∈ [0, 1)`: equality holds iff $G \cong K_{1, \Delta}$. -/
theorem bou1_part4_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    alphaEnergy G α =
        (α * ((G.maxDegree : ℝ) + 1) +
          Real.sqrt (α ^ 2 * ((G.maxDegree : ℝ) + 1) ^ 2 +
            4 * (G.maxDegree : ℝ) * (1 - 2 * α))) -
          4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ↔
      Nonempty (G ≃g completeBipartiteGraph Unit (Fin G.maxDegree)) := by
  have : Nonempty V := hG.nonempty
  have hΔ : 0 < G.maxDegree := connected_of_two_le_card_maxDegree_pos hG hcard
  have hlam : G.convexAdjSpectralRadius α = G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ :=
    G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le
  constructor
  · intro heq
    obtain ⟨hlam_eq, _⟩ := sortedConvexAdjEigenvalue_zero_eq_of_alphaEnergy_eq G α
      (SimpleGraph.nikiforovAlphaBound G.maxDegree α)
      (hlam ▸ G.convexAdjSpectralRadius_ge_nikiforovAlphaBound hΔ hα0 hα1.le)
      (by rw [heq, SimpleGraph.nikiforovAlphaBound_def]; ring)
    exact (G.convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff_of_two_le_card
      hG hcard hα0 hα1).mp (hlam.trans hlam_eq)
  · rintro ⟨φ⟩
    classical
    have hrad := (G.convexAdjSpectralRadius_eq_nikiforovAlphaBound_iff_of_two_le_card
      hG hcard hα0 hα1).mpr ⟨φ⟩
    have hcard_eq : Fintype.card V = G.maxDegree + 1 := by
      have h := Fintype.card_congr φ.toEquiv; simp at h; omega
    have hm : G.edgeFinset.card = G.maxDegree := by
      rw [φ.card_edgeFinset_eq, card_edgeFinset_completeBipartiteGraph]; simp
    have h1 := iso_completeBipartite_sortedConvexAdjEigenvalue_eq
      (φ.trans (completeBipartiteSwapIso Unit (Fin G.maxDegree))) α ⟨1, by omega⟩
      (by simp [Nat.succ_le_iff.mp hΔ])
    have : Nonempty (Fin G.maxDegree) := Fin.pos_iff_nonempty.mp hΔ
    have hqp : Fintype.card Unit ≤ Fintype.card (Fin G.maxDegree) := by simp; omega
    have hθ1 : G.sortedConvexAdjEigenvalue α ⟨1, by omega⟩ ≤
        2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
      rw [h1, hm, show (Fintype.card V : ℝ) = (G.maxDegree : ℝ) + 1 by exact_mod_cast hcard_eq]
      rcases Nat.eq_or_lt_of_le (show 1 ≤ G.maxDegree from hΔ) with hΔ1 | hΔ2
      · rw [show (⟨1, by simp [Nat.succ_le_iff.mp hΔ]⟩ :
            Fin (Fintype.card (Fin G.maxDegree ⊕ Unit))) =
            ⟨Fintype.card (Fin G.maxDegree ⊕ Unit) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
            from Fin.ext (by simp [← hΔ1]),
          SimpleGraph.sortedConvexLapEigenvalue_completeBipartiteGraph_last hqp hα0]
        simp only [Fintype.card_fin, Fintype.card_unit, ← hΔ1, Nat.cast_one,
          SimpleGraph.completeBipartiteLapRootMinus_apply]
        rw [show α ^ 2 * (1 + 1) ^ 2 + 4 * 1 * 1 * (1 - 2 * α) = (2 - 2 * α) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]; linarith
      · rw [SimpleGraph.sortedConvexLapEigenvalue_completeBipartiteGraph_of_card_right_le
          hqp hα0 (by simp) (by simp; omega)]
        simp only [Fintype.card_unit, Nat.cast_one, mul_one]; rw [le_div_iff₀ (by positivity)]
        nlinarith [show (2 : ℝ) ≤ (G.maxDegree : ℝ) by exact_mod_cast hΔ2]
    have hE_eq := (alphaEnergy_eq_two_mul_shifted_zero_iff hcard G α).mpr hθ1
    rw [← hlam, hrad, SimpleGraph.nikiforovAlphaBound_def] at hE_eq
    linarith [show 4 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) =
      2 * (2 * α * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) by ring]

end Bounds

end Papers.arxiv_2304_02905
