module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14244.InclusionExclusion

/-!
# Machine-Checked Counterexamples for Source Statement Discrepancies

Establishes machine-checked counterexamples on `Hypermatrix k V ℝ` and
`TauCeti.UniformHypergraph k V` for each of the six statement discrepancies documented in
`README.md#formalization-notes` for Hongying Lin, Lu Zheng, and Bo Zhou, *Largest and Least
H-Eigenvalues of Symmetric Tensors and Hypergraphs* (`arXiv:2306.14244v1`).

## Main declarations

- `singleEdgeThreeFin4`, `spectralRadius_pos_singleEdgeThreeFin4`,
  `counterexample_perron_frobenius_without_weak_irreducibility`.
- `oddOrderPosMinTensor`, `contract_oddOrderPosMinTensor`,
  `minHEigenvalue_pos_oddOrderPosMinTensor`,
  `counterexample_odd_order_zero_diagonal_minHEigenvalue_pos`.
- `counterexample_odd_order_subtensor_interlacing_signed_eigenvector`,
  `counterexample_odd_order_deleteEdges_signed_eigenvector`.
- `counterexample_deleteVertices_spectralRadius_unfactored`,
  `counterexample_regular_deleteVertices_unfactored`.
- `k3LeastEigenvector`, `counterexample_deleteVertices_minHEigenvalue_denominator`,
  `singleEdgeFin3LeastEigenvector`, `counterexample_linear_coord_equality_isolated_vertex`.

## Source correspondence

`main.tex` (line numbers) & `README.md#formalization-notes`:
- Item 1 (`\label{PF}`, 130–135): `counterexample_perron_frobenius_without_weak_irreducibility`.
- Item 2 (`\label{1OK}`, 279–281): `counterexample_odd_order_zero_diagonal_minHEigenvalue_pos`.
- Item 3 (`\label{bound-1}`, 494–501 & `\label{bound-2}`, 1141–1148):
  `counterexample_odd_order_subtensor_interlacing_signed_eigenvector`,
  `counterexample_odd_order_deleteEdges_signed_eigenvector`.
- Item 4 (`\label{up-1}`, 745 & Example 4.5, 788):
  `counterexample_deleteVertices_spectralRadius_unfactored`,
  `counterexample_regular_deleteVertices_unfactored`.
- Item 5 (`\label{lower-1}`, 1313): `counterexample_deleteVertices_minHEigenvalue_denominator`.
- Item 6 (`\label{linear}`, `\eqref{Eq-22-5-25}`, 1402–1410):
  `counterexample_linear_coord_equality_isolated_vertex`.
- Refutes all six un-repaired claims in `README.md#formalization-notes` (`arXiv:2306.14244v1`).
-/

public section

namespace Papers.arxiv_2306_14244

open TauCeti
open scoped Finset Hypergraph

/-! ### Section 1: Proposition 1.1 (`\label{PF}`) without weak irreducibility (Errata Item 1) -/

/-- The `3`-uniform hypergraph on `Fin 4` with single edge `{0, 1, 2}` and isolated vertex `3`. -/
def singleEdgeThreeFin4 : UniformHypergraph 3 (Fin 4) := ⟨{{0, 1, 2}}, by decide⟩

/-- The hyperedge finset of `singleEdgeThreeFin4` is `{{0, 1, 2}}`. -/
@[simp]
theorem edges_singleEdgeThreeFin4 : singleEdgeThreeFin4.edges = {{0, 1, 2}} := by rfl

private lemma incEdges_singleEdgeThreeFin4_of_mem {v : Fin 4}
    (hv : v ∈ ({0, 1, 2} : Finset (Fin 4))) : singleEdgeThreeFin4.incEdges v = {{0, 1, 2}} := by
  ext e; simp only [UniformHypergraph.mem_incEdges_iff, edges_singleEdgeThreeFin4,
    Finset.mem_singleton, and_iff_left_iff_imp]; exact fun h ↦ h ▸ hv

private lemma incEdges_singleEdgeThreeFin4_three : singleEdgeThreeFin4.incEdges 3 = ∅ := by
  ext e; simp only [UniformHypergraph.mem_incEdges_iff, edges_singleEdgeThreeFin4,
    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]; rintro rfl; decide

private lemma isEigenvector_one_singleEdgeThreeFin4 :
    (adjTensor singleEdgeThreeFin4).IsEigenvector 1 ![1, 1, 1, 0] := by
  refine ⟨fun h ↦ by simpa using congrFun h 0, funext fun u ↦ ?_⟩
  rw [contract_adjTensor_eq (by decide) singleEdgeThreeFin4 ![1, 1, 1, 0] u,
    Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply]
  by_cases hu : u ∈ ({0, 1, 2} : Finset (Fin 4))
  · rw [incEdges_singleEdgeThreeFin4_of_mem hu, Finset.sum_singleton, edgeMonomial_apply,
      Finset.prod_eq_one fun w hw ↦ by
        have := Finset.mem_of_mem_erase hw; fin_cases w <;> simp_all]
    fin_cases u <;> simp_all
  · have hu3 : u = 3 := by fin_cases u <;> simp_all
    rw [hu3, incEdges_singleEdgeThreeFin4_three, Finset.sum_empty]; norm_num

/-- The adjacency tensor of `singleEdgeThreeFin4` has strictly positive spectral radius. -/
theorem spectralRadius_pos_singleEdgeThreeFin4 :
    0 < (adjTensor singleEdgeThreeFin4).spectralRadius := by
  have hle := Hypermatrix.abs_le_spectralRadius (by decide : 1 ≤ 3)
    isEigenvector_one_singleEdgeThreeFin4.isEigenvalue
  norm_num at hle; linarith

/-- The adjacency tensor of `singleEdgeThreeFin4` is symmetric and entrywise nonnegative with
strictly positive spectral radius, yet admits no strictly positive H-eigenvector associated with
its spectral radius. -/
theorem counterexample_perron_frobenius_without_weak_irreducibility :
    (adjTensor singleEdgeThreeFin4).IsSymmetric ∧ (adjTensor singleEdgeThreeFin4).IsNonneg ∧
      0 < (adjTensor singleEdgeThreeFin4).spectralRadius ∧
      ¬ ∃ x ∈ Hypermatrix.posOrthant (Fin 4),
        (adjTensor singleEdgeThreeFin4).IsEigenvector
          (adjTensor singleEdgeThreeFin4).spectralRadius x := by
  refine ⟨isSymmetric_adjTensor singleEdgeThreeFin4, isNonneg_adjTensor singleEdgeThreeFin4,
    spectralRadius_pos_singleEdgeThreeFin4, fun ⟨x, hx_pos, hx_eig⟩ ↦ ?_⟩
  have h3 := congrFun hx_eig.2 3
  rw [contract_adjTensor_eq (by decide) singleEdgeThreeFin4 x 3,
    incEdges_singleEdgeThreeFin4_three, Finset.sum_empty, Pi.smul_apply, smul_eq_mul,
    Hypermatrix.powVec_apply] at h3
  linarith [mul_pos spectralRadius_pos_singleEdgeThreeFin4
    (pow_pos (Hypermatrix.mem_posOrthant.mp hx_pos 3) (3 - 1))]

/-! ### Section 2: Lemma 2.3 (`\label{1OK}`) for odd order `k = 3` (Errata Item 2) -/

/-- The symmetric nonnegative zero-diagonal order-`3` tensor on `Fin 3` whose entry at
`m : Fin 3 → Fin 3` equals `1` when `m` takes exactly two distinct values and `0` otherwise. -/
def oddOrderPosMinTensor : Hypermatrix 3 (Fin 3) ℝ :=
  fun m ↦ if #(Finset.univ.image m) = 2 then 1 else 0

/-- Entrywise evaluation of `oddOrderPosMinTensor`. -/
@[simp]
theorem oddOrderPosMinTensor_apply (m : Fin 3 → Fin 3) :
    oddOrderPosMinTensor m = if #(Finset.univ.image m) = 2 then 1 else 0 := by rfl

/-- `oddOrderPosMinTensor` is invariant under all mode permutations. -/
theorem isSymmetric_oddOrderPosMinTensor : oddOrderPosMinTensor.IsSymmetric := by
  intro σ m; simp only [oddOrderPosMinTensor_apply]
  have himg : Finset.univ.image (m ∘ σ) = Finset.univ.image m := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
  rw [himg]

/-- `oddOrderPosMinTensor` is entrywise nonnegative. -/
theorem isNonneg_oddOrderPosMinTensor : oddOrderPosMinTensor.IsNonneg :=
  fun m ↦ by rw [oddOrderPosMinTensor_apply]; split_ifs <;> norm_num

/-- `oddOrderPosMinTensor` has zero diagonal. -/
theorem isZeroDiagonal_oddOrderPosMinTensor : IsZeroDiagonal oddOrderPosMinTensor := by
  rw [isZeroDiagonal_iff]; intro i; rw [oddOrderPosMinTensor_apply]
  exact ite_eq_right (by fin_cases i <;> decide)

private def tailEquivFin3 : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) where
  toFun p := ![p.1, p.2]
  invFun m := (m 0, m 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv m := funext fun j ↦ by fin_cases j <;> rfl

/-- Closed-form quadratic contraction identity for `oddOrderPosMinTensor` at every coordinate
`i : Fin 3`. -/
theorem contract_oddOrderPosMinTensor (x : Fin 3 → ℝ) (i : Fin 3) :
    oddOrderPosMinTensor.contract x i =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * (x 0 + x 1 + x 2) * x i - 3 * x i ^ 2 := by
  let c (a b : Fin 3) : ℕ := if #(Finset.univ.image (Fin.cons i ![a, b])) = 2 then 1 else 0
  have hc_eq (a b : Fin 3) : oddOrderPosMinTensor (Fin.cons i ![a, b]) = (c a b : ℝ) := by
    dsimp only [c]; rw [oddOrderPosMinTensor_apply]; split_ifs <;> simp
  rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp tailEquivFin3, Fintype.sum_prod_type]
  simp_rw [tailEquivFin3, Equiv.coe_fn_mk, hc_eq, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.sum_univ_three]
  fin_cases i
  · rw [show c 0 0 = 0 by decide, show c 0 1 = 1 by decide, show c 0 2 = 1 by decide,
      show c 1 0 = 1 by decide, show c 1 1 = 1 by decide, show c 1 2 = 0 by decide,
      show c 2 0 = 1 by decide, show c 2 1 = 0 by decide, show c 2 2 = 1 by decide]
    push_cast; ring
  · rw [show c 0 0 = 1 by decide, show c 0 1 = 1 by decide, show c 0 2 = 0 by decide,
      show c 1 0 = 1 by decide, show c 1 1 = 0 by decide, show c 1 2 = 1 by decide,
      show c 2 0 = 0 by decide, show c 2 1 = 1 by decide, show c 2 2 = 1 by decide]
    push_cast; ring
  · rw [show c 0 0 = 1 by decide, show c 0 1 = 0 by decide, show c 0 2 = 1 by decide,
      show c 1 0 = 0 by decide, show c 1 1 = 1 by decide, show c 1 2 = 1 by decide,
      show c 2 0 = 1 by decide, show c 2 1 = 1 by decide, show c 2 2 = 0 by decide]
    push_cast; ring

/-- The real H-eigenvalue set of `oddOrderPosMinTensor` is nonempty (containing `6`). -/
theorem hEigenvalueSet_nonempty_oddOrderPosMinTensor :
    oddOrderPosMinTensor.hEigenvalueSet.Nonempty := by
  refine ⟨6, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0, funext fun i ↦ ?_⟩
  rw [contract_oddOrderPosMinTensor]; simp [Hypermatrix.powVec_apply]; norm_num

private lemma two_le_of_pair_quad {lam a b : ℝ} (hQ : 0 < 2 * a ^ 2 + b ^ 2)
    (ha : (lam + 3) * a ^ 2 - 2 * (2 * a + b) * a - (2 * a ^ 2 + b ^ 2) = 0)
    (hb : (lam + 3) * b ^ 2 - 2 * (2 * a + b) * b - (2 * a ^ 2 + b ^ 2) = 0) : 2 ≤ lam := by
  by_cases hba : b = a
  · rw [hba] at hQ ha
    rcases mul_eq_zero.mp (by linarith : (lam - 6) * a ^ 2 = 0) with hlam | hsq <;> linarith
  · have hlin : (lam - 1) * a + (lam + 1) * b = 0 :=
      (mul_eq_zero.mp (by linear_combination ha - hb :
        (a - b) * ((lam - 1) * a + (lam + 1) * b) = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hba))
    have ha_ne : a ≠ 0 := by rintro rfl; linarith
    have hcub : lam ^ 3 - 3 * lam - 6 = 0 :=
      (mul_eq_zero.mp (by
        linear_combination (lam + 1) ^ 2 * ha + (4 * a + (lam - 1) * a + (lam + 1) * b) * hlin :
          a ^ 2 * (lam ^ 3 - 3 * lam - 6) = 0)).resolve_left (pow_ne_zero 2 ha_ne)
    have hfac : (lam - 2) * (lam + 1) ^ 2 = 4 := by linear_combination hcub
    nlinarith [sq_nonneg (lam + 1)]

/-- Every real H-eigenvalue of `oddOrderPosMinTensor` is at least `2`, so
`2 ≤ oddOrderPosMinTensor.minHEigenvalue`. -/
theorem two_le_minHEigenvalue_oddOrderPosMinTensor :
    2 ≤ oddOrderPosMinTensor.minHEigenvalue := by
  refine le_csInf hEigenvalueSet_nonempty_oddOrderPosMinTensor fun lam ⟨x, hx_ne, hx_eq⟩ ↦ ?_
  set S : ℝ := x 0 + x 1 + x 2; set Q : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  have hquad (i : Fin 3) : (lam + 3) * x i ^ 2 - 2 * S * x i - Q = 0 := by
    have hi := congrFun hx_eq i
    rw [contract_oddOrderPosMinTensor, Pi.smul_apply, smul_eq_mul,
      Hypermatrix.powVec_apply] at hi
    change _ = lam * x i ^ 2 at hi; dsimp only [S, Q]; linarith
  have hQ_pos : 0 < Q := by
    by_contra! hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    exact hx_ne (funext fun i ↦ by fin_cases i <;> assumption)
  have hS_ne : S ≠ 0 := fun hS0 ↦ by
    have hq0 := hquad 0; have hq1 := hquad 1; have hq2 := hquad 2; rw [hS0] at hq0 hq1 hq2
    have hlam3 : lam + 3 ≠ 0 := fun h0 ↦ by rw [h0] at hq0; linarith
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by rw [h0] at hq0; linarith
    have hsq1 : x 1 ^ 2 = x 0 ^ 2 := mul_left_cancel₀ hlam3 (by linarith)
    have hsq2 : x 2 ^ 2 = x 0 ^ 2 := mul_left_cancel₀ hlam3 (by linarith)
    have hsum0 : x 0 + x 1 + x 2 = 0 := hS0
    rcases mul_eq_zero.mp (by linarith : (x 1 - x 0) * (x 1 + x 0) = 0) with h1 | h1 <;>
      rcases mul_eq_zero.mp (by linarith : (x 2 - x 0) * (x 2 + x 0) = 0) with h2 | h2 <;>
      exact hx0_ne (by linarith)
  have hlam3_ne : lam + 3 ≠ 0 := fun h0 ↦ by
    have hq0 := hquad 0; have hq1 := hquad 1; have hq2 := hquad 2; rw [h0] at hq0 hq1 hq2
    have hx10 : x 1 = x 0 := by
      linarith [(mul_eq_zero.mp (by linarith : S * (x 1 - x 0) = 0)).resolve_left hS_ne]
    have hx20 : x 2 = x 0 := by
      linarith [(mul_eq_zero.mp (by linarith : S * (x 2 - x 0) = 0)).resolve_left hS_ne]
    have hS_eq : S = 3 * x 0 := by dsimp [S]; linarith
    have hQ_eq : Q = 3 * x 0 ^ 2 := by dsimp [Q]; rw [hx10, hx20]; ring
    rw [hS_eq, hQ_eq] at hq0; nlinarith
  have hpair (i k : Fin 3) (hS2 : S = 2 * x i + x k) (hQ2 : Q = 2 * x i ^ 2 + x k ^ 2) :
      2 ≤ lam :=
    two_le_of_pair_quad (a := x i) (b := x k) (by linarith)
      (by have h := hquad i; rw [hS2, hQ2] at h; exact h)
      (by have h := hquad k; rw [hS2, hQ2] at h; exact h)
  by_cases h01 : x 1 = x 0
  · exact hpair 0 2 (by dsimp [S]; rw [h01]; ring) (by dsimp [Q]; rw [h01]; ring)
  · by_cases h02 : x 2 = x 0
    · exact hpair 0 1 (by dsimp [S]; rw [h02]; ring) (by dsimp [Q]; rw [h02]; ring)
    · have hr1 := (mul_eq_zero.mp (by linear_combination hquad 1 - hquad 0 :
        (x 1 - x 0) * ((lam + 3) * (x 1 + x 0) - 2 * S) = 0)).resolve_left (sub_ne_zero.mpr h01)
      have hr2 := (mul_eq_zero.mp (by linear_combination hquad 2 - hquad 0 :
        (x 2 - x 0) * ((lam + 3) * (x 2 + x 0) - 2 * S) = 0)).resolve_left (sub_ne_zero.mpr h02)
      have h12 : x 2 = x 1 := by
        linarith [(mul_eq_zero.mp (by linarith : (lam + 3) * (x 1 - x 2) = 0)).resolve_left
          hlam3_ne]
      exact hpair 1 0 (by dsimp [S]; rw [h12]; ring) (by dsimp [Q]; rw [h12]; ring)

/-- `oddOrderPosMinTensor` has strictly positive minimum real H-eigenvalue. -/
theorem minHEigenvalue_pos_oddOrderPosMinTensor :
    0 < oddOrderPosMinTensor.minHEigenvalue :=
  lt_of_lt_of_le (by norm_num) two_le_minHEigenvalue_oddOrderPosMinTensor

/-- Counterexample showing that an odd-order (`k = 3`) zero-diagonal symmetric nonnegative tensor
with nonempty real H-spectrum can satisfy `0 < minHEigenvalue`. -/
theorem counterexample_odd_order_zero_diagonal_minHEigenvalue_pos :
    oddOrderPosMinTensor.IsSymmetric ∧ oddOrderPosMinTensor.IsNonneg ∧
      IsZeroDiagonal oddOrderPosMinTensor ∧ oddOrderPosMinTensor.hEigenvalueSet.Nonempty ∧
      2 ≤ oddOrderPosMinTensor.minHEigenvalue ∧ 0 < oddOrderPosMinTensor.minHEigenvalue :=
  ⟨isSymmetric_oddOrderPosMinTensor, isNonneg_oddOrderPosMinTensor,
    isZeroDiagonal_oddOrderPosMinTensor, hEigenvalueSet_nonempty_oddOrderPosMinTensor,
    two_le_minHEigenvalue_oddOrderPosMinTensor, minHEigenvalue_pos_oddOrderPosMinTensor⟩

/-! ### Section 3: Theorems 4.1 (`\label{bound-1}`) and 4.7 (`\label{bound-2}`) for odd `k = 3`
without nonnegativity of the unit eigenvector (Errata Item 3) -/

private lemma spectralRadius_zero {k : ℕ} {W : Type*} [Fintype W] (hk : 1 ≤ k) :
    (0 : Hypermatrix k W ℝ).spectralRadius = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (Hypermatrix.spectralRadius_nonneg _)
  rintro _ ⟨μ, ⟨z, hz⟩, rfl⟩
  simpa using Hypermatrix.norm_le_sum_abs_of_isEigenvector_toComplex hk hz

private lemma maxHEigenvalue_zero {k : ℕ} {W : Type*} [Fintype W] [Nonempty W] (hk : 2 ≤ k) :
    maxHEigenvalue (0 : Hypermatrix k W ℝ) = 0 :=
  (maxHEigenvalue_eq_spectralRadius_of_isNonneg hk Hypermatrix.isNonneg_zero).trans
    (spectralRadius_zero (by omega))

private lemma spectralRadius_eq_of_card_incEdges {k d : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (hk : 1 ≤ k) (G : UniformHypergraph k W) (hdeg : ∀ v : W, #(G.incEdges v) = d) :
    hypergraphSpectralRadius G = (d : ℝ) := by
  have hreg : G.toHypergraph.IsRegularOfDegree d := by
    rw [Hypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ G.toHypergraph_vertexSet]
    intro v; rw [← G.toHypergraph.card_incEdgeFinset, incEdgeFinset_toHypergraph, hdeg v]
  rw [hypergraphSpectralRadius_def]
  exact hreg.spectralRadius_eq hk G.toHypergraph_vertexSet G.isUniform_toHypergraph

private lemma edges_complete_three_fin3 :
    (UniformHypergraph.complete 3 (Fin 3)).edges = {{0, 1, 2}} := by
  ext e; rw [UniformHypergraph.mem_edges_complete, Finset.mem_singleton]
  refine ⟨fun hc ↦ ?_, fun h ↦ by rw [h]; decide⟩
  rw [Finset.eq_univ_of_card e (by simpa using hc)]; decide

private lemma incEdges_complete_three_fin3 (v : Fin 3) :
    (UniformHypergraph.complete 3 (Fin 3)).incEdges v = {{0, 1, 2}} := by
  ext e
  simp only [UniformHypergraph.mem_incEdges_iff, edges_complete_three_fin3, Finset.mem_singleton,
    and_iff_left_iff_imp]
  rintro rfl; fin_cases v <;> decide

private lemma spectralRadius_complete_three_fin3 :
    hypergraphSpectralRadius (UniformHypergraph.complete 3 (Fin 3)) = 1 := by
  simpa using spectralRadius_eq_of_card_incEdges (d := 1) (by decide : 1 ≤ 3)
    (UniformHypergraph.complete 3 (Fin 3)) fun v ↦ by
      rw [incEdges_complete_three_fin3, Finset.card_singleton]

private lemma neg_uniformVec_three_fin3_props :
    (-Hypermatrix.uniformVec 3 (Fin 3)) ∈ lpNormSphere 3 (Fin 3) ∧
      (adjTensor (UniformHypergraph.complete 3 (Fin 3))).IsEigenvector
        (maxHEigenvalue (adjTensor (UniformHypergraph.complete 3 (Fin 3))))
        (-Hypermatrix.uniformVec 3 (Fin 3)) ∧
      ((-Hypermatrix.uniformVec 3 (Fin 3)) 2) ^ 3 = -(1 / 3 : ℝ) := by
  let G := UniformHypergraph.complete 3 (Fin 3)
  let u := Hypermatrix.uniformVec 3 (Fin 3)
  have hu_sph := Hypermatrix.uniformVec_mem_unitSphereNonneg (r := 3) (V := Fin 3) (by decide)
  have hu_cube : u 0 ^ 3 = 1 / 3 := by
    have hsum := hu_sph.2
    simp only [Fin.sum_univ_three, u, Hypermatrix.uniformVec_apply] at hsum ⊢; linarith
  have hx_sph : (-u) ∈ lpNormSphere 3 (Fin 3) := by
    rw [mem_lpNormSphere_iff, Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.neg_apply, abs_neg, abs_of_nonneg (hu_sph.1 i)], hu_sph.2]
  have hmax : maxHEigenvalue (adjTensor G) = 1 :=
    (maxHEigenvalue_adjTensor (by decide : 2 ≤ 3) G).trans spectralRadius_complete_three_fin3
  have hx_eig : (adjTensor G).IsEigenvector (maxHEigenvalue (adjTensor G)) (-u) := by
    refine ⟨ne_zero_of_mem_lpNormSphere (by decide : 1 ≤ 3) hx_sph, funext fun v ↦ ?_⟩
    rw [hmax, contract_adjTensor_eq (by decide) G (-u) v, incEdges_complete_three_fin3,
      Finset.sum_singleton, Pi.smul_apply, one_smul, Hypermatrix.powVec_apply]
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp
      (show #( ({0, 1, 2} : Finset (Fin 3)).erase v) = 2 by fin_cases v <;> decide)
    rw [heq, edgeMonomial_apply, Finset.prod_pair hab]
    simp only [u, Pi.neg_apply, Hypermatrix.uniformVec_apply]; ring
  refine ⟨hx_sph, hx_eig, ?_⟩
  change (-u 2) ^ 3 = -(1 / 3 : ℝ); rw [show u 2 = u 0 from rfl]; linear_combination -hu_cube

/-- On `complete 3 (Fin 3)`, `-uniformVec 3 (Fin 3)` is a unit H-eigenvector for
`maxHEigenvalue (adjTensor G) = 1`, yet for `I = {0, 1}` the principal subtensor has
`maxHEigenvalue = 0` while the un-signed subtensor lower-bound expression evaluates to `2 > 0`. -/
theorem counterexample_odd_order_subtensor_interlacing_signed_eigenvector :
    let G := UniformHypergraph.complete 3 (Fin 3); let x := -Hypermatrix.uniformVec 3 (Fin 3)
    let I : Finset (Fin 3) := {0, 1}
    x ∈ lpNormSphere 3 (Fin 3) ∧
      (adjTensor G).IsEigenvector (maxHEigenvalue (adjTensor G)) x ∧
      maxHEigenvalue (principalSubtensor (adjTensor G) I) = 0 ∧
      maxHEigenvalue (adjTensor G) * (1 - (3 : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ 3) -
          interlacingRemainder (adjTensor G) I x = 2 ∧
      ¬ (maxHEigenvalue (adjTensor G) * (1 - (3 : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ 3) -
            interlacingRemainder (adjTensor G) I x ≤
          maxHEigenvalue (principalSubtensor (adjTensor G) I)) := by
  intro G x I
  rcases neg_uniformVec_three_fin3_props with ⟨hx_sph, hx_eig, hx2_cube⟩
  have : Nonempty I := ⟨⟨0, by decide⟩⟩
  have hsub_zero : principalSubtensor (adjTensor G) I = 0 := by
    rw [← adjTensor_induceSubtype]; funext m; rw [adjTensor_apply]
    have hempty : (induceSubtype G I).edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun e he ↦ by
        have := (induceSubtype G I).edge_card e he; have := Finset.card_le_univ e
        have : Fintype.card I = 2 := by rw [Fintype.card_coe]; decide
        omega
    exact ite_eq_right (by rw [UniformHypergraph.toHypergraph_edgeSet, hempty]; simp)
  have hmax_sub : maxHEigenvalue (principalSubtensor (adjTensor G) I) = 0 := by
    rw [hsub_zero]; exact maxHEigenvalue_zero (by decide : 2 ≤ 3)
  have hrem : interlacingRemainder (adjTensor G) I x = 0 := by
    have hneg := neg_interlacingRemainder_adjTensor (by decide : 2 ≤ 3) G {2} x
    rw [show Finset.univ \ ({2} : Finset (Fin 3)) = I by decide,
      show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Finset.sum_pair (by decide),
      edges_complete_three_fin3, Finset.filter_singleton, Finset.filter_singleton,
      ite_eq_right (by decide), ite_eq_right (by decide)] at hneg
    simp only [Finset.sum_empty, add_zero, mul_zero] at hneg; linarith
  have hlhs : maxHEigenvalue (adjTensor G) * (1 - (3 : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ 3) -
      interlacingRemainder (adjTensor G) I x = 2 := by
    rw [maxHEigenvalue_adjTensor (by decide : 2 ≤ 3) G, spectralRadius_complete_three_fin3,
      show Finset.univ \ I = ({2} : Finset (Fin 3)) by decide, Finset.sum_singleton, hx2_cube, hrem]
    norm_num
  exact ⟨hx_sph, hx_eig, hmax_sub, hlhs, by rw [hlhs, hmax_sub]; norm_num⟩

/-- On `complete 3 (Fin 3)`, `-uniformVec 3 (Fin 3)` is a unit H-eigenvector for
`hypergraphSpectralRadius G = 1`, yet deleting `E = {{0, 1, 2}}` gives spectral radius `0` while
`hypergraphSpectralRadius G - 3 * ∑_{e ∈ E} x^e = 2 > 0`. -/
theorem counterexample_odd_order_deleteEdges_signed_eigenvector :
    let G := UniformHypergraph.complete 3 (Fin 3); let x := -Hypermatrix.uniformVec 3 (Fin 3)
    let E : Finset (Finset (Fin 3)) := {{0, 1, 2}}
    E ⊆ G.edges ∧ x ∈ lpNormSphere 3 (Fin 3) ∧
      (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x ∧
      hypergraphSpectralRadius (deleteEdges G E) = 0 ∧
      hypergraphSpectralRadius G - (3 : ℝ) * (∑ e ∈ E, edgeMonomial x e) = 2 ∧
      ¬ (hypergraphSpectralRadius G - (3 : ℝ) * (∑ e ∈ E, edgeMonomial x e) ≤
          hypergraphSpectralRadius (deleteEdges G E)) := by
  intro G x E
  rcases neg_uniformVec_three_fin3_props with ⟨hx_sph, hx_eig, hx2_cube⟩
  rw [maxHEigenvalue_adjTensor (by decide : 2 ≤ 3) G] at hx_eig
  have hdel_zero : adjTensor (deleteEdges G E) = 0 := funext fun m ↦ by
    rw [adjTensor_apply]
    have hempty : (deleteEdges G E).edges = ∅ := by
      dsimp [G, E]; rw [edges_deleteEdges, edges_complete_three_fin3, Finset.sdiff_self]
    exact ite_eq_right (by rw [UniformHypergraph.toHypergraph_edgeSet, hempty]; simp)
  have hrho_del : hypergraphSpectralRadius (deleteEdges G E) = 0 := by
    rw [hypergraphSpectralRadius_eq_adjTensor, hdel_zero]; exact spectralRadius_zero (by decide)
  have hmon : edgeMonomial x {0, 1, 2} = -(1 / 3 : ℝ) := by
    rw [edgeMonomial_apply, show ({0, 1, 2} : Finset (Fin 3)) = insert 0 {1, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    change x 0 * (x 1 * x 2) = -(1 / 3 : ℝ)
    rw [show x 0 = x 2 from rfl, show x 1 = x 2 from rfl]; linear_combination hx2_cube
  have hlhs : hypergraphSpectralRadius G - (3 : ℝ) * (∑ e ∈ E, edgeMonomial x e) = 2 := by
    rw [spectralRadius_complete_three_fin3, Finset.sum_singleton, hmon]; norm_num
  exact ⟨by dsimp [G, E]; rw [edges_complete_three_fin3], hx_sph, hx_eig, hrho_del, hlhs,
    by rw [hlhs, hrho_del]; norm_num⟩

/-! ### Section 4: Theorem 4.3 (`\label{up-1}`) & Example 4.5 numerator factoring (Errata Item 4) -/

private lemma card_incEdges_complete_two {W : Type*} [Fintype W] [DecidableEq W] (v : W) :
    #((UniformHypergraph.complete 2 W).incEdges v) = Fintype.card W - 1 := by
  rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ v)]; symm
  refine Finset.card_bij (fun w _ ↦ ({v, w} : Finset W))
    (fun w hw ↦ UniformHypergraph.mem_incEdges_iff.mpr
      ⟨UniformHypergraph.mem_edges_complete.mpr
        (Finset.card_pair (Ne.symm (Finset.mem_erase.mp hw).1)), Finset.mem_insert_self v {w}⟩)
    (fun w₁ hw₁ w₂ _ hEq ↦ by
      rcases Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁))
        with rfl | hw
      · exact absurd rfl (Finset.mem_erase.mp hw₁).1
      · exact Finset.mem_singleton.mp hw)
    (fun e he ↦ ?_)
  rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heC, hve⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem hve, UniformHypergraph.mem_edges_complete.mp heC])
  exact ⟨w, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).1,
    Finset.mem_univ w⟩, by rw [← Finset.insert_erase hve, hw]⟩

private lemma deleteVertices_complete {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (I : Finset W) : deleteVertices (UniformHypergraph.complete k W) I =
      UniformHypergraph.complete k ↥(Finset.univ \ I) := by
  ext e
  simp [deleteVertices_def, mem_induceSubtype_edges_iff, UniformHypergraph.mem_edges_complete]

private lemma spectralRadius_complete_two_fin4 :
    hypergraphSpectralRadius (UniformHypergraph.complete 2 (Fin 4)) = 3 := by
  simpa using spectralRadius_eq_of_card_incEdges (d := 3) (by decide : 1 ≤ 2)
    (UniformHypergraph.complete 2 (Fin 4)) fun v ↦ by rw [card_incEdges_complete_two]; decide

private lemma spectralRadius_deleteVertices_complete_two_fin4 :
    hypergraphSpectralRadius
      (deleteVertices (UniformHypergraph.complete 2 (Fin 4)) ({0, 1} : Finset (Fin 4))) = 1 := by
  rw [deleteVertices_complete]
  have : Nonempty ↥(Finset.univ \ ({0, 1} : Finset (Fin 4))) := ⟨⟨2, by decide⟩⟩
  simpa using spectralRadius_eq_of_card_incEdges (d := 1) (by decide : 1 ≤ 2)
    (UniformHypergraph.complete 2 ↥(Finset.univ \ ({0, 1} : Finset (Fin 4)))) fun u ↦ by
      rw [card_incEdges_complete_two, Fintype.card_coe]; decide

private lemma isConnected_complete_two_fin4 :
    (UniformHypergraph.complete 2 (Fin 4)).toHypergraph.IsConnected := by
  let G := UniformHypergraph.complete 2 (Fin 4)
  rw [Hypergraph.isConnected_iff_forall_cut G.toHypergraph_vertexSet]
  intro S ⟨a, haS⟩ hSne
  obtain ⟨b, hbS⟩ : ∃ b : Fin 4, b ∉ S := by
    by_contra! hall; exact hSne (Set.eq_univ_of_forall hall)
  have hmem : ({a, b} : Finset (Fin 4)) ∈ G.edges :=
    UniformHypergraph.mem_edges_complete.mpr (Finset.card_pair fun hEq ↦ hbS (hEq ▸ haS))
  exact ⟨({a, b} : Finset (Fin 4)), UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr hmem,
    ⟨a, by simp, haS⟩, ⟨b, by simp, hbS⟩⟩

private lemma uniformVec_two_fin4_apply (i : Fin 4) :
    Hypermatrix.uniformVec 2 (Fin 4) i = 1 / 2 := by
  let x := Hypermatrix.uniformVec 2 (Fin 4)
  have hx_sph := Hypermatrix.uniformVec_mem_unitSphereNonneg (r := 2) (V := Fin 4) (by decide)
  have hx0_nonneg : 0 ≤ x 0 := hx_sph.1 0
  have hx0_sq : x 0 ^ 2 = 1 / 4 := by
    have hsum := hx_sph.2
    simp only [Fin.sum_univ_four, x, Hypermatrix.uniformVec_apply] at hsum ⊢; linarith
  change x i = 1 / 2; rw [show x i = x 0 from rfl]; nlinarith

private lemma filter_edges_complete_two_inter_eq_two {W : Type*} [Fintype W] [DecidableEq W]
    {I : Finset W} (hI : #I = 2) :
    (UniformHypergraph.complete 2 W).edges.filter (fun e ↦ #(e ∩ I) = 2) = {I} := by
  ext e; rw [Finset.mem_filter, UniformHypergraph.mem_edges_complete, Finset.mem_singleton]
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun hEq ↦ by rw [hEq, Finset.inter_self]; exact ⟨hI, hI⟩⟩
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))

/-- On `K_4 = complete 2 (Fin 4)` with unit positive eigenvector `uniformVec 2 (Fin 4)` and
`I = {0, 1}`, `hypergraphSpectralRadius (deleteVertices G I) = 1`, whereas multiplying the entire
vertex-deletion numerator by `hypergraphSpectralRadius G = 3` yields `3 > 1` (while the repaired
bound yields `1 ≤ 1`). -/
theorem counterexample_deleteVertices_spectralRadius_unfactored :
    let G := UniformHypergraph.complete 2 (Fin 4); let x := Hypermatrix.uniformVec 2 (Fin 4)
    let I : Finset (Fin 4) := {0, 1}
    G.toHypergraph.IsConnected ∧ x ∈ Hypermatrix.unitSphereNonneg 2 (Fin 4) ∧
      (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x ∧
      ∑ i ∈ I, x i ^ 2 ≠ 1 ∧ hypergraphSpectralRadius (deleteVertices G I) = 1 ∧
      ¬ (hypergraphSpectralRadius G *
            (((1 - (2 : ℝ) * ∑ i ∈ I, x i ^ 2) + (2 : ℝ) * ∑ j ∈ Finset.Icc 2 2,
              ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j),
                ((j : ℝ) - 1) * edgeMonomial x e) / (1 - ∑ i ∈ I, x i ^ 2)) ≤
          hypergraphSpectralRadius (deleteVertices G I)) ∧
      (hypergraphSpectralRadius G * (1 - (2 : ℝ) * ∑ i ∈ I, x i ^ 2) + (2 : ℝ) *
          ∑ j ∈ Finset.Icc 2 2, ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j),
            ((j : ℝ) - 1) * edgeMonomial x e) / (1 - ∑ i ∈ I, x i ^ 2) ≤
        hypergraphSpectralRadius (deleteVertices G I) := by
  intro G x I
  have hx_sph := Hypermatrix.uniformVec_mem_unitSphereNonneg (r := 2) (V := Fin 4) (by decide)
  have hx_eig : (adjTensor G).IsEigenvector (hypergraphSpectralRadius G) x := by
    rw [← maxHEigenvalue_adjTensor (by decide : 2 ≤ 2) G]
    refine isEigenvector_maxHEigenvalue_of_eval_eq (by decide : 2 ≤ 2) (isSymmetric_adjTensor G)
      (isNonneg_adjTensor G) hx_sph ?_
    rw [maxHEigenvalue_adjTensor (by decide : 2 ≤ 2) G, spectralRadius_complete_two_fin4,
      adjTensor_def, G.toHypergraph.eval_adjTensor_uniformVec (by decide : 1 ≤ 2)
        G.isUniform_toHypergraph]
    have hdeg (i : Fin 4) : (G.toHypergraph.degree i : ℝ) = 3 := by
      rw [← G.toHypergraph.card_incEdgeFinset, incEdgeFinset_toHypergraph,
        card_incEdges_complete_two]; norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hdeg i, Fintype.card_fin]; norm_num
  have hsum_I : ∑ i ∈ I, x i ^ 2 = 1 / 2 := by
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]; dsimp only [x]
    rw [uniformVec_two_fin4_apply, uniformVec_two_fin4_apply]; norm_num
  have hfilt : G.edges.filter (fun e ↦ #(e ∩ I) = 2) = {I} :=
    filter_edges_complete_two_inter_eq_two (by decide)
  have hmon : edgeMonomial x I = 1 / 4 := by
    rw [edgeMonomial_apply, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]; dsimp only [x]
    rw [uniformVec_two_fin4_apply, uniformVec_two_fin4_apply]; norm_num
  have hIcc : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  refine ⟨isConnected_complete_two_fin4, hx_sph, hx_eig, by rw [hsum_I]; norm_num,
    spectralRadius_deleteVertices_complete_two_fin4, ?_, ?_⟩ <;>
    (rw [spectralRadius_complete_two_fin4, spectralRadius_deleteVertices_complete_two_fin4,
      hsum_I, hIcc, Finset.sum_singleton, hfilt, Finset.sum_singleton, hmon]; norm_num)

/-- On the connected `3`-regular `2`-uniform hypergraph `K_4 = complete 2 (Fin 4)` with
`I = {0, 1}`, the unfactored regular-hypergraph lower-bound expression evaluates to `3`, exceeding
`hypergraphSpectralRadius (deleteVertices G I) = 1`. -/
theorem counterexample_regular_deleteVertices_unfactored :
    let G := UniformHypergraph.complete 2 (Fin 4); let I : Finset (Fin 4) := {0, 1}
    hypergraphSpectralRadius G *
        (((4 - (2 : ℝ) * (#I : ℝ)) + (2 : ℝ) * ∑ j ∈ Finset.Icc 2 2,
          ∑ _e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1)) / (4 - (#I : ℝ))) = 3 ∧
      ¬ (hypergraphSpectralRadius G *
            (((4 - (2 : ℝ) * (#I : ℝ)) + (2 : ℝ) * ∑ j ∈ Finset.Icc 2 2,
              ∑ _e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1)) / (4 - (#I : ℝ))) ≤
          hypergraphSpectralRadius (deleteVertices G I)) := by
  intro G I
  have hcardI : #I = 2 := by decide
  have hval : hypergraphSpectralRadius G *
      (((4 - (2 : ℝ) * (#I : ℝ)) + (2 : ℝ) * ∑ j ∈ Finset.Icc 2 2,
        ∑ _e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j), ((j : ℝ) - 1)) / (4 - (#I : ℝ))) = 3 := by
    rw [spectralRadius_complete_two_fin4, hcardI, show Finset.Icc 2 2 = ({2} : Finset ℕ) by decide,
      Finset.sum_singleton, filter_edges_complete_two_inter_eq_two hcardI, Finset.sum_singleton]
    norm_num
  exact ⟨hval, by rw [hval, spectralRadius_deleteVertices_complete_two_fin4]; norm_num⟩

/-! ### Section 5: Corollary 5.1 (`\label{lower-1}`) denominator discrepancy (Errata Item 5) -/

private lemma minHEigenvalue_eq_neg_one_of_eval_ge {W : Type*} [Fintype W] [Nonempty W]
    {H : UniformHypergraph 2 W} (hsize : 1 ≤ #H.edges)
    (hge : ∀ y : W → ℝ, (∑ w : W, y w ^ 2 = 1) → -1 ≤ (adjTensor H).eval y) :
    hypergraphMinHEigenvalue H = -1 := by
  refine le_antisymm ?_ ?_
  · rw [hypergraphMinHEigenvalue_def]
    refine Hypergraph.minHEigenvalue_le_neg_one even_two (le_refl 2) H.isUniform_toHypergraph ?_
    rwa [← H.toHypergraph.card_edgeFinset, edgeFinset_toHypergraph]
  · rw [hypergraphMinHEigenvalue_eq_adjTensor]
    have hleast := isLeast_eval_lpNormSphere even_two (le_refl 2) (isSymmetric_adjTensor H)
    rw [← hleast.csInf_eq]
    refine le_csInf ⟨_, hleast.1⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hge y (by
      rwa [lpNormSphere_eq_lpUnitSphere_of_even even_two, Hypermatrix.mem_lpUnitSphere_iff] at hy)

private lemma isLeastEigenvector_of_eval_eq_neg_one {W : Type*} [Fintype W] [Nonempty W]
    {H : UniformHypergraph 2 W} (hmin : hypergraphMinHEigenvalue H = -1)
    {x : W → ℝ} (hsum : ∑ w : W, x w ^ 2 = 1) (heval : (adjTensor H).eval x = -1) :
    IsLeastEigenvector H x := by
  have hx_sph : x ∈ lpNormSphere 2 W := by
    rwa [lpNormSphere_eq_lpUnitSphere_of_even even_two, Hypermatrix.mem_lpUnitSphere_iff]
  rw [isLeastEigenvector_iff]; refine ⟨hx_sph, ?_⟩
  rw [hypergraphMinHEigenvalue_eq_adjTensor,
    ← (adjTensor H).eval_eq_minHEigenvalue_mul_sum_pow_iff even_two (le_refl 2)
      (isSymmetric_adjTensor H) (ne_zero_of_mem_lpNormSphere (by decide) hx_sph),
    ← hypergraphMinHEigenvalue_eq_adjTensor, hmin, hsum, mul_one]
  exact heval

/-- Explicit unit least eigenvector `(1 / √6, 1 / √6, -2 / √6)` of `K_3 = complete 2 (Fin 3)`. -/
noncomputable def k3LeastEigenvector : Fin 3 → ℝ :=
  ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6]

private lemma edges_complete_two_fin3 :
    (UniformHypergraph.complete 2 (Fin 3)).edges = {{0, 1}, {0, 2}, {1, 2}} := by
  ext e; simp only [UniformHypergraph.mem_edges_complete, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have hs : #(Finset.univ \ e) = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, Fintype.card_fin,
        hc]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hs
    have he : e = Finset.univ \ {v} := by
      ext w; have hw := congrArg (w ∈ ·) hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hw ⊢; tauto
    rw [he]; fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · right; right; decide
    · right; left; decide
    · left; decide
  · rintro (rfl | rfl | rfl) <;> decide

private lemma eval_complete_two_fin3 (y : Fin 3 → ℝ) :
    (adjTensor (UniformHypergraph.complete 2 (Fin 3))).eval y =
      2 * (y 0 * y 1 + y 0 * y 2 + y 1 * y 2) := by
  rw [eval_adjTensor_eq (by decide : 1 ≤ 2) _ y, edges_complete_two_fin3,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [edgeMonomial_apply, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Nat.cast_ofNat]
  ring

private lemma minHEigenvalue_complete_two_fin3 :
    hypergraphMinHEigenvalue (UniformHypergraph.complete 2 (Fin 3)) = -1 := by
  refine minHEigenvalue_eq_neg_one_of_eval_ge ?_ fun y hy ↦ ?_
  · rw [edges_complete_two_fin3, Finset.card_insert_of_notMem (by decide),
      Finset.card_pair (by decide)]; omega
  · rw [Fin.sum_univ_three] at hy; rw [eval_complete_two_fin3]
    nlinarith [sq_nonneg (y 0 + y 1 + y 2)]

/-- `k3LeastEigenvector` is a unit least eigenvector of `complete 2 (Fin 3)`. -/
theorem isLeastEigenvector_complete_two_fin3 :
    IsLeastEigenvector (UniformHypergraph.complete 2 (Fin 3)) k3LeastEigenvector := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hne6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine isLeastEigenvector_of_eval_eq_neg_one minHEigenvalue_complete_two_fin3 ?_ ?_
  · rw [Fin.sum_univ_three]; dsimp [k3LeastEigenvector]; field_simp; nlinarith
  · rw [eval_complete_two_fin3]; dsimp [k3LeastEigenvector]; field_simp; nlinarith

private lemma minHEigenvalue_deleteVertices_k3_zero :
    hypergraphMinHEigenvalue
      (deleteVertices (UniformHypergraph.complete 2 (Fin 3)) ({0} : Finset (Fin 3))) = -1 := by
  rw [deleteVertices_complete]
  let u₁ : ↥(Finset.univ \ ({0} : Finset (Fin 3))) := ⟨1, by decide⟩
  let u₂ : ↥(Finset.univ \ ({0} : Finset (Fin 3))) := ⟨2, by decide⟩
  have : Nonempty ↥(Finset.univ \ ({0} : Finset (Fin 3))) := ⟨u₁⟩
  have huniv : (Finset.univ : Finset ↥(Finset.univ \ ({0} : Finset (Fin 3)))) = {u₁, u₂} := by
    decide
  have hedges : (UniformHypergraph.complete 2 ↥(Finset.univ \ ({0} : Finset (Fin 3)))).edges =
      {{u₁, u₂}} := by
    ext e; rw [UniformHypergraph.mem_edges_complete, Finset.mem_singleton]
    refine ⟨fun hc ↦ ?_, fun h ↦ by rw [h, Finset.card_pair (by decide)]⟩
    rw [← huniv]
    exact Finset.eq_univ_of_card e (by rw [Fintype.card_coe]; exact hc.trans (by decide))
  refine minHEigenvalue_eq_neg_one_of_eval_ge (by rw [hedges, Finset.card_singleton]) fun y hy ↦ ?_
  rw [huniv, Finset.sum_pair (by decide)] at hy
  rw [eval_adjTensor_eq (by decide : 1 ≤ 2) _ y, hedges, Finset.sum_singleton, edgeMonomial_apply,
    Finset.prod_pair (by decide : u₁ ≠ u₂), Nat.cast_ofNat]
  nlinarith [sq_nonneg (y u₁ + y u₂)]

/-- On `K_3 = complete 2 (Fin 3)` with least eigenvector `k3LeastEigenvector` and `I = {0}`,
`hypergraphMinHEigenvalue (deleteVertices G I) = -1` and `∑_{i ∈ I} x_i^2 = 1 / 6 ≠ 0`, yet
dividing by `∑_{i ∈ I} x_i^2` gives `-4 < -1` (refuting the un-repaired upper bound), whereas
dividing by `1 - ∑_{i ∈ I} x_i^2 = 5 / 6` gives `-4 / 5 ≥ -1`. -/
theorem counterexample_deleteVertices_minHEigenvalue_denominator :
    let G := UniformHypergraph.complete 2 (Fin 3); let x := k3LeastEigenvector
    let I : Finset (Fin 3) := {0}
    IsLeastEigenvector G x ∧ ∑ i ∈ I, x i ^ 2 = 1 / 6 ∧
      hypergraphMinHEigenvalue (deleteVertices G I) = -1 ∧
      ¬ (hypergraphMinHEigenvalue (deleteVertices G I) ≤
          (hypergraphMinHEigenvalue G * (1 - (2 : ℝ) * ∑ i ∈ I, x i ^ 2) + (2 : ℝ) *
            ∑ j ∈ Finset.Icc 2 2, ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j),
              ((j : ℝ) - 1) * edgeMonomial x e) / (∑ i ∈ I, x i ^ 2)) ∧
      hypergraphMinHEigenvalue (deleteVertices G I) ≤
        (hypergraphMinHEigenvalue G * (1 - (2 : ℝ) * ∑ i ∈ I, x i ^ 2) + (2 : ℝ) *
          ∑ j ∈ Finset.Icc 2 2, ∑ e ∈ G.edges.filter (fun e ↦ #(e ∩ I) = j),
            ((j : ℝ) - 1) * edgeMonomial x e) / (1 - ∑ i ∈ I, x i ^ 2) := by
  intro G x I
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hne6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsum_I : ∑ i ∈ I, x i ^ 2 = 1 / 6 := by
    rw [Finset.sum_singleton]; dsimp [x, k3LeastEigenvector]; field_simp; linarith
  have hfilt : G.edges.filter (fun e ↦ #(e ∩ I) = 2) = ∅ :=
    Finset.filter_false_of_mem fun e _ ↦ by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := e) (s₂ := I))
      have : #I = 1 := Finset.card_singleton 0; omega
  have hIcc : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  refine ⟨isLeastEigenvector_complete_two_fin3, hsum_I, minHEigenvalue_deleteVertices_k3_zero,
    ?_, ?_⟩ <;> (rw [minHEigenvalue_deleteVertices_k3_zero, minHEigenvalue_complete_two_fin3,
      hsum_I, hIcc, Finset.sum_singleton, hfilt, Finset.sum_empty]; norm_num)

/-! ### Section 6: Theorem 5.3 (`\label{linear}`) equality at an isolated vertex (Errata Item 6) -/

/-- Explicit unit least eigenvector `(1 / √2, -1 / √2, 0)` of `singleEdgeFin3` (`{{0, 1}}` on
`Fin 3`). -/
noncomputable def singleEdgeFin3LeastEigenvector : Fin 3 → ℝ :=
  ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0]

private lemma minHEigenvalue_singleEdgeFin3 :
    hypergraphMinHEigenvalue UniformHypergraph.singleEdgeFin3 = -1 := by
  refine minHEigenvalue_eq_neg_one_of_eval_ge
    (by rw [UniformHypergraph.edges_singleEdgeFin3, Finset.card_singleton]) fun y hy ↦ ?_
  rw [Fin.sum_univ_three] at hy
  rw [eval_adjTensor_eq (by decide : 1 ≤ 2) _ y, UniformHypergraph.edges_singleEdgeFin3,
    Finset.sum_singleton, edgeMonomial_apply, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Nat.cast_ofNat]
  nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 2)]

/-- `singleEdgeFin3LeastEigenvector` is a unit least eigenvector of `singleEdgeFin3`. -/
theorem isLeastEigenvector_singleEdgeFin3 :
    IsLeastEigenvector UniformHypergraph.singleEdgeFin3 singleEdgeFin3LeastEigenvector := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine isLeastEigenvector_of_eval_eq_neg_one minHEigenvalue_singleEdgeFin3 ?_ ?_
  · rw [Fin.sum_univ_three]; dsimp [singleEdgeFin3LeastEigenvector]; field_simp; nlinarith
  · rw [eval_adjTensor_eq (by decide : 1 ≤ 2) _ singleEdgeFin3LeastEigenvector,
      UniformHypergraph.edges_singleEdgeFin3, Finset.sum_singleton, edgeMonomial_apply,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Nat.cast_ofNat]
    dsimp [singleEdgeFin3LeastEigenvector]; field_simp; nlinarith

/-- On the linear `2`-uniform hypergraph `singleEdgeFin3` (`{{0, 1}}` on `Fin 3`) with least
eigenvector `x = (1 / √2, -1 / √2, 0)`, the isolated vertex `i = 2` (`degree 2 = 0`) attains
equality `x_2^2 = d_2 / (d_2 + |λ(G)|^2) = 0`, yet the distinct non-adjacent vertex `j = 0` has
`x 0 = 1 / √2 ≠ 0`. -/
theorem counterexample_linear_coord_equality_isolated_vertex :
    let G := UniformHypergraph.singleEdgeFin3; let x := singleEdgeFin3LeastEigenvector
    G.IsLinear ∧ G.edges.Nonempty ∧ IsLeastEigenvector G x ∧ G.degree 2 = 0 ∧
      (G.degree 2 : ℝ) + |hypergraphMinHEigenvalue G| ^ 2 = 1 ∧
      x 2 ^ 2 = (G.degree 2 : ℝ) / ((G.degree 2 : ℝ) + |hypergraphMinHEigenvalue G| ^ 2) ∧
      ((0 : Fin 3) ≠ 2 ∧ ¬ G.primalGraph.Adj 0 2 ∧ x 0 ≠ 0) := by
  intro G x
  have hlin : G.IsLinear := UniformHypergraph.isLinear_iff_card_inter_le_one.mpr
    fun e₁ he₁ e₂ he₂ hne ↦ by
      rw [UniformHypergraph.edges_singleEdgeFin3, Finset.mem_singleton] at he₁ he₂
      exact absurd (he₁.trans he₂.symm) hne
  have hdeg2 : G.degree 2 = 0 := by
    rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def,
      UniformHypergraph.edges_singleEdgeFin3, Finset.filter_singleton, ite_eq_right (by decide),
      Finset.card_empty]
  have hden : (G.degree 2 : ℝ) + |hypergraphMinHEigenvalue G| ^ 2 = 1 := by
    rw [hdeg2, minHEigenvalue_singleEdgeFin3]; norm_num
  have heq : x 2 ^ 2 = (G.degree 2 : ℝ) / ((G.degree 2 : ℝ) + |hypergraphMinHEigenvalue G| ^ 2) :=
    by rw [hden, hdeg2]; dsimp [x, singleEdgeFin3LeastEigenvector]; norm_num
  have hnot_adj : ¬ G.primalGraph.Adj 0 2 := by
    rw [UniformHypergraph.primalGraph_adj]; rintro ⟨_, e, he, _, h2⟩
    rw [UniformHypergraph.edges_singleEdgeFin3, Finset.mem_singleton] at he
    rw [he] at h2; revert h2; decide
  exact ⟨hlin, ⟨{0, 1}, by simp [G]⟩, isLeastEigenvector_singleEdgeFin3, hdeg2, hden, heq,
    by decide, hnot_adj, div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))⟩

end Papers.arxiv_2306_14244
