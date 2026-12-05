module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2306_06204.StructureTheorem

/-!
# Concrete Spectrahedral Geometries: Butterfly Graph, $K_4$ Boat, and $K_5$

This module formalizes the three explicit $k$-isospectral spectrahedral examples in
`Papers.«arxiv-2306.06204»` under standard Lean axioms:

1. **Butterfly graph (`butterflyGraph`)**: ordered eigenvalues `![0, 1, 3, 3, 5]`, exact
   nonnegative-orthant parametrization of $\mathrm{Sp}_G(2)$ (`isospectralLaplacianSet_butterfly`),
   automatic positive semidefiniteness on the linear constraint set, the spanning-tree
   $2$-sparsifier `starGraph 0` at `(0, 0)`, and the shifted spectrum `![0, 1, 5, 6, 11]` at
   `(5 / 2, 5)`.
2. **Complete graph $K_4$ boat (`k4BoatMatrix`)**: exact seven-inequality spectrahedral
   description of $\mathrm{Sp}_{K_4}(2)$ (`isospectralLaplacianSet_k4`), unboundedness along
   `(0, b, 0)`, and the three explicit $2$-sparsifiers at `(4, 0, 0)`, `(4, 100, 4 * √2)`, and
   `(4, 8, 4 * √2)`.
3. **Complete graph $K_5$ (`k5Phi`)**: five-inequality square-pyramid polyhedron $P_{K_5}(3)$,
   strict inactivity of $-b \pm \sqrt{5} c \le 5$ on $P_{K_5}(3) \cap S_{K_5}(3)$ (retention of all
   edges incident to vertex `4`), spanning-tree $3$-sparsifier at `(0, 20, 0)`, and all three
   eigenbasis orderings for $k = 4$ (`[0, 20]` unique tree sparsifier, `[0, 4]` unique non-tree
   sparsifier, and `[0, ∞)` with no $4$-sparsifiers).

## Source correspondence

`main.tex`:
- `\label{ex:butterfly}` (`main.tex:239–322`, `458`): `butterflyGraph`, `butterflyLaplacianParam`,
  `isLaplacianEigenbasis_butterfly`, `isospectralLaplacianSet_butterfly`,
  `butterfly_posSemidef_of_linear_constraints`, `butterfly_zero_zero_isKSparsifier`,
  `isOrderedEigenbasis_butterfly_five_halves_five`.
- `\label{ex:K4}` (`main.tex:324–454`): `k4BoatMatrix`, `isLaplacianEigenbasis_k4`,
  `isospectralLaplacianSet_k4`, `k4BoatMatrix_unbounded_ray`, `k4_four_zero_zero_isKSparsifier`,
  `k4_four_hundred_isTree_isKSparsifier`, `k4_four_eight_isTree_isKSparsifier`.
- `\label{subsec:example K5}` (`main.tex:589–670`): `k5Phi`, `isLaplacianEigenbasis_k5`,
  `mem_sparsifierPolyhedron_k5_three_iff`, `k5_three_strict_vertex_four_ineq`,
  `k5_three_adj_four_of_isKIsospectralSubgraph`, `k5_three_star_isKSparsifier`,
  `mem_inter_k5_four_last4_iff`, `k5_four_last4_unique_isKSparsifier`,
  `mem_inter_k5_four_last3_iff`, `k5_four_last3_no_tree_isKSparsifier`,
  `mem_inter_k5_four_last1_iff`, `k5_four_last1_not_isKSparsifier`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators InnerProductSpace Matrix

/-! ### Small-Matrix Radical and Positive-Semidefiniteness Helpers -/

section SmallMatrixHelpers

private lemma sqrt2_ne_zero : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
private lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma inv_sqrt2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  field_simp [sqrt2_ne_zero]; rw [sq_sqrt2]
private lemma inv_sqrt5 : (Real.sqrt 5)⁻¹ = Real.sqrt 5 / 5 := by
  field_simp [sqrt5_ne_zero]; rw [sq_sqrt5]
private lemma sqrt4_eq : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma fin5_cases (P : Fin 5 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (u : Fin 5) : P u := by fin_cases u <;> assumption

private lemma isSymm_toMatrix {n : Type*} (Y : SymmFrobenius n) : Y.toMatrix.IsSymm := by
  ext i j; exact Y.toMatrix_apply_comm j i

private lemma posSemidef_two_by_two_iff (a b c : ℝ) :
    (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ b ∧ c ^ 2 ≤ a * b := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, c; c, b]
  have hquad : ∀ u v : ℝ, ![u, v] ⬝ᵥ (M *ᵥ ![u, v]) = a * u ^ 2 + 2 * c * u * v + b * v ^ 2 := by
    intro u v; simp only [dotProduct, mulVec, Fin.sum_univ_two]; dsimp [M]; ring
  refine ⟨fun hM ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ ?_⟩
  · have hq : ∀ u v : ℝ, 0 ≤ a * u ^ 2 + 2 * c * u * v + b * v ^ 2 := fun u v ↦ by
      rw [← hquad u v]; simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg ![u, v]
    have ha : 0 ≤ a := by linarith [hq 1 0]
    have hb : 0 ≤ b := by linarith [hq 0 1]
    refine ⟨ha, hb, ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; nlinarith [hq (b / 2 + 1) (-c)]
    · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0), hq (-c) a]
  · have hSymm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [star_trivial, hx, hquad]
    by_cases ha0 : a = 0
    · subst ha0; have hc0 : c = 0 := by nlinarith
      subst hc0; nlinarith [sq_nonneg (x 1)]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hid : a * (a * x 0 ^ 2 + 2 * c * x 0 * x 1 + b * x 1 ^ 2) =
          (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * x 1 ^ 2 := by ring
      nlinarith [sq_nonneg (a * x 0 + c * x 1), sq_nonneg (x 1)]

private lemma symmFrobenius_fin2_toMatrix (Y : SymmFrobenius (Fin 2)) :
    Y.toMatrix = !![Y.toMatrix 0 0, Y.toMatrix 0 1; Y.toMatrix 0 1, Y.toMatrix 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> dsimp; exact Y.toMatrix_apply_comm 1 0

private lemma posSemidef_one_by_one_iff (a : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ↔ 0 ≤ a := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := !![a]
  refine ⟨fun hM ↦ ?_, fun ha ↦ ?_⟩
  · simpa [M, dotProduct, mulVec] using hM.dotProduct_mulVec_nonneg ![1]
  · have hSymm : M.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
    rw [star_trivial]; simp only [dotProduct, mulVec, Fin.sum_univ_one]; dsimp [M]
    nlinarith [sq_nonneg (x 0)]

private lemma symmFrobenius_fin1_toMatrix (Y : SymmFrobenius (Fin 1)) :
    Y.toMatrix = !![Y.toMatrix 0 0] := by ext i j; fin_cases i; fin_cases j; rfl

private lemma posSemidef_diagonal_fin3 {d0 d1 d2 : ℝ} (h0 : 0 ≤ d0) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) :
    (Matrix.diagonal ![d0, d1, d2]).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_diagonal _)) fun x ↦ ?_
  rw [star_trivial]; simp [dotProduct, mulVec, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

end SmallMatrixHelpers

/-! ### Butterfly Graph (`Fin 5`) -/

section ButterflyExample

/-- The 5-vertex Butterfly Graph with hub `0` adjacent to `1, 2, 3, 4` and wing edges `(1, 2)` and
`(3, 4)` (corresponding to 1-indexed vertices `1, 2, 3, 4, 5`). -/
def butterflyGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency instance for `butterflyGraph`. -/
instance instDecidableRelButterflyGraphAdj : DecidableRel butterflyGraph.Adj :=
  fun u v ↦ by dsimp only [butterflyGraph]; infer_instance

@[simp, grind =] theorem butterflyGraph_adj (u v : Fin 5) :
    butterflyGraph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) := Iff.rfl

/-- Two-parameter family of `5 × 5` symmetric matrices indexing $\mathrm{Sp}_G(2)$ of the Butterfly
Graph with wing weights `a` on `(1, 2)` and `b` on `(3, 4)`. -/
def butterflyLaplacianParam (a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![4, -1, -1, -1, -1; -1, 1 + a, -a, 0, 0; -1, -a, 1 + a, 0, 0;
     -1, 0, 0, 1 + b, -b; -1, 0, 0, -b, 1 + b]

/-- Ordered Laplacian eigenvalues `![0, 1, 3, 3, 5]` of `butterflyGraph`. -/
def butterflyLam : Fin 5 → ℝ := ![0, 1, 3, 3, 5]

/-- Explicit orthonormal eigenbasis of `butterflyGraph` starting with
$\phi_1 = \frac{1}{\sqrt{5}}(1,1,1,1,1)$ and $\phi_2 = \frac{1}{2}(0,-1,-1,1,1)$. -/
noncomputable def butterflyPhi : Fin 5 → Fin 5 → ℝ
  | 0 => fun _ ↦ 1 / Real.sqrt 5
  | 1 => (1 / 2 : ℝ) • ![0, -1, -1, 1, 1]
  | 2 => (1 / Real.sqrt 2) • ![0, 1, -1, 0, 0]
  | 3 => (1 / Real.sqrt 2) • ![0, 0, 0, 1, -1]
  | 4 => (1 / (2 * Real.sqrt 5)) • ![-4, 1, 1, 1, 1]

/-- The unweighted Laplacian of `butterflyGraph` equals `butterflyLaplacianParam 1 1`. -/
theorem lapMatrix_butterflyGraph :
    butterflyGraph.lapMatrix ℝ = butterflyLaplacianParam 1 1 := by
  rw [← weightedLapMatrix_unitEdgeWeight]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weightedLapMatrix_apply_same, weightedLapMatrix_apply_of_ne, Fin.sum_univ_five,
      butterflyLaplacianParam, butterflyGraph]; norm_num

private lemma dotProduct_butterflyPhi (i j : Fin 5) :
    butterflyPhi i ⬝ᵥ butterflyPhi j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    fin_cases i <;>
      (simp only [dotProduct, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_div, mul_inv,
        inv_sqrt2, inv_sqrt5, butterflyPhi]; ring_nf) <;>
      norm_num [sq_sqrt2, sq_sqrt5]
  · simp only [hij, ↓reduceIte]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      (simp only [dotProduct, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_div, mul_inv,
        inv_sqrt2, inv_sqrt5, butterflyPhi]; ring)

private lemma butterflyLaplacianParam_mulVec_phi (a b : ℝ) :
    butterflyLaplacianParam a b *ᵥ butterflyPhi 0 = 0 ∧
    butterflyLaplacianParam a b *ᵥ butterflyPhi 1 = butterflyPhi 1 ∧
    butterflyLaplacianParam a b *ᵥ butterflyPhi 2 = (1 + 2 * a) • butterflyPhi 2 ∧
    butterflyLaplacianParam a b *ᵥ butterflyPhi 3 = (1 + 2 * b) • butterflyPhi 3 ∧
    butterflyLaplacianParam a b *ᵥ butterflyPhi 4 = (5 : ℝ) • butterflyPhi 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext v; fin_cases v <;>
      simp [butterflyLaplacianParam, butterflyPhi, mulVec, dotProduct, Fin.sum_univ_five] <;> ring)

/-- `(butterflyLam, butterflyPhi)` is a Laplacian eigenbasis of the unweighted Butterfly Graph. -/
theorem isLaplacianEigenbasis_butterfly :
    IsLaplacianEigenbasis butterflyGraph (unitEdgeWeight butterflyGraph)
      butterflyLam butterflyPhi := by
  refine ⟨⟨by simp, dotProduct_butterflyPhi, fun i ↦ ?_, ?_⟩,
    fun _ ↦ ⟨rfl, by ext v; simp [butterflyPhi]⟩⟩
  · rw [weightedLapMatrix_unitEdgeWeight, lapMatrix_butterflyGraph]
    obtain ⟨h0, h1, h2, h3, h4⟩ := butterflyLaplacianParam_mulVec_phi 1 1
    fin_cases i <;> dsimp [butterflyLam]
    · simpa using h0
    · simpa using h1
    · rw [h2]; norm_num
    · rw [h3]; norm_num
    · exact h4
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [butterflyLam] at hij ⊢ <;> norm_num

/-- Because $\lambda_2 = 1 < 3 = \lambda_3$, $\mathrm{Sp}_G(2)$ of `butterflyGraph` is independent
of the choice of orthonormal eigenbasis. -/
theorem isospectralLaplacianSet_butterfly_eq_of_basis {lam' : Fin 5 → ℝ} {phi' : Fin 5 → Fin 5 → ℝ}
    (hBasis' : IsLaplacianEigenbasis butterflyGraph (unitEdgeWeight butterflyGraph) lam' phi') :
    isospectralLaplacianSet butterflyGraph (unitEdgeWeight butterflyGraph) lam' phi' 2 =
      isospectralLaplacianSet butterflyGraph (unitEdgeWeight butterflyGraph)
        butterflyLam butterflyPhi 2 :=
  (isospectralLaplacianSet_eq_of_lam_lt isLaplacianEigenbasis_butterfly hBasis'
    (by decide) (by decide) (by simp [butterflyLam])).symm

private lemma butterfly_pencil_eq_param (a b : ℝ) :
    isospectralPencilEval butterflyLam butterflyPhi 2 (by decide) (by decide)
      (Matrix.diagonal ![2 * a, 2 * b, 4]) = butterflyLaplacianParam a b := by
  have hF := isospectralFixedMatrix_two_eq isLaplacianEigenbasis_butterfly (by decide)
  ext s t; rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
  fin_cases s <;> fin_cases t <;>
    (simp [dotProduct, mulVec, Fin.sum_univ_three, butterflyLam, butterflyPhi,
      butterflyLaplacianParam, inv_sqrt2, inv_sqrt5];
      ring_nf; simp only [sq_sqrt2, sq_sqrt5]; ring)

private lemma butterfly_missing_edges_force_diagonal {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : Y.IsSymm)
    (hzero : ∀ s t : Fin 5, s ≠ t → ¬butterflyGraph.Adj s t →
      isospectralPencilEval butterflyLam butterflyPhi 2 (by decide) (by decide) Y s t = 0) :
    Y = Matrix.diagonal ![Y 0 0, Y 1 1, 4] := by
  have hF := isospectralFixedMatrix_two_eq isLaplacianEigenbasis_butterfly (by decide)
  have entry : ∀ s t : Fin 5, s ≠ t →
      isospectralPencilEval butterflyLam butterflyPhi 2 (by decide) (by decide) Y s t =
        -1 / 5 + (fun j : Fin 3 ↦ butterflyPhi ⟨2 + j.1, by omega⟩ s) ⬝ᵥ
          (Y *ᵥ fun j : Fin 3 ↦ butterflyPhi ⟨2 + j.1, by omega⟩ t) := fun s t hne ↦ by
    rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
    simp [butterflyLam, Matrix.one_apply_ne hne]; ring
  have e13 := hzero 1 3 (by decide) (by decide); have e14 := hzero 1 4 (by decide) (by decide)
  have e23 := hzero 2 3 (by decide) (by decide); have e24 := hzero 2 4 (by decide) (by decide)
  rw [entry 1 3 (by decide)] at e13; rw [entry 1 4 (by decide)] at e14
  rw [entry 2 3 (by decide)] at e23; rw [entry 2 4 (by decide)] at e24
  simp [dotProduct, mulVec, Fin.sum_univ_three, butterflyPhi, hSymm.apply 1 2,
    inv_sqrt2, inv_sqrt5] at e13 e14 e23 e24
  ring_nf at e13 e14 e23 e24
  simp only [sq_sqrt2, sq_sqrt5] at e13 e14 e23 e24
  have hy22 : Y 2 2 = 4 := by linarith
  have hy01 : Y 0 1 = 0 := by linarith
  have hnz : Real.sqrt 2 * Real.sqrt 5 ≠ 0 := mul_ne_zero sqrt2_ne_zero sqrt5_ne_zero
  have hy02 : Y 0 2 = 0 := by
    have h : Real.sqrt 2 * Real.sqrt 5 * Y 0 2 = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left hnz
  have hy12 : Y 1 2 = 0 := by
    have h : Real.sqrt 2 * Real.sqrt 5 * Y 1 2 = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left hnz
  ext i j; fin_cases i <;> fin_cases j <;> simp only [diagonal_apply, Fin.isValue, ↓reduceIte] <;>
    dsimp <;> linarith [hy22, hy01, hy02, hy12, hSymm.apply 0 1, hSymm.apply 0 2, hSymm.apply 1 2]

/-- **Automatic PSD satisfaction on the Butterfly Graph**: every symmetric parameter `Y` in
`sparsifierPolyhedron ∩ sparsifierMissingEdgeSubspace` for `k = 2` is automatically positive
semidefinite. -/
theorem butterfly_posSemidef_of_linear_constraints {Y : SymmFrobenius (Fin 3)}
    (hpoly : Y ∈ sparsifierPolyhedron butterflyGraph butterflyLam butterflyPhi 2
      (by decide) (by decide))
    (hmiss : Y ∈ sparsifierMissingEdgeSubspace butterflyGraph butterflyLam butterflyPhi 2
      (by decide) (by decide)) :
    Y.toMatrix.PosSemidef := by
  have hdiag := butterfly_missing_edges_force_diagonal (isSymm_toMatrix Y) hmiss
  have hpar : isospectralPencilEval butterflyLam butterflyPhi 2 (by decide) (by decide)
      Y.toMatrix = butterflyLaplacianParam (Y.toMatrix 0 0 / 2) (Y.toMatrix 1 1 / 2) := by
    conv_lhs => rw [hdiag]
    rw [← butterfly_pencil_eq_param (Y.toMatrix 0 0 / 2) (Y.toMatrix 1 1 / 2)]
    congr 2; ext i; fin_cases i
    · dsimp; ring
    · dsimp; ring
    · rfl
  rw [mem_sparsifierPolyhedron_iff] at hpoly
  have h12 := hpoly 1 2 (by decide); have h34 := hpoly 3 4 (by decide)
  rw [hpar] at h12 h34; simp [butterflyLaplacianParam] at h12 h34
  rw [hdiag]; exact posSemidef_diagonal_fin3 (by linarith) (by linarith) (by norm_num)

/-- **Exact characterization of $\mathrm{Sp}_G(2)$ for the Butterfly Graph**: the $2$-isospectral
Laplacians of `butterflyGraph` are indexed by the nonnegative orthant `(a, b) ≥ 0`. -/
theorem isospectralLaplacianSet_butterfly :
    isospectralLaplacianSet butterflyGraph (unitEdgeWeight butterflyGraph)
      butterflyLam butterflyPhi 2 = {L | ∃ a ≥ 0, ∃ b ≥ 0, L = butterflyLaplacianParam a b} := by
  rw [isospectralLaplacianSet_eq_pencilSet isLaplacianEigenbasis_butterfly (by decide) (by decide)]
  ext L; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨Y, hY_psd, rfl, _, hzero⟩
    have hdiag := butterfly_missing_edges_force_diagonal
      (isHermitian_iff_isSymm.mp hY_psd.isHermitian) hzero
    have hy0 : 0 ≤ Y 0 0 := by
      have h := hY_psd.dotProduct_mulVec_nonneg ![1, 0, 0]
      rw [hdiag] at h; simpa [dotProduct, mulVec, Fin.sum_univ_three] using h
    have hy1 : 0 ≤ Y 1 1 := by
      have h := hY_psd.dotProduct_mulVec_nonneg ![0, 1, 0]
      rw [hdiag] at h; simpa [dotProduct, mulVec, Fin.sum_univ_three] using h
    refine ⟨Y 0 0 / 2, by linarith, Y 1 1 / 2, by linarith, ?_⟩
    conv_lhs => rw [hdiag]
    rw [← butterfly_pencil_eq_param (Y 0 0 / 2) (Y 1 1 / 2)]
    congr 2; ext i; fin_cases i
    · dsimp; ring
    · dsimp; ring
    · rfl
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨Matrix.diagonal ![2 * a, 2 * b, 4],
      posSemidef_diagonal_fin3 (by linarith) (by linarith) (by norm_num),
      (butterfly_pencil_eq_param a b).symm, ?_, ?_⟩
    · intro s t hadj; fin_cases s <;> fin_cases t <;>
        simp_all [butterflyGraph, butterflyLaplacianParam]
    · intro s t hne hna; fin_cases s <;> fin_cases t <;>
        simp_all [butterflyGraph, butterflyLaplacianParam]

/-- At `(a, b) = (0, 0)`, `butterflyLaplacianParam 0 0` is the unweighted Laplacian of
`starGraph 0`, which is a spanning-tree $2$-sparsifier of `butterflyGraph`. -/
theorem butterfly_zero_zero_isKSparsifier :
    (starGraph (0 : Fin 5)).IsTree ∧
    (starGraph (0 : Fin 5)).weightedLapMatrix (unitEdgeWeight (starGraph 0)) =
      butterflyLaplacianParam 0 0 ∧
    IsKSparsifier butterflyGraph (unitEdgeWeight butterflyGraph) butterflyLam butterflyPhi 2
      (starGraph 0) (unitEdgeWeight (starGraph 0)) := by
  have hLap : (starGraph (0 : Fin 5)).weightedLapMatrix (unitEdgeWeight (starGraph 0)) =
      butterflyLaplacianParam 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [weightedLapMatrix_apply_same, weightedLapMatrix_apply_of_ne, Fin.sum_univ_five,
        starGraph_adj, butterflyLaplacianParam]; norm_num
  have hlt : starGraph (0 : Fin 5) < butterflyGraph :=
    lt_of_le_of_ne (fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [starGraph_adj])
      fun heq ↦ by
        have hadj : (starGraph (0 : Fin 5)).Adj 1 2 :=
          heq.symm ▸ (by decide : butterflyGraph.Adj 1 2)
        simp [starGraph_adj] at hadj
  have hIso : IsKIsospectralSubgraph butterflyGraph (unitEdgeWeight butterflyGraph)
      butterflyLam butterflyPhi 2 (starGraph 0) (unitEdgeWeight (starGraph 0)) := by
    rw [← weightedLapMatrix_mem_isospectralLaplacianSet_iff (isPosEdgeWeight_unitEdgeWeight _),
      hLap, isospectralLaplacianSet_butterfly]
    exact ⟨0, le_rfl, 0, le_rfl, rfl⟩
  exact ⟨isTree_starGraph 0, hLap, hlt, hIso⟩

/-- At `(a, b) = (5 / 2, 5)`, `butterflyLaplacianParam (5 / 2) 5` has ordered eigenvalues
`![0, 1, 5, 6, 11]` while preserving `butterflyPhi 0` and `butterflyPhi 1`. -/
theorem isOrderedEigenbasis_butterfly_five_halves_five :
    IsOrderedEigenbasis (butterflyLaplacianParam (5 / 2) 5) ![0, 1, 5, 6, 11]
      ![butterflyPhi 0, butterflyPhi 1, butterflyPhi 4, butterflyPhi 2, butterflyPhi 3] := by
  refine ⟨by simp, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [dotProduct_butterflyPhi]
  · obtain ⟨h0, h1, h2, h3, h4⟩ := butterflyLaplacianParam_mulVec_phi (5 / 2) 5
    fin_cases i <;> dsimp
    · simpa using h0
    · simpa using h1
    · exact h4
    · rw [h2]; norm_num
    · rw [h3]; norm_num
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

end ButterflyExample

/-! ### Complete Graph $K_4$ Boat (`Fin 4`) -/

section K4BoatExample

/-- Ordered Laplacian eigenvalues `![0, 4, 4, 4]` of $K_4$. -/
def k4Lam : Fin 4 → ℝ := ![0, 4, 4, 4]

/-- Orthonormal eigenbasis of $K_4$ with $\phi_1 = \frac{1}{2}(1,1,1,1)$ and
$\phi_2 = \frac{1}{\sqrt{2}}(1,-1,0,0)$. -/
noncomputable def k4Phi : Fin 4 → Fin 4 → ℝ
  | 0 => fun _ ↦ 1 / 2
  | 1 => (1 / Real.sqrt 2) • ![1, -1, 0, 0]
  | 2 => (1 / 2 : ℝ) • ![-1, -1, 1, 1]
  | 3 => (1 / Real.sqrt 2) • ![0, 0, -1, 1]

/-- Three-parameter `4 × 4` symmetric matrix family indexing the $K_4$ boat
$\mathrm{Sp}_{K_4}(2)$. -/
noncomputable def k4BoatMatrix (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r12 := -a / 4 + c / (2 * Real.sqrt 2) - 1
  let r13 := -a / 4 - c / (2 * Real.sqrt 2) - 1
  !![3 + a / 4, a / 4 - 1, r12, r13;
     a / 4 - 1, 3 + a / 4, r12, r13;
     r12, r12, 3 + a / 4 + b / 2 - c / Real.sqrt 2, a / 4 - b / 2 - 1;
     r13, r13, a / 4 - b / 2 - 1, 3 + a / 4 + b / 2 + c / Real.sqrt 2]

private lemma weightedLapMatrix_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).weightedLapMatrix (unitEdgeWeight ⊤) =
      !![3, -1, -1, -1; -1, 3, -1, -1; -1, -1, 3, -1; -1, -1, -1, 3] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weightedLapMatrix_apply_same, weightedLapMatrix_apply_of_ne, Fin.sum_univ_four] <;>
    norm_num

/-- `(k4Lam, k4Phi)` is a Laplacian eigenbasis of `(⊤ : SimpleGraph (Fin 4))`. -/
theorem isLaplacianEigenbasis_k4 :
    IsLaplacianEigenbasis (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi := by
  refine ⟨⟨by simp, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun _ ↦ ⟨rfl, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_four, k4Phi] <;>
      field_simp [sqrt2_ne_zero] <;> ring_nf <;> repeat rw [sq_sqrt2]
  · rw [weightedLapMatrix_top_fin4]; ext v; fin_cases i <;> fin_cases v <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, k4Lam, k4Phi] <;> ring
  · fin_cases i <;> fin_cases j <;> simp [k4Lam] at hij ⊢
  · ext v; simp [k4Phi, sqrt4_eq]

/-- `k4BoatMatrix a b c` coincides with `isospectralPencilEval` of `!![a, c; c, b]`. -/
theorem k4BoatMatrix_eq_isospectralPencilEval (a b c : ℝ) :
    k4BoatMatrix a b c =
      isospectralPencilEval k4Lam k4Phi 2 (by decide) (by decide) !![a, c; c, b] := by
  have hF := isospectralFixedMatrix_two_eq isLaplacianEigenbasis_k4 (by decide)
  ext s t; rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
  fin_cases s <;> fin_cases t <;>
    simp [dotProduct, mulVec, Fin.sum_univ_two, k4BoatMatrix, k4Lam, k4Phi] <;>
    field_simp [sqrt2_ne_zero] <;> ring_nf <;> (repeat rw [sq_sqrt2]; ring)

private lemma k4BoatMatrix_nonpos_offDiag_iff (a b c : ℝ) :
    (∀ s t : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj s t → k4BoatMatrix a b c s t ≤ 0) ↔
      a ≤ 4 ∧ -a + Real.sqrt 2 * c ≤ 4 ∧ -a - Real.sqrt 2 * c ≤ 4 ∧ a - 2 * b ≤ 4 := by
  have hc_id : c / (2 * Real.sqrt 2) = Real.sqrt 2 * c / 4 := by
    field_simp [sqrt2_ne_zero]; ring_nf; rw [sq_sqrt2]; ring
  constructor
  · intro h
    have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide)
    have h03 := h 0 3 (by decide); have h23 := h 2 3 (by decide)
    simp [k4BoatMatrix, hc_id] at h01 h02 h03 h23
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩ s t hadj
    fin_cases s <;> fin_cases t <;> simp at hadj <;> simp [k4BoatMatrix, hc_id] <;> linarith

/-- **Exact characterization of the $K_4$ boat $\mathrm{Sp}_{K_4}(2)$** via four linear half-spaces
and the `2 × 2` positive semidefinite cone inequalities. -/
theorem isospectralLaplacianSet_k4 :
    isospectralLaplacianSet (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi 2 =
      {L | ∃ a b c : ℝ, a ≤ 4 ∧ -a + Real.sqrt 2 * c ≤ 4 ∧ -a - Real.sqrt 2 * c ≤ 4 ∧
        a - 2 * b ≤ 4 ∧ 0 ≤ a ∧ 0 ≤ b ∧ c ^ 2 ≤ a * b ∧ L = k4BoatMatrix a b c} := by
  rw [isospectralLaplacianSet_eq_image_inter isLaplacianEigenbasis_k4 (by decide) (by decide),
    sparsifierSpectrahedron_top]
  ext L; simp only [Set.mem_image, Set.mem_inter_iff, mem_sparsifierPolyhedron_iff, SetLike.mem_coe,
    ProperCone.mem_psdCone_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Y, ⟨hpoly, hpsd⟩, rfl⟩
    rw [symmFrobenius_fin2_toMatrix Y] at hpoly hpsd ⊢
    rw [← k4BoatMatrix_eq_isospectralPencilEval, k4BoatMatrix_nonpos_offDiag_iff] at hpoly
    rw [posSemidef_two_by_two_iff] at hpsd
    exact ⟨Y.toMatrix 0 0, Y.toMatrix 1 1, Y.toMatrix 0 1, hpoly.1, hpoly.2.1, hpoly.2.2.1,
      hpoly.2.2.2, hpsd.1, hpsd.2.1, hpsd.2.2, (k4BoatMatrix_eq_isospectralPencilEval _ _ _).symm⟩
  · rintro ⟨a, b, c, h1, h2, h3, h4, ha, hb, hc, rfl⟩
    let Y : SymmFrobenius (Fin 2) :=
      SymmFrobenius.ofIsSymm !![a, c; c, b] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    refine ⟨Y, ⟨?_, (posSemidef_two_by_two_iff a b c).mpr ⟨ha, hb, hc⟩⟩,
      (k4BoatMatrix_eq_isospectralPencilEval a b c).symm⟩
    change ∀ s t, (⊤ : SimpleGraph (Fin 4)).Adj s t →
      isospectralPencilEval k4Lam k4Phi 2 (by decide) (by decide) !![a, c; c, b] s t ≤ 0
    simp only [← k4BoatMatrix_eq_isospectralPencilEval]
    exact (k4BoatMatrix_nonpos_offDiag_iff a b c).mpr ⟨h1, h2, h3, h4⟩

/-- **Unboundedness of $\mathrm{Sp}_{K_4}(2)$ along `(0, b, 0)`**: `k4BoatMatrix 0 b 0` belongs to
$\mathrm{Sp}_{K_4}(2)$ for all `0 ≤ b` with `(2, 2)`-entry `3 + b / 2` growing arbitrarily large. -/
theorem k4BoatMatrix_unbounded_ray :
    (∀ b : ℝ, 0 ≤ b → k4BoatMatrix 0 b 0 ∈
      isospectralLaplacianSet (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi 2) ∧
    (∀ M : ℝ, ∃ L ∈ isospectralLaplacianSet (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤)
      k4Lam k4Phi 2, M ≤ L 2 2) := by
  have hray : ∀ b : ℝ, 0 ≤ b → k4BoatMatrix 0 b 0 ∈
      isospectralLaplacianSet (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi 2 :=
    fun b hb ↦ isospectralLaplacianSet_k4.symm ▸
      ⟨0, b, 0, by norm_num, by norm_num, by norm_num, by linarith, le_rfl, hb, by norm_num, rfl⟩
  refine ⟨hray, fun M ↦ ⟨k4BoatMatrix 0 (max 0 (2 * (M - 3))) 0, hray _ (le_max_left _ _), ?_⟩⟩
  have hmax : 2 * (M - 3) ≤ max 0 (2 * (M - 3)) := le_max_right _ _
  simp [k4BoatMatrix]; linarith

private lemma isKSparsifier_graphOfLaplacian_of_mem_k4 {L : Matrix (Fin 4) (Fin 4) ℝ}
    (hmem : L ∈ isospectralLaplacianSet (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi 2)
    {s t : Fin 4} (hne : s ≠ t) (hzero : L s t = 0) :
    IsKSparsifier (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi 2
      (graphOfLaplacian L) (weightOfLaplacian L) := by
  obtain ⟨H, w', hIso, rfl⟩ := hmem
  rw [hIso.isPosEdgeWeight.graphOfLaplacian_weightedLapMatrix,
    hIso.isPosEdgeWeight.weightOfLaplacian_weightedLapMatrix]
  refine ⟨lt_of_le_of_ne le_top fun htop ↦ ?_, hIso⟩
  have hadj : H.Adj s t := htop.symm ▸ (by simp [hne] : (⊤ : SimpleGraph (Fin 4)).Adj s t)
  exact (hIso.isPosEdgeWeight.pos hadj).ne'
    (neg_eq_zero.mp ((weightedLapMatrix_apply_of_adj H w' hadj).symm.trans hzero))

/-- At `(4, 0, 0)`, `k4BoatMatrix 4 0 0` defines a $2$-sparsifier of $K_4$ missing edges `(0, 1)`
and `(2, 3)`. -/
theorem k4_four_zero_zero_isKSparsifier :
    k4BoatMatrix 4 0 0 = !![4, 0, -2, -2; 0, 4, -2, -2; -2, -2, 4, 0; -2, -2, 0, 4] ∧
    ¬(graphOfLaplacian (k4BoatMatrix 4 0 0)).Adj 0 1 ∧
    ¬(graphOfLaplacian (k4BoatMatrix 4 0 0)).Adj 2 3 ∧
    IsKSparsifier (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi 2
      (graphOfLaplacian (k4BoatMatrix 4 0 0)) (weightOfLaplacian (k4BoatMatrix 4 0 0)) := by
  have hL : k4BoatMatrix 4 0 0 = !![4, 0, -2, -2; 0, 4, -2, -2; -2, -2, 4, 0; -2, -2, 0, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [k4BoatMatrix] <;> norm_num
  have hmem : k4BoatMatrix 4 0 0 ∈ isospectralLaplacianSet (⊤ : SimpleGraph (Fin 4))
      (unitEdgeWeight ⊤) k4Lam k4Phi 2 :=
    isospectralLaplacianSet_k4.symm ▸ ⟨4, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, rfl⟩
  refine ⟨hL, by simp [graphOfLaplacian_adj_iff, hL], by simp [graphOfLaplacian_adj_iff, hL],
    isKSparsifier_graphOfLaplacian_of_mem_k4 hmem (s := 0) (t := 1) (by decide) (by simp [hL])⟩

/-- At `(4, 100, 4 * √2)`, `k4BoatMatrix` yields the spanning star tree `starGraph 3` as a
spanning-tree $2$-sparsifier of $K_4$. -/
theorem k4_four_hundred_isTree_isKSparsifier :
    let L := k4BoatMatrix 4 100 (4 * Real.sqrt 2)
    L = !![4, 0, 0, -4; 0, 4, 0, -4; 0, 0, 50, -50; -4, -4, -50, 58] ∧
    graphOfLaplacian L = starGraph 3 ∧ (graphOfLaplacian L).IsTree ∧
    IsKSparsifier (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi 2
      (graphOfLaplacian L) (weightOfLaplacian L) := by
  intro L
  have hL : L = !![4, 0, 0, -4; 0, 4, 0, -4; 0, 0, 50, -50; -4, -4, -50, 58] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, k4BoatMatrix] <;>
      field_simp [sqrt2_ne_zero] <;> ring_nf
  have hG : graphOfLaplacian L = starGraph 3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [graphOfLaplacian_adj_iff, starGraph_adj, hL]
  have hmem : L ∈ isospectralLaplacianSet (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤)
      k4Lam k4Phi 2 := by
    rw [isospectralLaplacianSet_k4]
    refine ⟨4, 100, 4 * Real.sqrt 2, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num,
      ?_, rfl⟩
    · ring_nf; rw [sq_sqrt2]; norm_num
    · nlinarith [Real.sqrt_nonneg 2]
    · ring_nf; rw [sq_sqrt2]; norm_num
  exact ⟨hL, hG, hG ▸ isTree_starGraph 3,
    isKSparsifier_graphOfLaplacian_of_mem_k4 hmem (s := 0) (t := 1) (by decide) (by simp [hL])⟩

/-- At `(4, 8, 4 * √2)`, `k4BoatMatrix` yields a second spanning-tree $2$-sparsifier on
`starGraph 3` with uniform weight `4`. -/
theorem k4_four_eight_isTree_isKSparsifier :
    let L := k4BoatMatrix 4 8 (4 * Real.sqrt 2)
    L = !![4, 0, 0, -4; 0, 4, 0, -4; 0, 0, 4, -4; -4, -4, -4, 12] ∧
    graphOfLaplacian L = starGraph 3 ∧ (graphOfLaplacian L).IsTree ∧
    IsKSparsifier (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤) k4Lam k4Phi 2
      (graphOfLaplacian L) (weightOfLaplacian L) := by
  intro L
  have hL : L = !![4, 0, 0, -4; 0, 4, 0, -4; 0, 0, 4, -4; -4, -4, -4, 12] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, k4BoatMatrix] <;>
      field_simp [sqrt2_ne_zero] <;> ring_nf
  have hG : graphOfLaplacian L = starGraph 3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [graphOfLaplacian_adj_iff, starGraph_adj, hL]
  have hmem : L ∈ isospectralLaplacianSet (⊤ : SimpleGraph (Fin 4)) (unitEdgeWeight ⊤)
      k4Lam k4Phi 2 := by
    rw [isospectralLaplacianSet_k4]
    refine ⟨4, 8, 4 * Real.sqrt 2, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num,
      ?_, rfl⟩
    · ring_nf; rw [sq_sqrt2]; norm_num
    · nlinarith [Real.sqrt_nonneg 2]
    · ring_nf; rw [sq_sqrt2]; norm_num
  exact ⟨hL, hG, hG ▸ isTree_starGraph 3,
    isKSparsifier_graphOfLaplacian_of_mem_k4 hmem (s := 0) (t := 1) (by decide) (by simp [hL])⟩

end K4BoatExample

/-! ### Complete Graph $K_5$: $k = 3$ and Three Eigenbasis Orderings for $k = 4$ -/

section K5Example

/-- Ordered Laplacian eigenvalues `![0, 5, 5, 5, 5]` of $K_5$. -/
def k5Lam : Fin 5 → ℝ := ![0, 5, 5, 5, 5]

/-- Explicit orthonormal eigenbasis of $K_5$ from the paper (`0`-indexed on `Fin 5`). -/
noncomputable def k5Phi : Fin 5 → Fin 5 → ℝ
  | 0 => fun _ ↦ 1 / Real.sqrt 5
  | 1 => (1 / Real.sqrt 2) • ![1, -1, 0, 0, 0]
  | 2 => (1 / Real.sqrt 2) • ![0, 0, 1, -1, 0]
  | 3 => (1 / 2 : ℝ) • ![1, 1, -1, -1, 0]
  | 4 => (1 / (2 * Real.sqrt 5)) • ![1, 1, 1, 1, -4]

/-- Permuted eigenbasis of $K_5$ placing `k5Phi 3` last (`\Phi_{>4} = \phi_4`). -/
noncomputable def k5PhiLast3 : Fin 5 → Fin 5 → ℝ :=
  ![k5Phi 0, k5Phi 1, k5Phi 2, k5Phi 4, k5Phi 3]

/-- Permuted eigenbasis of $K_5$ placing `k5Phi 1` last (`\Phi_{>4} = \phi_2`). -/
noncomputable def k5PhiLast1 : Fin 5 → Fin 5 → ℝ :=
  ![k5Phi 0, k5Phi 2, k5Phi 3, k5Phi 4, k5Phi 1]

private lemma weightedLapMatrix_top_fin5 :
    (⊤ : SimpleGraph (Fin 5)).weightedLapMatrix (unitEdgeWeight ⊤) =
      !![4, -1, -1, -1, -1; -1, 4, -1, -1, -1; -1, -1, 4, -1, -1;
         -1, -1, -1, 4, -1; -1, -1, -1, -1, 4] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weightedLapMatrix_apply_same, weightedLapMatrix_apply_of_ne, Fin.sum_univ_five] <;>
    norm_num

private lemma dotProduct_k5Phi (i j : Fin 5) :
    k5Phi i ⬝ᵥ k5Phi j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    fin_cases i <;>
      (simp only [dotProduct, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_div, mul_inv,
        inv_sqrt2, inv_sqrt5, k5Phi]; ring_nf) <;>
      norm_num [sq_sqrt2, sq_sqrt5]
  · simp only [hij, ↓reduceIte]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      (simp only [dotProduct, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, one_div, mul_inv,
        inv_sqrt2, inv_sqrt5, k5Phi]; ring)

private lemma k5_mulVec_k5Phi (i : Fin 5) :
    (⊤ : SimpleGraph (Fin 5)).weightedLapMatrix (unitEdgeWeight ⊤) *ᵥ k5Phi i =
      k5Lam i • k5Phi i := by
  rw [weightedLapMatrix_top_fin5]; ext v; fin_cases i <;> fin_cases v <;>
    simp [mulVec, dotProduct, Fin.sum_univ_five, k5Lam, k5Phi] <;> ring

/-- `(k5Lam, k5Phi)` is a Laplacian eigenbasis of `(⊤ : SimpleGraph (Fin 5))`. -/
theorem isLaplacianEigenbasis_k5 :
    IsLaplacianEigenbasis (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5Phi :=
  ⟨⟨by simp, dotProduct_k5Phi, k5_mulVec_k5Phi, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [k5Lam] at hij ⊢⟩,
    fun _ ↦ ⟨rfl, by ext v; simp [k5Phi]⟩⟩

private lemma isLaplacianEigenbasis_k5_perm (σ : Equiv.Perm (Fin 5)) (h0 : σ 0 = 0) :
    IsLaplacianEigenbasis (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤)
      k5Lam (fun i ↦ k5Phi (σ i)) := by
  have hlam : ∀ i : Fin 5, k5Lam (σ i) = k5Lam i := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; rw [h0]
    · have hσ : σ i ≠ 0 := fun hc ↦ hi (σ.injective (hc.trans h0.symm))
      fin_cases i <;> simp at hi <;>
        (revert hσ; generalize σ _ = j; intro hσ; fin_cases j <;> simp [k5Lam] at hσ ⊢)
  refine ⟨⟨by simp, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    fun _ ↦ ⟨rfl, by ext v; simp [h0, k5Phi]⟩⟩
  · simp [dotProduct_k5Phi, σ.injective.eq_iff]
  · rw [k5_mulVec_k5Phi (σ i), hlam i]
  · fin_cases i <;> fin_cases j <;> simp [k5Lam] at hij ⊢

/-- `(k5Lam, k5PhiLast3)` is a Laplacian eigenbasis of $K_5$. -/
theorem isLaplacianEigenbasis_k5_last3 :
    IsLaplacianEigenbasis (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5PhiLast3 := by
  have heq : k5PhiLast3 = fun i ↦ k5Phi (Equiv.swap (3 : Fin 5) 4 i) := by
    ext i v; fin_cases i <;> rfl
  rw [heq]; exact isLaplacianEigenbasis_k5_perm (Equiv.swap 3 4) (by decide)

/-- `(k5Lam, k5PhiLast1)` is a Laplacian eigenbasis of $K_5$. -/
theorem isLaplacianEigenbasis_k5_last1 :
    IsLaplacianEigenbasis (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5PhiLast1 := by
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := ![0, 2, 3, 4, 1], invFun := ![0, 4, 1, 2, 3],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  have heq : k5PhiLast1 = fun i ↦ k5Phi (σ i) := by ext i v; fin_cases i <;> rfl
  rw [heq]; exact isLaplacianEigenbasis_k5_perm σ rfl

private lemma k5_fixedMatrix_eq {phi : Fin 5 → Fin 5 → ℝ}
    (hB : IsLaplacianEigenbasis (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam phi)
    {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    isospectralFixedMatrix k5Lam phi k (by omega) hk5 =
      (5 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) - Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [isospectralFixedMatrix_eq_of_lam_const hB hk2 hk5 (fun i hi1 _ ↦ by
    fin_cases i <;> simp [k5Lam] at hi1 ⊢)]
  ext s t; simp [k5Lam, Matrix.one_apply]; split_ifs <;> norm_num

private lemma k5_three_offDiag_entries (a b c : ℝ) :
    let L := isospectralPencilEval k5Lam k5Phi 3 (by decide) (by decide) !![a, c; c, b]
    L 0 1 = -1 + (5 * a + b + 2 * Real.sqrt 5 * c) / 20 ∧
    L 2 3 = -1 + (5 * a + b - 2 * Real.sqrt 5 * c) / 20 ∧
    (∀ s ∈ ({0, 1} : Finset (Fin 5)), ∀ t ∈ ({2, 3} : Finset (Fin 5)),
      L s t = -1 + (-5 * a + b) / 20) ∧
    (∀ s ∈ ({0, 1} : Finset (Fin 5)), L s 4 = -1 + (-b - Real.sqrt 5 * c) / 5) ∧
    (∀ s ∈ ({2, 3} : Finset (Fin 5)), L s 4 = -1 + (-b + Real.sqrt 5 * c) / 5) := by
  have hF := k5_fixedMatrix_eq isLaplacianEigenbasis_k5 (k := 3) (by decide) (by decide)
  have hentry : ∀ s t : Fin 5, s ≠ t →
      isospectralPencilEval k5Lam k5Phi 3 (by decide) (by decide) !![a, c; c, b] s t =
        -1 + (fun j : Fin 2 ↦ k5Phi ⟨3 + j.1, by omega⟩ s) ⬝ᵥ
          (!![a, c; c, b] *ᵥ fun j : Fin 2 ↦ k5Phi ⟨3 + j.1, by omega⟩ t) := fun s t hne ↦ by
    rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
    simp [Matrix.one_apply_ne hne]
  refine ⟨?_, ?_, fun s hs t ht ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hentry 0 1 (by decide)]; simp [dotProduct, mulVec, Fin.sum_univ_two, k5Phi, inv_sqrt5]
    ring_nf; simp only [sq_sqrt5]; ring
  · rw [hentry 2 3 (by decide)]; simp [dotProduct, mulVec, Fin.sum_univ_two, k5Phi, inv_sqrt5]
    ring_nf; simp only [sq_sqrt5]; ring
  · fin_cases s <;> simp at hs <;> fin_cases t <;> simp at ht <;>
      (rw [hentry _ _ (by decide)]; simp [dotProduct, mulVec, Fin.sum_univ_two, k5Phi, inv_sqrt5];
        ring_nf; simp only [sq_sqrt5]; ring)
  · fin_cases s <;> simp at hs <;>
      (rw [hentry _ 4 (by decide)]; simp [dotProduct, mulVec, Fin.sum_univ_two, k5Phi, inv_sqrt5];
        ring_nf; simp only [sq_sqrt5]; ring)
  · fin_cases s <;> simp at hs <;>
      (rw [hentry _ 4 (by decide)]; simp [dotProduct, mulVec, Fin.sum_univ_two, k5Phi, inv_sqrt5];
        ring_nf; simp only [sq_sqrt5]; ring)

/-- **Five-inequality characterization of the square pyramid $P_{K_5}(3)$**. -/
theorem mem_sparsifierPolyhedron_k5_three_iff (Y : SymmFrobenius (Fin 2)) :
    Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5Phi 3 (by decide) (by decide) ↔
      let a := Y.toMatrix 0 0; let b := Y.toMatrix 1 1; let c := Y.toMatrix 0 1
      5 * a + b + 2 * Real.sqrt 5 * c ≤ 20 ∧ 5 * a + b - 2 * Real.sqrt 5 * c ≤ 20 ∧
      -5 * a + b ≤ 20 ∧ -b - Real.sqrt 5 * c ≤ 5 ∧ -b + Real.sqrt 5 * c ≤ 5 := by
  let a := Y.toMatrix 0 0; let b := Y.toMatrix 1 1; let c := Y.toMatrix 0 1
  obtain ⟨e01, e23, ecross, e04, e24⟩ := k5_three_offDiag_entries a b c
  rw [mem_sparsifierPolyhedron_iff]
  have hY : Y.toMatrix = !![a, c; c, b] := symmFrobenius_fin2_toMatrix Y
  have hsym : (isospectralPencilEval k5Lam k5Phi 3 (by decide) (by decide) Y.toMatrix).IsSymm :=
    isSymm_isospectralPencilEval (isSymm_toMatrix Y)
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := h 0 1 (by decide); rw [hY, e01] at this; linarith
    · have := h 2 3 (by decide); rw [hY, e23] at this; linarith
    · have := h 0 2 (by decide); rw [hY, ecross 0 (by decide) 2 (by decide)] at this; linarith
    · have := h 0 4 (by decide); rw [hY, e04 0 (by decide)] at this; linarith
    · have := h 2 4 (by decide); rw [hY, e24 2 (by decide)] at this; linarith
  · rintro ⟨h1, h2, h3, h4, h5⟩ s t hadj
    suffices hlt_ord : ∀ u v : Fin 5, u < v →
        isospectralPencilEval k5Lam k5Phi 3 (by decide) (by decide) Y.toMatrix u v ≤ 0 by
      rcases lt_or_gt_of_ne hadj.ne with huv | hvu
      · exact hlt_ord s t huv
      · rw [← hsym.apply s t]; exact hlt_ord t s hvu
    intro u v; rw [hY]
    refine fin5_cases (fun u ↦ u < v → isospectralPencilEval k5Lam k5Phi 3
      (by decide) (by decide) !![a, c; c, b] u v ≤ 0) ?_ ?_ ?_ ?_ ?_ u <;>
      refine fin5_cases (fun v ↦ _ < v → isospectralPencilEval k5Lam k5Phi 3
        (by decide) (by decide) !![a, c; c, b] _ v ≤ 0) ?_ ?_ ?_ ?_ ?_ v <;>
      intro huv <;> simp at huv
    · rw [e01]; linarith
    · rw [ecross 0 (by decide) 2 (by decide)]; linarith
    · rw [ecross 0 (by decide) 3 (by decide)]; linarith
    · rw [e04 0 (by decide)]; linarith
    · rw [ecross 1 (by decide) 2 (by decide)]; linarith
    · rw [ecross 1 (by decide) 3 (by decide)]; linarith
    · rw [e04 1 (by decide)]; linarith
    · rw [e23]; linarith
    · rw [e24 2 (by decide)]; linarith
    · rw [e24 3 (by decide)]; linarith

/-- **Strict inactivity of the vertex-`4` hyperplanes on $P_{K_5}(3) \cap S_{K_5}(3)$**: every
feasible `Y` satisfies `-b - √5 * c < 5` and `-b + √5 * c < 5` strictly. -/
theorem k5_three_strict_vertex_four_ineq {Y : SymmFrobenius (Fin 2)}
    (hY : Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5Phi 3 (by decide) (by decide) ∩
      sparsifierSpectrahedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5Phi 3 (by decide) (by decide)) :
    -Y.toMatrix 1 1 - Real.sqrt 5 * Y.toMatrix 0 1 < 5 ∧
      -Y.toMatrix 1 1 + Real.sqrt 5 * Y.toMatrix 0 1 < 5 := by
  obtain ⟨hpoly, hspec⟩ := hY
  rw [sparsifierSpectrahedron_top, SetLike.mem_coe, ProperCone.mem_psdCone_iff] at hspec
  have hpsd := hspec; rw [symmFrobenius_fin2_toMatrix Y, posSemidef_two_by_two_iff] at hpsd
  obtain ⟨ha, hb, hc⟩ := hpsd
  obtain ⟨h1, h2, _, _, _⟩ := (mem_sparsifierPolyhedron_k5_three_iff Y).mp hpoly
  set a := Y.toMatrix 0 0; set b := Y.toMatrix 1 1; set c := Y.toMatrix 0 1
  have haux : ∀ d : ℝ, d ^ 2 ≤ a * b → 5 * a + b + 2 * Real.sqrt 5 * d ≤ 20 →
      -b + Real.sqrt 5 * d < 5 := by
    intro d hd hlin; by_contra! hge
    have h1' : (b + 5) ^ 2 ≤ (Real.sqrt 5 * d) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2' : (Real.sqrt 5 * d) ^ 2 = 5 * d ^ 2 := by ring_nf; rw [sq_sqrt5]; ring
    nlinarith [sq_nonneg b]
  exact ⟨by linarith [haux (-c) (by simpa using hc) (by linarith)], haux c hc h1⟩

/-- No $3$-isospectral subgraph of $K_5$ with respect to `k5Phi` deletes any edge incident to
vertex `4`. -/
theorem k5_three_adj_four_of_isKIsospectralSubgraph {H : SimpleGraph (Fin 5)}
    {w' : Fin 5 → Fin 5 → ℝ}
    (hIso : IsKIsospectralSubgraph (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤)
      k5Lam k5Phi 3 H w') {s : Fin 5} (hs : s ≠ 4) : H.Adj s 4 := by
  set Y := isospectralSymmRecover k5Lam k5Phi 3 (by decide) (by decide) (H.weightedLapMatrix w')
  have hY := hIso.isospectralSymmRecover_mem_inter isLaplacianEigenbasis_k5 (by decide) (by decide)
  obtain ⟨hlt1, hlt2⟩ := k5_three_strict_vertex_four_ineq hY
  obtain ⟨_, _, _, e04, e24⟩ := k5_three_offDiag_entries (Y.toMatrix 0 0) (Y.toMatrix 1 1)
    (Y.toMatrix 0 1)
  by_contra hna
  revert hs hna
  refine fin5_cases (fun s ↦ s ≠ 4 → ¬H.Adj s 4 → False)
    ?_ ?_ ?_ ?_ (fun hs _ ↦ hs rfl) s <;> intro _ hna <;>
    (have h0 := (hIso.not_adj_iff_isospectralPencilEval_eq_zero isLaplacianEigenbasis_k5
      (by decide) (by decide) (by decide)).mp hna;
      change isospectralPencilEval k5Lam k5Phi 3 (by decide) (by decide) Y.toMatrix _ 4 = 0 at h0;
      rw [symmFrobenius_fin2_toMatrix Y] at h0)
  · rw [e04 0 (by decide)] at h0; linarith
  · rw [e04 1 (by decide)] at h0; linarith
  · rw [e24 2 (by decide)] at h0; linarith
  · rw [e24 3 (by decide)] at h0; linarith

/-- At `(a, b, c) = (0, 20, 0)`, `starGraph 4` with edge weight `5` is a spanning-tree
$3$-sparsifier (and $4$-sparsifier) of $K_5$ with respect to `k5Phi`. -/
theorem k5_three_star_isKSparsifier :
    (starGraph (4 : Fin 5)).IsTree ∧
    IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5Phi 3
      (starGraph 4) ((5 : ℝ) • unitEdgeWeight (starGraph 4)) ∧
    IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5Phi 4
      (starGraph 4) ((5 : ℝ) • unitEdgeWeight (starGraph 4)) := by
  let w' : Fin 5 → Fin 5 → ℝ := (5 : ℝ) • unitEdgeWeight (starGraph 4)
  have hw' : IsPosEdgeWeight (starGraph 4) w' :=
    (isPosEdgeWeight_unitEdgeWeight (starGraph 4)).smul (by norm_num)
  have hL : (starGraph (4 : Fin 5)).weightedLapMatrix w' =
      isospectralPencilEval k5Lam k5Phi 4 (by decide) (by decide) !![(20 : ℝ)] := by
    have hF := k5_fixedMatrix_eq isLaplacianEigenbasis_k5 (k := 4) (by decide) (by decide)
    ext s t; rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
    fin_cases s <;> fin_cases t <;>
      (simp [w', weightedLapMatrix_apply_same, weightedLapMatrix_apply_of_ne, Fin.sum_univ_five,
        starGraph_adj, dotProduct, mulVec, k5Phi, inv_sqrt5];
        ring_nf; simp only [sq_sqrt5]; ring)
  have hIso4 : IsKIsospectralSubgraph (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤)
      k5Lam k5Phi 4 (starGraph 4) w' := by
    rw [← weightedLapMatrix_mem_isospectralLaplacianSet_iff hw',
      isospectralLaplacianSet_eq_pencilSet isLaplacianEigenbasis_k5 (by decide) (by decide)]
    refine ⟨!![(20 : ℝ)], (posSemidef_one_by_one_iff 20).mpr (by norm_num), hL,
      fun s t hadj ↦ ?_, fun _ _ hne hna ↦ False.elim (hna (by simp [hne]))⟩
    by_cases hst : (starGraph (4 : Fin 5)).Adj s t
    · rw [weightedLapMatrix_apply_of_adj _ _ hst]; linarith [hw'.pos hst]
    · rw [weightedLapMatrix_apply_of_ne _ _ hadj.ne]; simp only [hst, ↓reduceIte, le_refl]
  have hlt : starGraph (4 : Fin 5) < ⊤ :=
    lt_of_le_of_ne le_top fun htop ↦ by
      have hadj : (starGraph (4 : Fin 5)).Adj 0 1 :=
        htop.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 1)
      simp [starGraph_adj] at hadj
  have hSp4 : IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5Phi 4
      (starGraph 4) w' := ⟨hlt, hIso4⟩
  exact ⟨isTree_starGraph 4, hSp4.anti_k (by decide), hSp4⟩

/-- **Ordering 1 (`k = 4`, last eigenvector `k5Phi 4`)**: $P_{K_5}(4)$ is `-5 ≤ a ≤ 20` and
$P_{K_5}(4) \cap S_{K_5}(4)$ is `0 ≤ a ≤ 20`. -/
theorem mem_inter_k5_four_last4_iff (Y : SymmFrobenius (Fin 1)) :
    (Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5Phi 4 (by decide) (by decide) ↔
      -5 ≤ Y.toMatrix 0 0 ∧ Y.toMatrix 0 0 ≤ 20) ∧
    (Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5Phi 4 (by decide) (by decide) ∩
      sparsifierSpectrahedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5Phi 4 (by decide) (by decide) ↔
      Y.toMatrix 0 0 ∈ Set.Icc 0 20) := by
  have hF := k5_fixedMatrix_eq isLaplacianEigenbasis_k5 (k := 4) (by decide) (by decide)
  have hpoly : Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5Phi 4
      (by decide) (by decide) ↔ -5 ≤ Y.toMatrix 0 0 ∧ Y.toMatrix 0 0 ≤ 20 := by
    rw [mem_sparsifierPolyhedron_iff]; constructor
    · intro h; have h01 := h 0 1 (by decide); have h04 := h 0 4 (by decide)
      rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply] at h01 h04
      simp [dotProduct, mulVec, k5Phi, inv_sqrt5] at h01 h04
      ring_nf at h01 h04; simp only [sq_sqrt5] at h01 h04
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hu⟩ s t hadj
      rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
      fin_cases s <;> fin_cases t <;> simp at hadj <;>
        (simp [dotProduct, mulVec, k5Phi, inv_sqrt5]; ring_nf; simp only [sq_sqrt5]; linarith)
  refine ⟨hpoly, ?_⟩
  rw [Set.mem_inter_iff, hpoly, sparsifierSpectrahedron_top, SetLike.mem_coe,
    ProperCone.mem_psdCone_iff, Set.mem_Icc]
  have hpsd : Y.toMatrix.PosSemidef ↔ 0 ≤ Y.toMatrix 0 0 := by
    conv_lhs => rw [symmFrobenius_fin1_toMatrix Y]
    exact posSemidef_one_by_one_iff (Y.toMatrix 0 0)
  rw [hpsd]; exact ⟨fun ⟨⟨_, hu⟩, h0⟩ ↦ ⟨h0, hu⟩, fun ⟨h0, hu⟩ ↦ ⟨⟨by linarith, hu⟩, h0⟩⟩

/-- **Unique $4$-sparsifier under Ordering 1**: `(starGraph 4, 5 • unitEdgeWeight (starGraph 4))`
is the unique $4$-sparsifier of $K_5$ with respect to `k5Phi`. -/
theorem k5_four_last4_unique_isKSparsifier {H : SimpleGraph (Fin 5)} {w' : Fin 5 → Fin 5 → ℝ} :
    IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5Phi 4 H w' ↔
      H = starGraph 4 ∧ w' = (5 : ℝ) • unitEdgeWeight (starGraph 4) := by
  constructor
  · intro hSp
    set Y := isospectralSymmRecover k5Lam k5Phi 4 (by decide) (by decide) (H.weightedLapMatrix w')
    have hY := hSp.isKIsospectralSubgraph.isospectralSymmRecover_mem_inter isLaplacianEigenbasis_k5
      (by decide) (by decide)
    obtain ⟨ha0, _⟩ := (mem_inter_k5_four_last4_iff Y).2.mp hY
    obtain ⟨u, v, huvG, huvH⟩ := hSp.exists_adj_not_adj
    have h0 := (hSp.isKIsospectralSubgraph.not_adj_iff_isospectralPencilEval_eq_zero
      isLaplacianEigenbasis_k5 (by decide) (by decide) huvG).mp huvH
    have hF := k5_fixedMatrix_eq isLaplacianEigenbasis_k5 (k := 4) (by decide) (by decide)
    have ha_eq : Y.toMatrix 0 0 = 20 := by
      change isospectralPencilEval k5Lam k5Phi 4 (by decide) (by decide) Y.toMatrix u v = 0 at h0
      rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply] at h0
      fin_cases u <;> fin_cases v <;> simp at huvG <;>
        (simp [dotProduct, mulVec, k5Phi, inv_sqrt5] at h0;
          ring_nf at h0; simp only [sq_sqrt5] at h0; linarith)
    have hY20 : Y.toMatrix = !![(20 : ℝ)] := by rw [symmFrobenius_fin1_toMatrix Y, ha_eq]
    have hLap_eq : H.weightedLapMatrix w' =
        (starGraph (4 : Fin 5)).weightedLapMatrix ((5 : ℝ) • unitEdgeWeight (starGraph 4)) := by
      rw [hSp.isKIsospectralSubgraph.weightedLapMatrix_eq_isospectralPencilEval
        isLaplacianEigenbasis_k5 (by decide) (by decide), hY20]
      ext s t; rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
      fin_cases s <;> fin_cases t <;>
        (simp [weightedLapMatrix_apply_same, weightedLapMatrix_apply_of_ne, Fin.sum_univ_five,
          starGraph_adj, dotProduct, mulVec, k5Phi, inv_sqrt5];
          ring_nf; simp only [sq_sqrt5]; ring)
    exact eq_and_eq_of_weightedLapMatrix_eq hSp.isKIsospectralSubgraph.isPosEdgeWeight
      ((isPosEdgeWeight_unitEdgeWeight (starGraph 4)).smul (by norm_num)) hLap_eq
  · rintro ⟨rfl, rfl⟩; exact k5_three_star_isKSparsifier.2.2

/-- **Ordering 2 (`k = 4`, last eigenvector `k5Phi 3`)**: $P_{K_5}(4)$ is `-4 ≤ a ≤ 4` and
$P_{K_5}(4) \cap S_{K_5}(4)$ is `0 ≤ a ≤ 4`. -/
theorem mem_inter_k5_four_last3_iff (Y : SymmFrobenius (Fin 1)) :
    (Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5PhiLast3 4 (by decide) (by decide) ↔
      -4 ≤ Y.toMatrix 0 0 ∧ Y.toMatrix 0 0 ≤ 4) ∧
    (Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5PhiLast3 4 (by decide) (by decide) ∩
      sparsifierSpectrahedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5PhiLast3 4 (by decide) (by decide) ↔
      Y.toMatrix 0 0 ∈ Set.Icc 0 4) := by
  have hF := k5_fixedMatrix_eq isLaplacianEigenbasis_k5_last3 (k := 4) (by decide) (by decide)
  have hpoly : Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5PhiLast3 4
      (by decide) (by decide) ↔ -4 ≤ Y.toMatrix 0 0 ∧ Y.toMatrix 0 0 ≤ 4 := by
    rw [mem_sparsifierPolyhedron_iff]; constructor
    · intro h; have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide)
      rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply] at h01 h02
      simp [dotProduct, mulVec, k5PhiLast3, k5Phi] at h01 h02
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hu⟩ s t hadj
      rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
      fin_cases s <;> fin_cases t <;> simp at hadj <;>
        simp [dotProduct, mulVec, k5PhiLast3, k5Phi] <;> linarith
  refine ⟨hpoly, ?_⟩
  rw [Set.mem_inter_iff, hpoly, sparsifierSpectrahedron_top, SetLike.mem_coe,
    ProperCone.mem_psdCone_iff, Set.mem_Icc]
  have hpsd : Y.toMatrix.PosSemidef ↔ 0 ≤ Y.toMatrix 0 0 := by
    conv_lhs => rw [symmFrobenius_fin1_toMatrix Y]
    exact posSemidef_one_by_one_iff (Y.toMatrix 0 0)
  rw [hpsd]; exact ⟨fun ⟨⟨_, hu⟩, h0⟩ ↦ ⟨h0, hu⟩, fun ⟨h0, hu⟩ ↦ ⟨⟨by linarith, hu⟩, h0⟩⟩

/-- Weighted Laplacian of the unique $4$-sparsifier of $K_5$ under `k5PhiLast3` (`a = 4`). -/
noncomputable def k5FourLast3Laplacian : Matrix (Fin 5) (Fin 5) ℝ :=
  isospectralPencilEval k5Lam k5PhiLast3 4 (by decide) (by decide) !![(4 : ℝ)]

/-- **Unique $4$-sparsifier and absence of spanning-tree $4$-sparsifiers under Ordering 2**:
`K_5` admits a unique $4$-sparsifier (at `a = 4`, missing only `(0, 1)` and `(2, 3)`), and no
spanning-tree $4$-sparsifier. -/
theorem k5_four_last3_no_tree_isKSparsifier :
    IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5PhiLast3 4
      (graphOfLaplacian k5FourLast3Laplacian) (weightOfLaplacian k5FourLast3Laplacian) ∧
    (∀ H w', IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5PhiLast3 4 H w' →
      H = graphOfLaplacian k5FourLast3Laplacian ∧ w' = weightOfLaplacian k5FourLast3Laplacian) ∧
    ¬∃ H w', H.IsTree ∧
      IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5PhiLast3 4 H w' := by
  have hF := k5_fixedMatrix_eq isLaplacianEigenbasis_k5_last3 (k := 4) (by decide) (by decide)
  have hEval : k5FourLast3Laplacian =
      !![5, 0, -2, -2, -1; 0, 5, -2, -2, -1; -2, -2, 5, 0, -1;
         -2, -2, 0, 5, -1; -1, -1, -1, -1, 4] := by
    ext s t; simp only [k5FourLast3Laplacian, isospectralPencilEval_apply, hF,
      highEigenMatrix_mul_mul_transpose_apply, dotProduct, mulVec]
    fin_cases s <;> fin_cases t <;> simp [k5PhiLast3, k5Phi] <;> norm_num
  have hL4_mem : k5FourLast3Laplacian ∈ isospectralLaplacianSet (⊤ : SimpleGraph (Fin 5))
      (unitEdgeWeight ⊤) k5Lam k5PhiLast3 4 := by
    rw [isospectralLaplacianSet_eq_pencilSet isLaplacianEigenbasis_k5_last3 (by decide) (by decide)]
    refine ⟨!![(4 : ℝ)], (posSemidef_one_by_one_iff 4).mpr (by norm_num), rfl,
      fun s t hadj ↦ ?_, fun _ _ hne hna ↦ False.elim (hna (by simp [hne]))⟩
    rw [hEval]; fin_cases s <;> fin_cases t <;> simp at hadj <;> norm_num
  obtain ⟨H4, w4, hIso4, hEq4⟩ := hL4_mem
  have hGH : graphOfLaplacian k5FourLast3Laplacian = H4 := by
    rw [hEq4, hIso4.isPosEdgeWeight.graphOfLaplacian_weightedLapMatrix]
  have hWH : weightOfLaplacian k5FourLast3Laplacian = w4 := by
    rw [hEq4, hIso4.isPosEdgeWeight.weightOfLaplacian_weightedLapMatrix]
  have h01_zero : k5FourLast3Laplacian 0 1 = 0 := by rw [hEval]; rfl
  have hSp4 : IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5PhiLast3 4
      (graphOfLaplacian k5FourLast3Laplacian) (weightOfLaplacian k5FourLast3Laplacian) := by
    rw [hGH, hWH]; refine ⟨lt_of_le_of_ne le_top fun htop ↦ ?_, hIso4⟩
    have hadj : H4.Adj 0 1 := htop.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 1)
    rw [hEq4, weightedLapMatrix_apply_of_adj _ _ hadj] at h01_zero
    linarith [hIso4.isPosEdgeWeight.pos hadj]
  have huniq : ∀ H w', IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤)
      k5Lam k5PhiLast3 4 H w' → H = graphOfLaplacian k5FourLast3Laplacian ∧
        w' = weightOfLaplacian k5FourLast3Laplacian := by
    intro H w' hSp
    set Y := isospectralSymmRecover k5Lam k5PhiLast3 4 (by decide) (by decide)
      (H.weightedLapMatrix w')
    have hY := hSp.isKIsospectralSubgraph.isospectralSymmRecover_mem_inter
      isLaplacianEigenbasis_k5_last3 (by decide) (by decide)
    obtain ⟨ha0, _⟩ := (mem_inter_k5_four_last3_iff Y).2.mp hY
    obtain ⟨u, v, huvG, huvH⟩ := hSp.exists_adj_not_adj
    have h0 := (hSp.isKIsospectralSubgraph.not_adj_iff_isospectralPencilEval_eq_zero
      isLaplacianEigenbasis_k5_last3 (by decide) (by decide) huvG).mp huvH
    have ha4 : Y.toMatrix 0 0 = 4 := by
      change isospectralPencilEval k5Lam k5PhiLast3 4 (by decide) (by decide) Y.toMatrix u v = 0
        at h0
      rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply] at h0
      fin_cases u <;> fin_cases v <;> simp at huvG <;>
        simp [dotProduct, mulVec, k5PhiLast3, k5Phi] at h0 <;> linarith
    have hY4 : Y.toMatrix = !![(4 : ℝ)] := by rw [symmFrobenius_fin1_toMatrix Y, ha4]
    have hLap : H.weightedLapMatrix w' = H4.weightedLapMatrix w4 := by
      rw [hSp.isKIsospectralSubgraph.weightedLapMatrix_eq_isospectralPencilEval
        isLaplacianEigenbasis_k5_last3 (by decide) (by decide), hY4, ← k5FourLast3Laplacian, hEq4]
    obtain ⟨rfl, rfl⟩ := eq_and_eq_of_weightedLapMatrix_eq
      hSp.isKIsospectralSubgraph.isPosEdgeWeight hIso4.isPosEdgeWeight hLap
    exact ⟨hGH.symm, hWH.symm⟩
  refine ⟨hSp4, huniq, ?_⟩
  rintro ⟨H, w', hTree, hSp⟩
  obtain ⟨rfl, _⟩ := huniq H w' hSp
  have hadj02 : (graphOfLaplacian k5FourLast3Laplacian).Adj 0 2 := by
    simp [graphOfLaplacian_adj_iff, hEval]
  have hadj24 : (graphOfLaplacian k5FourLast3Laplacian).Adj 2 4 := by
    simp [graphOfLaplacian_adj_iff, hEval]
  have hadj40 : (graphOfLaplacian k5FourLast3Laplacian).Adj 4 0 := by
    simp [graphOfLaplacian_adj_iff, hEval]
  let c : (graphOfLaplacian k5FourLast3Laplacian).Walk 0 0 :=
    Walk.cons hadj02 (Walk.cons hadj24 (Walk.cons hadj40 .nil))
  have hc : c.IsCycle := by rw [Walk.isCycle_def, Walk.isTrail_def]; simp [c]
  exact hTree.isAcyclic c hc

private lemma k5_four_last1_offDiag (Y : SymmFrobenius (Fin 1)) {s t : Fin 5} (hne : s ≠ t) :
    isospectralPencilEval k5Lam k5PhiLast1 4 (by decide) (by decide) Y.toMatrix s t =
      if (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) then -1 - Y.toMatrix 0 0 / 2 else -1 := by
  have hF := k5_fixedMatrix_eq isLaplacianEigenbasis_k5_last1 (k := 4) (by decide) (by decide)
  rw [isospectralPencilEval_apply, hF, highEigenMatrix_mul_mul_transpose_apply]
  by_cases h01 : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)
  · rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [dotProduct, mulVec, k5PhiLast1, k5Phi, inv_sqrt2]; ring_nf; rw [sq_sqrt2]; ring)
  · simp only [h01, ↓reduceIte]
    fin_cases s <;> fin_cases t <;> simp at hne h01 <;>
      simp [dotProduct, mulVec, k5PhiLast1, k5Phi]

/-- **Ordering 3 (`k = 4`, last eigenvector `k5Phi 1`)**: $P_{K_5}(4)$ is `-2 ≤ a` and
$P_{K_5}(4) \cap S_{K_5}(4)$ is `0 ≤ a`. -/
theorem mem_inter_k5_four_last1_iff (Y : SymmFrobenius (Fin 1)) :
    (Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5PhiLast1 4 (by decide) (by decide) ↔
      -2 ≤ Y.toMatrix 0 0) ∧
    (Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5PhiLast1 4 (by decide) (by decide) ∩
      sparsifierSpectrahedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5PhiLast1 4 (by decide) (by decide) ↔
      Y.toMatrix 0 0 ∈ Set.Ici 0) := by
  have hpoly : Y ∈ sparsifierPolyhedron (⊤ : SimpleGraph (Fin 5)) k5Lam k5PhiLast1 4
      (by decide) (by decide) ↔ -2 ≤ Y.toMatrix 0 0 := by
    rw [mem_sparsifierPolyhedron_iff]; constructor
    · intro h; have h01 := h 0 1 (by decide)
      rw [k5_four_last1_offDiag Y (by decide)] at h01
      simp only [and_self, true_or, ↓reduceIte] at h01; linarith
    · intro hl s t hadj
      rw [k5_four_last1_offDiag Y hadj.ne]; split_ifs <;> linarith
  refine ⟨hpoly, ?_⟩
  rw [Set.mem_inter_iff, hpoly, sparsifierSpectrahedron_top, SetLike.mem_coe,
    ProperCone.mem_psdCone_iff, Set.mem_Ici]
  have hpsd : Y.toMatrix.PosSemidef ↔ 0 ≤ Y.toMatrix 0 0 := by
    conv_lhs => rw [symmFrobenius_fin1_toMatrix Y]
    exact posSemidef_one_by_one_iff (Y.toMatrix 0 0)
  rw [hpsd]; exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨by linarith, h0⟩⟩

/-- **Non-existence of $4$-sparsifiers of $K_5$ under Ordering 3 (`k5PhiLast1`)**. -/
theorem k5_four_last1_not_isKSparsifier (H : SimpleGraph (Fin 5)) (w' : Fin 5 → Fin 5 → ℝ) :
    ¬IsKSparsifier (⊤ : SimpleGraph (Fin 5)) (unitEdgeWeight ⊤) k5Lam k5PhiLast1 4 H w' := by
  intro hSp
  set Y := isospectralSymmRecover k5Lam k5PhiLast1 4 (by decide) (by decide)
    (H.weightedLapMatrix w')
  have hY := hSp.isKIsospectralSubgraph.isospectralSymmRecover_mem_inter
    isLaplacianEigenbasis_k5_last1 (by decide) (by decide)
  have ha0 : 0 ≤ Y.toMatrix 0 0 := (mem_inter_k5_four_last1_iff Y).2.mp hY
  obtain ⟨u, v, huvG, huvH⟩ := hSp.exists_adj_not_adj
  have h0 := (hSp.isKIsospectralSubgraph.not_adj_iff_isospectralPencilEval_eq_zero
    isLaplacianEigenbasis_k5_last1 (by decide) (by decide) huvG).mp huvH
  change isospectralPencilEval k5Lam k5PhiLast1 4 (by decide) (by decide) Y.toMatrix u v = 0 at h0
  rw [k5_four_last1_offDiag Y huvG.ne] at h0; split_ifs at h0 <;> linarith

end K5Example

end Papers.arxiv_2306_06204
