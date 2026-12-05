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

public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import Papers.arxiv_2306_06204.SpectralPencil

/-!
# Spectral Structure Theorem and Polyhedral-Spectrahedral Geometry of $k$-Sparsifiers

This module formalizes the spectral matrix-pencil characterization and convex conic geometry of the
set $\mathrm{Sp}_G(k)$ of weighted Laplacians of $k$-isospectral subgraphs of a graph $G$ in
`Papers.«arxiv-2306.06204»` under standard Lean axioms:

1. **Main structure theorem (`isospectralLaplacianSet_eq_pencilSet`)**:
   $\mathrm{Sp}_G(k) = \{L = F + \Phi_{>k} Y \Phi_{>k}^\top : Y \succeq 0,\; L_{st} \le 0
   \text{ on } E,\; L_{st} = 0 \text{ on non-edges}\}$.
2. **Polyhedron $P_G(k)$, spectrahedron $S_G(k)$, convexity, nestedness, and active faces**:
   `sparsifierPolyhedron`, `sparsifierPolyhedralRep`, `sparsifierMissingEdgeSubspace`,
   `sparsifierSpectrahedron`, `convex_isospectralLaplacianSet`,
   `isospectralLaplacianSet_subset_pred`,
   `IsKIsospectralSubgraph.not_adj_iff_forall_mem_face_eq_zero`, and
   `IsKSparsifier.face_ssubset_and_not_adj_iff`.
3. **Basis independence and constant-eigenvalue formula for $F$**:
   `isospectralFixedMatrix_eq_of_lam_lt`, `isospectralLaplacianSet_eq_of_lam_lt`,
   `isospectralFixedMatrix_eq_of_lam_const`, and
   `isospectralFixedMatrix_eq_smul_top_lapMatrix_of_lam_const`.

## Source correspondence

`main.tex`:
- `\label{thm:k sparsifier}`: `isospectralLaplacianSet_eq_pencilSet`,
  `IsLaplacianEigenbasis.posSemidef_and_connected_of_mem_isospectralLaplacianSet`.
- `\label{eq:polyhedron}`: `sparsifierPolyhedron`, `sparsifierPolyhedralRep`,
  `isConvexPolyhedron_sparsifierPolyhedron`.
- `\label{eq:spectrahedron}`: `sparsifierSpectrahedron`, `sparsifierMissingEdgeSubspace`,
  `sparsifierSpectrahedron_eq_psdCone_inter`, `isospectralLaplacianSet_eq_image_inter`.
- `\label{cor:nestedness}`: `convex_isospectralLaplacianSet`,
  `isospectralLaplacianSet_subset_pred`, `isospectralLaplacianSet_succ_subset`.
- `\label{cor:23}`: `IsKIsospectralSubgraph.existsUnique_isFace_sparsifierPolyhedron`,
  `IsKIsospectralSubgraph.not_adj_iff_forall_mem_face_eq_zero`,
  `IsKSparsifier.face_ssubset_and_not_adj_iff`.
- `\label{thm: Sp2 independent of basis}`: `isospectralFixedMatrix_eq_of_lam_lt`,
  `isospectralLaplacianSet_eq_of_lam_lt`.
- `\label{lem: F for one fixed eigenval}`: `isospectralFixedMatrix_eq_of_lam_const`,
  `isospectralFixedMatrix_eq_smul_top_lapMatrix_of_lam_const`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators InnerProductSpace Matrix

/-! ### Main Structure Theorem and Polyhedral-Spectrahedral Geometry of $\mathrm{Sp}_G(k)$ -/

section TransitionHelpers
variable {V : Type*} [Fintype V] {n : ℕ}

private lemma highEigenMatrix_mul_transition_eq {L₀ L₁ : Matrix V V ℝ}
    {lam lam' : Fin n → ℝ} {phi phi' : Fin n → V → ℝ}
    (h₀ : IsOrderedEigenbasis L₀ lam phi) (h₁ : IsOrderedEigenbasis L₁ lam' phi')
    {k : ℕ} (hkn : k ≤ n) (horth : ∀ i : Fin n, i.1 < k → ∀ r : Fin (n - k),
      phi i ⬝ᵥ phi' ⟨k + r.1, by omega⟩ = 0) :
    let B := (highEigenMatrix phi k)ᵀ * highEigenMatrix phi' k
    highEigenMatrix phi k * B = highEigenMatrix phi' k ∧ B * Bᵀ = 1 := by
  intro B
  have hmul : highEigenMatrix phi k * B = highEigenMatrix phi' k := by
    ext v r
    have hexp := congrFun (h₀.eq_sum_dotProduct_phi (phi' ⟨k + r.1, by omega⟩)) v
    rw [sum_fin_split hkn] at hexp
    have hlow : (∑ j : Fin k, ((phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ ⬝ᵥ
        phi' ⟨k + r.1, by omega⟩) • phi ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩)) v = 0 := by
      rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Pi.smul_apply, horth ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ j.2 r, zero_smul]
    rw [Pi.add_apply, hlow, zero_add, Finset.sum_apply] at hexp
    rw [Matrix.mul_apply]; conv_rhs => rw [highEigenMatrix_apply, hexp]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hBsr : B s r = phi ⟨k + s.1, by omega⟩ ⬝ᵥ phi' ⟨k + r.1, by omega⟩ := by
      simp [B, Matrix.mul_apply, dotProduct]
    rw [highEigenMatrix_apply, hBsr, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨hmul, mul_eq_one_comm.mp ?_⟩
  calc Bᵀ * B = (highEigenMatrix phi' k)ᵀ * (highEigenMatrix phi k * B) := by
        simp [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = 1 := by rw [hmul, h₁.transpose_highEigenMatrix_mul_self k]

private lemma dotProduct_phi_eq_zero_of_lam_lt {L₀ : Matrix V V ℝ}
    {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → V → ℝ}
    (h₁ : IsOrderedEigenbasis L₀ lam₁ phi₁) (h₂ : IsOrderedEigenbasis L₀ lam₂ phi₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hlt : lam₁ ⟨k - 1, by omega⟩ < lam₁ ⟨k, hkn⟩)
    {i j : Fin n} (hi : i.1 < k) (hj : k ≤ j.1) : phi₁ i ⬝ᵥ phi₂ j = 0 := by
  have hlam_eq : lam₁ = lam₂ := h₁.lam_eq h₂; subst hlam_eq
  have hle_i : lam₁ i ≤ lam₁ ⟨k - 1, by omega⟩ := h₁.monotone_lam (Fin.mk_le_mk.mpr (by omega))
  have hle_j : lam₁ ⟨k, hkn⟩ ≤ lam₁ j := h₂.monotone_lam (Fin.mk_le_mk.mpr hj)
  have h1 : phi₁ i ⬝ᵥ (L₀ *ᵥ phi₂ j) = lam₁ j * (phi₁ i ⬝ᵥ phi₂ j) := by
    rw [h₂.mulVec_phi j, dotProduct_smul, smul_eq_mul]
  have h2 : phi₁ i ⬝ᵥ (L₀ *ᵥ phi₂ j) = lam₁ i * (phi₁ i ⬝ᵥ phi₂ j) := by
    rw [dotProduct_mulVec_eq, h₁.isSymm.eq, h₁.mulVec_phi i, smul_dotProduct, smul_eq_mul]
  exact (mul_eq_zero.mp (show (lam₁ i - lam₁ j) * (phi₁ i ⬝ᵥ phi₂ j) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr (by linarith))

end TransitionHelpers

section RowSumAndStructureTheorem
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ}
  {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}

/-- For a Laplacian eigenbasis and `1 ≤ k`, $\Phi_{>k}^\top \mathbf{1} = 0$. -/
theorem IsLaplacianEigenbasis.transpose_highEigenMatrix_mulVec_one
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) :
    (highEigenMatrix phi k)ᵀ *ᵥ (1 : V → ℝ) = 0 := by
  ext r; simp only [mulVec, dotProduct, transpose_apply, highEigenMatrix_apply, Pi.one_apply,
    mul_one, Pi.zero_apply]
  exact hBasis.sum_phi_eq_zero_of_pos (i := ⟨k + r.1, by omega⟩) (by simp; omega)

/-- For a Laplacian eigenbasis and `1 ≤ k ≤ n`, `isospectralFixedMatrix` annihilates `1`. -/
theorem IsLaplacianEigenbasis.isospectralFixedMatrix_mulVec_one
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    isospectralFixedMatrix lam phi k hk1 hkn *ᵥ (1 : V → ℝ) = 0 := by
  have h0 : 0 < n := by omega
  have hone : (1 : V → ℝ) = Real.sqrt (n : ℝ) • phi ⟨0, h0⟩ := by
    ext v; rw [Pi.smul_apply, hBasis.phi_zero_apply h0 v, smul_eq_mul,
      mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr h0)), Pi.one_apply]
  rw [hone, mulVec_smul, hBasis.isOrderedEigenbasis.isospectralFixedMatrix_mulVec_phi_of_lt hk1 hkn
    (show (⟨0, h0⟩ : Fin n).1 < k by simp; omega), hBasis.lam_zero h0, zero_smul, smul_zero]

/-- For a Laplacian eigenbasis and `1 ≤ k ≤ n`, $L(Y)\mathbf{1} = 0$ for every matrix `Y`. -/
theorem IsLaplacianEigenbasis.isospectralPencilEval_mulVec_one
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) :
    isospectralPencilEval lam phi k hk1 hkn Y *ᵥ (1 : V → ℝ) = 0 := by
  rw [isospectralPencilEval_def, add_mulVec, hBasis.isospectralFixedMatrix_mulVec_one hk1 hkn,
    zero_add, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    hBasis.transpose_highEigenMatrix_mulVec_one hk1, mulVec_zero, mulVec_zero]

/-- Representation of `G.weightedLapMatrix w` itself in the $k$-isospectral matrix pencil. -/
theorem IsLaplacianEigenbasis.weightedLapMatrix_eq_isospectralPencilEval_diagonal
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    G.weightedLapMatrix w = isospectralPencilEval lam phi k hk1 hkn
      (Matrix.diagonal fun r : Fin (n - k) ↦ lam ⟨k + r.1, by omega⟩ - lam ⟨k - 1, by omega⟩) :=
  hBasis.isOrderedEigenbasis.eq_isospectralPencilEval_diagonal hk1 hkn

/-- Positive semidefiniteness of `isospectralPencilEval` for positively weighted graphs. -/
theorem IsLaplacianEigenbasis.posSemidef_isospectralPencilEval (hw : IsPosEdgeWeight G w)
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ} (hY : Y.PosSemidef) :
    (isospectralPencilEval lam phi k hk1 hkn Y).PosSemidef :=
  hBasis.isOrderedEigenbasis.posSemidef_isospectralPencilEval
    hw.posSemidef_weightedLapMatrix hk1 hkn hY

/-- **Spectral structure characterization of $k$-isospectral Laplacians**: for any graph `G` with
Laplacian eigenbasis `(lam, phi)` and `1 ≤ k ≤ n`, `isospectralLaplacianSet G w lam phi k` equals
the set of matrices $L = F + \Phi_{>k} Y \Phi_{>k}^\top$ with $Y \succeq 0$, $L_{st} \le 0$ on
edges of `G`, and $L_{st} = 0$ on distinct non-edges of `G`. -/
theorem isospectralLaplacianSet_eq_pencilSet
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    isospectralLaplacianSet G w lam phi k =
      {L | ∃ Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ, Y.PosSemidef ∧
        L = isospectralPencilEval lam phi k hk1 hkn Y ∧
        (∀ s t, G.Adj s t → L s t ≤ 0) ∧ (∀ s t, s ≠ t → ¬G.Adj s t → L s t = 0)} := by
  ext L; rw [mem_isospectralLaplacianSet_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨H, w', ⟨hHG, hw', lam', phi', hBasis', hAgree⟩, rfl⟩
    have hL_props := (exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff G
      (H.weightedLapMatrix w')).mp ⟨H, w', hHG, hw', rfl⟩
    have horth : ∀ i : Fin n, i.1 < k → ∀ r : Fin (n - k),
        phi i ⬝ᵥ phi' ⟨k + r.1, by omega⟩ = 0 := fun i hi r ↦ by
      rw [← (hAgree i hi).2]; exact hBasis'.dotProduct_phi_of_ne fun heq ↦ by
        have := Fin.ext_iff.mp heq; simp only at this; omega
    obtain ⟨hΨ, hBBT⟩ :=
      highEigenMatrix_mul_transition_eq hBasis.isOrderedEigenbasis hBasis' hkn horth
    let B := (highEigenMatrix phi k)ᵀ * highEigenMatrix phi' k
    let d : Fin (n - k) → ℝ := fun r ↦ lam' ⟨k + r.1, by omega⟩ - lam ⟨k - 1, by omega⟩
    let Y := B * Matrix.diagonal d * Bᵀ
    have hd_nn : ∀ r : Fin (n - k), 0 ≤ d r := fun r ↦ by
      have hk_eq := (hAgree ⟨k - 1, by omega⟩ (by simp; omega)).1
      linarith [hBasis'.monotone_lam (show ⟨k - 1, by omega⟩ ≤ (⟨k + r.1, by omega⟩ : Fin n) from
        Fin.mk_le_mk.mpr (by omega)), show d r = _ from rfl]
    have hdiagPSD : (Matrix.diagonal d).PosSemidef :=
      PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (isSymm_diagonal d))
        fun x ↦ by
          rw [star_trivial]; simp only [dotProduct, mulVec, diagonal_apply, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_nonneg fun r _ ↦ by
            rw [← mul_assoc, mul_comm (x r) (d r), mul_assoc]
            exact mul_nonneg (hd_nn r) (mul_self_nonneg (x r))
    refine ⟨Y, posSemidef_conj_transpose B hdiagPSD, ?_, hL_props.2.2.1, hL_props.2.2.2⟩
    rw [hBasis'.spectral_decomp, sum_fin_split hkn]
    have hlow_eq : (∑ j : Fin k, lam' ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ •
        vecMulVec (phi' ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩)
          (phi' ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩)) =
        lowEigenMatrix phi k hkn * lowEigenDiag lam k hkn * (lowEigenMatrix phi k hkn)ᵀ := by
      rw [lowEigenMatrix_mul_lowEigenDiag_mul_transpose]; exact Finset.sum_congr rfl fun j _ ↦ by
        obtain ⟨hl, hp⟩ := hAgree ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ j.2; rw [hl, hp]
    have hhigh_eq : (∑ r : Fin (n - k), lam' ⟨k + r.1, by omega⟩ •
        vecMulVec (phi' ⟨k + r.1, by omega⟩) (phi' ⟨k + r.1, by omega⟩)) =
        lam ⟨k - 1, by omega⟩ • (highEigenMatrix phi k * (highEigenMatrix phi k)ᵀ) +
          highEigenMatrix phi k * Y * (highEigenMatrix phi k)ᵀ := by
      rw [← highEigenMatrix_mul_diagonal_mul_transpose phi' k (fun r ↦ lam' ⟨k + r.1, by omega⟩)]
      have hsplit_diag : Matrix.diagonal (fun r : Fin (n - k) ↦ lam' ⟨k + r.1, by omega⟩) =
          lam ⟨k - 1, by omega⟩ • (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) +
            Matrix.diagonal d := by ext r s; by_cases hrs : r = s <;> simp [hrs, d]
      have hΨ_eq : highEigenMatrix phi k * B = highEigenMatrix phi' k := hΨ
      rw [hsplit_diag, ← hΨ_eq, transpose_mul, Matrix.mul_add, Matrix.add_mul]
      refine congrArg₂ (· + ·) ?_ (by simp only [Y, Matrix.mul_assoc])
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B Bᵀ, hBBT, Matrix.one_mul]
    rw [hlow_eq, hhigh_eq, ← add_assoc, ← isospectralFixedMatrix_def, ← isospectralPencilEval_def]
  · rintro ⟨Y, hY_psd, rfl, hneg, hzero⟩
    let L := isospectralPencilEval lam phi k hk1 hkn Y
    have hYSymm : Y.IsSymm := isHermitian_iff_isSymm.mp hY_psd.isHermitian
    obtain ⟨H, w', hHG, hw', hHL⟩ := (exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff G L).mpr
      ⟨isSymm_isospectralPencilEval hYSymm, hBasis.isospectralPencilEval_mulVec_one hk1 hkn Y,
        hneg, hzero⟩
    obtain ⟨nu, b, hYBasis⟩ := exists_isOrderedEigenbasis hYSymm (Fintype.card_fin (n - k))
    have hnu_nn : ∀ r : Fin (n - k), 0 ≤ nu r := hYBasis.posSemidef_iff_lam_nonneg.mp hY_psd
    let lam' : Fin n → ℝ := fun i ↦
      if hi : i.1 < k then lam i else lam ⟨k - 1, by omega⟩ + nu ⟨i.1 - k, by have := i.2; omega⟩
    let phi' : Fin n → V → ℝ := fun i ↦ if hi : i.1 < k then phi i
      else highEigenMatrix phi k *ᵥ b ⟨i.1 - k, by have := i.2; omega⟩
    have hHigh_low : ∀ i : Fin n, i.1 < k → (highEigenMatrix phi k)ᵀ *ᵥ phi i = 0 := fun i hi ↦ by
      ext r; have hr_ne : (⟨k + r.1, by omega⟩ : Fin n) ≠ i := by
        intro heq; have := Fin.ext_iff.mp heq; simp only at this; omega
      simpa [mulVec, dotProduct] using hBasis.isOrderedEigenbasis.dotProduct_phi_of_ne hr_ne
    have hFixed_high : ∀ u : Fin (n - k) → ℝ,
        isospectralFixedMatrix lam phi k hk1 hkn *ᵥ (highEigenMatrix phi k *ᵥ u) =
          lam ⟨k - 1, by omega⟩ • (highEigenMatrix phi k *ᵥ u) := fun u ↦ by
      have hexp : highEigenMatrix phi k *ᵥ u =
          ∑ r : Fin (n - k), u r • phi ⟨k + r.1, by omega⟩ := by
        ext v; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hexp, mulVec_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mulVec_smul, hBasis.isOrderedEigenbasis.isospectralFixedMatrix_mulVec_phi_of_le hk1 hkn
        (show k ≤ (⟨k + r.1, by omega⟩ : Fin n).1 by simp), smul_comm]
    have hBasis' : IsOrderedEigenbasis L lam' phi' := by
      refine ⟨hBasis.card_eq, fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp [phi', hi, hj, hBasis.isOrderedEigenbasis.dotProduct_phi i j]
        · simp [phi', hi, hj, show i ≠ j from fun heq ↦ hj (heq ▸ hi),
            dotProduct_mulVec_eq, hHigh_low i hi]
        · rw [dotProduct_comm]; simp [phi', hi, hj, show i ≠ j from fun heq ↦ hi (heq.symm ▸ hj),
            dotProduct_mulVec_eq, hHigh_low j hj]
        · simp only [phi', hi, hj, ↓reduceDIte]
          rw [dotProduct_mulVec_eq, mulVec_mulVec,
            hBasis.isOrderedEigenbasis.transpose_highEigenMatrix_mul_self k, one_mulVec,
            hYBasis.dotProduct_phi]
          simp [show (⟨i.1 - k, by have := i.2; omega⟩ : Fin (n - k)) =
              ⟨j.1 - k, by have := j.2; omega⟩ ↔ i = j by
            simp only [Fin.ext_iff]; have := i.2; have := j.2; omega]
      · by_cases hi : i.1 < k
        · simp only [L, phi', lam', hi, ↓reduceDIte]
          rw [isospectralPencilEval_def, add_mulVec,
            hBasis.isOrderedEigenbasis.isospectralFixedMatrix_mulVec_phi_of_lt hk1 hkn hi,
            Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hHigh_low i hi,
            mulVec_zero, mulVec_zero, add_zero]
        · simp only [L, phi', lam', hi, ↓reduceDIte]
          rw [isospectralPencilEval_def, add_mulVec, hFixed_high, ← mulVec_mulVec,
            mulVec_mulVec (b ⟨i.1 - k, by have := i.2; omega⟩) (highEigenMatrix phi k)ᵀ,
            hBasis.isOrderedEigenbasis.transpose_highEigenMatrix_mul_self k, one_mulVec,
            ← mulVec_mulVec, hYBasis.mulVec_phi, mulVec_smul, add_smul]
      · by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp [lam', hi, hj, hBasis.isOrderedEigenbasis.monotone_lam hij]
        · simp only [lam', hi, hj, ↓reduceDIte]
          linarith [hBasis.isOrderedEigenbasis.monotone_lam
            (show i ≤ ⟨k - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega)),
            hnu_nn ⟨j.1 - k, by have := j.2; omega⟩]
        · exfalso; have := Fin.le_iff_val_le_val.mp hij; omega
        · simp only [lam', hi, hj, ↓reduceDIte, add_le_add_iff_left]
          exact hYBasis.monotone_lam (Fin.mk_le_mk.mpr (by
            have := Fin.le_iff_val_le_val.mp hij; omega))
    exact ⟨H, w', ⟨hHG, hw', lam', phi', hHL ▸ hBasis', fun i hi ↦ by simp [lam', phi', hi]⟩,
      hHL.symm⟩

/-- For a connected positively weighted graph `G` and `2 ≤ k`, every `L` in
`isospectralLaplacianSet G w lam phi k` is PSD and reconstructs a connected `graphOfLaplacian L`. -/
theorem IsLaplacianEigenbasis.posSemidef_and_connected_of_mem_isospectralLaplacianSet
    (hG : G.Connected) (hw : IsPosEdgeWeight G w) (hBasis : IsLaplacianEigenbasis G w lam phi)
    (hk2 : 2 ≤ k) {L : Matrix V V ℝ} (hL : L ∈ isospectralLaplacianSet G w lam phi k) :
    L.PosSemidef ∧ (graphOfLaplacian L).Connected := by
  obtain ⟨H, w', hIso, rfl⟩ := (mem_isospectralLaplacianSet_iff G w lam phi k L).mp hL
  rw [hIso.isPosEdgeWeight.graphOfLaplacian_weightedLapMatrix]
  exact ⟨hIso.isPosEdgeWeight.posSemidef_weightedLapMatrix, hIso.connected hG hw hBasis hk2⟩

end RowSumAndStructureTheorem

/-! ### Polyhedron $P_G(k)$, Spectrahedron $S_G(k)$, and Parameter-Space Decomposition -/

section PolyhedronAndSpectrahedron

section ExplicitGeometry
variable {V : Type*} (G : SimpleGraph V) {n : ℕ} (lam : Fin n → ℝ) (phi : Fin n → V → ℝ)
  (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)

/-- The convex polyhedron
$P_G(k) = \{Y \in \mathbb{S}^{n-k} : L(Y)_{st} \le 0 \;\forall (s,t) \in E\}$. -/
def sparsifierPolyhedron : Set (SymmFrobenius (Fin (n - k))) :=
  {Y | ∀ s t, G.Adj s t → isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t ≤ 0}

/-- Definitional expansion of `sparsifierPolyhedron`. -/
theorem sparsifierPolyhedron_def : sparsifierPolyhedron G lam phi k hk1 hkn =
    {Y | ∀ s t, G.Adj s t → isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t ≤ 0} := rfl

@[simp, grind =] theorem mem_sparsifierPolyhedron_iff {Y : SymmFrobenius (Fin (n - k))} :
    Y ∈ sparsifierPolyhedron G lam phi k hk1 hkn ↔
      ∀ s t, G.Adj s t → isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t ≤ 0 := Iff.rfl

/-- Affine subspace of `SymmFrobenius (Fin (n - k))` cut out by the missing-edge equations
$L(Y)_{st} = 0$ for all `s ≠ t` with `¬G.Adj s t`. -/
noncomputable def sparsifierMissingEdgeSubspace :
    AffineSubspace ℝ (SymmFrobenius (Fin (n - k))) where
  carrier := {Y | ∀ s t, s ≠ t → ¬G.Adj s t →
    isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0}
  smul_vsub_vadd_mem' r Y₁ Y₂ Y₃ h₁ h₂ h₃ s t hne hna := by
    change isospectralPencilEval lam phi k hk1 hkn (r • (Y₁ - Y₂) + Y₃).toMatrix s t = 0
    have e₁ := h₁ s t hne hna; have e₂ := h₂ s t hne hna; have e₃ := h₃ s t hne hna
    rw [isospectralPencilEval_toMatrix_apply_eq_add_inner] at e₁ e₂ e₃ ⊢
    rw [inner_add_right, real_inner_smul_right, inner_sub_right,
      eq_neg_of_add_eq_zero_right e₁, eq_neg_of_add_eq_zero_right e₂,
      eq_neg_of_add_eq_zero_right e₃]; ring

/-- Definitional expansion of `sparsifierMissingEdgeSubspace`. -/
theorem sparsifierMissingEdgeSubspace_def :
    (sparsifierMissingEdgeSubspace G lam phi k hk1 hkn : Set (SymmFrobenius (Fin (n - k)))) =
      {Y | ∀ s t, s ≠ t → ¬G.Adj s t →
        isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0} := rfl

@[simp, grind =] theorem mem_sparsifierMissingEdgeSubspace_iff {Y : SymmFrobenius (Fin (n - k))} :
    Y ∈ sparsifierMissingEdgeSubspace G lam phi k hk1 hkn ↔ ∀ s t, s ≠ t → ¬G.Adj s t →
      isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0 := Iff.rfl

/-- The spectrahedron $S_G(k) = \{Y \in \mathbb{S}^{n-k} : L(Y)_{st} = 0 \;\forall s \neq t,
(s,t) \notin E \;\text{and}\; Y \succeq 0\}$. -/
def sparsifierSpectrahedron : Set (SymmFrobenius (Fin (n - k))) :=
  {Y | (∀ s t, s ≠ t → ¬G.Adj s t →
      isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0) ∧ Y.toMatrix.PosSemidef}

/-- Definitional expansion of `sparsifierSpectrahedron`. -/
theorem sparsifierSpectrahedron_def : sparsifierSpectrahedron G lam phi k hk1 hkn =
    {Y | (∀ s t, s ≠ t → ¬G.Adj s t →
      isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0) ∧ Y.toMatrix.PosSemidef} := rfl

@[simp, grind =] theorem mem_sparsifierSpectrahedron_iff {Y : SymmFrobenius (Fin (n - k))} :
    Y ∈ sparsifierSpectrahedron G lam phi k hk1 hkn ↔ (∀ s t, s ≠ t → ¬G.Adj s t →
      isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0) ∧ Y.toMatrix.PosSemidef :=
  Iff.rfl

/-- Decomposition of `sparsifierSpectrahedron` as PSD cone intersected with missing-edge plane. -/
theorem sparsifierSpectrahedron_eq_psdCone_inter : sparsifierSpectrahedron G lam phi k hk1 hkn =
    (ProperCone.psdCone (Fin (n - k)) : Set (SymmFrobenius (Fin (n - k)))) ∩
      (sparsifierMissingEdgeSubspace G lam phi k hk1 hkn : Set (SymmFrobenius (Fin (n - k)))) := by
  ext Y; simp [and_comm]

/-- `sparsifierSpectrahedron` is convex. -/
theorem convex_sparsifierSpectrahedron :
    Convex ℝ (sparsifierSpectrahedron G lam phi k hk1 hkn) := by
  rw [sparsifierSpectrahedron_eq_psdCone_inter]
  exact (ProperCone.psdCone (Fin (n - k))).convex.inter
    (sparsifierMissingEdgeSubspace G lam phi k hk1 hkn).convex

/-- `sparsifierSpectrahedron` is closed. -/
theorem isClosed_sparsifierSpectrahedron :
    IsClosed (sparsifierSpectrahedron G lam phi k hk1 hkn) := by
  rw [sparsifierSpectrahedron_eq_psdCone_inter]
  refine (ProperCone.psdCone (Fin (n - k))).isClosed.inter ?_
  rw [sparsifierMissingEdgeSubspace_def]
  have heq : {Y : SymmFrobenius (Fin (n - k)) | ∀ s t, s ≠ t → ¬G.Adj s t →
      isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0} =
      ⋂ (s : V) (t : V) (_ : s ≠ t) (_ : ¬G.Adj s t),
        {Y | isospectralFixedMatrix lam phi k hk1 hkn s t +
          ⟪isospectralSymmPair phi k s t, Y⟫_ℝ = 0} := by
    ext Y; simp only [Set.mem_ofPred_eq, Set.mem_iInter,
      isospectralPencilEval_toMatrix_apply_eq_add_inner]
  rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦
      isClosed_eq (continuous_const.add (continuous_const.inner continuous_id)) continuous_const

end ExplicitGeometry

section PolyhedralRepGeometry
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ} (lam : Fin n → ℝ)
  (phi : Fin n → V → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)

/-- Explicit finite half-space presentation `Optimization.PolyhedralRep` of $P_G(k)$ indexed by
adjacent vertex pairs `(s, t)` of `G`, representing $\langle A_{st}, Y \rangle \le -F_{st}$. -/
noncomputable def sparsifierPolyhedralRep :
    Optimization.PolyhedralRep (SymmFrobenius (Fin (n - k))) where
  constraints := @Finset.image (V × V) (SymmFrobenius (Fin (n - k)) × ℝ) (Classical.decEq _)
    (fun p ↦ (isospectralSymmPair phi k p.1 p.2,
      -isospectralFixedMatrix lam phi k hk1 hkn p.1 p.2))
    (@Finset.filter (V × V) (fun p ↦ G.Adj p.1 p.2) (Classical.decPred _) Finset.univ)

/-- Definitional expansion of `(sparsifierPolyhedralRep ...).constraints`. -/
theorem sparsifierPolyhedralRep_def :
    (sparsifierPolyhedralRep G lam phi k hk1 hkn).constraints =
      @Finset.image (V × V) (SymmFrobenius (Fin (n - k)) × ℝ) (Classical.decEq _)
        (fun p ↦ (isospectralSymmPair phi k p.1 p.2,
          -isospectralFixedMatrix lam phi k hk1 hkn p.1 p.2))
        (@Finset.filter (V × V) (fun p ↦ G.Adj p.1 p.2) (Classical.decPred _) Finset.univ) := rfl

@[simp, grind =] theorem mem_constraints_sparsifierPolyhedralRep
    {c : SymmFrobenius (Fin (n - k)) × ℝ} :
    c ∈ (sparsifierPolyhedralRep G lam phi k hk1 hkn).constraints ↔
      ∃ s t : V, G.Adj s t ∧ c = (isospectralSymmPair phi k s t,
        -isospectralFixedMatrix lam phi k hk1 hkn s t) := by
  rw [sparsifierPolyhedralRep_def, @Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨s, t, hadj, hc⟩ ↦ ⟨s, t, hadj, hc.symm⟩, fun ⟨s, t, hadj, hc⟩ ↦ ⟨s, t, hadj, hc.symm⟩⟩

/-- The carrier of `sparsifierPolyhedralRep` equals `sparsifierPolyhedron`. -/
@[simp, grind =] theorem carrier_sparsifierPolyhedralRep :
    (sparsifierPolyhedralRep G lam phi k hk1 hkn).carrier =
      sparsifierPolyhedron G lam phi k hk1 hkn := by
  ext Y; rw [Optimization.PolyhedralRep.mem_carrier_iff, mem_sparsifierPolyhedron_iff]
  refine ⟨fun h s t hadj ↦ ?_, fun h c hc ↦ ?_⟩
  · have hle := h _ ((mem_constraints_sparsifierPolyhedralRep G lam phi k hk1 hkn).mpr
      ⟨s, t, hadj, rfl⟩)
    rw [isospectralPencilEval_toMatrix_apply_eq_add_inner]; dsimp only at hle; linarith
  · obtain ⟨s, t, hadj, rfl⟩ := (mem_constraints_sparsifierPolyhedralRep G lam phi k hk1 hkn).mp hc
    have hle := h s t hadj
    rw [isospectralPencilEval_toMatrix_apply_eq_add_inner] at hle; dsimp only; linarith

/-- Active-face membership characterization for `sparsifierPolyhedralRep`. -/
theorem mem_activeFace_sparsifierPolyhedralRep_iff {Y₀ Y : SymmFrobenius (Fin (n - k))} :
    Y ∈ (sparsifierPolyhedralRep G lam phi k hk1 hkn).activeFace Y₀ ↔
      Y ∈ sparsifierPolyhedron G lam phi k hk1 hkn ∧ ∀ s t, G.Adj s t →
        isospectralPencilEval lam phi k hk1 hkn Y₀.toMatrix s t = 0 →
        isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0 := by
  rw [Optimization.PolyhedralRep.mem_activeFace_iff, carrier_sparsifierPolyhedralRep]
  refine and_congr_right fun _ ↦ ⟨fun h s t hadj h0 ↦ ?_, fun h c hc ↦ ?_⟩
  · let c := (isospectralSymmPair phi k s t, -isospectralFixedMatrix lam phi k hk1 hkn s t)
    have hc_act : c ∈ (sparsifierPolyhedralRep G lam phi k hk1 hkn).activeConstraints Y₀ := by
      rw [Optimization.PolyhedralRep.mem_activeConstraints_iff,
        mem_constraints_sparsifierPolyhedralRep]; refine ⟨⟨s, t, hadj, rfl⟩, ?_⟩
      rw [isospectralPencilEval_toMatrix_apply_eq_add_inner] at h0; dsimp only [c]; linarith
    have heq := h c hc_act
    rw [isospectralPencilEval_toMatrix_apply_eq_add_inner]; dsimp only [c] at heq; linarith
  · obtain ⟨hc_mem, hc_eq⟩ := (Optimization.PolyhedralRep.mem_activeConstraints_iff _).mp hc
    obtain ⟨s, t, hadj, rfl⟩ :=
      (mem_constraints_sparsifierPolyhedralRep G lam phi k hk1 hkn).mp hc_mem
    have h0 : isospectralPencilEval lam phi k hk1 hkn Y₀.toMatrix s t = 0 := by
      rw [isospectralPencilEval_toMatrix_apply_eq_add_inner]; dsimp only at hc_eq; linarith
    have hY0 := h s t hadj h0
    rw [isospectralPencilEval_toMatrix_apply_eq_add_inner] at hY0; dsimp only; linarith

end PolyhedralRepGeometry

section PolyhedronFinite
variable {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ} (lam : Fin n → ℝ)
  (phi : Fin n → V → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)

/-- `sparsifierPolyhedron` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_sparsifierPolyhedron :
    TauCeti.IsConvexPolyhedron (sparsifierPolyhedron G lam phi k hk1 hkn) := by
  cases nonempty_fintype V; rw [← carrier_sparsifierPolyhedralRep]
  exact (sparsifierPolyhedralRep G lam phi k hk1 hkn).isConvexPolyhedron_carrier

/-- `sparsifierPolyhedron` is convex. -/
theorem convex_sparsifierPolyhedron : Convex ℝ (sparsifierPolyhedron G lam phi k hk1 hkn) :=
  (isConvexPolyhedron_sparsifierPolyhedron G lam phi k hk1 hkn).convex

/-- `sparsifierPolyhedron` is closed. -/
theorem isClosed_sparsifierPolyhedron : IsClosed (sparsifierPolyhedron G lam phi k hk1 hkn) :=
  (isConvexPolyhedron_sparsifierPolyhedron G lam phi k hk1 hkn).isClosed

end PolyhedronFinite

/-- For the complete graph `⊤`, `sparsifierSpectrahedron` coincides with the full PSD cone. -/
@[simp] theorem sparsifierSpectrahedron_top {V : Type*} {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    sparsifierSpectrahedron (⊤ : SimpleGraph V) lam phi k hk1 hkn =
      (ProperCone.psdCone (Fin (n - k)) : Set (SymmFrobenius (Fin (n - k)))) := by
  ext Y; rw [mem_sparsifierSpectrahedron_iff, SetLike.mem_coe, ProperCone.mem_psdCone_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ _ hne hna ↦ False.elim (hna (by simp [hne])), h⟩⟩

/-- Image characterization of $\mathrm{Sp}_G(k)$ as the image of $P_G(k) \cap S_G(k)$ under the
injective affine pencil map $Y \mapsto F + \Phi_{>k} Y \Phi_{>k}^\top$. -/
theorem isospectralLaplacianSet_eq_image_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    isospectralLaplacianSet G w lam phi k =
      (fun Y : SymmFrobenius (Fin (n - k)) ↦
        isospectralPencilEval lam phi k hk1 hkn Y.toMatrix) ''
        (sparsifierPolyhedron G lam phi k hk1 hkn ∩
          sparsifierSpectrahedron G lam phi k hk1 hkn) := by
  rw [isospectralLaplacianSet_eq_pencilSet hBasis hk1 hkn]
  ext L; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff,
    mem_sparsifierPolyhedron_iff, mem_sparsifierSpectrahedron_iff]
  exact ⟨fun ⟨Y, hY_psd, hL, hneg, hzero⟩ ↦
      ⟨SymmFrobenius.ofIsSymm Y (isHermitian_iff_isSymm.mp hY_psd.isHermitian),
        ⟨hL ▸ hneg, hL ▸ hzero, hY_psd⟩, hL.symm⟩,
    fun ⟨Ys, ⟨hneg, hzero, hY_psd⟩, hL⟩ ↦ ⟨Ys.toMatrix, hY_psd, hL.symm, hL ▸ hneg, hL ▸ hzero⟩⟩

end PolyhedronAndSpectrahedron

/-! ### Convexity and Nestedness of $\mathrm{Sp}_G(k)$ -/

section NestednessAndConvexity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Convexity of $\mathrm{Sp}_G(k)$**: for any graph `G` admitting a Laplacian eigenbasis
`(lam, phi)` and every `k : ℕ`, `isospectralLaplacianSet G w lam phi k` is convex. -/
theorem convex_isospectralLaplacianSet {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} (hBasis : IsLaplacianEigenbasis G w lam phi) (k : ℕ) :
    Convex ℝ (isospectralLaplacianSet G w lam phi k) := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq : isospectralLaplacianSet G w lam phi 0 = {L | L.IsSymm ∧ L *ᵥ 1 = 0 ∧
        (∀ s t, G.Adj s t → L s t ≤ 0) ∧ (∀ s t, s ≠ t → ¬G.Adj s t → L s t = 0)} := by
      ext L; rw [mem_isospectralLaplacianSet_iff, Set.mem_ofPred_eq,
        ← exists_le_isPosEdgeWeight_weightedLapMatrix_eq_iff G L]
      exact ⟨fun ⟨H, w', hIso, hL⟩ ↦ ⟨H, w', hIso.le, hIso.isPosEdgeWeight, hL.symm⟩,
        fun ⟨H, w', hHG, hw', hL⟩ ↦
          ⟨H, w', (isKIsospectralSubgraph_zero_iff hBasis.card_eq lam phi).mpr ⟨hHG, hw'⟩, hL.symm⟩⟩
    rw [heq]; rintro L₁ ⟨hS₁, hO₁, hN₁, hZ₁⟩ L₂ ⟨hS₂, hO₂, hN₂, hZ₂⟩ a b ha hb _
    refine ⟨(hS₁.smul a).add (hS₂.smul b), by
      rw [add_mulVec, smul_mulVec, smul_mulVec, hO₁, hO₂, smul_zero, smul_zero, add_zero],
      fun s t hadj ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hN₁ s t hadj))
        (mul_nonpos_of_nonneg_of_nonpos hb (hN₂ s t hadj)),
      fun s t hne hna ↦ by simp [hZ₁ s t hne hna, hZ₂ s t hne hna]⟩
  · have hk1 : 1 ≤ k := Nat.pos_iff_ne_zero.mpr hk0
    by_cases hkn : k ≤ n
    · rw [isospectralLaplacianSet_eq_image_inter hBasis hk1 hkn]
      rintro L₁ ⟨Y₁, hY₁, rfl⟩ L₂ ⟨Y₂, hY₂, rfl⟩ a b ha hb hab
      refine ⟨a • Y₁ + b • Y₂, ((convex_sparsifierPolyhedron G lam phi k hk1 hkn).inter
        (convex_sparsifierSpectrahedron G lam phi k hk1 hkn)) hY₁ hY₂ ha hb hab, ?_⟩
      dsimp only; rw [map_add, map_smul, map_smul,
        isospectralPencilEval_affine_combo lam phi k hk1 hkn hab]
    · refine Set.Subsingleton.convex fun L₁ h₁ L₂ h₂ ↦ ?_
      obtain ⟨_, _, ⟨_, _, lam₁, phi₁, hB₁, hA₁⟩, rfl⟩ := h₁
      obtain ⟨_, _, ⟨_, _, lam₂, phi₂, hB₂, hA₂⟩, rfl⟩ := h₂
      rw [hB₁.spectral_decomp, hB₂.spectral_decomp,
        show lam₁ = lam from funext fun i ↦ (hA₁ i (by omega)).1,
        show phi₁ = phi from funext fun i ↦ (hA₁ i (by omega)).2,
        show lam₂ = lam from funext fun i ↦ (hA₂ i (by omega)).1,
        show phi₂ = phi from funext fun i ↦ (hA₂ i (by omega)).2]

/-- Nestedness $\mathrm{Sp}_G(k + 1) \subseteq \mathrm{Sp}_G(k)$ for every `k : ℕ`. -/
theorem isospectralLaplacianSet_succ_subset (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) :
    isospectralLaplacianSet G w lam phi (k + 1) ⊆ isospectralLaplacianSet G w lam phi k :=
  isospectralLaplacianSet_anti G w lam phi (Nat.le_succ k)

/-- **Nestedness of $\mathrm{Sp}_G(k)$**: $\mathrm{Sp}_G(k) \subseteq \mathrm{Sp}_G(k - 1)$. -/
theorem isospectralLaplacianSet_subset_pred (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) :
    isospectralLaplacianSet G w lam phi k ⊆ isospectralLaplacianSet G w lam phi (k - 1) :=
  isospectralLaplacianSet_anti G w lam phi (Nat.sub_le k 1)
end NestednessAndConvexity

/-! ### Active Polyhedral Faces and Sparsity Patterns of $k$-Sparsifiers -/

section PolyhedralFacesOfSparsifiers
variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {w w' : V → V → ℝ}
  {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}

private lemma isospectralSymmRecover_spec (hBasis : IsLaplacianEigenbasis G w lam phi)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hIso : IsKIsospectralSubgraph G w lam phi k H w') :
    isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w') ∈
        sparsifierPolyhedron G lam phi k hk1 hkn ∩ sparsifierSpectrahedron G lam phi k hk1 hkn ∧
      H.weightedLapMatrix w' = isospectralPencilEval lam phi k hk1 hkn
        (isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w')).toMatrix := by
  have hmem : H.weightedLapMatrix w' ∈ isospectralLaplacianSet G w lam phi k := ⟨H, w', hIso, rfl⟩
  rw [isospectralLaplacianSet_eq_image_inter hBasis hk1 hkn] at hmem
  rcases hmem with ⟨Y, hYmem, hYeq⟩; dsimp only at hYeq
  have hrec : isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w') = Y := by
    rw [← hYeq, hBasis.isOrderedEigenbasis.isospectralSymmRecover_eval hk1 hkn Y]
  exact ⟨hrec.symm ▸ hYmem, by rw [hrec, hYeq]⟩

/-- Every $k$-isospectral subgraph `(H, w')` (`1 ≤ k ≤ n`) satisfies
`H.weightedLapMatrix w' = isospectralPencilEval ... Y_H.toMatrix`. -/
theorem IsKIsospectralSubgraph.weightedLapMatrix_eq_isospectralPencilEval
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') : H.weightedLapMatrix w' =
      isospectralPencilEval lam phi k hk1 hkn
        (isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w')).toMatrix :=
  (isospectralSymmRecover_spec hBasis hk1 hkn hIso).2

/-- The recovered parameter `Y_H` of `(H, w')` lies in $P_G(k) \cap S_G(k)$. -/
theorem IsKIsospectralSubgraph.isospectralSymmRecover_mem_inter
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') :
    isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w') ∈
      sparsifierPolyhedron G lam phi k hk1 hkn ∩ sparsifierSpectrahedron G lam phi k hk1 hkn :=
  (isospectralSymmRecover_spec hBasis hk1 hkn hIso).1

/-- Uniqueness of the symmetric parameter `Y` representing `H.weightedLapMatrix w'`. -/
theorem IsKIsospectralSubgraph.existsUnique_isospectralPencilEval
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') :
    ∃! Y : SymmFrobenius (Fin (n - k)),
      Y ∈ sparsifierPolyhedron G lam phi k hk1 hkn ∩ sparsifierSpectrahedron G lam phi k hk1 hkn ∧
        H.weightedLapMatrix w' = isospectralPencilEval lam phi k hk1 hkn Y.toMatrix :=
  ⟨isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w'),
    isospectralSymmRecover_spec hBasis hk1 hkn hIso, fun Y ⟨_, hYeq⟩ ↦ by
      rw [hYeq, hBasis.isOrderedEigenbasis.isospectralSymmRecover_eval hk1 hkn Y]⟩

/-- Every $k$-isospectral subgraph `(H, w')` (`1 ≤ k ≤ n`) determines a unique face `F` of $P_G(k)$
containing `Y_H` in `intrinsicInterior ℝ F`. -/
theorem IsKIsospectralSubgraph.existsUnique_isFace_sparsifierPolyhedron
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') :
    ∃! F : Set (SymmFrobenius (Fin (n - k))),
      Optimization.IsFace (sparsifierPolyhedron G lam phi k hk1 hkn) F ∧
        isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w') ∈
          intrinsicInterior ℝ F := by
  have hY_mem : isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w') ∈
      (sparsifierPolyhedralRep G lam phi k hk1 hkn).carrier :=
    (carrier_sparsifierPolyhedralRep G lam phi k hk1 hkn).symm ▸
      (hIso.isospectralSymmRecover_mem_inter hBasis hk1 hkn).1
  simpa only [carrier_sparsifierPolyhedralRep] using
    (sparsifierPolyhedralRep G lam phi k hk1 hkn).existsUnique_isFace_and_mem_intrinsicInterior
      hY_mem

/-- Pointwise edge-deletion characterization: for `G.Adj s t`, `¬H.Adj s t ↔ L(Y_H)_{st} = 0`. -/
theorem IsKIsospectralSubgraph.not_adj_iff_isospectralPencilEval_eq_zero
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') {s t : V} (hadj : G.Adj s t) :
    ¬H.Adj s t ↔ isospectralPencilEval lam phi k hk1 hkn
      (isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w')).toMatrix s t = 0 := by
  rw [hIso.isPosEdgeWeight.not_adj_iff_weightedLapMatrix_eq_zero hadj.ne,
    ← hIso.weightedLapMatrix_eq_isospectralPencilEval hBasis hk1 hkn]

/-- **Polyhedral face characterization of deleted edges**: if `F` is the face of $P_G(k)$
containing `Y_H` in `intrinsicInterior ℝ F`, an edge `(s, t)` of `G` is missing in `H` iff
$L(Y)_{st} = 0$ across `F`. -/
theorem IsKIsospectralSubgraph.not_adj_iff_forall_mem_face_eq_zero
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') {F : Set (SymmFrobenius (Fin (n - k)))}
    (hF : Optimization.IsFace (sparsifierPolyhedron G lam phi k hk1 hkn) F)
    (hY : isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w') ∈
      intrinsicInterior ℝ F) {s t : V} (hadj : G.Adj s t) :
    ¬H.Adj s t ↔ ∀ Y ∈ F, isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0 := by
  rw [hIso.not_adj_iff_isospectralPencilEval_eq_zero hBasis hk1 hkn hadj]
  set Y_H := isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w')
  let R := sparsifierPolyhedralRep G lam phi k hk1 hkn
  have hF_eq : F = R.activeFace Y_H := R.eq_activeFace_of_isFace_of_mem_intrinsicInterior
    ((carrier_sparsifierPolyhedralRep G lam phi k hk1 hkn).symm ▸ hF) hY
  refine ⟨fun h0 Y hYF ↦ ?_, fun hall ↦ hall Y_H (intrinsicInterior_subset hY)⟩
  rw [hF_eq, mem_activeFace_sparsifierPolyhedralRep_iff] at hYF; exact hYF.2 s t hadj h0

/-- **Active-face characterization for $k$-sparsifiers**: if `(H, w')` is a $k$-sparsifier of
`(G, w)` (`1 ≤ k ≤ n`) and `F` is the face of $P_G(k)$ containing `Y_H` in `intrinsicInterior ℝ F`,
then `F ⊂ P_G(k)` and `¬H.Adj s t ↔ ∀ Y ∈ F, L(Y)_{st} = 0`. -/
theorem IsKSparsifier.face_ssubset_and_not_adj_iff (hw : IsPosEdgeWeight G w)
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hSp : IsKSparsifier G w lam phi k H w') {F : Set (SymmFrobenius (Fin (n - k)))}
    (hF : Optimization.IsFace (sparsifierPolyhedron G lam phi k hk1 hkn) F)
    (hY : isospectralSymmRecover lam phi k hk1 hkn (H.weightedLapMatrix w') ∈
      intrinsicInterior ℝ F) :
    F ⊂ sparsifierPolyhedron G lam phi k hk1 hkn ∧ ∀ s t : V, G.Adj s t → (¬H.Adj s t ↔
      ∀ Y ∈ F, isospectralPencilEval lam phi k hk1 hkn Y.toMatrix s t = 0) := by
  have hiff := fun s t (hadj : G.Adj s t) ↦
    hSp.isKIsospectralSubgraph.not_adj_iff_forall_mem_face_eq_zero hBasis hk1 hkn hF hY hadj
  refine ⟨⟨hF.subset, fun hsup ↦ ?_⟩, hiff⟩
  obtain ⟨u, v, huvG, huvH⟩ := hSp.exists_adj_not_adj
  have hIsoG := hBasis.isKIsospectralSubgraph_self hw k
  let Y_G := isospectralSymmRecover lam phi k hk1 hkn (G.weightedLapMatrix w)
  have h0 : isospectralPencilEval lam phi k hk1 hkn Y_G.toMatrix u v = 0 :=
    (hiff u v huvG).mp huvH Y_G (hsup (hIsoG.isospectralSymmRecover_mem_inter hBasis hk1 hkn).1)
  rw [← hIsoG.weightedLapMatrix_eq_isospectralPencilEval hBasis hk1 hkn,
    weightedLapMatrix_apply_of_adj G w huvG] at h0
  exact (hw.pos huvG).ne' (neg_eq_zero.mp h0)

end PolyhedralFacesOfSparsifiers

/-! ### Eigenbasis Independence at Spectral Gaps and Constant-Eigenvalue Formula for $F$ -/

section BasisIndependenceAndConstantEigenvalue
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ}

/-- **Eigenbasis independence of the fixed matrix $F$ under a spectral gap**: if `(lam₁, phi₁)` and
`(lam₂, phi₂)` are Laplacian eigenbases of `(G, w)` (`1 ≤ k < n`) with $\lambda_k < \lambda_{k+1}$,
then `isospectralFixedMatrix` is identical in both bases. -/
theorem isospectralFixedMatrix_eq_of_lam_lt {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → V → ℝ}
    (hBasis₁ : IsLaplacianEigenbasis G w lam₁ phi₁) (hBasis₂ : IsLaplacianEigenbasis G w lam₂ phi₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hlt : lam₁ ⟨k - 1, by omega⟩ < lam₁ ⟨k, hkn⟩) :
    isospectralFixedMatrix lam₁ phi₁ k hk1 hkn.le =
      isospectralFixedMatrix lam₂ phi₂ k hk1 hkn.le := by
  let L₀ := G.weightedLapMatrix w
  have h₁ := hBasis₁.isOrderedEigenbasis; have h₂ := hBasis₂.isOrderedEigenbasis
  have hlam : lam₁ = lam₂ := h₁.lam_eq h₂
  have hlt₂ : lam₂ ⟨k - 1, by omega⟩ < lam₂ ⟨k, hkn⟩ := hlam ▸ hlt
  let F₁ := isospectralFixedMatrix lam₁ phi₁ k hk1 hkn.le
  let F₂ := isospectralFixedMatrix lam₂ phi₂ k hk1 hkn.le
  have hphi : ∀ m : Fin n, F₁ *ᵥ phi₁ m = F₂ *ᵥ phi₁ m := fun m ↦ by
    by_cases hm : m.1 < k
    · have hmem₂ : phi₁ m ∈ lowEigenSpan phi₂ k :=
        (h₂.mem_lowEigenSpan_iff_dotProduct_eq_zero k (phi₁ m)).mpr fun j hj ↦ by
          rw [dotProduct_comm]; exact dotProduct_phi_eq_zero_of_lam_lt h₁ h₂ hk1 hkn hlt hm hj
      have hF₂_eq_L₀ : ∀ x ∈ lowEigenSpan phi₂ k, F₂ *ᵥ x = L₀ *ᵥ x := fun x hx ↦ by
        refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by
          rw [mulVec_add, mulVec_add, hy, hz]) (fun c y _ hy ↦ by
          rw [mulVec_smul, mulVec_smul, hy]) hx
        rintro _ ⟨i, hi, rfl⟩
        rw [h₂.isospectralFixedMatrix_mulVec_phi_of_lt hk1 hkn.le hi, h₂.mulVec_phi i]
      rw [h₁.isospectralFixedMatrix_mulVec_phi_of_lt hk1 hkn.le hm, ← h₁.mulVec_phi m,
        ← hF₂_eq_L₀ (phi₁ m) hmem₂]
    · have hm_ge : k ≤ m.1 := Nat.le_of_not_lt hm
      rw [h₁.isospectralFixedMatrix_mulVec_phi_of_le hk1 hkn.le hm_ge]
      have hexp := h₂.eq_sum_dotProduct_phi (phi₁ m); conv_rhs => rw [hexp]
      rw [mulVec_sum]
      have hsum : (∑ j : Fin n, F₂ *ᵥ ((phi₂ j ⬝ᵥ phi₁ m) • phi₂ j)) =
          ∑ j : Fin n, lam₂ ⟨k - 1, by omega⟩ • ((phi₂ j ⬝ᵥ phi₁ m) • phi₂ j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j.1 < k
          · simp [dotProduct_phi_eq_zero_of_lam_lt h₂ h₁ hk1 hkn hlt₂ hj hm_ge]
          · rw [mulVec_smul, h₂.isospectralFixedMatrix_mulVec_phi_of_le hk1 hkn.le
              (Nat.le_of_not_lt hj), smul_comm]
      rw [hsum, ← Finset.smul_sum, ← hexp, ← hlam]
  refine matrix_eq_of_mulVec_eq fun x ↦ ?_
  rw [h₁.eq_sum_dotProduct_phi x, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [mulVec_smul, mulVec_smul, hphi m]

/-- **Eigenbasis independence of $\mathrm{Sp}_G(k)$ under a spectral gap**: if `(lam₁, phi₁)` and
`(lam₂, phi₂)` are Laplacian eigenbases of `(G, w)` (`1 ≤ k < n`) with $\lambda_k < \lambda_{k+1}$,
then `isospectralLaplacianSet G w lam₁ phi₁ k = isospectralLaplacianSet G w lam₂ phi₂ k`. -/
theorem isospectralLaplacianSet_eq_of_lam_lt {lam₁ lam₂ : Fin n → ℝ} {phi₁ phi₂ : Fin n → V → ℝ}
    (hBasis₁ : IsLaplacianEigenbasis G w lam₁ phi₁) (hBasis₂ : IsLaplacianEigenbasis G w lam₂ phi₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hlt : lam₁ ⟨k - 1, by omega⟩ < lam₁ ⟨k, hkn⟩) :
    isospectralLaplacianSet G w lam₁ phi₁ k = isospectralLaplacianSet G w lam₂ phi₂ k := by
  have hF := isospectralFixedMatrix_eq_of_lam_lt hBasis₁ hBasis₂ hk1 hkn hlt
  have hlam : lam₁ = lam₂ := hBasis₁.isOrderedEigenbasis.lam_eq hBasis₂.isOrderedEigenbasis
  have hlt₂ : lam₂ ⟨k - 1, by omega⟩ < lam₂ ⟨k, hkn⟩ := hlam ▸ hlt
  rw [isospectralLaplacianSet_eq_pencilSet hBasis₁ hk1 hkn.le,
    isospectralLaplacianSet_eq_pencilSet hBasis₂ hk1 hkn.le]
  have hsub : ∀ {la lb : Fin n → ℝ} {pa pb : Fin n → V → ℝ},
      IsLaplacianEigenbasis G w la pa → IsLaplacianEigenbasis G w lb pb →
      la ⟨k - 1, by omega⟩ < la ⟨k, hkn⟩ →
      isospectralFixedMatrix la pa k hk1 hkn.le = isospectralFixedMatrix lb pb k hk1 hkn.le →
      ∀ Y : Matrix (Fin (n - k)) (Fin (n - k)) ℝ, Y.PosSemidef →
      ∃ Y' : Matrix (Fin (n - k)) (Fin (n - k)) ℝ, Y'.PosSemidef ∧
        isospectralPencilEval la pa k hk1 hkn.le Y =
          isospectralPencilEval lb pb k hk1 hkn.le Y' := by
    intro la lb pa pb hBa hBb hlta hFab Y hY
    have horth : ∀ i : Fin n, i.1 < k → ∀ r : Fin (n - k), pb i ⬝ᵥ pa ⟨k + r.1, by omega⟩ = 0 :=
      fun i hi r ↦ dotProduct_phi_eq_zero_of_lam_lt hBb.isOrderedEigenbasis hBa.isOrderedEigenbasis
        hk1 hkn ((hBa.isOrderedEigenbasis.lam_eq hBb.isOrderedEigenbasis) ▸ hlta) hi (by simp)
    obtain ⟨hΨ, _⟩ := highEigenMatrix_mul_transition_eq
      hBb.isOrderedEigenbasis hBa.isOrderedEigenbasis hkn.le horth
    let U := (highEigenMatrix pb k)ᵀ * highEigenMatrix pa k
    refine ⟨U * Y * Uᵀ, posSemidef_conj_transpose U hY, ?_⟩
    have hU_eq : highEigenMatrix pb k * U = highEigenMatrix pa k := hΨ
    rw [isospectralPencilEval_def, isospectralPencilEval_def, hFab, ← hU_eq, transpose_mul]
    simp only [Matrix.mul_assoc]
  ext L; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨Y, hY, hL, hneg, hzero⟩ ↦ let ⟨Y', hY', hEq⟩ := hsub hBasis₁ hBasis₂ hlt hF Y hY
      ⟨Y', hY', hL.trans hEq, hneg, hzero⟩,
    fun ⟨Y, hY, hL, hneg, hzero⟩ ↦ let ⟨Y', hY', hEq⟩ := hsub hBasis₂ hBasis₁ hlt₂ hF.symm Y hY
      ⟨Y', hY', hL.trans hEq, hneg, hzero⟩⟩

/-- **Closed-form identity for $F$ under a single nonzero frozen eigenvalue**: for any graph `G`
with Laplacian eigenbasis `(lam, phi)` (`2 ≤ k ≤ n`) and `lam i = lam ⟨1, _⟩` for `1 ≤ i.1 < k`,
$F = \lambda_2 (I_n - \frac{1}{n} J_n)$. -/
theorem isospectralFixedMatrix_eq_of_lam_const {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G w lam phi) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hconst : ∀ i : Fin n, 1 ≤ i.1 → i.1 < k → lam i = lam ⟨1, by omega⟩) :
    isospectralFixedMatrix lam phi k (by omega) hkn =
      lam ⟨1, by omega⟩ • (1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ))) := by
  have h0 : 0 < n := (by omega); let i0 : Fin n := ⟨0, h0⟩
  have hphi0_outer : vecMulVec (phi i0) (phi i0) =
      (1 / (n : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) := by
    ext u v; rw [vecMulVec_apply, hBasis.phi_zero_apply h0 u, hBasis.phi_zero_apply h0 v,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, one_div_mul_one_div,
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hF_ite : isospectralFixedMatrix lam phi k (by omega) hkn = ∑ i : Fin n,
      (if i.1 = 0 then (0 : ℝ) else lam ⟨1, by omega⟩) • vecMulVec (phi i) (phi i) := by
    rw [isospectralFixedMatrix_def, lowEigenMatrix_mul_lowEigenDiag_mul_transpose,
      highEigenMatrix_mul_transpose, Finset.smul_sum, sum_fin_split hkn]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      (Finset.sum_congr rfl fun r _ ↦ ?_)
    · by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, hBasis.lam_zero]
      · simp only [hj0, ↓reduceIte,
          hconst ⟨j.1, Nat.lt_of_lt_of_le j.2 hkn⟩ (Nat.pos_iff_ne_zero.mpr hj0) j.2]
    · have hne : (⟨k + r.1, by omega⟩ : Fin n).1 ≠ 0 := by simp; omega
      simp only [hne, ↓reduceIte, hconst ⟨k - 1, by omega⟩ (by simp; omega) (by simp; omega)]
  have hsum_eq : isospectralFixedMatrix lam phi k (by omega) hkn +
      lam ⟨1, by omega⟩ • vecMulVec (phi i0) (phi i0) =
      lam ⟨1, by omega⟩ • ∑ i : Fin n, vecMulVec (phi i) (phi i) := by
    rw [hF_ite, Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (s := Finset.univ) (a := i0)
        (f := fun i : Fin n ↦ lam ⟨1, by omega⟩ • vecMulVec (phi i) (phi i)) (Finset.mem_univ i0)]
    simp only [i0, ↓reduceIte, zero_smul, zero_add, add_comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ by
      simp [show i.1 ≠ 0 from fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)])
  rw [hBasis.isOrderedEigenbasis.sum_vecMulVec_phi_eq_one, hphi0_outer] at hsum_eq
  rw [eq_sub_of_add_eq hsum_eq, ← smul_sub]

/-- **Complete-graph Laplacian form of $F$ under a single nonzero frozen eigenvalue**: if
`lam i = lam ⟨1, _⟩` for all `1 ≤ i.1 < k` (`2 ≤ k ≤ n`), then $F = \frac{\lambda_2}{n} L_{K_n}$. -/
theorem isospectralFixedMatrix_eq_smul_top_lapMatrix_of_lam_const {lam : Fin n → ℝ}
    {phi : Fin n → V → ℝ} (hBasis : IsLaplacianEigenbasis G w lam phi) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ n) (hconst : ∀ i : Fin n, 1 ≤ i.1 → i.1 < k → lam i = lam ⟨1, by omega⟩) :
    isospectralFixedMatrix lam phi k (by omega) hkn =
      (lam ⟨1, by omega⟩ / (n : ℝ)) • (⊤ : SimpleGraph V).lapMatrix ℝ := by
  rw [isospectralFixedMatrix_eq_of_lam_const hBasis hk2 hkn hconst]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htop : (⊤ : SimpleGraph V).lapMatrix ℝ =
      (n : ℝ) • (1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ))) := by
    rw [← weightedLapMatrix_unitEdgeWeight (⊤ : SimpleGraph V)]; ext u v
    by_cases huv : u = v
    · subst huv; rw [weightedLapMatrix_apply_same, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [top_adj, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have hterm : ∀ x ∈ Finset.univ.erase u,
          (if x ≠ u then unitEdgeWeight (⊤ : SimpleGraph V) x u else 0) = (1 : ℝ) := fun x hx ↦ by
        have hxu : x ≠ u := Finset.ne_of_mem_erase hx
        simp [hxu, (by simp [hxu] : (⊤ : SimpleGraph V).Adj x u)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hBasis.card_eq,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply,
        smul_eq_mul]; field_simp [hn_ne]
    · have hadj : (⊤ : SimpleGraph V).Adj u v := by simp [huv]
      rw [weightedLapMatrix_apply_of_adj (⊤ : SimpleGraph V) _ hadj,
        unitEdgeWeight_of_adj (⊤ : SimpleGraph V) hadj]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne huv, Matrix.of_apply,
        smul_eq_mul, zero_sub, mul_neg]; field_simp [hn_ne]
  rw [htop, smul_smul, div_mul_cancel₀ _ hn_ne]

/-- At `k = 2` (`2 ≤ n`), $F = \lambda_2 (I_n - \frac{1}{n} J_n)$ for any graph `G`. -/
theorem isospectralFixedMatrix_two_eq {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hn2 : 2 ≤ n) :
    isospectralFixedMatrix lam phi 2 (by omega) hn2 =
      lam ⟨1, by omega⟩ • (1 - (1 / (n : ℝ)) • Matrix.of (fun _ _ : V ↦ (1 : ℝ))) :=
  isospectralFixedMatrix_eq_of_lam_const hBasis le_rfl hn2 fun _ _ _ ↦
    congrArg lam (Fin.ext (by simp; omega))

/-- At `k = 2` (`2 ≤ n`), $F = \frac{\lambda_2}{n} L_{K_n}$ for any graph `G`. -/
theorem isospectralFixedMatrix_two_eq_smul_top_lapMatrix {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G w lam phi) (hn2 : 2 ≤ n) :
    isospectralFixedMatrix lam phi 2 (by omega) hn2 =
      (lam ⟨1, by omega⟩ / (n : ℝ)) • (⊤ : SimpleGraph V).lapMatrix ℝ :=
  isospectralFixedMatrix_eq_smul_top_lapMatrix_of_lam_const hBasis le_rfl hn2 fun _ _ _ ↦
    congrArg lam (Fin.ext (by simp; omega))

end BasisIndependenceAndConstantEigenvalue
end Papers.arxiv_2306_06204
