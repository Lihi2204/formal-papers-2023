module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Victor Galvão da Mata, Anders Hansson,
   Martin S. Andersen, "Direct System Identification of Dynamical Networks with Partial
   Measurements: a Maximum Likelihood Approach", arXiv:2311.00369 (v3),
   https://arxiv.org/abs/2311.00369, DOI: https://doi.org/10.23919/ECC64448.2024.10590797.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_2311_00369.DynamicNetwork
public import Papers.arxiv_2311_00369.NonsingularGaussian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Node Dynamical Network Experiment, Indirect Method, and Errata Counterexamples

This module formalizes Section 5 ("Numerical Experiment", Fig. 1 and eqs. (15)–(19)) of Galvão da
Mata, Hansson, and Andersen (`arXiv:2311.00369v3`), together with compiling genuine-carrier
counterexamples for the discrepancies documented in `README.md#formalization-notes`, under standard
Lean axioms:

1. **Three-node network topology and well-posedness (Fig. 1)**: interconnection matrices
   `threeNodeLambda` and `threeNodeOmega`, componentwise node-input characterization, static
   loop-gain invertibility `1 - b₀¹ b₀³ ≠ 0`, connection to `isUnit_networkSystemMatrix_iff`,
   and the partial-observation equivalence isolating `u³` from `(y¹, y², y³, u¹, u²)`.
2. **Hurwitz stability of the three continuous-time benchmark subsystems**: `IsHurwitz` and
   proofs that `(s + 2)²`, `s² + 2s + 3/4`, and `(s + 1/2)²` have all complex roots in the open
   left half-plane.
3. **Indirect approach transfer-function and polynomial identities (eqs. (15)–(18))**: rational
   transfer-function `tfRat` (`tfRat_def`) and loop elimination
   (`Δ u₃ = G₁ r₁ + G₁ G₂ r₂ + r₃ + H₁ e₁ + G₁ H₂ e₂ + G₁ H₃ e₃`), cleared-denominator
   polynomials `indirectBarA`, `indirectBarB₁`, `indirectBarB₂`, `indirectBarB₃`
   (`indirectBarA_def`, `indirectBarB₁_def`, `indirectBarB₂_def`, `indirectBarB₃_def`) with
   repaired `e₂` noise term, module recovery `B¹/A¹ = B̄¹/B̄³`, `B²/A² = B̄²/B̄¹`,
   `B³/A³ = (B̄³ - Ā)/B̄¹`, and polynomial degrees (`6` and `4`).
4. **Goodness-of-fit metric (eq. (19))**: `meanVec` and `signalFit`, upper bound `signalFit ≤ 1`,
   and characterization of exact signal reconstruction `signalFit = 1`.
5. **Errata counterexamples**: concrete `2 × 2` nonsingular linear-Gaussian witness proving that
   `paperNegLogLik - exactMarginalNegLogLik` varies with `λ`, and concrete degree-2 polynomial
   witness demonstrating the `e²` vs. `e³` coefficient discrepancy in eq. (16).
-/

namespace Papers.arxiv_2311_00369

open scoped Matrix Kronecker
open Matrix ProbabilityTheory TauCeti.Probability

noncomputable section

public section

/-! ### 1. Three-Node Network Topology and Well-Posedness (Fig. 1) -/

section ThreeNodeTopology

/-- Interconnection matrix `Λ = [[0, 1, 1], [0, 0, 0], [1, 0, 0]]` of the three-node dynamic
network in Fig. 1. -/
@[expose] def threeNodeLambda : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 1; 0, 0, 0; 1, 0, 0]

/-- Definitional unfolding of `threeNodeLambda`. -/
theorem threeNodeLambda_def :
    threeNodeLambda = !![0, 1, 1; 0, 0, 0; 1, 0, 0] := rfl

/-- Exogenous input matrix `Ω = I₃` of the three-node dynamic network in Fig. 1. -/
@[expose] def threeNodeOmega : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Definitional unfolding of `threeNodeOmega`. -/
theorem threeNodeOmega_def : threeNodeOmega = (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- Componentwise expansion of the three-node interconnection `u = Λ y + Ω r`:
`u¹ = y² + y³ + r¹`, `u² = r²`, and `u³ = y¹ + r³`. -/
theorem threeNode_interconnection_iff (y u r : Fin 3 → ℝ) :
    u = threeNodeLambda *ᵥ y + threeNodeOmega *ᵥ r ↔
      u 0 = y 1 + y 2 + r 0 ∧ u 1 = r 1 ∧ u 2 = y 0 + r 2 := by
  rw [threeNodeLambda_def, threeNodeOmega_def, Matrix.one_mulVec]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun h 0
      simp [dotProduct, Fin.sum_univ_three] at h0
      linarith
    · have h1 := congrFun h 1
      simp [dotProduct, Fin.sum_univ_three] at h1
      linarith
    · have h2 := congrFun h 2
      simp [dotProduct, Fin.sum_univ_three] at h2
      linarith
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, h0, h1, h2]

private lemma kronecker_one_slice {M N : ℕ} (W : Matrix (Fin M) (Fin M) ℝ)
    (v : Fin M × Fin N → ℝ) (i : Fin M) (k : Fin N) :
    ((W ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ v) (i, k) =
      (W *ᵥ (fun j : Fin M ↦ v (j, k))) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hinner : ∀ j : Fin M,
      (∑ k' : Fin N, W i j * (if k = k' then (1 : ℝ) else 0) * v (j, k')) = W i j * v (j, k) := by
    intro j
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [Ne.symm hk']
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  simp_rw [hinner]
  rfl

/-- Time-horizon version of `threeNode_interconnection_iff` for
`SatisfiesNetworkInterconnection`. -/
theorem threeNode_satisfiesNetworkInterconnection_iff {N : ℕ} (y u r : Fin 3 × Fin N → ℝ) :
    SatisfiesNetworkInterconnection threeNodeLambda threeNodeOmega y u r ↔
      ∀ k : Fin N,
        u (0, k) = y (1, k) + y (2, k) + r (0, k) ∧
          u (1, k) = r (1, k) ∧
          u (2, k) = y (0, k) + r (2, k) := by
  rw [satisfiesNetworkInterconnection_iff_kronecker]
  constructor
  · intro h k
    have hvec : (fun i : Fin 3 ↦ u (i, k)) =
        threeNodeLambda *ᵥ (fun j : Fin 3 ↦ y (j, k)) +
          threeNodeOmega *ᵥ (fun q : Fin 3 ↦ r (q, k)) := by
      ext i
      have hik := congrFun h (i, k)
      simpa only [Pi.add_apply, kronecker_one_slice] using hik
    exact (threeNode_interconnection_iff _ _ _).mp hvec
  · intro h
    ext ⟨i, k⟩
    have hvec := (threeNode_interconnection_iff
      (fun j : Fin 3 ↦ y (j, k)) (fun j : Fin 3 ↦ u (j, k)) (fun q : Fin 3 ↦ r (q, k))).mpr (h k)
    have hi := congrFun hvec i
    simpa only [Pi.add_apply, kronecker_one_slice] using hi

/-- Static loop-gain well-posedness of the three-node network: `I - Λ diag(b₀₁, b₀₂, b₀₃)` is
invertible if and only if the 1–3 feedback loop gain satisfies `1 - b₀₁ b₀₃ ≠ 0`. -/
theorem threeNode_wellPosed_iff (b₀₁ b₀₂ b₀₃ : ℝ) :
    IsUnit (1 - threeNodeLambda * Matrix.diagonal ![b₀₁, b₀₂, b₀₃]) ↔
      1 - b₀₁ * b₀₃ ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp [threeNodeLambda_def, Matrix.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  ring_nf

private lemma inv_lowerTriangular_of_unit_diag {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : L.IsLowerTriangular) (hdet : IsUnit L.det) (hdiag : ∀ k : Fin N, L k k = 1) :
    L⁻¹.IsLowerTriangular := by
  have hmul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hdet
  have hrec : ∀ (m : ℕ) (i j : Fin N), i.1 = m → i < j → L⁻¹ i j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i j him hij
      have h0 : (L * L⁻¹) i j = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_lt hij)]
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at h0
      · rwa [hdiag i, one_mul] at h0
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [ih k.1 (him ▸ hlt) k j rfl (lt_trans hlt hij), mul_zero]
        · rw [hL hgt, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
  exact fun i j hij ↦ hrec i.1 i j rfl hij

private lemma inv_diag_eq_one_of_unit_diag {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : L.IsLowerTriangular) (hdet : IsUnit L.det) (hdiag : ∀ k : Fin N, L k k = 1)
    (k : Fin N) :
    L⁻¹ k k = 1 := by
  have hinv : L⁻¹.IsLowerTriangular := inv_lowerTriangular_of_unit_diag hL hdet hdiag
  have hmul : (L * L⁻¹) k k = 1 := by
    rw [Matrix.mul_nonsing_inv L hdet, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single k] at hmul
  · rwa [hdiag k, one_mul] at hmul
  · intro m _ hmk
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · rw [hinv hlt, mul_zero]
    · rw [hL hgt, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

private lemma inv_cSeq_mul_isLowerTriangular (p : ARMAXNodeParams) (N : ℕ) (coeff : ℕ → ℝ) :
    ((causalToeplitz N (cSeq p))⁻¹ * causalToeplitz N coeff).IsLowerTriangular := by
  have hTcDet : IsUnit (causalToeplitz N (cSeq p)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_causalToeplitz_cSeq p N)
  have hinv : (causalToeplitz N (cSeq p))⁻¹.IsLowerTriangular :=
    inv_lowerTriangular_of_unit_diag (isLowerTriangular_causalToeplitz N (cSeq p)) hTcDet
      (fun k ↦ by simp)
  intro i j hij
  have hij' : i < j := hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i < k
  · rw [hinv hik, zero_mul]
  · rw [causalToeplitz_apply_of_lt coeff (lt_of_le_of_lt (not_lt.mp hik) hij'), mul_zero]

private lemma inv_cSeq_mul_diag (p : ARMAXNodeParams) (N : ℕ) (coeff : ℕ → ℝ) (k : Fin N) :
    ((causalToeplitz N (cSeq p))⁻¹ * causalToeplitz N coeff) k k = coeff 0 := by
  have hTcDet : IsUnit (causalToeplitz N (cSeq p)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_causalToeplitz_cSeq p N)
  have hinv : (causalToeplitz N (cSeq p))⁻¹.IsLowerTriangular :=
    inv_lowerTriangular_of_unit_diag (isLowerTriangular_causalToeplitz N (cSeq p)) hTcDet
      (fun m ↦ by simp)
  have hinvDiag : (causalToeplitz N (cSeq p))⁻¹ k k = 1 :=
    inv_diag_eq_one_of_unit_diag (isLowerTriangular_causalToeplitz N (cSeq p)) hTcDet
      (fun m ↦ by simp) k
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [hinvDiag]
  · intro m _ hmk
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · rw [causalToeplitz_apply_of_lt coeff hlt, mul_zero]
    · rw [hinv hgt, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

private lemma nodeTy_eq (p : ARMAXNodeParams) (N : ℕ) :
    nodeTy p N = (causalToeplitz N (cSeq p))⁻¹ * causalToeplitz N (aSeq p) := by
  have hTcDet : IsUnit (causalToeplitz N (cSeq p)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_causalToeplitz_cSeq p N)
  ext i j
  have hv : nodeTy p N *ᵥ Pi.single j 1 =
      ((causalToeplitz N (cSeq p))⁻¹ * causalToeplitz N (aSeq p)) *ᵥ Pi.single j 1 := by
    have hrec := (satisfiesARMAXRecursion_iff_normalized p (Pi.single j 1) 0
      (nodeTy p N *ᵥ Pi.single j 1)).mpr (by simp)
    have htoep := (satisfiesARMAXRecursion_iff_toeplitz p (Pi.single j 1) 0
      (nodeTy p N *ᵥ Pi.single j 1)).mp hrec
    simp only [Matrix.mulVec_zero, zero_add] at htoep
    have hmul := congrArg ((causalToeplitz N (cSeq p))⁻¹ *ᵥ ·) htoep.symm
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTcDet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at hmul
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hv i

private lemma nodeTu_eq (p : ARMAXNodeParams) (N : ℕ) :
    nodeTu p N = (causalToeplitz N (cSeq p))⁻¹ * causalToeplitz N (bSeq p) := by
  have hTcDet : IsUnit (causalToeplitz N (cSeq p)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_causalToeplitz_cSeq p N)
  ext i j
  have hv : nodeTu p N *ᵥ Pi.single j 1 =
      ((causalToeplitz N (cSeq p))⁻¹ * causalToeplitz N (bSeq p)) *ᵥ Pi.single j 1 := by
    have hrec := (satisfiesARMAXRecursion_iff_normalized p 0 (Pi.single j 1)
      (-(nodeTu p N *ᵥ Pi.single j 1))).mpr (by simp)
    have htoep := (satisfiesARMAXRecursion_iff_toeplitz p 0 (Pi.single j 1)
      (-(nodeTu p N *ᵥ Pi.single j 1))).mp hrec
    simp only [Matrix.mulVec_zero, Matrix.mulVec_neg] at htoep
    have htoep' : causalToeplitz N (bSeq p) *ᵥ Pi.single j 1 =
        causalToeplitz N (cSeq p) *ᵥ (nodeTu p N *ᵥ Pi.single j 1) := by
      ext k
      have hk := congrFun htoep k
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hk
      linarith
    have hmul := congrArg ((causalToeplitz N (cSeq p))⁻¹ *ᵥ ·) htoep'.symm
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTcDet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at hmul
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hv i

private lemma nodeTy_isLowerTriangular (p : ARMAXNodeParams) (N : ℕ) :
    (nodeTy p N).IsLowerTriangular := by
  rw [nodeTy_eq]
  exact inv_cSeq_mul_isLowerTriangular p N (aSeq p)

private lemma nodeTu_isLowerTriangular (p : ARMAXNodeParams) (N : ℕ) :
    (nodeTu p N).IsLowerTriangular := by
  rw [nodeTu_eq]
  exact inv_cSeq_mul_isLowerTriangular p N (bSeq p)

private lemma nodeTy_diag (p : ARMAXNodeParams) (N : ℕ) (k : Fin N) :
    nodeTy p N k k = 1 := by
  rw [nodeTy_eq, inv_cSeq_mul_diag, aSeq_zero]

private lemma nodeTu_diag (p : ARMAXNodeParams) (N : ℕ) (k : Fin N) :
    nodeTu p N k k = bSeq p 0 := by
  rw [nodeTu_eq, inv_cSeq_mul_diag]

private lemma networkTu_mul_kronecker_apply {M N : ℕ} (nodes : Fin M → ARMAXNodeParams)
    (Λ : Matrix (Fin M) (Fin M) ℝ) (ik jk : Fin M × Fin N) :
    (networkTu nodes N * (Λ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) ik jk =
      nodeTu (nodes ik.1) N ik.2 jk.2 * Λ ik.1 jk.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [networkTu_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ik.1]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single jk.2]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hnot
      exact absurd (Finset.mem_univ jk.2) hnot
  · intro i _ hi
    simp [Ne.symm hi]
  · intro hnot
    exact absurd (Finset.mem_univ ik.1) hnot

private def fiberEquiv {N M : ℕ} (k : (Fin N)ᵒᵈ) :
    { a : Fin N × Fin M // (OrderDual.toDual ∘ Prod.fst) a = k } ≃ Fin M where
  toFun a := a.1.2
  invFun i := ⟨(OrderDual.ofDual k, i), rfl⟩
  left_inv a := by
    rcases a with ⟨⟨k', i⟩, h⟩
    cases h
    rfl
  right_inv _ := rfl

private lemma fiberEquiv_symm_apply {N M : ℕ} (k : (Fin N)ᵒᵈ) (i : Fin M) :
    ((fiberEquiv k).symm i).1 = (OrderDual.ofDual k, i) := rfl

/-- Connection between `isUnit_networkSystemMatrix_iff` from `DynamicNetwork` and the static
three-node loop-gain criterion `1 - b₀₁ b₀₃ ≠ 0` over any positive horizon `N > 0`. -/
theorem threeNode_isUnit_networkSystemMatrix_iff {N nₒ nₘ : ℕ} (hN : 0 < N)
    (nodes : Fin 3 → ARMAXNodeParams)
    (σ : (Fin 3 × Fin N) ⊕ (Fin 3 × Fin N) ≃ Fin nₒ ⊕ Fin nₘ) :
    IsUnit ((networkSystemMatrix nodes threeNodeLambda σ).submatrix id σ) ↔
      1 - (nodes 0).b 0 * (nodes 2).b 0 ≠ 0 := by
  rw [isUnit_networkSystemMatrix_iff, Matrix.isUnit_iff_isUnit_det]
  let e := Equiv.prodComm (Fin 3) (Fin N)
  let W : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
    Matrix.reindex e e (networkTy nodes N - networkTu nodes N * (threeNodeLambda ⊗ₖ 1))
  have hdetW : W.det =
      (networkTy nodes N - networkTu nodes N * (threeNodeLambda ⊗ₖ 1)).det :=
    Matrix.det_reindex_self e _
  have htri : W.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
    intro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hk
    have hk' : k₁ < k₂ := OrderDual.toDual_lt_toDual.mp hk
    dsimp only [W, e]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, Matrix.sub_apply]
    rw [networkTy_apply, networkTu_mul_kronecker_apply,
      nodeTy_isLowerTriangular (nodes i₁) N hk', nodeTu_isLowerTriangular (nodes i₁) N hk']
    simp
  have hblock : ∀ k : (Fin N)ᵒᵈ,
      (W.toSquareBlock (OrderDual.toDual ∘ Prod.fst) k).det =
        (1 - Matrix.diagonal ![(nodes 0).b 0, (nodes 1).b 0, (nodes 2).b 0] *
          threeNodeLambda).det := by
    intro k
    rw [← Matrix.det_reindex_self (fiberEquiv k)]
    congr 1
    ext i₁ i₂
    dsimp only [W, e, Matrix.toSquareBlock_def]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      fiberEquiv_symm_apply, fiberEquiv_symm_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, Matrix.sub_apply]
    rw [networkTy_apply, networkTu_mul_kronecker_apply, nodeTy_diag, nodeTu_diag,
      bSeq_of_lt _ (Nat.zero_lt_succ _)]
    fin_cases i₁ <;> fin_cases i₂ <;> simp [threeNodeLambda_def]
  have himg :
      (Finset.univ : Finset (Fin N × Fin 3)).image (OrderDual.toDual ∘ Prod.fst) = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and, iff_true]
    exact ⟨(OrderDual.ofDual k, 0), rfl⟩
  rw [← hdetW, Matrix.BlockTriangular.det htri, himg]
  simp only [hblock, Finset.prod_const, Finset.card_univ, Fintype.card_orderDual, Fintype.card_fin]
  have hdet3 : (1 - Matrix.diagonal ![(nodes 0).b 0, (nodes 1).b 0, (nodes 2).b 0] *
      threeNodeLambda).det =
      1 - (nodes 0).b 0 * (nodes 2).b 0 := by
    rw [Matrix.det_fin_three]
    simp [threeNodeLambda_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hdet3, isUnit_iff_ne_zero]
  exact pow_ne_zero_iff hN.ne'

private def threeNodeToPartial (N : ℕ) :
    (Fin 3 × Fin N) ⊕ (Fin 3 × Fin N) → Fin N ⊕ (Fin 5 × Fin N)
  | Sum.inl (i, k) => Sum.inr (⟨i.1, by omega⟩, k)
  | Sum.inr (i, k) =>
      if h : i = 2 then Sum.inl k
      else Sum.inr (⟨3 + i.1, by have := i.2; fin_cases i <;> simp at h ⊢⟩, k)

private def partialToThreeNode (N : ℕ) :
    Fin N ⊕ (Fin 5 × Fin N) → (Fin 3 × Fin N) ⊕ (Fin 3 × Fin N)
  | Sum.inl k => Sum.inr (2, k)
  | Sum.inr (j, k) =>
      if h : j.1 < 3 then Sum.inl (⟨j.1, h⟩, k)
      else Sum.inr (⟨j.1 - 3, by omega⟩, k)

/-- Partial-measurement partition equivalence for Section 5 isolating the single observed node
input `x_o = (u³)` (`Sum.inl k`) from the five missing trajectories `(y¹, y², y³, u¹, u²)`
(`Sum.inr (j, k)`). -/
def threeNodePartialObsEquiv (N : ℕ) :
    (Fin 3 × Fin N) ⊕ (Fin 3 × Fin N) ≃ Fin N ⊕ (Fin 5 × Fin N) where
  toFun := threeNodeToPartial N
  invFun := partialToThreeNode N
  left_inv x := by
    rcases x with ⟨i, k⟩ | ⟨i, k⟩
    · simp [threeNodeToPartial, partialToThreeNode]
    · fin_cases i <;> simp [threeNodeToPartial, partialToThreeNode]
  right_inv x := by
    rcases x with k | ⟨j, k⟩
    · simp [threeNodeToPartial, partialToThreeNode]
    · fin_cases j <;> simp [threeNodeToPartial, partialToThreeNode]

/-- `threeNodePartialObsEquiv` maps `u³_k = Sum.inr (2, k)` to the observed coordinate
`Sum.inl k`. -/
@[simp]
theorem threeNodePartialObsEquiv_apply_u3 (N : ℕ) (k : Fin N) :
    threeNodePartialObsEquiv N (Sum.inr (2, k)) = Sum.inl k := by
  simp [threeNodePartialObsEquiv, threeNodeToPartial]

end ThreeNodeTopology

/-! ### 2. Hurwitz Stability of Continuous-Time Benchmark Subsystems -/

section HurwitzStability

/-- A real polynomial is Hurwitz if every complex root has strictly negative real part. -/
@[expose] def IsHurwitz (p : Polynomial ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0

/-- Definitional unfolding of `IsHurwitz`. -/
theorem isHurwitz_def (p : Polynomial ℝ) :
    IsHurwitz p ↔ ∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0 := Iff.rfl

/-- Hurwitz stability of the denominator `(s + 2)²` of `G¹(s) = 0.5 / (s + 2)²`. -/
theorem hurwitz_benchmarkDen1 :
    IsHurwitz ((Polynomial.X + Polynomial.C 2) ^ 2) := by
  intro z hz
  simp only [map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hz
  norm_num at hz
  have hre : (z + 2).re = 0 := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.re_ofNat] at hre
  linarith

/-- Hurwitz stability of the denominator `s² + 2s + 3/4` of `G²(s) = 1 / (s² + 2s + 0.75)`. -/
theorem hurwitz_benchmarkDen2 :
    IsHurwitz (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C (3 / 4)) := by
  intro z hz
  simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hz
  norm_num at hz
  have hfac : (z + 1 / 2) * (z + 3 / 2) = 0 := by
    linear_combination hz
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hre : (z + 1 / 2).re = 0 := congrArg Complex.re h1
    norm_num at hre
    linarith
  · have hre : (z + 3 / 2).re = 0 := congrArg Complex.re h2
    norm_num at hre
    linarith

/-- Hurwitz stability of the denominator `(s + 1/2)²` of `G³(s) = 0.5 / (s + 0.5)²`. -/
theorem hurwitz_benchmarkDen3 :
    IsHurwitz ((Polynomial.X + Polynomial.C (1 / 2)) ^ 2) := by
  intro z hz
  simp only [map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hz
  norm_num at hz
  have hre : (z + 1 / 2).re = 0 := congrArg Complex.re hz
  norm_num at hre
  linarith

end HurwitzStability

/-! ### 3. Indirect Approach Transfer-Function and Polynomial Identities (Eqs. (15)–(18)) -/

section IndirectApproach

/-- Rational transfer function `num / den` in `RatFunc ℝ`. -/
@[expose] def tfRat (num den : Polynomial ℝ) : RatFunc ℝ :=
  algebraMap (Polynomial ℝ) (RatFunc ℝ) num / algebraMap (Polynomial ℝ) (RatFunc ℝ) den

/-- Definitional unfolding of `tfRat`. -/
theorem tfRat_def (num den : Polynomial ℝ) :
    tfRat num den =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) num /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) den := rfl

/-- Indirect denominator polynomial `Ā = A² (A¹ A³ - B¹ B³)` in eq. (16). -/
@[expose] def indirectBarA (A₁ B₁ A₂ A₃ B₃ : Polynomial ℝ) : Polynomial ℝ :=
  A₂ * (A₁ * A₃ - B₁ * B₃)

/-- Definitional unfolding of `indirectBarA`. -/
theorem indirectBarA_def (A₁ B₁ A₂ A₃ B₃ : Polynomial ℝ) :
    indirectBarA A₁ B₁ A₂ A₃ B₃ = A₂ * (A₁ * A₃ - B₁ * B₃) := rfl

/-- Indirect numerator polynomial `B̄¹ = B¹ A² A³` in eq. (16). -/
@[expose] def indirectBarB₁ (B₁ A₂ A₃ : Polynomial ℝ) : Polynomial ℝ :=
  B₁ * A₂ * A₃

/-- Definitional unfolding of `indirectBarB₁`. -/
theorem indirectBarB₁_def (B₁ A₂ A₃ : Polynomial ℝ) :
    indirectBarB₁ B₁ A₂ A₃ = B₁ * A₂ * A₃ := rfl

/-- Indirect numerator polynomial `B̄² = B¹ B² A³` in eq. (16). -/
@[expose] def indirectBarB₂ (B₁ B₂ A₃ : Polynomial ℝ) : Polynomial ℝ :=
  B₁ * B₂ * A₃

/-- Definitional unfolding of `indirectBarB₂`. -/
theorem indirectBarB₂_def (B₁ B₂ A₃ : Polynomial ℝ) :
    indirectBarB₂ B₁ B₂ A₃ = B₁ * B₂ * A₃ := rfl

/-- Indirect numerator polynomial `B̄³ = A¹ A² A³` in eq. (16). -/
@[expose] def indirectBarB₃ (A₁ A₂ A₃ : Polynomial ℝ) : Polynomial ℝ :=
  A₁ * A₂ * A₃

/-- Definitional unfolding of `indirectBarB₃`. -/
theorem indirectBarB₃_def (A₁ A₂ A₃ : Polynomial ℝ) :
    indirectBarB₃ A₁ A₂ A₃ = A₁ * A₂ * A₃ := rfl

private lemma algebraMap_ratFunc_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    algebraMap (Polynomial ℝ) (RatFunc ℝ) p ≠ 0 :=
  fun h ↦ hp (RatFunc.algebraMap_injective ℝ (h.trans (map_zero _).symm))

/-- Transfer-function loop elimination (eq. (15)): eliminating `y¹, y², y³, u¹, u²` from the
three-node network equations yields
`Δ u³ = G¹ r¹ + G¹ G₂ r₂ + r₃ + H¹ e¹ + G¹ H₂ e₂ + G¹ H₃ e³` where `Δ = 1 - G¹ G³`. -/
theorem indirect_transfer_elimination
    (G₁ G₂ G₃ H₁ H₂ H₃ Δ y₁ y₂ y₃ u₁ u₂ u₃ r₁ r₂ r₃ e₁ e₂ e₃ : RatFunc ℝ)
    (hΔ : Δ = 1 - G₁ * G₃)
    (hy₁ : y₁ = G₁ * u₁ + H₁ * e₁)
    (hy₂ : y₂ = G₂ * u₂ + H₂ * e₂)
    (hy₃ : y₃ = G₃ * u₃ + H₃ * e₃)
    (hu₁ : u₁ = y₂ + y₃ + r₁)
    (hu₂ : u₂ = r₂)
    (hu₃ : u₃ = y₁ + r₃) :
    Δ * u₃ =
      G₁ * r₁ + G₁ * G₂ * r₂ + r₃ + H₁ * e₁ + G₁ * H₂ * e₂ + G₁ * H₃ * e₃ := by
  have hy₃' : G₃ * u₃ = y₃ - H₃ * e₃ := (sub_eq_of_eq_add hy₃).symm
  rw [hΔ]
  calc (1 - G₁ * G₃) * u₃
      = u₃ - G₁ * (G₃ * u₃) := by ring
    _ = (y₁ + r₃) - G₁ * (y₃ - H₃ * e₃) := by
          rw [hy₃', hu₃]
    _ = (G₁ * (y₂ + y₃ + r₁) + H₁ * e₁ + r₃) - G₁ * (y₃ - H₃ * e₃) := by
          rw [hy₁, hu₁]
    _ = (G₁ * ((G₂ * r₂ + H₂ * e₂) + y₃ + r₁) + H₁ * e₁ + r₃) - G₁ * (y₃ - H₃ * e₃) := by
          rw [hy₂, hu₂]
    _ = G₁ * r₁ + G₁ * G₂ * r₂ + r₃ + H₁ * e₁ + G₁ * H₂ * e₂ + G₁ * H₃ * e₃ := by ring

/-- Cleared-denominator polynomial identity (repaired eq. (16)) in `RatFunc ℝ`: multiplying eq. (15)
by `A¹ A² A³` yields `Ā u³ = B̄¹ r¹ + B̄² r² + B̄³ r³ + C¹ A² A³ e¹ + B¹ C² A³ e² + B¹ A² C³ e³`. -/
theorem indirect_polynomial_clearing
    (A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Polynomial ℝ)
    (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) (hA₃ : A₃ ≠ 0)
    (y₁ y₂ y₃ u₁ u₂ u₃ r₁ r₂ r₃ e₁ e₂ e₃ : RatFunc ℝ)
    (hy₁ : y₁ = tfRat B₁ A₁ * u₁ + tfRat C₁ A₁ * e₁)
    (hy₂ : y₂ = tfRat B₂ A₂ * u₂ + tfRat C₂ A₂ * e₂)
    (hy₃ : y₃ = tfRat B₃ A₃ * u₃ + tfRat C₃ A₃ * e₃)
    (hu₁ : u₁ = y₂ + y₃ + r₁)
    (hu₂ : u₂ = r₂)
    (hu₃ : u₃ = y₁ + r₃) :
    algebraMap (Polynomial ℝ) (RatFunc ℝ) (indirectBarA A₁ B₁ A₂ A₃ B₃) * u₃ =
      algebraMap (Polynomial ℝ) (RatFunc ℝ) (indirectBarB₁ B₁ A₂ A₃) * r₁ +
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (indirectBarB₂ B₁ B₂ A₃) * r₂ +
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (indirectBarB₃ A₁ A₂ A₃) * r₃ +
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (C₁ * A₂ * A₃) * e₁ +
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (B₁ * C₂ * A₃) * e₂ +
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (B₁ * A₂ * C₃) * e₃ := by
  have hA₁' : algebraMap (Polynomial ℝ) (RatFunc ℝ) A₁ ≠ 0 := algebraMap_ratFunc_ne_zero hA₁
  have hA₂' : algebraMap (Polynomial ℝ) (RatFunc ℝ) A₂ ≠ 0 := algebraMap_ratFunc_ne_zero hA₂
  have hA₃' : algebraMap (Polynomial ℝ) (RatFunc ℝ) A₃ ≠ 0 := algebraMap_ratFunc_ne_zero hA₃
  have h15 := indirect_transfer_elimination
    (tfRat B₁ A₁) (tfRat B₂ A₂) (tfRat B₃ A₃)
    (tfRat C₁ A₁) (tfRat C₂ A₂) (tfRat C₃ A₃)
    (1 - tfRat B₁ A₁ * tfRat B₃ A₃)
    y₁ y₂ y₃ u₁ u₂ u₃ r₁ r₂ r₃ e₁ e₂ e₃ rfl hy₁ hy₂ hy₃ hu₁ hu₂ hu₃
  have hmul := congrArg
    (fun z ↦ algebraMap (Polynomial ℝ) (RatFunc ℝ) (A₁ * A₂ * A₃) * z) h15
  simp only [indirectBarA_def, indirectBarB₁_def, indirectBarB₂_def, indirectBarB₃_def,
    tfRat_def, map_mul, map_sub] at hmul ⊢
  field_simp [hA₁', hA₂', hA₃'] at hmul ⊢
  linear_combination hmul

/-- Direct polynomial-ring version of the cleared-denominator elimination identity (repaired
eq. (16)) for polynomial trajectories in `Polynomial ℝ`. -/
theorem indirect_polynomial_clearing_poly
    (A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ y₁ y₂ y₃ u₁ u₂ u₃ r₁ r₂ r₃ e₁ e₂ e₃ : Polynomial ℝ)
    (hy₁ : A₁ * y₁ = B₁ * u₁ + C₁ * e₁)
    (hy₂ : A₂ * y₂ = B₂ * u₂ + C₂ * e₂)
    (hy₃ : A₃ * y₃ = B₃ * u₃ + C₃ * e₃)
    (hu₁ : u₁ = y₂ + y₃ + r₁)
    (hu₂ : u₂ = r₂)
    (hu₃ : u₃ = y₁ + r₃) :
    indirectBarA A₁ B₁ A₂ A₃ B₃ * u₃ =
      indirectBarB₁ B₁ A₂ A₃ * r₁ +
        indirectBarB₂ B₁ B₂ A₃ * r₂ +
        indirectBarB₃ A₁ A₂ A₃ * r₃ +
        (C₁ * A₂ * A₃) * e₁ +
        (B₁ * C₂ * A₃) * e₂ +
        (B₁ * A₂ * C₃) * e₃ := by
  have hy₃' : B₃ * u₃ = A₃ * y₃ - C₃ * e₃ := (sub_eq_of_eq_add hy₃).symm
  calc indirectBarA A₁ B₁ A₂ A₃ B₃ * u₃
      = A₂ * A₃ * (A₁ * u₃) - B₁ * A₂ * (B₃ * u₃) := by
          rw [indirectBarA_def]; ring
    _ = A₂ * A₃ * (A₁ * (y₁ + r₃)) - B₁ * A₂ * (A₃ * y₃ - C₃ * e₃) := by
          rw [hy₃', hu₃]
    _ = A₂ * A₃ * (B₁ * (y₂ + y₃ + r₁) + C₁ * e₁ + A₁ * r₃) -
          B₁ * A₂ * (A₃ * y₃ - C₃ * e₃) := by
          rw [mul_add, hy₁, hu₁]
    _ = A₃ * (B₁ * (A₂ * y₂) + B₁ * A₂ * (y₃ + r₁)) +
          A₂ * A₃ * (C₁ * e₁ + A₁ * r₃) - B₁ * A₂ * (A₃ * y₃ - C₃ * e₃) := by
          ring
    _ = A₃ * (B₁ * (B₂ * r₂ + C₂ * e₂) + B₁ * A₂ * (y₃ + r₁)) +
          A₂ * A₃ * (C₁ * e₁ + A₁ * r₃) - B₁ * A₂ * (A₃ * y₃ - C₃ * e₃) := by
          rw [hy₂, hu₂]
    _ = indirectBarB₁ B₁ A₂ A₃ * r₁ + indirectBarB₂ B₁ B₂ A₃ * r₂ +
          indirectBarB₃ A₁ A₂ A₃ * r₃ + (C₁ * A₂ * A₃) * e₁ +
          (B₁ * C₂ * A₃) * e₂ + (B₁ * A₂ * C₃) * e₃ := by
          rw [indirectBarB₁_def, indirectBarB₂_def, indirectBarB₃_def]; ring

/-- Recovery of the three subsystem transfer functions from the identified indirect polynomials
(eq. (18)): `B̄¹/B̄³ = B¹/A¹`, `B̄²/B̄¹ = B²/A²`, and `(B̄³ - Ā)/B̄¹ = B³/A³`. -/
theorem indirect_module_recovery
    (A₁ B₁ A₂ B₂ A₃ B₃ : Polynomial ℝ)
    (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) (hA₃ : A₃ ≠ 0) (hB₁ : B₁ ≠ 0) :
    tfRat (indirectBarB₁ B₁ A₂ A₃) (indirectBarB₃ A₁ A₂ A₃) = tfRat B₁ A₁ ∧
      tfRat (indirectBarB₂ B₁ B₂ A₃) (indirectBarB₁ B₁ A₂ A₃) = tfRat B₂ A₂ ∧
      tfRat (indirectBarB₃ A₁ A₂ A₃ - indirectBarA A₁ B₁ A₂ A₃ B₃)
        (indirectBarB₁ B₁ A₂ A₃) = tfRat B₃ A₃ := by
  have hA₁' : algebraMap (Polynomial ℝ) (RatFunc ℝ) A₁ ≠ 0 := algebraMap_ratFunc_ne_zero hA₁
  have hA₂' : algebraMap (Polynomial ℝ) (RatFunc ℝ) A₂ ≠ 0 := algebraMap_ratFunc_ne_zero hA₂
  have hA₃' : algebraMap (Polynomial ℝ) (RatFunc ℝ) A₃ ≠ 0 := algebraMap_ratFunc_ne_zero hA₃
  have hB₁' : algebraMap (Polynomial ℝ) (RatFunc ℝ) B₁ ≠ 0 := algebraMap_ratFunc_ne_zero hB₁
  refine ⟨?_, ?_, ?_⟩
  · simp only [tfRat_def, indirectBarB₁_def, indirectBarB₃_def, map_mul]
    field_simp [hA₁', hA₂', hA₃']
  · simp only [tfRat_def, indirectBarB₂_def, indirectBarB₁_def, map_mul]
    field_simp [hB₁', hA₂', hA₃']
  · simp only [tfRat_def, indirectBarB₃_def, indirectBarA_def, indirectBarB₁_def,
      map_sub, map_mul]
    field_simp [hB₁', hA₂', hA₃']
    ring

private lemma coeff_mul_four_of_deg_le_two {P Q : Polynomial ℝ}
    (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2) :
    (P * Q).coeff 4 = P.coeff 2 * Q.coeff 2 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (2, 2)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (fun h1 : x.1 = 2 ↦ hne (Prod.ext h1 (by omega))) with hlt | hgt
    · have h2 : 2 < x.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt), zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (by decide : 2 + 2 = 4)) hnot

/-- Degree bounds and exact leading degrees for the indirect ARMAX polynomials (lines 507–514)
when `A¹, A², A³` are monic of degree `2`, `deg Bⁱ ≤ 2`, `Cⁱ = 1`, and `1 - b₀¹ b₀³ ≠ 0`:
`deg Ā = deg B̄³ = 6`, `deg B̄¹, deg B̄² ≤ 6`, `deg(A² A³) = 4`, and
`deg(B¹ A³), deg(B¹ A²) ≤ 4`. -/
theorem indirect_polynomial_degrees
    {A₁ B₁ A₂ B₂ A₃ B₃ : Polynomial ℝ}
    (hA₁_monic : A₁.Monic) (hA₁_deg : A₁.natDegree = 2)
    (hA₂_monic : A₂.Monic) (hA₂_deg : A₂.natDegree = 2)
    (hA₃_monic : A₃.Monic) (hA₃_deg : A₃.natDegree = 2)
    (hB₁_deg : B₁.natDegree ≤ 2)
    (hB₂_deg : B₂.natDegree ≤ 2)
    (hB₃_deg : B₃.natDegree ≤ 2)
    (hLoop : 1 - B₁.coeff 2 * B₃.coeff 2 ≠ 0) :
    (indirectBarA A₁ B₁ A₂ A₃ B₃).natDegree = 6 ∧
      (indirectBarB₃ A₁ A₂ A₃).natDegree = 6 ∧
      (indirectBarB₁ B₁ A₂ A₃).natDegree ≤ 6 ∧
      (indirectBarB₂ B₁ B₂ A₃).natDegree ≤ 6 ∧
      (A₂ * A₃).natDegree = 4 ∧
      (B₁ * A₃).natDegree ≤ 4 ∧
      (B₁ * A₂).natDegree ≤ 4 := by
  have hA₁_ne : A₁ ≠ 0 := hA₁_monic.ne_zero
  have hA₂_ne : A₂ ≠ 0 := hA₂_monic.ne_zero
  have hA₃_ne : A₃ ≠ 0 := hA₃_monic.ne_zero
  have hA₁A₃_monic : (A₁ * A₃).Monic := hA₁_monic.mul hA₃_monic
  have hA₁A₃_deg : (A₁ * A₃).natDegree = 4 := by
    rw [Polynomial.natDegree_mul hA₁_ne hA₃_ne, hA₁_deg, hA₃_deg]
  have hA₁A₃_coeff : (A₁ * A₃).coeff 4 = 1 := by
    rw [← hA₁A₃_deg]
    exact hA₁A₃_monic.leadingCoeff
  have hB₁B₃_deg : (B₁ * B₃).natDegree ≤ 4 :=
    (Polynomial.natDegree_mul_le).trans (by omega)
  have hB₁B₃_coeff : (B₁ * B₃).coeff 4 = B₁.coeff 2 * B₃.coeff 2 :=
    coeff_mul_four_of_deg_le_two hB₁_deg hB₃_deg
  have hdiff_coeff : (A₁ * A₃ - B₁ * B₃).coeff 4 ≠ 0 := by
    rw [Polynomial.coeff_sub, hA₁A₃_coeff, hB₁B₃_coeff]
    exact hLoop
  have hdiff_ne : A₁ * A₃ - B₁ * B₃ ≠ 0 := fun h ↦ hdiff_coeff (by simp [h])
  have hdiff_deg : (A₁ * A₃ - B₁ * B₃).natDegree = 4 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hdiff_coeff)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hA₁A₃_deg.le hB₁B₃_deg)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [indirectBarA_def, Polynomial.natDegree_mul hA₂_ne hdiff_ne, hA₂_deg, hdiff_deg]
  · rw [indirectBarB₃_def, Polynomial.natDegree_mul (mul_ne_zero hA₁_ne hA₂_ne) hA₃_ne,
      Polynomial.natDegree_mul hA₁_ne hA₂_ne, hA₁_deg, hA₂_deg, hA₃_deg]
  · rw [indirectBarB₁_def]
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add ((Polynomial.natDegree_mul_le).trans (by omega)) hA₃_deg.le)
  · rw [indirectBarB₂_def]
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add ((Polynomial.natDegree_mul_le).trans (by omega)) hA₃_deg.le)
  · rw [Polynomial.natDegree_mul hA₂_ne hA₃_ne, hA₂_deg, hA₃_deg]
  · exact (Polynomial.natDegree_mul_le).trans (by omega)
  · exact (Polynomial.natDegree_mul_le).trans (by omega)

end IndirectApproach

/-! ### 4. Goodness-of-Fit Metric (Section 5.3, Eq. (19)) -/

section GoodnessOfFit

/-- Constant mean vector `𝟏 x̄` in `ℝⁿ` whose coordinates all equal `(∑ i, x i) / n`. -/
@[expose] def meanVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (∑ i : Fin n, x i) / (n : ℝ))

/-- Definitional unfolding of `meanVec`. -/
theorem meanVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    meanVec x = WithLp.toLp 2 (fun _ : Fin n ↦ (∑ i : Fin n, x i) / (n : ℝ)) := rfl

/-- Coordinate projection of `meanVec`. -/
@[simp]
theorem meanVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    meanVec x i = (∑ j : Fin n, x j) / (n : ℝ) := rfl

/-- Goodness-of-fit metric `fit(x̂) = 1 - ‖x̂ - x^ref‖₂ / ‖x̂ - 𝟏 x̄^ref‖₂` (eq. (19)). -/
@[expose] def signalFit {n : ℕ} (xHat xRef : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - ‖xHat - xRef‖ / ‖xHat - meanVec xRef‖

/-- Definitional unfolding of `signalFit`. -/
theorem signalFit_def {n : ℕ} (xHat xRef : EuclideanSpace ℝ (Fin n)) :
    signalFit xHat xRef = 1 - ‖xHat - xRef‖ / ‖xHat - meanVec xRef‖ := rfl

/-- Perfect reconstruction `x̂ = x^ref` achieves `signalFit x^ref x^ref = 1` whenever
`x^ref ≠ 𝟏 x̄^ref`. -/
theorem signalFit_self_eq_one {n : ℕ} {xRef : EuclideanSpace ℝ (Fin n)}
    (hx : xRef ≠ meanVec xRef) :
    signalFit xRef xRef = 1 := by
  have hne : ‖xRef - meanVec xRef‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have h1 : ‖xRef - meanVec xRef‖ / ‖xRef - meanVec xRef‖ = 1 := div_self hne
  rw [signalFit_def, sub_self, norm_zero, zero_div]
  linarith

/-- Upper bound `signalFit x̂ x^ref ≤ 1` for all vectors `x̂, x^ref ∈ ℝⁿ`. -/
theorem signalFit_le_one {n : ℕ} (xHat xRef : EuclideanSpace ℝ (Fin n)) :
    signalFit xHat xRef ≤ 1 := by
  rw [signalFit_def]
  exact sub_le_self 1 (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Characterization of unit fit: when `x̂ ≠ 𝟏 x̄^ref`, `signalFit x̂ x^ref = 1 ↔ x̂ = x^ref`. -/
theorem signalFit_eq_one_iff {n : ℕ} {xHat xRef : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ≠ meanVec xRef) :
    signalFit xHat xRef = 1 ↔ xHat = xRef := by
  have hne : ‖xHat - meanVec xRef‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxHat)
  rw [signalFit_def, sub_eq_self, div_eq_zero_iff, or_iff_left hne, norm_eq_zero, sub_eq_zero]

end GoodnessOfFit

/-! ### 5. Compiling Genuine-Carrier Counterexamples for `README.md#formalization-notes` -/

section ErrataWitnesses

/-- Observed-column block `Φ_o = [1; 0]` of the `2 × 2` identity witness `Φ = I₂`. -/
@[expose] def erratumPhiO : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with | Sum.inl _ => 1 | Sum.inr _ => 0

/-- Missing-column block `Φ_m = [0; 1]` of the `2 × 2` identity witness `Φ = I₂`. -/
@[expose] def erratumPhiM : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with | Sum.inl _ => 0 | Sum.inr _ => 1

/-- Concatenating `erratumPhiO` and `erratumPhiM` yields the `2 × 2` identity matrix. -/
theorem erratum_fromCols_eq_one :
    Matrix.fromCols erratumPhiO erratumPhiM =
      (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [erratumPhiO, erratumPhiM]

/-- The `2 × 2` witness matrix `[Φ_o Φ_m] = I₂` is nonsingular. -/
theorem erratum_isUnit_fromCols :
    IsUnit (Matrix.fromCols erratumPhiO erratumPhiM) := by
  rw [erratum_fromCols_eq_one]
  exact isUnit_one

/-- Counterexample witness for `README.md#formalization-notes` (Section 2, eq. (2)): on the
nonsingular `2 × 2`
linear-Gaussian model `Φ = I₂` (`m = 2`, `n_o = 1`, `n_m = 1`, `Γ = 0`, `x_o = 0`), the difference
between `paperNegLogLik` (which uses `(m / 2) ln λ`) and `exactMarginalNegLogLik` (which uses
`(n_o / 2) ln λ`) is `(1 / 2) ln λ - (1 / 2) ln(2π)`, taking distinct values at `λ = 1` and
`λ = exp 2` rather than differing by a `λ`-independent constant. -/
theorem erratum_negLogLik_not_additive_constant :
    paperNegLogLik 2 erratumPhiO erratumPhiM 0 0 (Real.exp 2) -
        exactMarginalNegLogLik erratumPhiO erratumPhiM 0 0 (Real.exp 2) ≠
      paperNegLogLik 2 erratumPhiO erratumPhiM 0 0 1 -
        exactMarginalNegLogLik erratumPhiO erratumPhiM 0 0 1 := by
  have hΦ := erratum_isUnit_fromCols
  have h2 := paperNegLogLik_sub_exactMarginalNegLogLik hΦ 0 0 (Real.exp 2)
  have h1 := paperNegLogLik_sub_exactMarginalNegLogLik hΦ 0 0 1
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.reduceAdd, Nat.cast_one,
    Real.log_exp, Real.log_one, mul_zero, zero_sub] at h2 h1
  intro hEq
  rw [h2, h1] at hEq
  linarith

/-- Density-level formulation of `erratum_negLogLik_not_additive_constant` comparing
`paperNegLogLik` directly against `-Real.log (multivariateGaussianPDFReal ...)` at `λ = 1 > 0`
and `λ = exp 2 > 0`. -/
theorem erratum_negLogLik_sub_neg_log_pdf_not_constant :
    paperNegLogLik 2 erratumPhiO erratumPhiM 0 0 (Real.exp 2) -
        (-Real.log (multivariateGaussianPDFReal
          (marginalMeanObs erratumPhiO erratumPhiM 0)
          ((Real.exp 2) • (erratumPhiOᵀ * orthProjComplement erratumPhiM * erratumPhiO)⁻¹) 0)) ≠
      paperNegLogLik 2 erratumPhiO erratumPhiM 0 0 1 -
        (-Real.log (multivariateGaussianPDFReal
          (marginalMeanObs erratumPhiO erratumPhiM 0)
          ((1 : ℝ) • (erratumPhiOᵀ * orthProjComplement erratumPhiM * erratumPhiO)⁻¹) 0)) := by
  have hΦ := erratum_isUnit_fromCols
  rw [← exactMarginalNegLogLik_eq_neg_log_pdf hΦ 0 (Real.exp_pos 2) 0,
    ← exactMarginalNegLogLik_eq_neg_log_pdf hΦ 0 zero_lt_one 0]
  exact erratum_negLogLik_not_additive_constant

/-- Counterexample witness for `README.md#formalization-notes` (Section 5.2, eq. (16)): for monic
degree-2
polynomials `A¹ = A² = A³ = X²`, `B¹ = 1`, `C² = 1` and disturbances `e² = 1`, `e³ = 0`, the true
cleared-denominator disturbance term `(B¹ C² A³) e² = X²` from eq. (15) is nonzero whereas the
printed term `(B¹ C² A³) e³ = 0` vanishes. -/
theorem erratum_indirect_noise_term_discrepancy :
    let A₁ : Polynomial ℝ := Polynomial.X ^ 2
    let A₂ : Polynomial ℝ := Polynomial.X ^ 2
    let A₃ : Polynomial ℝ := Polynomial.X ^ 2
    let B₁ : Polynomial ℝ := 1
    let C₂ : Polynomial ℝ := 1
    let e₂ : Polynomial ℝ := 1
    let e₃ : Polynomial ℝ := 0
    A₁.Monic ∧ A₁.natDegree = 2 ∧
      A₂.Monic ∧ A₂.natDegree = 2 ∧
      A₃.Monic ∧ A₃.natDegree = 2 ∧
      (B₁ * C₂ * A₃) * e₂ = Polynomial.X ^ 2 ∧
      (B₁ * C₂ * A₃) * e₃ = 0 ∧
      (B₁ * C₂ * A₃) * e₂ ≠ (B₁ * C₂ * A₃) * e₃ := by
  dsimp only
  refine ⟨Polynomial.monic_X_pow 2, Polynomial.natDegree_X_pow 2,
    Polynomial.monic_X_pow 2, Polynomial.natDegree_X_pow 2,
    Polynomial.monic_X_pow 2, Polynomial.natDegree_X_pow 2,
    by simp, by simp, ?_⟩
  simp [pow_ne_zero 2 Polynomial.X_ne_zero]

end ErrataWitnesses

end

end

end Papers.arxiv_2311_00369
