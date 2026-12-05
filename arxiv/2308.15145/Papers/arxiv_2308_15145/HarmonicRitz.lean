module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   "Limited memory gradient methods for unconstrained optimization", arXiv:2308.15145v1,
   https://arxiv.org/abs/2308.15145v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15145.SecantPerturbation
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import PaperLib.Analysis.Toeplitz.Basic

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Harmonic Rayleigh–Ritz Extraction, Pentadiagonality, and Least-Squares Secant Conditions

Formalization of Section 2.2 and Proposition 3(ii),(iii)
of Ferrandi and Hochstenbach: harmonic Galerkin equivalences, `[λ₁(A), λₙ(A)]` bounds, `m = 1`
BB2 reduction, Fletcher/Curtis–Guo factorizations and `P.IsBanded 2`, pivoted-QR/Cholesky/SVD
`A⁻¹` projections, Morgan's refined Rayleigh quotient, and Frobenius least-squares secant
conditions.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_15145

open Matrix

/-! ### Private Inner-Product, Spectral, and Projection Helpers -/

private lemma dotProduct_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u v : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

private lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h ↦ hv <| funext fun i ↦
    mul_self_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
      h.symm i (Finset.mem_univ _)

private lemma posDef_dotProduct_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (A *ᵥ v) := by simpa using hA.dotProduct_mulVec_pos hv

private lemma isUnit_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

private lemma injective_mulVec_of_orthonormalCols {n s : ℕ} {U : Matrix (Fin n) (Fin s) ℝ}
    (hU : Uᵀ * U = 1) : Function.Injective U.mulVec := fun _ _ hxy ↦ by
  simpa [Matrix.mulVec_mulVec, hU] using congrArg (Uᵀ *ᵥ ·) hxy

private lemma mulVec_ne_zero_of_orthonormalCols {n s : ℕ} {U : Matrix (Fin n) (Fin s) ℝ}
    (hU : Uᵀ * U = 1) {z : Fin s → ℝ} (hz : z ≠ 0) : U *ᵥ z ≠ 0 :=
  fun h0 ↦ hz (injective_mulVec_of_orthonormalCols hU (by rw [h0, Matrix.mulVec_zero]))

private lemma isUnit_invStepDiag_inv {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j, α j ≠ 0) :
    IsUnit (invStepDiag α)⁻¹ := by
  rw [invStepDiag_inv_eq_diagonal hα, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (hα j))

private lemma range_orthog_iff_transpose_mulVec_eq_zero {n m : ℕ}
    (Y : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) :
    (∀ y ∈ LinearMap.range Y.mulVecLin, y ⬝ᵥ v = 0) ↔ Yᵀ *ᵥ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h y ⟨u, hu⟩ ↦ by rw [← hu, mulVecLin_apply, dotProduct_comm,
    dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]⟩
  have hv := h _ ⟨Yᵀ *ᵥ v, rfl⟩
  rw [mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose] at hv
  by_contra h0; exact (dotProduct_self_pos h0).ne' hv

private lemma exists_rayleighQuotient_eq_eigenvaluesInc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ Matrix.rayleighQuotient A x = hH.eigenvaluesInc k := by
  let j := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k.rev
  let u := hH.eigenvectorBasis j; have hu1 : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have hu0 : u.ofLp ≠ 0 := fun h ↦ by
    rw [show u = 0 from WithLp.ofLp_injective 2 (by simpa using h), norm_zero] at hu1
    norm_num at hu1
  have hdot1 : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    simpa [dotProduct, sq, hu1] using (EuclideanSpace.norm_sq_eq u).symm
  refine ⟨u.ofLp, hu0, ?_⟩
  rw [rayleighQuotient_def, hH.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul,
    hdot1, mul_one, div_one]; dsimp only [IsHermitian.eigenvalues]
  rw [Equiv.symm_apply_apply, IsHermitian.eigenvaluesInc_def]

private lemma eigenvaluesInc_zero_pos_of_posDef {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨x, hx0, hrx⟩ :=
    exists_rayleighQuotient_eq_eigenvaluesInc hA.isHermitian ⟨0, Fintype.card_pos⟩
  rw [← hrx, rayleighQuotient_def]
  exact div_pos (posDef_dotProduct_pos hA hx0) (dotProduct_self_pos hx0)

private lemma rayleighQuotient_inv_mem_Icc {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) :
    Matrix.rayleighQuotient A⁻¹ x ∈ Set.Icc
      ((hA.isHermitian.eigenvaluesInc
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
      ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) := by
  set y := A⁻¹ *ᵥ x
  have hAy : A *ᵥ y = x := by
    rw [show y = A⁻¹ *ᵥ x from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_posDef hA)),
      one_mulVec]
  have hy0 : y ≠ 0 := fun hy ↦ hx (by rw [← hAy, hy, mulVec_zero])
  have hrq : Matrix.rayleighQuotient A⁻¹ x = (bb2InvStep A y)⁻¹ := by
    rw [rayleighQuotient_def, bb2InvStep_eq_harmonic hA.isHermitian.isSymm y, inv_div,
      show x ⬝ᵥ (A⁻¹ *ᵥ x) = y ⬝ᵥ (A *ᵥ y) by
        nth_rw 1 [← hAy]; exact dotProduct_comm _ _, hAy]
  obtain ⟨-, -, -, -, -, hbb12, hlam1, hlamn⟩ := bb1InvStep_eq_rayleighQuotient hA hy0
  rw [hrq]; exact ⟨inv_anti₀ (bb2InvStep_pos hA hy0) hlamn,
    inv_anti₀ (eigenvaluesInc_zero_pos_of_posDef hA) (hlam1.trans hbb12)⟩

private lemma harmonic_proj_spec {n s : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {U : Matrix (Fin n) (Fin s) ℝ} {H : Matrix (Fin s) (Fin s) ℝ}
    (hU : Uᵀ * U = 1) (heq : Uᵀ * A⁻¹ * U = H) :
    Uᵀ * A⁻¹ * U = H ∧ H.IsSymm ∧ H.PosDef ∧
      ∀ k : Fin (Fintype.card (Fin s)), ∃ hH : H.IsHermitian, hH.eigenvaluesInc k ∈ Set.Icc
        ((hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
        ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) := by
  have hpos0 : (Uᵀ * A⁻¹ * U).PosDef := by
    simpa using hA.inv.conjTranspose_mul_mul_same (injective_mulVec_of_orthonormalCols hU)
  have hpos : H.PosDef := heq ▸ hpos0
  refine ⟨heq, hpos.isHermitian.isSymm, hpos, fun k ↦ ⟨hpos.isHermitian, ?_⟩⟩
  obtain ⟨z, hz0, hrz⟩ := exists_rayleighQuotient_eq_eigenvaluesInc hpos0.isHermitian k
  rw [IsHermitian.eigenvaluesInc_congr heq.symm hpos.isHermitian hpos0.isHermitian, ← hrz,
    rayleighQuotient_conjTranspose_mul_mul A⁻¹ hU z]
  exact rayleighQuotient_inv_mem_Icc hA (mulVec_ne_zero_of_orthonormalCols hU hz0)

/-! ### 1. Harmonic Galerkin Condition and Spectral Bounds -/

/-- **Harmonic Galerkin pencil equivalence (`\eqref{eq:harmritz}`)**: for invertible `A` and
`Y = A * S`, the inverse Galerkin condition on `range Y` holds iff
`(Yᵀ * S) *ᵥ c = θ⁻¹ • ((Yᵀ * Y) *ᵥ c)`. -/
theorem harmGalerkin_inv_iff_pencil {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y : Matrix (Fin n) (Fin m) ℝ} {c : Fin m → ℝ} {θ : ℝ} (hA : IsUnit A) (hY : Y = A * S) :
    (∀ y ∈ LinearMap.range Y.mulVecLin, y ⬝ᵥ (A⁻¹ *ᵥ (Y *ᵥ c) - θ⁻¹ • (Y *ᵥ c)) = 0) ↔
      (Yᵀ * S) *ᵥ c = θ⁻¹ • ((Yᵀ * Y) *ᵥ c) := by
  rw [range_orthog_iff_transpose_mulVec_eq_zero, show A⁻¹ *ᵥ (Y *ᵥ c) = S *ᵥ c by
      rw [hY, mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul],
    mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, sub_eq_zero]

/-- **Inverse-to-direct harmonic Galerkin equivalence**: for invertible `A`, `Y = A * S`, and
`θ ≠ 0`, `A⁻¹ Y c - θ⁻¹ Y c ⊥ range Y` iff `A S c - θ S c ⊥ range (A * S)`. -/
theorem harmGalerkin_inv_iff_direct {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {S Y : Matrix (Fin n) (Fin m) ℝ} {c : Fin m → ℝ} {θ : ℝ}
    (hA : IsUnit A) (hY : Y = A * S) (hθ : θ ≠ 0) :
    (∀ y ∈ LinearMap.range Y.mulVecLin, y ⬝ᵥ (A⁻¹ *ᵥ (Y *ᵥ c) - θ⁻¹ • (Y *ᵥ c)) = 0) ↔
      ∀ z ∈ LinearMap.range (A * S).mulVecLin, z ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0 := by
  have hvec : A⁻¹ *ᵥ (Y *ᵥ c) - θ⁻¹ • (Y *ᵥ c) = -(θ⁻¹) • (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) := by
    rw [hY, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul,
      mulVec_mulVec, smul_sub, neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hθ, one_smul]; abel
  rw [hvec, hY]
  exact ⟨fun h z hz ↦ (mul_eq_zero.mp (by simpa [dotProduct_smul, smul_eq_mul] using h z hz))
    |>.resolve_left (neg_ne_zero.mpr (inv_ne_zero hθ)),
    fun h z hz ↦ by rw [dotProduct_smul, smul_eq_mul, h z hz, mul_zero]⟩

/-- **Harmonic Ritz direct Galerkin characterization**: for SPD `A`, `Y = A * S`, and
`S *ᵥ c ≠ 0`, a direct harmonic Galerkin value `θ` satisfies `0 < θ`,
`θ = ‖A S c‖² / ((S c) ⬝ᵥ (A S c))`, and `(Yᵀ * S) *ᵥ c = θ⁻¹ • ((Yᵀ * Y) *ᵥ c)`. -/
theorem harmGalerkin_direct_spec {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {S Y : Matrix (Fin n) (Fin m) ℝ} (hY : Y = A * S) {c : Fin m → ℝ} {θ : ℝ}
    (hgal : ∀ z ∈ LinearMap.range (A * S).mulVecLin,
      z ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) (hsc : S *ᵥ c ≠ 0) :
    0 < θ ∧ θ = ((A *ᵥ (S *ᵥ c)) ⬝ᵥ (A *ᵥ (S *ᵥ c))) / ((S *ᵥ c) ⬝ᵥ (A *ᵥ (S *ᵥ c))) ∧
      (Yᵀ * S) *ᵥ c = θ⁻¹ • ((Yᵀ * Y) *ᵥ c) := by
  set s := S *ᵥ c; have hsAs : 0 < s ⬝ᵥ (A *ᵥ s) := posDef_dotProduct_pos hA hsc
  have hAs0 : A *ᵥ s ≠ 0 := fun h0 ↦ by simp [h0] at hsAs
  have horth := hgal (A *ᵥ s) ⟨c, by rw [mulVecLin_apply, mulVec_mulVec]⟩
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero, dotProduct_comm _ s] at horth
  have hθ_eq : θ = ((A *ᵥ s) ⬝ᵥ (A *ᵥ s)) / (s ⬝ᵥ (A *ᵥ s)) :=
    (eq_div_iff hsAs.ne').mpr horth.symm
  have hθ_pos : 0 < θ := hθ_eq ▸ div_pos (dotProduct_self_pos hAs0) hsAs
  exact ⟨hθ_pos, hθ_eq, (harmGalerkin_inv_iff_pencil (isUnit_of_posDef hA) hY).mp
    ((harmGalerkin_inv_iff_direct (isUnit_of_posDef hA) hY hθ_pos.ne').mpr hgal)⟩

section HarmonicSpectrum

open scoped MatrixOrder

/-- **Harmonic Ritz eigenvalue containment**: for `[NeZero n]`, SPD `A`, and `S *ᵥ c ≠ 0`, every
harmonic Ritz value `θ` satisfies `0 < θ`, `θ ∈ [λ₁(A), λₙ(A)]` (via `CFC.sqrt A *ᵥ (S *ᵥ c)`),
and `θ⁻¹ ∈ [λₙ(A)⁻¹, λ₁(A)⁻¹]`. -/
theorem harmRitz_mem_Icc_eigenvaluesInc {n m : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {S : Matrix (Fin n) (Fin m) ℝ} {c : Fin m → ℝ} {θ : ℝ}
    (hgal : ∀ z ∈ LinearMap.range (A * S).mulVecLin,
      z ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) (hsc : S *ᵥ c ≠ 0) :
    0 < θ ∧
      θ ∈ Set.Icc (hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
        (hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ∧
      θ⁻¹ ∈ Set.Icc
        ((hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
        ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) := by
  obtain ⟨hθ_pos, hθ_eq, -⟩ := harmGalerkin_direct_spec hA rfl hgal hsc
  let R := CFC.sqrt A
  have hR : R.IsSymm := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.isSymm
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  let w := R *ᵥ (S *ᵥ c)
  have hww : w ⬝ᵥ w = (S *ᵥ c) ⬝ᵥ (A *ᵥ (S *ᵥ c)) := by
    rw [show w = R *ᵥ (S *ᵥ c) from rfl, dotProduct_mulVec_symm hR, mulVec_mulVec, hRR]
  have hw0 : w ≠ 0 := fun h0 ↦
    (posDef_dotProduct_pos hA hsc).ne' (by rw [← hww, h0, zero_dotProduct])
  have hwAw : w ⬝ᵥ (A *ᵥ w) = (A *ᵥ (S *ᵥ c)) ⬝ᵥ (A *ᵥ (S *ᵥ c)) := by
    have hRw : R *ᵥ w = A *ᵥ (S *ᵥ c) := by dsimp only [w]; rw [mulVec_mulVec, hRR]
    rw [show A *ᵥ w = (R * R) *ᵥ w by rw [hRR], ← mulVec_mulVec, dotProduct_mulVec_symm hR, hRw]
  have hrq : θ = Matrix.rayleighQuotient A w := by rw [hθ_eq, rayleighQuotient_def, hwAw, hww]
  have hlo := hrq ▸ hA.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hw0
  have hhi := hrq ▸ hA.isHermitian.rayleighQuotient_le_eigenvaluesInc_last hw0
  exact ⟨hθ_pos, ⟨hlo, hhi⟩,
    ⟨inv_anti₀ hθ_pos hhi, inv_anti₀ (eigenvaluesInc_zero_pos_of_posDef hA) hlo⟩⟩

end HarmonicSpectrum

/-- **Memoryless harmonic Ritz specialization (`m = 1`)**: for SPD `A`, nonzero column
`s := fun i ↦ S i 0`, nonzero `c 0`, and `Y = A * S`, the direct, inverse, and pencil harmonic
Galerkin conditions all hold iff `θ = bb2InvStep A s` (equivalently `θ⁻¹ = bb2Step A s`). -/
theorem harmGalerkin_m_one_iff_bb2 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {S Y : Matrix (Fin n) (Fin 1) ℝ} (hY : Y = A * S) {c : Fin 1 → ℝ} {θ : ℝ}
    (hs : (fun i ↦ S i 0) ≠ 0) (hc : c 0 ≠ 0) :
    ((∀ z ∈ LinearMap.range (A * S).mulVecLin,
        z ⬝ᵥ (A *ᵥ (S *ᵥ c) - θ • (S *ᵥ c)) = 0) ↔ θ = bb2InvStep A (fun i ↦ S i 0)) ∧
    ((∀ y ∈ LinearMap.range Y.mulVecLin,
        y ⬝ᵥ (A⁻¹ *ᵥ (Y *ᵥ c) - θ⁻¹ • (Y *ᵥ c)) = 0) ↔ θ = bb2InvStep A (fun i ↦ S i 0)) ∧
    ((Yᵀ * S) *ᵥ c = θ⁻¹ • ((Yᵀ * Y) *ᵥ c) ↔ θ⁻¹ = bb2Step A (fun i ↦ S i 0)) ∧
    (θ = bb2InvStep A (fun i ↦ S i 0) ↔ θ⁻¹ = bb2Step A (fun i ↦ S i 0)) := by
  set s := fun i ↦ S i 0
  have hsym := hA.isHermitian.isSymm
  have hAs0 : A *ᵥ s ≠ 0 := fun h0 ↦ by have hp := posDef_dotProduct_pos hA hs; simp [h0] at hp
  have hSc : S *ᵥ c = c 0 • s := by ext i; simp [Matrix.mulVec, dotProduct, s, mul_comm]
  have hY0 : ∀ i, Y i 0 = (A *ᵥ s) i := fun i ↦ by rw [hY]; rfl
  have h_inv_eq : θ = bb2InvStep A s ↔ θ⁻¹ = bb2Step A s :=
    ⟨fun h ↦ by rw [h, bb2InvStep_eq_inv, inv_inv], fun h ↦ by
      have hθ0 : θ ≠ 0 := fun h0 ↦ (bb2Step_pos hA hs).ne' (by simpa [h0] using h.symm)
      rw [← inv_inv θ, h, bb2InvStep_eq_inv]⟩
  have h_pencil : (Yᵀ * S) *ᵥ c = θ⁻¹ • ((Yᵀ * Y) *ᵥ c) ↔ θ⁻¹ = bb2Step A s := by
    have hYs : ((Yᵀ * S) *ᵥ c) 0 = (s ⬝ᵥ (A *ᵥ s)) * c 0 := by
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, hY0, s, mul_comm]
    have hYY : (θ⁻¹ • ((Yᵀ * Y) *ᵥ c)) 0 = (θ⁻¹ * ((A *ᵥ s) ⬝ᵥ (A *ᵥ s))) * c 0 := by
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, hY0]; ring
    rw [funext_iff, Fin.forall_fin_one, hYs, hYY, mul_left_inj' hc, bb2Step_apply,
      dotProduct_sq_mulVec_eq hsym, eq_comm, eq_div_iff (dotProduct_self_pos hAs0).ne']
  have h_inv : (∀ y ∈ LinearMap.range Y.mulVecLin,
      y ⬝ᵥ (A⁻¹ *ᵥ (Y *ᵥ c) - θ⁻¹ • (Y *ᵥ c)) = 0) ↔ θ = bb2InvStep A s := by
    rw [harmGalerkin_inv_iff_pencil (isUnit_of_posDef hA) hY, h_pencil, h_inv_eq]
  refine ⟨⟨fun hgal ↦ ?_, fun hθ ↦ (harmGalerkin_inv_iff_direct (isUnit_of_posDef hA) hY
    (by rw [hθ]; exact (bb2InvStep_pos hA hs).ne')).mp (h_inv.mpr hθ)⟩, h_inv, h_pencil, h_inv_eq⟩
  obtain ⟨-, hθ_eq, -⟩ :=
    harmGalerkin_direct_spec hA hY hgal (by rw [hSc]; exact smul_ne_zero hc hs)
  simp only [hθ_eq, hSc, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hc hc), bb2InvStep_eq_harmonic hsym s]

/-! ### 2. Fletcher and Curtis–Guo Harmonic Factorization and Pentadiagonality -/

/-- Fletcher's projected squared-Hessian matrix `P = Qᵀ * (A * A) * Q`. -/
def fletcherHarmonicP {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := Qᵀ * (A * A) * Q
theorem fletcherHarmonicP_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin m) ℝ) : fletcherHarmonicP A Q = Qᵀ * (A * A) * Q := by rfl
@[simp] theorem fletcherHarmonicP_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    fletcherHarmonicP A Q i j = (Qᵀ * (A * A) * Q) i j := by rfl

/-- Orthogonal projection contracts norm squared: `(Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) ≤ v ⬝ᵥ v` for
`Qᵀ * Q = 1`. -/
theorem dotProduct_transpose_mulVec_self_le {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ}
    (hQ : Qᵀ * Q = 1) (v : Fin n → ℝ) : (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) ≤ v ⬝ᵥ v := by
  have hw : 0 ≤ (v - Q *ᵥ (Qᵀ *ᵥ v)) ⬝ᵥ (v - Q *ᵥ (Qᵀ *ᵥ v)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h1 : v ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ v)) = (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h2 : (Q *ᵥ (Qᵀ *ᵥ v)) ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ v)) = (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, h1, h2, dotProduct_comm (Q *ᵥ (Qᵀ *ᵥ v))] at hw
  linarith

/-- Existence of `ρ ≥ 0` with `(Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) + ρ ^ 2 = v ⬝ᵥ v` whenever `Qᵀ * Q = 1`. -/
theorem exists_cholesky_last_scalar {n m : ℕ} {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Qᵀ * Q = 1)
    (v : Fin n → ℝ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) + ρ ^ 2 = v ⬝ᵥ v :=
  ⟨Real.sqrt (v ⬝ᵥ v - (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v)), Real.sqrt_nonneg _, by
    rw [Real.sq_sqrt (sub_nonneg.mpr (dotProduct_transpose_mulVec_self_le hQ v))]; ring⟩

/-- `curtisGuoMChol R r ρ` is upper triangular whenever `R` is upper triangular. -/
theorem isUpperTriangular_curtisGuoMChol {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.IsUpperTriangular) (r : Fin m → ℝ) (ρ : ℝ) :
    (curtisGuoMChol R r ρ).IsUpperTriangular := by
  intro i j hij
  refine Fin.lastCases (fun h ↦ Fin.lastCases (fun h0 ↦ absurd h0 (lt_irrefl _))
      (fun j₀ _ ↦ curtisGuoMChol_last_castSucc R r ρ j₀) j h)
    (fun i₀ h ↦ Fin.lastCases (fun h0 ↦ absurd h0 (lt_asymm (Fin.castSucc_lt_last i₀)))
      (fun j₀ h0 ↦ by rw [curtisGuoMChol_castSucc_castSucc]; exact hR h0) j h) i hij

/-- Gramian factorization `(M_ch)ᵀ * M_ch = [G  g_{m+1}]ᵀ * [G  g_{m+1}]` for `curtisGuoMChol`. -/
theorem curtisGuoMChol_transpose_mul_self {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {r : Fin m → ℝ} {ρ : ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hr : r = Qᵀ *ᵥ g (Fin.last m))
    (hρ : r ⬝ᵥ r + ρ ^ 2 = g (Fin.last m) ⬝ᵥ g (Fin.last m)) :
    (curtisGuoMChol R r ρ)ᵀ * curtisGuoMChol R r ρ =
      (extendedGradMatrix g)ᵀ * extendedGradMatrix g := by
  have hGG : (gradMatrix g)ᵀ * gradMatrix g = Rᵀ * R := by
    rw [hG, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R, hQ, Matrix.one_mul]
  have hGr : (gradMatrix g)ᵀ *ᵥ g (Fin.last m) = Rᵀ *ᵥ r := by
    rw [hG, Matrix.transpose_mul, ← mulVec_mulVec, hr]
  ext a b; rw [Matrix.mul_apply, Matrix.mul_apply, extendedGradMatrix_eq_appendCol]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · simpa [Fin.sum_univ_castSucc, dotProduct, sq] using hρ
  · simpa [Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct, mul_comm] using (congrFun hGr j).symm
  · simpa [Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct] using (congrFun hGr i).symm
  · simpa [Fin.sum_univ_castSucc, Matrix.mul_apply] using (congrFun (congrFun hGG i) j).symm

/-- Exact projected Hessian formula `Qᵀ * A * Q = [R  r] * J * R⁻¹` (`\eqref{eq:fletcherT}`). -/
theorem transpose_mul_mul_eq_fletcherMatrixT {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin (m + 1) → Fin n → ℝ} {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R)
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    Qᵀ * A * Q = appendCol R (Qᵀ *ᵥ g (Fin.last m)) * fletcherMatrixJ α * R⁻¹ := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  calc Qᵀ * A * Q = Qᵀ * (A * gradMatrix g) * R⁻¹ := by
          rw [hG]; simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv R hdetR, Matrix.mul_one]
    _ = (Qᵀ * appendCol (gradMatrix g) (g (Fin.last m))) * fletcherMatrixJ α * R⁻¹ := by
          rw [mul_gradMatrix_eq_extendedGradMatrix_mul_J hchain hα,
            extendedGradMatrix_eq_appendCol]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [transpose_mul_appendCol, hG, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- **Fletcher and Curtis–Guo harmonic factorization** (`\eqref{eq:fletcherP}`):
`fletcherHarmonicP A Q` factors through `curtisGuoMChol R r ρ * fletcherMatrixJ α * R⁻¹` and
equals `curtisGuoPTilde (appendCol R r * fletcherMatrixJ α * R⁻¹) (curtisGuoXi ρ α R)`. -/
theorem fletcherHarmonicP_eq_curtisGuo {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {g : Fin (m + 1) → Fin n → ℝ} {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {ρ : ℝ} (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R)
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    (hρ : (Qᵀ *ᵥ g (Fin.last m)) ⬝ᵥ (Qᵀ *ᵥ g (Fin.last m)) + ρ ^ 2 =
      g (Fin.last m) ⬝ᵥ g (Fin.last m)) :
    let r := Qᵀ *ᵥ g (Fin.last m)
    fletcherHarmonicP A Q =
      (curtisGuoMChol R r ρ * fletcherMatrixJ α * R⁻¹)ᵀ *
        (curtisGuoMChol R r ρ * fletcherMatrixJ α * R⁻¹) ∧
    fletcherHarmonicP A Q =
      curtisGuoPTilde (appendCol R r * fletcherMatrixJ α * R⁻¹) (curtisGuoXi ρ α R) := by
  intro r
  have hAQ : A * Q = extendedGradMatrix g * fletcherMatrixJ α * R⁻¹ := by
    rw [← mul_gradMatrix_eq_extendedGradMatrix_mul_J hchain hα, hG, ← Matrix.mul_assoc A,
      Matrix.mul_assoc (A * Q), Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR),
      Matrix.mul_one]
  have hM := curtisGuoMChol_transpose_mul_self hG hQ (r := r) rfl hρ
  have hfac : fletcherHarmonicP A Q =
      (curtisGuoMChol R r ρ * fletcherMatrixJ α * R⁻¹)ᵀ *
        (curtisGuoMChol R r ρ * fletcherMatrixJ α * R⁻¹) := by
    rw [fletcherHarmonicP_def, show Qᵀ * (A * A) * Q = (A * Q)ᵀ * (A * Q) by
      rw [Matrix.transpose_mul, hA.eq]; simp only [Matrix.mul_assoc], hAQ]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((extendedGradMatrix g)ᵀ), ← hM]; simp only [Matrix.mul_assoc]
  exact ⟨hfac, hfac.trans (curtisGuoP_eq_curtisGuoPTilde R r ρ α)⟩

/-- **Positivity and generalized-to-standard eigenvalue reduction for `(P, T)`**
(`\eqref{eq:harmfletcher}`): `T` and `P` are SPD,
`P *ᵥ c = θ • (T *ᵥ c) ↔ (T⁻¹ * P) *ᵥ c = θ • c`, and for `c = -(R * (invStepDiag α)⁻¹) *ᵥ z`
(`θ ≠ 0`), this matches `(Yᵀ * S) *ᵥ z = θ⁻¹ • ((Yᵀ * Y) *ᵥ z)`. -/
theorem fletcherHarmonicP_posDef_and_pencil {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ} {Q : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hR : IsUnit R)
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    (z : Fin m → ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    let T := Qᵀ * A * Q
    let P := fletcherHarmonicP A Q
    let c := -(R * (invStepDiag α)⁻¹) *ᵥ z
    let S := stepMatrix g α
    let Y := gradDiffMatrix g
    T.PosDef ∧ P.PosDef ∧ (P *ᵥ c = θ • (T *ᵥ c) ↔ (T⁻¹ * P) *ᵥ c = θ • c) ∧
      (P *ᵥ c = θ • (T *ᵥ c) ↔ (Yᵀ * S) *ᵥ z = θ⁻¹ • ((Yᵀ * Y) *ᵥ z)) := by
  intro T P c S Y
  have hAsym := hA.isHermitian.isSymm; have hQinj := injective_mulVec_of_orthonormalCols hQ
  have hTpos : T.PosDef := by simpa [T] using hA.conjTranspose_mul_mul_same hQinj
  have hPpos : P.PosDef := by
    rw [show P = (A * Q)ᵀ * (A * Q) by dsimp only [P]; rw [fletcherHarmonicP_def,
      Matrix.transpose_mul, hAsym.eq]; simp only [Matrix.mul_assoc]]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (A * Q) fun _ _ hxy ↦ hQinj
        (Matrix.mulVec_injective_of_isUnit (isUnit_of_posDef hA)
          (by simpa [← mulVec_mulVec] using hxy))
  have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp (isUnit_of_posDef hTpos)
  set M := -(R * (invStepDiag α)⁻¹)
  have hMTinj : Function.Injective Mᵀ.mulVec := Matrix.mulVec_injective_of_isUnit <| by
    rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact (hR.mul (isUnit_invStepDiag_inv hα)).neg
  have hS_eq : S = Q * M := by
    dsimp only [S]; rw [stepMatrix_def, hG, Matrix.mul_neg, Matrix.mul_assoc]
  have hY_eq : Y = A * (Q * M) := by
    dsimp only [Y]; rw [gradDiffMatrix_eq_mul_stepMatrix hchain hα, ← hS_eq]
  have hLHS : (Yᵀ * S) *ᵥ z = Mᵀ *ᵥ (T *ᵥ c) := by
    rw [hY_eq, hS_eq, Matrix.transpose_mul, Matrix.transpose_mul, hAsym.eq]
    simp only [Matrix.mul_assoc, mulVec_mulVec, T, c, M]
  have hRHS : (Yᵀ * Y) *ᵥ z = Mᵀ *ᵥ (P *ᵥ c) := by
    rw [hY_eq, Matrix.transpose_mul, Matrix.transpose_mul, hAsym.eq]
    simp only [P, fletcherHarmonicP_def, Matrix.mul_assoc, mulVec_mulVec, c, M]
  refine ⟨hTpos, hPpos, ⟨fun h ↦ by
      simpa [mulVec_mulVec, mulVec_smul, Matrix.nonsing_inv_mul T hdetT]
        using congrArg (T⁻¹ *ᵥ ·) h, fun h ↦ by
      simpa [mulVec_mulVec, ← Matrix.mul_assoc T T⁻¹ P, Matrix.mul_nonsing_inv T hdetT,
        mulVec_smul] using congrArg (T *ᵥ ·) h⟩, ?_⟩
  rw [hLHS, hRHS, ← Matrix.mulVec_smul Mᵀ θ⁻¹ (P *ᵥ c), hMTinj.eq_iff]
  exact ⟨fun h ↦ by rw [h, smul_smul, inv_mul_cancel₀ hθ, one_smul],
    fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ hθ] using congrArg (θ • ·) h.symm⟩

/-- For upper-triangular invertible `R`, `curtisGuoXi ρ α R` vanishes strictly before `m - 1`. -/
theorem curtisGuoXi_eq_zero_of_ne_last {m : ℕ} {ρ : ℝ} {α : Fin m → ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hRtri : R.IsUpperTriangular) (hR : IsUnit R)
    {r : Fin m} (hr : (r : ℕ) + 1 < m) : curtisGuoXi ρ α R r = 0 := by
  have hRinvInst := Matrix.invertibleOfIsUnitDet R ((Matrix.isUnit_iff_isUnit_det R).mp hR)
  have hRinv : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hRtri
  rw [curtisGuoXi_def, Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkm : (k : ℕ) + 1 = m
  · have hrk : r < k := Fin.lt_def.mpr (by omega); rw [transpose_apply, hRinv hrk, zero_mul]
  · suffices ((fletcherMatrixJ α)ᵀ *ᵥ
        fun i : Fin (m + 1) ↦ if (i : ℕ) = m then ρ else 0) k = 0 by rw [this, mul_zero]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ by
        simp [Nat.ne_of_lt i.isLt], zero_add, transpose_apply, fletcherMatrixJ_apply]
    have h2 : Fin.last m ≠ k.succ := fun h ↦ hkm (by simpa using (congrArg Fin.val h).symm)
    simp [(Fin.castSucc_lt_last k).ne', h2]

/-- `vecMulVec (curtisGuoXi ρ α R) (curtisGuoXi ρ α R)` is diagonal (`IsBanded 0`). -/
theorem isBanded_zero_vecMulVec_curtisGuoXi {m : ℕ} (ρ : ℝ) (α : Fin m → ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hRtri : R.IsUpperTriangular) (hR : IsUnit R) :
    (Matrix.vecMulVec (curtisGuoXi ρ α R) (curtisGuoXi ρ α R)).IsBanded 0 := by
  rw [Matrix.isBanded_iff]; intro i j hij; have hi := i.isLt; have hj := j.isLt
  rw [vecMulVec_apply]; rcases hij with hij | hji
  · rw [curtisGuoXi_eq_zero_of_ne_last hRtri hR (r := i) (by omega), zero_mul]
  · rw [curtisGuoXi_eq_zero_of_ne_last hRtri hR (r := j) (by omega), mul_zero]

/-- Squaring a tridiagonal matrix `T` yields a pentadiagonal (`IsBanded 2`) matrix `Tᵀ * T`. -/
theorem isBanded_two_transpose_mul_self_of_isTridiagonal {m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsTridiagonal) : (Tᵀ * T).IsBanded 2 := by
  rw [Matrix.isBanded_iff]; intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [transpose_apply]
  rcases hij with hij | hji <;> [by_cases hk : (i : ℕ) + 1 < k; by_cases hk : (j : ℕ) + 1 < k]
  · rw [(isTridiagonal_iff.mp hT) k i (Or.inr hk), zero_mul]
  · rw [(isTridiagonal_iff.mp hT) k j (Or.inl (by omega)), mul_zero]
  · rw [(isTridiagonal_iff.mp hT) k j (Or.inr hk), mul_zero]
  · rw [(isTridiagonal_iff.mp hT) k i (Or.inl (by omega)), zero_mul]

/-- **Pentadiagonality of Fletcher's harmonic matrix `P`**:
`(fletcherHarmonicP A Q).IsBanded 2`. -/
theorem isBanded_two_fletcherHarmonicP {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {g : Fin (m + 1) → Fin n → ℝ} {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1)
    (hRtri : R.IsUpperTriangular) (hR : IsUnit R)
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0) :
    (fletcherHarmonicP A Q).IsBanded 2 := by
  obtain ⟨ρ, -, hρ⟩ := exists_cholesky_last_scalar hQ (g (Fin.last m))
  set r := Qᵀ *ᵥ g (Fin.last m)
  have hTsym : (appendCol R r * fletcherMatrixJ α * R⁻¹).IsSymm := by
    rw [← transpose_mul_mul_eq_fletcherMatrixT hG hQ hR hchain hα, Matrix.IsSymm,
      Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hTtri := Matrix.isTridiagonal_of_isHermitian_of_isUpperHessenberg
    (Matrix.isHermitian_iff_isSymm.mpr hTsym) (isUpperHessenberg_fletcherMatrixT hRtri hR r α)
  rw [(fletcherHarmonicP_eq_curtisGuo hA hG hQ hR hchain hα hρ).2, curtisGuoPTilde_def]
  exact (isBanded_two_transpose_mul_self_of_isTridiagonal hTtri).add
    ((isBanded_zero_vecMulVec_curtisGuoXi ρ α hRtri hR).mono (by omega))

/-! ### 3. Gradient-Difference Factorizations for Inverse-Hessian Projections -/

private lemma harmonic_proj_formula {n m s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    {U : Matrix (Fin n) (Fin s) ℝ} {V : Matrix (Fin m) (Fin s) ℝ}
    {L : Matrix (Fin s) (Fin m) ℝ} {R : Matrix (Fin s) (Fin s) ℝ}
    (hUY : Uᵀ * gradDiffMatrix g = L) (hYV : gradDiffMatrix g * V = U * R) (hR : IsUnit R) :
    Uᵀ * A⁻¹ * U =
      appendCol L (-(Uᵀ *ᵥ g (Fin.last m))) * harmonicMatrixJ α * V * R⁻¹ := by
  nth_rw 2 [show U = gradDiffMatrix g * V * R⁻¹ by rw [hYV, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR), Matrix.mul_one]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹ (gradDiffMatrix g),
    inv_mul_gradDiffMatrix_eq_appendCol_harmonicMatrixJ hA hchain hα,
    ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, transpose_mul_appendCol, hUY, mulVec_neg]
  simp only [Matrix.mul_assoc]

private lemma orthonormalCols_submatrix_castLE {n m s : ℕ} (hs : s ≤ m)
    {Q : Matrix (Fin n) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) :
    (Q.submatrix id (Fin.castLE hs))ᵀ * (Q.submatrix id (Fin.castLE hs)) = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
    (Fin.castLE_injective hs).eq_iff] using
      congrFun (congrFun hQ (Fin.castLE hs i)) (Fin.castLE hs j)

private lemma submatrix_transpose_mul_eq_ite {n r s : ℕ} (hs : s ≤ r)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) (i : Fin s) (k : Fin r) :
    (Uᵀ.submatrix (Fin.castLE hs) id * U) i k = if Fin.castLE hs i = k then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU (Fin.castLE hs i)) k

private lemma transpose_mul_submatrix_eq_ite {n r s : ℕ} (hs : s ≤ r)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) (k : Fin r) (j : Fin s) :
    (Uᵀ * U.submatrix id (Fin.castLE hs)) k j = if k = Fin.castLE hs j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU k) (Fin.castLE hs j)

/-- Matrix-free pivoted-QR harmonic projection formula (`\eqref{eq:qrbb2}`). -/
noncomputable def harmQRProjectedH {m s : ℕ} (hs : s ≤ m) (π : Equiv.Perm (Fin m))
    (R_hat : Matrix (Fin m) (Fin m) ℝ) (r_Y : Fin s → ℝ) (α : Fin m → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  appendCol (R_hat.submatrix (Fin.castLE hs) id * π.permMatrix ℝ) (-r_Y) *
    harmonicMatrixJ α * (((π⁻¹).permMatrix ℝ).submatrix id (Fin.castLE hs)) *
    (R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs))⁻¹
theorem harmQRProjectedH_def {m s : ℕ} (hs : s ≤ m) (π : Equiv.Perm (Fin m))
    (R_hat : Matrix (Fin m) (Fin m) ℝ) (r_Y : Fin s → ℝ) (α : Fin m → ℝ) :
    harmQRProjectedH hs π R_hat r_Y α =
      appendCol (R_hat.submatrix (Fin.castLE hs) id * π.permMatrix ℝ) (-r_Y) *
        harmonicMatrixJ α * (((π⁻¹).permMatrix ℝ).submatrix id (Fin.castLE hs)) *
        (R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs))⁻¹ := by rfl
@[simp] theorem harmQRProjectedH_apply {m s : ℕ} (hs : s ≤ m) (π : Equiv.Perm (Fin m))
    (R_hat : Matrix (Fin m) (Fin m) ℝ) (r_Y : Fin s → ℝ) (α : Fin m → ℝ) (i j : Fin s) :
    harmQRProjectedH hs π R_hat r_Y α i j =
      (appendCol (R_hat.submatrix (Fin.castLE hs) id * π.permMatrix ℝ) (-r_Y) *
        harmonicMatrixJ α * (((π⁻¹).permMatrix ℝ).submatrix id (Fin.castLE hs)) *
        (R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs))⁻¹) i j := by rfl

/-- **Algebraic pivoted-QR harmonic projection (`\eqref{eq:qrbb2}`)**:
`Q_Yᵀ * A⁻¹ * Q_Y = harmQRProjectedH hs π R_hat (Q_Yᵀ *ᵥ g (Fin.last m)) α`. -/
theorem harmQRProjectedH_eq {n m s : ℕ} (hs : s ≤ m) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    {π : Equiv.Perm (Fin m)} {Q_hat : Matrix (Fin n) (Fin m) ℝ}
    {R_hat : Matrix (Fin m) (Fin m) ℝ}
    (hQR : gradDiffMatrix g * (π⁻¹).permMatrix ℝ = Q_hat * R_hat) (hQ : Q_hatᵀ * Q_hat = 1)
    (hRtri : R_hat.IsUpperTriangular)
    (hRY : IsUnit (R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs))) :
    let Q_Y := Q_hat.submatrix id (Fin.castLE hs)
    Q_Yᵀ * A⁻¹ * Q_Y = harmQRProjectedH hs π R_hat (Q_Yᵀ *ᵥ g (Fin.last m)) α := by
  intro Q_Y; set R_top := R_hat.submatrix (Fin.castLE hs) id
  have hQY_Y : Q_Yᵀ * gradDiffMatrix g = R_top * π.permMatrix ℝ := by
    have h1 : Q_Yᵀ * (Q_hat * R_hat) = R_top := by
      ext i j; rw [← Matrix.mul_assoc, Matrix.mul_apply]
      simp [Q_Y, R_top, submatrix_transpose_mul_eq_ite hs hQ]
    rw [← h1, ← hQR]; simp only [Matrix.mul_assoc]
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.mul_one]
  have hY_PiY : gradDiffMatrix g * ((π⁻¹).permMatrix ℝ).submatrix id (Fin.castLE hs) =
      Q_Y * R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs) := by
    rw [show gradDiffMatrix g * ((π⁻¹).permMatrix ℝ).submatrix id (Fin.castLE hs) =
        (gradDiffMatrix g * (π⁻¹).permMatrix ℝ).submatrix id (Fin.castLE hs) by
      ext a j; simp [Matrix.mul_apply], hQR]
    ext a j; simp only [submatrix_apply, id_eq, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hs)))]
    · rw [Finset.sum_image fun x _ y _ hxy ↦ Fin.castLE_injective hs hxy]; rfl
    · intro k _ hk; have : s ≤ (k : ℕ) := by_contra fun hlt ↦
        hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [hRtri (Fin.lt_def.mpr (by simp; omega)), mul_zero]
  exact harmonic_proj_formula hA hchain hα hQY_Y hY_PiY hRY

/-- **Spectral and SPD properties of pivoted-QR harmonic projection**. -/
theorem harmQRProjectedH_spec {n m s : ℕ} [NeZero n] (hs : s ≤ m)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ}
    {α : Fin m → ℝ} (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    {π : Equiv.Perm (Fin m)} {Q_hat : Matrix (Fin n) (Fin m) ℝ}
    {R_hat : Matrix (Fin m) (Fin m) ℝ}
    (hQR : gradDiffMatrix g * (π⁻¹).permMatrix ℝ = Q_hat * R_hat) (hQ : Q_hatᵀ * Q_hat = 1)
    (hRtri : R_hat.IsUpperTriangular)
    (hRY : IsUnit (R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs))) :
    let Q_Y := Q_hat.submatrix id (Fin.castLE hs)
    let H_QR := harmQRProjectedH hs π R_hat (Q_Yᵀ *ᵥ g (Fin.last m)) α
    Q_Yᵀ * A⁻¹ * Q_Y = H_QR ∧ H_QR.IsSymm ∧ H_QR.PosDef ∧
      ∀ k : Fin (Fintype.card (Fin s)), ∃ hH : H_QR.IsHermitian, hH.eigenvaluesInc k ∈ Set.Icc
        ((hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
        ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) :=
  harmonic_proj_spec hA (orthonormalCols_submatrix_castLE hs hQ)
    (harmQRProjectedH_eq hs (isUnit_of_posDef hA) hchain hα hQR hQ hRtri hRY)

/-- Matrix-free Cholesky harmonic projection formula (`\eqref{eq:HYR}`). -/
noncomputable def harmCholProjectedH {m : ℕ} (R_tilde : Matrix (Fin m) (Fin m) ℝ)
    (r_tilde : Fin m → ℝ) (α : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  appendCol R_tilde r_tilde * harmonicMatrixJ α * R_tilde⁻¹
theorem harmCholProjectedH_def {m : ℕ} (R_tilde : Matrix (Fin m) (Fin m) ℝ)
    (r_tilde : Fin m → ℝ) (α : Fin m → ℝ) :
    harmCholProjectedH R_tilde r_tilde α =
      appendCol R_tilde r_tilde * harmonicMatrixJ α * R_tilde⁻¹ := by rfl
@[simp] theorem harmCholProjectedH_apply {m : ℕ} (R_tilde : Matrix (Fin m) (Fin m) ℝ)
    (r_tilde : Fin m → ℝ) (α : Fin m → ℝ) (i j : Fin m) :
    harmCholProjectedH R_tilde r_tilde α i j =
      (appendCol R_tilde r_tilde * harmonicMatrixJ α * R_tilde⁻¹) i j := by rfl

/-- **Algebraic Cholesky harmonic projection (`\eqref{eq:HYR}`)**:
`Q_tildeᵀ * A⁻¹ * Q_tilde = harmCholProjectedH R_tilde r_tilde α`, `R_tildeᵀ * R_tilde = Yᵀ * Y`,
and `R_tildeᵀ *ᵥ r_tilde = -(Yᵀ *ᵥ g (Fin.last m))`. -/
theorem harmCholProjectedH_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    {Q_tilde : Matrix (Fin n) (Fin m) ℝ} {R_tilde : Matrix (Fin m) (Fin m) ℝ}
    (hY : gradDiffMatrix g = Q_tilde * R_tilde) (hQ : Q_tildeᵀ * Q_tilde = 1)
    (hR : IsUnit R_tilde) :
    let r_tilde := -(Q_tildeᵀ *ᵥ g (Fin.last m))
    Q_tildeᵀ * A⁻¹ * Q_tilde = harmCholProjectedH R_tilde r_tilde α ∧
      R_tildeᵀ * R_tilde = (gradDiffMatrix g)ᵀ * gradDiffMatrix g ∧
      R_tildeᵀ *ᵥ r_tilde = -((gradDiffMatrix g)ᵀ *ᵥ g (Fin.last m)) := by
  intro r_tilde
  have hQtY : Q_tildeᵀ * gradDiffMatrix g = R_tilde := by
    rw [hY, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have hform := harmonic_proj_formula hA hchain hα hQtY (by rw [Matrix.mul_one, hY]) hR
  rw [Matrix.mul_one] at hform; refine ⟨hform, ?_, ?_⟩
  · rw [hY, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q_tildeᵀ Q_tilde, hQ,
      Matrix.one_mul]
  · dsimp only [r_tilde]; rw [hY, Matrix.transpose_mul, ← mulVec_mulVec, mulVec_neg]

/-- **Spectral and SPD properties of Cholesky harmonic projection**. -/
theorem harmCholProjectedH_spec {n m : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    {Q_tilde : Matrix (Fin n) (Fin m) ℝ} {R_tilde : Matrix (Fin m) (Fin m) ℝ}
    (hY : gradDiffMatrix g = Q_tilde * R_tilde) (hQ : Q_tildeᵀ * Q_tilde = 1)
    (hR : IsUnit R_tilde) :
    let H_CH := harmCholProjectedH R_tilde (-(Q_tildeᵀ *ᵥ g (Fin.last m))) α
    Q_tildeᵀ * A⁻¹ * Q_tilde = H_CH ∧ H_CH.IsSymm ∧ H_CH.PosDef ∧
      ∀ k : Fin (Fintype.card (Fin m)), ∃ hH : H_CH.IsHermitian, hH.eigenvaluesInc k ∈ Set.Icc
        ((hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
        ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) :=
  harmonic_proj_spec hA hQ (harmCholProjectedH_eq (isUnit_of_posDef hA) hchain hα hY hQ hR).1

/-- **Cholesky-only variant of `\eqref{eq:HYR}`**: from `R_tildeᵀ * R_tilde = Yᵀ * Y` and
`R_tildeᵀ *ᵥ r_tilde = -(Yᵀ *ᵥ g (Fin.last m))`, `Q_tilde := Y * R_tilde⁻¹` realizes
`harmCholProjectedH`, symmetry, SPD, and spectral bounds. -/
theorem harmCholProjectedH_of_gram {n m : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    {R_tilde : Matrix (Fin m) (Fin m) ℝ} {r_tilde : Fin m → ℝ} (hR : IsUnit R_tilde)
    (hGram : R_tildeᵀ * R_tilde = (gradDiffMatrix g)ᵀ * gradDiffMatrix g)
    (hr : R_tildeᵀ *ᵥ r_tilde = -((gradDiffMatrix g)ᵀ *ᵥ g (Fin.last m))) :
    let Q_tilde := gradDiffMatrix g * R_tilde⁻¹
    let H_CH := harmCholProjectedH R_tilde r_tilde α
    Q_tildeᵀ * Q_tilde = 1 ∧ gradDiffMatrix g = Q_tilde * R_tilde ∧
      Q_tildeᵀ * A⁻¹ * Q_tilde = H_CH ∧ H_CH.IsSymm ∧ H_CH.PosDef ∧
      ∀ k : Fin (Fintype.card (Fin m)), ∃ hH : H_CH.IsHermitian, hH.eigenvaluesInc k ∈ Set.Icc
        ((hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
        ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) := by
  intro Q_tilde H_CH
  have hdetR : IsUnit R_tilde.det := (Matrix.isUnit_iff_isUnit_det R_tilde).mp hR
  have hdetRT : IsUnit (R_tildeᵀ).det := by rwa [det_transpose]
  have hQ_orth : Q_tildeᵀ * Q_tilde = 1 := by
    dsimp only [Q_tilde]
    rw [Matrix.transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc,
      ← Matrix.mul_assoc (gradDiffMatrix g)ᵀ, ← hGram, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R_tilde hdetR, Matrix.mul_one,
      Matrix.nonsing_inv_mul R_tildeᵀ hdetRT]
  have hY : gradDiffMatrix g = Q_tilde * R_tilde := by
    dsimp only [Q_tilde]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R_tilde hdetR, Matrix.mul_one]
  have hr_eq : -(Q_tildeᵀ *ᵥ g (Fin.last m)) = r_tilde := by
    dsimp only [Q_tilde]
    rw [Matrix.transpose_mul, ← mulVec_mulVec, ← mulVec_neg, ← hr, transpose_nonsing_inv,
      mulVec_mulVec, Matrix.nonsing_inv_mul R_tildeᵀ hdetRT, one_mulVec]
  obtain ⟨heq, hsymm, hpos, heig⟩ := harmCholProjectedH_spec hA hchain hα hY hQ_orth hR
  rw [hr_eq] at heq hsymm hpos heig; exact ⟨hQ_orth, hY, heq, hsymm, hpos, heig⟩

/-- Matrix-free truncated-SVD harmonic projection formula (`\eqref{eq:svdbb2}`). -/
noncomputable def harmSVDProjectedH {m s : ℕ} (s_Y : Fin s → ℝ)
    (V_Y : Matrix (Fin m) (Fin s) ℝ) (r_Y : Fin s → ℝ) (α : Fin m → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  appendCol (Matrix.diagonal s_Y * V_Yᵀ) (-r_Y) * harmonicMatrixJ α * V_Y *
    (Matrix.diagonal s_Y)⁻¹
theorem harmSVDProjectedH_def {m s : ℕ} (s_Y : Fin s → ℝ) (V_Y : Matrix (Fin m) (Fin s) ℝ)
    (r_Y : Fin s → ℝ) (α : Fin m → ℝ) :
    harmSVDProjectedH s_Y V_Y r_Y α =
      appendCol (Matrix.diagonal s_Y * V_Yᵀ) (-r_Y) * harmonicMatrixJ α * V_Y *
        (Matrix.diagonal s_Y)⁻¹ := by rfl
@[simp] theorem harmSVDProjectedH_apply {m s : ℕ} (s_Y : Fin s → ℝ)
    (V_Y : Matrix (Fin m) (Fin s) ℝ) (r_Y : Fin s → ℝ) (α : Fin m → ℝ) (i j : Fin s) :
    harmSVDProjectedH s_Y V_Y r_Y α i j =
      (appendCol (Matrix.diagonal s_Y * V_Yᵀ) (-r_Y) * harmonicMatrixJ α * V_Y *
        (Matrix.diagonal s_Y)⁻¹) i j := by rfl

/-- **Algebraic truncated-SVD harmonic projection (`\eqref{eq:svdbb2}`)**:
`U_Yᵀ * A⁻¹ * U_Y = harmSVDProjectedH s_Y V_Y (U_Yᵀ *ᵥ g (Fin.last m)) α`. -/
theorem harmSVDProjectedH_eq {n m r s : ℕ} (hs : s ≤ r) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    {D : Matrix.CompactSVD n m r} (hD : D.IsCompactSVD (gradDiffMatrix g))
    (hspos : ∀ j : Fin s, 0 < D.s (Fin.castLE hs j)) :
    let U_Y := D.U.submatrix id (Fin.castLE hs)
    let V_Y := D.V.submatrix id (Fin.castLE hs)
    let s_Y := fun j : Fin s ↦ D.s (Fin.castLE hs j)
    U_Yᵀ * A⁻¹ * U_Y = harmSVDProjectedH s_Y V_Y (U_Yᵀ *ᵥ g (Fin.last m)) α := by
  intro U_Y V_Y s_Y
  rcases (CompactSVD.isCompactSVD_iff D (gradDiffMatrix g)).mp hD with ⟨hU, hV, -, hDeval⟩
  have hY_eq := hDeval.trans (CompactSVD.eval_def D)
  have hY_VY : gradDiffMatrix g * V_Y = U_Y * diagonal s_Y := by
    rw [hY_eq, Matrix.mul_assoc, Matrix.mul_assoc]; ext a j; rw [Matrix.mul_apply]
    simp [V_Y, U_Y, s_Y, diagonal_mul, mul_diagonal, transpose_mul_submatrix_eq_ite hs hV]
  have hU_Y : U_Yᵀ * gradDiffMatrix g = diagonal s_Y * V_Yᵀ := by
    rw [hY_eq, Matrix.mul_assoc D.U, ← Matrix.mul_assoc U_Yᵀ]; ext i b; rw [Matrix.mul_apply]
    simp [U_Y, V_Y, s_Y, diagonal_mul, submatrix_transpose_mul_eq_ite hs hU]
  exact harmonic_proj_formula hA hchain hα hU_Y hY_VY <| by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hspos j).ne'

/-- **Spectral and SPD properties of truncated-SVD harmonic projection**. -/
theorem harmSVDProjectedH_spec {n m r s : ℕ} [NeZero n] (hs : s ≤ r)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ}
    {α : Fin m → ℝ} (hchain : IsQuadGradientChain A g fun j ↦ (α j)⁻¹) (hα : ∀ j, α j ≠ 0)
    {D : Matrix.CompactSVD n m r} (hD : D.IsCompactSVD (gradDiffMatrix g))
    (hspos : ∀ j : Fin s, 0 < D.s (Fin.castLE hs j)) :
    let U_Y := D.U.submatrix id (Fin.castLE hs)
    let V_Y := D.V.submatrix id (Fin.castLE hs)
    let s_Y := fun j : Fin s ↦ D.s (Fin.castLE hs j)
    let H_SVD := harmSVDProjectedH s_Y V_Y (U_Yᵀ *ᵥ g (Fin.last m)) α
    U_Yᵀ * A⁻¹ * U_Y = H_SVD ∧ H_SVD.IsSymm ∧ H_SVD.PosDef ∧
      ∀ k : Fin (Fintype.card (Fin s)), ∃ hH : H_SVD.IsHermitian, hH.eigenvaluesInc k ∈ Set.Icc
        ((hA.isHermitian.eigenvaluesInc
          ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
        ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) :=
  harmonic_proj_spec hA (orthonormalCols_submatrix_castLE hs
      ((CompactSVD.isCompactSVD_iff D (gradDiffMatrix g)).mp hD).1)
    (harmSVDProjectedH_eq hs (isUnit_of_posDef hA) hchain hα hD hspos)

/-! ### 4. Morgan Refined Rayleigh Quotient -/

/-- **Morgan refined Rayleigh quotient formula**: `S *ᵥ c = Q *ᵥ d` and
`rayleighQuotient A (S *ᵥ c) = rayleighQuotient (Qᵀ * A * Q) d` for
`d = -((R * (invStepDiag α)⁻¹) *ᵥ c)`. -/
theorem harmRitz_rayleighQuotient_eq_T {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {g : Fin (m + 1) → Fin n → ℝ} {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (α c : Fin m → ℝ) (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) :
    let S := stepMatrix g α
    let T := Qᵀ * A * Q
    let d := -((R * (invStepDiag α)⁻¹) *ᵥ c)
    S *ᵥ c = Q *ᵥ d ∧ Matrix.rayleighQuotient A (S *ᵥ c) = Matrix.rayleighQuotient T d := by
  have hSc : stepMatrix g α *ᵥ c = Q *ᵥ (-((R * (invStepDiag α)⁻¹) *ᵥ c)) := by
    rw [stepMatrix_def, hG, neg_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_neg]
  exact ⟨hSc, by rw [hSc, rayleighQuotient_conjTranspose_mul_mul A hQ]⟩

/-- **Spectral enclosure of Morgan's refined Rayleigh quotient**:
`rayleighQuotient T d ∈ [λ₁(A), λₙ(A)]`. -/
theorem harmRitz_rayleighQuotient_mem_Icc {n m : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {g : Fin (m + 1) → Fin n → ℝ} {Q : Matrix (Fin n) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {α c : Fin m → ℝ} (hG : gradMatrix g = Q * R)
    (hQ : Qᵀ * Q = 1) (hR : IsUnit R) (hα : ∀ j, α j ≠ 0) (hc : c ≠ 0) :
    let T := Qᵀ * A * Q
    let d := -((R * (invStepDiag α)⁻¹) *ᵥ c)
    Matrix.rayleighQuotient A (stepMatrix g α *ᵥ c) = Matrix.rayleighQuotient T d ∧
      Matrix.rayleighQuotient T d ∈
        Set.Icc (hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
          (hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  intro T d; have hrq := (harmRitz_rayleighQuotient_eq_T A α c hG hQ).2
  have hQd0 : Q *ᵥ d ≠ 0 := mulVec_ne_zero_of_orthonormalCols hQ fun hd ↦ hc <|
    Matrix.mulVec_injective_of_isUnit (hR.mul (isUnit_invStepDiag_inv hα))
      (by rw [mulVec_zero]; exact neg_eq_zero.mp hd)
  rw [← (harmRitz_rayleighQuotient_eq_T A α c hG hQ).1] at hQd0
  exact ⟨hrq, hrq ▸ ⟨hA.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hQd0,
    hA.isHermitian.rayleighQuotient_le_eigenvaluesInc_last hQd0⟩⟩

/-- **Memoryless reduction (`m = 1`) of Morgan's refined Rayleigh quotient**:
for `m = 1`, `rayleighQuotient T d = bb1InvStep A (g 0)`. -/
theorem harmRitz_rayleighQuotient_m_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {g : Fin 2 → Fin n → ℝ} {Q : Matrix (Fin n) (Fin 1) ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {α c : Fin 1 → ℝ} (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1)
    (hα : α 0 ≠ 0) (hc : c 0 ≠ 0) :
    let T := Qᵀ * A * Q
    let d := -((R * (invStepDiag α)⁻¹) *ᵥ c)
    Matrix.rayleighQuotient T d = bb1InvStep A (g 0) := by
  intro T d; have hSc : stepMatrix g α *ᵥ c = (-(c 0 * (α 0)⁻¹)) • g 0 := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      stepMatrix_apply_of_ne_zero g (fun j ↦ by fin_cases j; exact hα) i 0]
    simp only [Fin.castSucc_zero, Pi.smul_apply, smul_eq_mul]; ring
  rw [← (harmRitz_rayleighQuotient_eq_T A α c hG hQ).2, hSc,
    rayleighQuotient_smul A (neg_ne_zero.mpr (mul_ne_zero hc (inv_ne_zero hα))) (g 0),
    bb1InvStep_apply, rayleighQuotient_def]

/-! ### 5. Least-Squares Secant Characterization (Proposition 3(ii), (iii)) -/

section HarmonicLeastSquares

open scoped Matrix.Norms.Frobenius

/-- **Proposition 3(ii)**: when `Y.mulVec` is injective, `H₀ = Y.pinv * S = (Yᵀ * Y)⁻¹ * (Yᵀ * S)`
is the unique Frobenius-norm minimizer of `‖Y * H - S‖`. -/
theorem prop_ls_harmonic_unique_min {n m : ℕ} {Y S : Matrix (Fin n) (Fin m) ℝ}
    (hY : Function.Injective Y.mulVec) :
    let H₀ := Y.pinv * S
    H₀ = (Yᵀ * Y)⁻¹ * (Yᵀ * S) ∧ Y.IsFrobeniusLeastSquares S H₀ ∧
      ∀ H : Matrix (Fin m) (Fin m) ℝ,
        ‖Y * H₀ - S‖ ≤ ‖Y * H - S‖ ∧ (‖Y * H - S‖ = ‖Y * H₀ - S‖ ↔ H = H₀) := by
  intro H₀
  have hpinv : Y.pinv = (Yᵀ * Y)⁻¹ * Yᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hY
  have hH₀ : H₀ = (Yᵀ * Y)⁻¹ * (Yᵀ * S) := by
    dsimp only [H₀]; rw [hpinv, Matrix.mul_assoc]
  have hls : Y.IsFrobeniusLeastSquares S H₀ := Matrix.isFrobeniusLeastSquares_pinv_mul Y S
  refine ⟨hH₀, hls, fun H ↦ ⟨hls H, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩⟩
  have hHls : Y.IsFrobeniusLeastSquares S H := fun X ↦ by rw [heq]; exact hls X
  exact (Matrix.isFrobeniusLeastSquares_iff_eq_pinv_mul_of_mulVec_injective hY).mp hHls

end HarmonicLeastSquares

/-- **Proposition 3(iii)**: eigenpairs `(μ, c)` of `Y.pinv * S` coincide with eigenpairs of
`(Yᵀ * S, Yᵀ * Y)`; for `Y = A * S` (`A.PosDef`, `S.mulVec` injective, `c ≠ 0`), `0 < μ`,
`μ ∈ [λₙ(A)⁻¹, λ₁(A)⁻¹]`, and `μ⁻¹` is a harmonic Ritz value in `[λ₁(A), λₙ(A)]`. -/
theorem prop_ls_harmonic_eigen {n m : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {S Y : Matrix (Fin n) (Fin m) ℝ} (hY : Y = A * S)
    (hS : Function.Injective S.mulVec) {c : Fin m → ℝ} (hc : c ≠ 0) (μ : ℝ) :
    ((Y.pinv * S) *ᵥ c = μ • c ↔ (Yᵀ * S) *ᵥ c = μ • ((Yᵀ * Y) *ᵥ c)) ∧
    ((Y.pinv * S) *ᵥ c = μ • c →
      0 < μ ∧
        μ ∈ Set.Icc
          ((hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
          ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) ∧
        S *ᵥ c ≠ 0 ∧
        (∀ z ∈ LinearMap.range (A * S).mulVecLin,
          z ⬝ᵥ (A *ᵥ (S *ᵥ c) - μ⁻¹ • (S *ᵥ c)) = 0) ∧
        μ⁻¹ ∈ Set.Icc (hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
          (hA.isHermitian.eigenvaluesInc
            ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) := by
  have hYinj : Function.Injective Y.mulVec := fun x y hxy ↦ hS (Matrix.mulVec_injective_of_isUnit
    (isUnit_of_posDef hA) (by rwa [hY, ← mulVec_mulVec, ← mulVec_mulVec] at hxy))
  have hpinv : Y.pinv = (Yᵀ * Y)⁻¹ * Yᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hYinj
  have hpdG : (Yᵀ * Y).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self Y hYinj
  have hdetG : IsUnit (Yᵀ * Y).det := (Matrix.isUnit_iff_isUnit_det _).mp hpdG.isUnit
  have hequiv : (Y.pinv * S) *ᵥ c = μ • c ↔ (Yᵀ * S) *ᵥ c = μ • ((Yᵀ * Y) *ᵥ c) := by
    rw [hpinv, Matrix.mul_assoc]
    exact ⟨fun h ↦ by simpa [mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (Yᵀ * Y) hdetG, mulVec_smul] using congrArg ((Yᵀ * Y) *ᵥ ·) h,
      fun h ↦ by rw [← mulVec_mulVec c, h, mulVec_smul, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdetG, one_mulVec]⟩
  refine ⟨hequiv, fun heig ↦ ?_⟩
  have hsc : S *ᵥ c ≠ 0 := fun h0 ↦ hc (hS (by rw [h0, mulVec_zero]))
  have hμ_pos : 0 < μ := by
    have hcYS : 0 < c ⬝ᵥ ((Yᵀ * S) *ᵥ c) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hY,
        ← mulVec_mulVec, dotProduct_comm (A *ᵥ (S *ᵥ c))]; exact posDef_dotProduct_pos hA hsc
    have hcYY : 0 < c ⬝ᵥ ((Yᵀ * Y) *ᵥ c) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      exact dotProduct_self_pos fun h0 ↦ hc (hYinj (by rw [h0, mulVec_zero]))
    have hdot := congrArg (c ⬝ᵥ ·) (hequiv.mp heig); rw [dotProduct_smul, smul_eq_mul] at hdot
    nlinarith
  have hgal_dir := (harmGalerkin_inv_iff_direct (isUnit_of_posDef hA) hY
    (inv_ne_zero hμ_pos.ne')).mp ((harmGalerkin_inv_iff_pencil (isUnit_of_posDef hA) hY).mpr
      (by simpa only [inv_inv] using hequiv.mp heig))
  obtain ⟨-, hθ_mem, hθinv_mem⟩ := harmRitz_mem_Icc_eigenvaluesInc hA hgal_dir hsc
  rw [inv_inv] at hθinv_mem; exact ⟨hμ_pos, hθinv_mem, hsc, hgal_dir, hθ_mem⟩

end Papers.arxiv_2308_15145
