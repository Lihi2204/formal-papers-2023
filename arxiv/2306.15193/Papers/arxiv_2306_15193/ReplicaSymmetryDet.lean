module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Cheng Jiang, Hui-Ming Wang, "Two-phase
   Unsourced Random Access in Massive MIMO: Performance Analysis and Approximate Message Passing
   Decoder", arXiv:2306.15193 (v1), https://arxiv.org/abs/2306.15193. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15193/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2306_15193.ReplicatedChannel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Replica-Symmetric Kronecker Determinants and Hubbard–Stratonovich Linearization

Formalizes the replica-symmetric (RS) Kronecker decomposition of the replicated channel covariance,
the exact Kronecker-block determinant over any commutative ring, its $n \to 0$ log-determinant
derivative, Hubbard–Stratonovich Gaussian linearization, and the matrix free entropy functional
$\bar{\Phi}(\mathbf{E})$ from Section IV.A and Appendix A of Jiang and Wang (`arXiv:2306.15193v1`).

## Main declarations

- `Papers.arxiv_2306_15193.replicatedCovarianceBlock_rs_eq_kronecker`: Kronecker decomposition
  of `replicatedCovarianceBlock` under replica symmetry.
- `Papers.arxiv_2306_15193.det_kronecker_allOnes_add_one`: exact block determinant
  $\det(\boldsymbol{\amalg}_n \otimes \mathbf{B} + \mathbf{I}_n \otimes \mathbf{D}) =
  (\det \mathbf{D})^{n - 1} \det(\mathbf{D} + n\mathbf{B})$ over any commutative ring.
- `Papers.arxiv_2306_15193.rsBlockLogDet`, `Papers.arxiv_2306_15193.exp_rsBlockLogDet_eq_det`,
  `Papers.arxiv_2306_15193.hasDerivAt_rsBlockLogDet_zero_general`,
  `Papers.arxiv_2306_15193.hasDerivAt_rsBlockLogDet_zero`: analytic continuation of the RS
  block log-determinant and its $n \to 0$ derivative.
- `Papers.arxiv_2306_15193.hubbardStratonovich_properComplexGaussian`: exact Hubbard–Stratonovich
  Gaussian linearization via `TauCeti.Probability.mgf_re_dotProduct_properComplexGaussianMeasure`.
- `Papers.arxiv_2306_15193.matrixFreeEntropyBar`: matrix free entropy functional
  $\bar{\Phi}(\mathbf{E})$.

## Source correspondence

From `a.tex` (`arXiv:2306.15193v1`):
- `\label{rs}` (Eq. 35) and Eq. (36) (`a.tex:816-818`):
  `replicatedCovarianceBlock_rs_eq_kronecker`.
- `\label{xm2}` (Eq. 37): `det_kronecker_allOnes_add_one`, `rsBlockLogDet`,
  `hasDerivAt_rsBlockLogDet_zero`.
- `a.tex:810-812` (Hubbard–Stratonovich transform):
  `hubbardStratonovich_properComplexGaussian`.
- `\label{fre_ent_E}` (Eq. 12): `matrixFreeEntropyBar`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2306_15193

/-- Under replica symmetry ($\mathbf{Q}^{(a)} = \mathbf{Q}$, $\mathbf{M}^{(a)} = \mathbf{M}$,
$\mathbf{T}^{(ab)} = \mathbf{T}$), `replicatedCovarianceBlock` splits as the Kronecker sum
$\boldsymbol{\amalg}_n \otimes (\alpha^{-1}(\mathbf{C} + \mathbf{T} - \mathbf{M} - \mathbf{M}^T) +
\sigma^2 \mathbf{I}_N) + \mathbf{I}_n \otimes \alpha^{-1}(\mathbf{Q} - \mathbf{T})$. -/
theorem replicatedCovarianceBlock_rs_eq_kronecker {N n : ℕ} (αInv σSq : ℝ)
    (C M_ov Q T : Matrix (Fin N) (Fin N) ℝ) :
    replicatedCovarianceBlock αInv σSq C (fun _ ↦ Q) (fun _ ↦ M_ov) (fun _ _ ↦ T) =
      ((allOnesMatrix n ℝ ⊗ₖ (αInv • (C + T - M_ov - M_ovᵀ) + σSq • 1)) +
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (αInv • (Q - T)))).map Complex.ofReal := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [replicatedCovarianceBlock_apply, Matrix.map_apply]
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, allOnesMatrix_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, hab, hij,
      ↓reduceIte, one_mul, zero_mul] <;> push_cast <;> ring

private def rsUnitLower (m : ℕ) (R : Type*) [CommRing R] (s : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun a b ↦ if a = b then 1 else if b = 0 then s else 0

private lemma det_rsUnitLower (m : ℕ) (R : Type*) [CommRing R] (s : R) :
    (rsUnitLower m R s).det = 1 := by
  have htri : (rsUnitLower m R s).IsLowerTriangular := fun a b hab ↦ by
    have hab_ne : a ≠ b := ne_of_lt hab
    have hb0 : b ≠ 0 := by intro hb; subst hb; exact Fin.not_lt_zero a hab
    simp only [rsUnitLower, Matrix.of_apply, hab_ne, hb0, ↓reduceIte]
  rw [Matrix.det_of_isLowerTriangular (rsUnitLower m R s) htri]; simp [rsUnitLower]

private lemma rsUnitLower_neg_row {m : ℕ} {R : Type*} [CommRing R] {a : Fin (m + 1)}
    (ha : a ≠ 0) (c : Fin (m + 1)) :
    rsUnitLower m R (-1) a c = (if c = a then 1 else 0) - (if c = 0 then 1 else 0) := by
  by_cases hca : c = a
  · subst hca; simp [rsUnitLower, ha]
  · by_cases hc0 : c = 0
    · subst hc0; simp [rsUnitLower, ha, ha.symm]
    · simp [rsUnitLower, hca, Ne.symm hca, hc0]

private lemma rsUnitLower_neg_mul_one (m : ℕ) (R : Type*) [CommRing R] :
    rsUnitLower m R (-1) * rsUnitLower m R 1 = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases ha : a = 0
  · subst ha
    rw [Finset.sum_eq_single 0]
    · by_cases hb : b = 0 <;> simp [rsUnitLower, hb, eq_comm]
    · intro c _ hc; simp [rsUnitLower, Ne.symm hc, hc]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · simp_rw [rsUnitLower_neg_row ha, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hb : b = 0
    · subst hb; simp [rsUnitLower, ha]
    · by_cases hab : a = b
      · subst hab; simp [rsUnitLower, hb, Ne.symm hb]
      · simp [rsUnitLower, hab, hb, Ne.symm hb]

private lemma rsUnitLower_neg_mul_allOnes (m : ℕ) (R : Type*) [CommRing R] :
    rsUnitLower m R (-1) * allOnesMatrix (m + 1) R * rsUnitLower m R 1 =
      Matrix.of fun a b ↦ if a = 0 then (if b = 0 then ((m + 1 : ℕ) : R) else 1) else 0 := by
  have h1 : rsUnitLower m R (-1) * allOnesMatrix (m + 1) R =
      Matrix.of fun a (_ : Fin (m + 1)) ↦ if a = 0 then 1 else 0 := by
    ext a c; rw [Matrix.mul_apply]; simp only [allOnesMatrix_apply, mul_one, Matrix.of_apply]
    by_cases ha : a = 0
    · subst ha
      rw [Finset.sum_eq_single 0]
      · simp [rsUnitLower]
      · intro b _ hb; simp [rsUnitLower, Ne.symm hb, hb]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · simp_rw [rsUnitLower_neg_row ha, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, sub_self]
      exact (ite_eq_right ha).symm
  rw [h1]; ext a b; rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
  by_cases ha : a = 0
  · subst ha
    simp only [ite_true, one_mul]
    by_cases hb : b = 0
    · subst hb
      have hcol : ∀ c : Fin (m + 1), rsUnitLower m R 1 c 0 = 1 :=
        fun c ↦ by by_cases hc : c = 0 <;> simp [rsUnitLower, hc]
      simp [hcol]
    · have hcol : ∀ c : Fin (m + 1), rsUnitLower m R 1 c b = if c = b then 1 else 0 :=
        fun c ↦ by by_cases hcb : c = b <;> simp [rsUnitLower, hcb, hb]
      simp [hcol, hb]
  · simp [ha]

private def unitSumFinEquiv (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by rcases x with ⟨⟩ | i <;> simp
  right_inv a := by refine Fin.cases ?_ ?_ a <;> simp

/-- Exact replica-symmetric Kronecker-block determinant over any commutative ring `[CommRing R]`
for $n > 0$:
$\det(\boldsymbol{\amalg}_n \otimes \mathbf{B} + \mathbf{I}_n \otimes \mathbf{D}) =
(\det \mathbf{D})^{n - 1} \det(\mathbf{D} + n\mathbf{B})$. -/
theorem det_kronecker_allOnes_add_one {n N : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (B D : Matrix (Fin N) (Fin N) R) :
    ((allOnesMatrix n R ⊗ₖ B) + ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ D)).det =
      D.det ^ (n - 1) * (D + (n : R) • B).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one]
  let L := rsUnitLower m R (-1)
  let U := rsUnitLower m R 1
  let I_N : Matrix (Fin N) (Fin N) R := 1
  have hdetL : (L ⊗ₖ I_N).det = 1 := by
    rw [Matrix.det_kronecker, det_rsUnitLower, Matrix.det_one, one_pow, one_pow, one_mul]
  have hdetU : (U ⊗ₖ I_N).det = 1 := by
    rw [Matrix.det_kronecker, det_rsUnitLower, Matrix.det_one, one_pow, one_pow, one_mul]
  have hmul :
      (L ⊗ₖ I_N) *
          (allOnesMatrix (m + 1) R ⊗ₖ B + (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) ⊗ₖ D) *
          (U ⊗ₖ I_N) =
        (rsUnitLower m R (-1) * allOnesMatrix (m + 1) R * rsUnitLower m R 1) ⊗ₖ B +
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) ⊗ₖ D := by
    rw [Matrix.mul_add, Matrix.add_mul]
    dsimp only [L, U, I_N]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, rsUnitLower_neg_mul_one]
  have hdet_eq :
      (allOnesMatrix (m + 1) R ⊗ₖ B + (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) ⊗ₖ D).det =
        ((rsUnitLower m R (-1) * allOnesMatrix (m + 1) R * rsUnitLower m R 1) ⊗ₖ B +
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) ⊗ₖ D).det := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, hdetL, hdetU, one_mul, mul_one] at h; exact h
  rw [hdet_eq, rsUnitLower_neg_mul_allOnes]
  let e : (Unit × Fin N) ⊕ (Fin m × Fin N) ≃ Fin (m + 1) × Fin N :=
    (Equiv.sumProdDistrib Unit (Fin m) (Fin N)).symm.trans
      ((unitSumFinEquiv m).prodCongr (Equiv.refl (Fin N)))
  rw [← Matrix.det_reindex_self e.symm]
  let M00 : Matrix (Unit × Fin N) (Unit × Fin N) R :=
    (D + ((m + 1 : ℕ) : R) • B).submatrix Prod.snd Prod.snd
  let M01 : Matrix (Unit × Fin N) (Fin m × Fin N) R := Matrix.of fun (_, i) (_, j) ↦ B i j
  let M11 : Matrix (Fin m × Fin N) (Fin m × Fin N) R := (1 : Matrix (Fin m) (Fin m) R) ⊗ₖ D
  have hblocks :
      Matrix.reindex e.symm e.symm
        ((Matrix.of fun a b ↦ if a = 0 then (if b = 0 then ((m + 1 : ℕ) : R) else 1) else 0) ⊗ₖ B +
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) ⊗ₖ D) =
        Matrix.fromBlocks M00 M01 0 M11 := by
    ext p q
    rcases p with ⟨⟨⟩, i⟩ | ⟨a, i⟩ <;> rcases q with ⟨⟨⟩, j⟩ | ⟨b, j⟩ <;>
      simp [e, unitSumFinEquiv, M00, M01, M11, Matrix.one_apply, Fin.succ_ne_zero,
        Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj, add_comm]
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁]
  let heUnit : Unit × Fin N ≃ Fin N := Equiv.uniqueProd (Fin N) Unit
  have hdet00 : M00.det = (D + ((m + 1 : ℕ) : R) • B).det := by
    have hsub : M00 = Matrix.reindex heUnit.symm heUnit.symm (D + ((m + 1 : ℕ) : R) • B) := by
      ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩; rfl
    rw [hsub, Matrix.det_reindex_self heUnit.symm]
  have hdet11 : M11.det = D.det ^ m := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin]
  rw [hdet00, hdet11, mul_comm]

/-- Analytic continuation of the RS block log-determinant
$(n - 1)\log\det \mathbf{D} + \log\det(\mathbf{D} + n\mathbf{B})$ for $n \in \mathbb{R}$. -/
def rsBlockLogDet {N : ℕ} (D B : Matrix (Fin N) (Fin N) ℝ) (n : ℝ) : ℝ :=
  (n - 1) * Real.log D.det + Real.log (D + n • B).det

/-- Definitional unfolding of `rsBlockLogDet`. -/
theorem rsBlockLogDet_def {N : ℕ} (D B : Matrix (Fin N) (Fin N) ℝ) (n : ℝ) :
    rsBlockLogDet D B n = (n - 1) * Real.log D.det + Real.log (D + n • B).det := by rfl

/-- For positive integer $n > 0$ with positive determinants, $\exp(\mathrm{rsBlockLogDet}\,D\,B\,n)$
recovers $\det(\boldsymbol{\amalg}_n \otimes \mathbf{B} + \mathbf{I}_n \otimes \mathbf{D})$. -/
theorem exp_rsBlockLogDet_eq_det {n N : ℕ} (hn : 0 < n) (D B : Matrix (Fin N) (Fin N) ℝ)
    (hD : 0 < D.det) (hDB : 0 < (D + (n : ℝ) • B).det) :
    Real.exp (rsBlockLogDet D B n) =
      ((allOnesMatrix n ℝ ⊗ₖ B) + ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D)).det := by
  rw [rsBlockLogDet_def, Real.exp_add, mul_comm ((n : ℝ) - 1), Real.exp_mul, Real.exp_log hD,
    Real.exp_log hDB, det_kronecker_allOnes_add_one hn B D]
  have hsub : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hsub, Real.rpow_natCast]

/-- Derivative at $n = 0$ of `rsBlockLogDet D B` for any invertible real matrix $\mathbf{D}$:
$\left.\frac{d}{dn}\right|_{n=0} \left((n - 1)\log\det\mathbf{D} + \log\det(\mathbf{D} +
n\mathbf{B})\right) = \log\det\mathbf{D} + \mathrm{Tr}(\mathbf{D}^{-1}\mathbf{B})$. -/
theorem hasDerivAt_rsBlockLogDet_zero_general {N : ℕ} (D B : Matrix (Fin N) (Fin N) ℝ)
    (hD : D.det ≠ 0) :
    HasDerivAt (rsBlockLogDet D B) (Real.log D.det + (D⁻¹ * B).trace) 0 := by
  have hfac : ∀ n : ℝ, (D + n • B).det = D.det * (1 + n • (D⁻¹ * B)).det := fun n ↦ by
    have hm : D * (1 + n • (D⁻¹ * B)) = D + n • B := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD), Matrix.one_mul]
    rw [← hm, Matrix.det_mul]
  have hdet : HasDerivAt (fun n : ℝ ↦ (D + n • B).det) (D.det * (D⁻¹ * B).trace) 0 := by
    simp_rw [hfac]
    exact (Matrix.hasDerivAt_det_one_add_smul (D⁻¹ * B)).const_mul D.det
  have hlog : HasDerivAt (fun n : ℝ ↦ Real.log (D + n • B).det) ((D⁻¹ * B).trace) 0 := by
    have hl := hdet.log (by simpa only [zero_smul, add_zero] using hD)
    simpa only [zero_smul, add_zero, mul_div_cancel_left₀ _ hD] using hl
  have hlin : HasDerivAt (fun n : ℝ ↦ (n - 1) * Real.log D.det) (Real.log D.det) 0 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).sub_const 1).mul_const (Real.log D.det)
  exact hlin.fun_add hlog

/-- Exact $n \to 0$ derivative of the RS channel log-determinant (`\label{xm2}`, Eq. 37). -/
theorem hasDerivAt_rsBlockLogDet_zero {N : ℕ} {α σSq : ℝ} (hσ : σSq ≠ 0)
    (C M_ov Q T : Matrix (Fin N) (Fin N) ℝ)
    (hA : (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T)).det ≠ 0) :
    let D : Matrix (Fin N) (Fin N) ℝ := 1 + (α * σSq)⁻¹ • (Q - T)
    let B : Matrix (Fin N) (Fin N) ℝ := σSq⁻¹ • (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1)
    HasDerivAt (rsBlockLogDet D B)
      (Real.log (1 + (α * σSq)⁻¹ • (Q - T)).det +
        ((σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • (Q - T))⁻¹ *
          (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1)).trace) 0 := by
  intro D B
  let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • (Q - T)
  have hD_eq : D = σSq⁻¹ • A := by
    simp only [D, A, smul_add, smul_smul, inv_mul_cancel₀ hσ, one_smul]; congr 2; ring
  have hD_det : D.det ≠ 0 := by
    rw [hD_eq, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero N (inv_ne_zero hσ)) hA
  have hD_inv : D⁻¹ = σSq • A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [hD_eq, smul_mul_smul_comm, mul_inv_cancel₀ hσ, one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)]
  have hDB : D⁻¹ * B = A⁻¹ * (α⁻¹ • (C + T - M_ov - M_ovᵀ) + σSq • 1) := by
    rw [hD_inv, smul_mul_smul_comm, mul_inv_cancel₀ hσ, one_smul]
  have hderiv := hasDerivAt_rsBlockLogDet_zero_general D B hD_det
  rwa [hDB] at hderiv

/-- Exact Hubbard–Stratonovich Gaussian linearization for any positive-semidefinite real symmetric
matrix $\hat{\mathbf{T}} \succeq 0$, proved via
`TauCeti.Probability.mgf_re_dotProduct_properComplexGaussianMeasure` at $t = 2$. -/
theorem hubbardStratonovich_properComplexGaussian {n N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : T.PosSemidef) (x : Fin n → Fin N → ℝ) :
    Real.exp (∑ a : Fin n, ∑ b : Fin n, if a < b then x a ⬝ᵥ (T *ᵥ x b) else 0) =
      ∫ z : Fin N → ℂ,
        Real.exp (∑ a : Fin n, Real.sqrt 2 * ((CFC.sqrt T *ᵥ x a) ⬝ᵥ (Complex.re ∘ z)) -
          2⁻¹ * ∑ a : Fin n, x a ⬝ᵥ (T *ᵥ x a))
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
  let u : Fin N → ℝ := (Real.sqrt 2)⁻¹ • ∑ a : Fin n, CFC.sqrt T *ᵥ x a
  let q : Fin N → ℂ := fun j ↦ (u j : ℂ)
  have hmgf := mgf_re_dotProduct_properComplexGaussianMeasure 0 q Matrix.PosDef.one.posSemidef 2
  change (∫ z : Fin N → ℂ, Real.exp (2 * (star q ⬝ᵥ z).re) ∂μ) =
    Real.exp (2 * (star q ⬝ᵥ (0 : Fin N → ℂ)).re +
      2 ^ 2 / 4 * (star q ⬝ᵥ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ q).re) at hmgf
  have hsqrt_symm : (CFC.sqrt T)ᵀ = CFC.sqrt T := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg T)).isHermitian.eq]
  have hT_symm : Tᵀ = T := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hT.isHermitian.eq]
  have hquad_single : ∀ a b : Fin n, (CFC.sqrt T *ᵥ x a) ⬝ᵥ (CFC.sqrt T *ᵥ x b) =
      x a ⬝ᵥ (T *ᵥ x b) := fun a b ↦ by
    calc (CFC.sqrt T *ᵥ x a) ⬝ᵥ (CFC.sqrt T *ᵥ x b)
        = (x a ᵥ* (CFC.sqrt T)ᵀ) ⬝ᵥ (CFC.sqrt T *ᵥ x b) := by rw [Matrix.vecMul_transpose]
      _ = x a ᵥ* CFC.sqrt T ᵥ* CFC.sqrt T ⬝ᵥ x b := by rw [hsqrt_symm, Matrix.dotProduct_mulVec]
      _ = x a ᵥ* (CFC.sqrt T * CFC.sqrt T) ⬝ᵥ x b := by rw [Matrix.vecMul_vecMul]
      _ = x a ⬝ᵥ (T *ᵥ x b) := by
        rw [CFC.sqrt_mul_sqrt_self T hT.nonneg, ← Matrix.dotProduct_mulVec]
  have hquad_symm : ∀ a b : Fin n, x a ⬝ᵥ (T *ᵥ x b) = x b ⬝ᵥ (T *ᵥ x a) := fun a b ↦ by
    calc x a ⬝ᵥ (T *ᵥ x b)
        = (x a ᵥ* T) ⬝ᵥ x b := by rw [Matrix.dotProduct_mulVec]
      _ = (x a ᵥ* Tᵀ) ⬝ᵥ x b := by rw [hT_symm]
      _ = (T *ᵥ x a) ⬝ᵥ x b := by rw [Matrix.vecMul_transpose]
      _ = x b ⬝ᵥ (T *ᵥ x a) := dotProduct_comm _ _
  have hlhs :
      ∀ z : Fin N → ℂ,
        2 * (star q ⬝ᵥ z).re =
          ∑ a : Fin n, Real.sqrt 2 * ((CFC.sqrt T *ᵥ x a) ⬝ᵥ (Complex.re ∘ z)) := by
    intro z
    have hdot : (star q ⬝ᵥ z).re = u ⬝ᵥ (Complex.re ∘ z) := by
      simp only [dotProduct, q, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.re_sum, Complex.re_ofReal_mul]; rfl
    rw [hdot]; simp only [u, smul_dotProduct, sum_dotProduct, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; linarith
    rw [← mul_assoc, h2]
  have hrhs :
      2 * (star q ⬝ᵥ (0 : Fin N → ℂ)).re +
          2 ^ 2 / 4 * (star q ⬝ᵥ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ q).re =
        (∑ a : Fin n, ∑ b : Fin n, if a < b then x a ⬝ᵥ (T *ᵥ x b) else 0) +
          2⁻¹ * ∑ a : Fin n, x a ⬝ᵥ (T *ᵥ x a) := by
    have h1 : (star q ⬝ᵥ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ q).re = u ⬝ᵥ u := by
      rw [Matrix.one_mulVec]
      simp only [dotProduct, q, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    simp only [dotProduct_zero, Complex.zero_re, mul_zero, zero_add,
      show (2 : ℝ) ^ 2 / 4 = 1 by norm_num, one_mul, h1]
    have huu : u ⬝ᵥ u = 2⁻¹ * ∑ a : Fin n, ∑ b : Fin n, x a ⬝ᵥ (T *ᵥ x b) := by
      simp only [u, smul_dotProduct, dotProduct_smul, sum_dotProduct, dotProduct_sum,
        smul_eq_mul, hquad_single]
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num),
        Finset.sum_comm]
    rw [huu]
    have htri :
        ∀ a b : Fin n,
          x a ⬝ᵥ (T *ᵥ x b) =
            (if a < b then x a ⬝ᵥ (T *ᵥ x b) else 0) +
              (if b < a then x a ⬝ᵥ (T *ᵥ x b) else 0) +
              (if a = b then x a ⬝ᵥ (T *ᵥ x b) else 0) := by
      intro a b; rcases lt_trichotomy a b with hab | rfl | hba
      · simp [hab, hab.asymm, hab.ne]
      · simp
      · simp [hba, hba.asymm, hba.ne']
    have hswap :
        (∑ a : Fin n, ∑ b : Fin n, if b < a then x a ⬝ᵥ (T *ᵥ x b) else 0) =
          ∑ a : Fin n, ∑ b : Fin n, if a < b then x a ⬝ᵥ (T *ᵥ x b) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
        by split_ifs <;> simp [hquad_symm a b]
    have hdiag :
        (∑ a : Fin n, ∑ b : Fin n, if a = b then x a ⬝ᵥ (T *ᵥ x b) else 0) =
          ∑ a : Fin n, x a ⬝ᵥ (T *ᵥ x a) :=
      Finset.sum_congr rfl fun a _ ↦ by simp
    conv_lhs =>
      arg 2
      rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ htri a b]
    simp_rw [Finset.sum_add_distrib, hswap, hdiag]; ring
  rw [hrhs] at hmgf; simp_rw [hlhs] at hmgf
  let c : ℝ := -(2⁻¹ * ∑ a : Fin n, x a ⬝ᵥ (T *ᵥ x a))
  have hmul_c := congrArg (fun v ↦ Real.exp c * v) hmgf
  rw [← integral_const_mul] at hmul_c
  have hint_rew :
      (∫ z : Fin N → ℂ,
          Real.exp c * Real.exp (∑ a : Fin n, Real.sqrt 2 *
            ((CFC.sqrt T *ᵥ x a) ⬝ᵥ (Complex.re ∘ z))) ∂μ) =
        ∫ z : Fin N → ℂ,
          Real.exp (∑ a : Fin n, Real.sqrt 2 * ((CFC.sqrt T *ᵥ x a) ⬝ᵥ (Complex.re ∘ z)) -
            2⁻¹ * ∑ a : Fin n, x a ⬝ᵥ (T *ᵥ x a)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; simp only [c]; ring)
  rw [hint_rew, ← Real.exp_add] at hmul_c
  have hexp_rhs :
      c + ((∑ a : Fin n, ∑ b : Fin n, if a < b then x a ⬝ᵥ (T *ᵥ x b) else 0) +
          2⁻¹ * ∑ a : Fin n, x a ⬝ᵥ (T *ᵥ x a)) =
        ∑ a : Fin n, ∑ b : Fin n, if a < b then x a ⬝ᵥ (T *ᵥ x b) else 0 := by
    simp only [c]; ring
  rw [hexp_rhs] at hmul_c
  exact hmul_c.symm

/-- Matrix-valued free entropy function $\bar{\Phi}(\mathbf{E})$ (`\label{fre_ent_E}`, Eq. 12). -/
def matrixFreeEntropyBar (N : ℕ) (α σSq : ℝ) (C E : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • E;
  -(A⁻¹ * ((α * σSq) • 1 + C)).trace -
    α * Real.log A.det +
    (N : ℝ)⁻¹ * ∑ i : Fin N,
      ∫ z : Fin N → ℂ,
        Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
          Real.exp (2 * ((A⁻¹ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) +
            2 * ((CFC.sqrt A⁻¹ *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
            (A⁻¹ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j))
        ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))

/-- Definitional unfolding of `matrixFreeEntropyBar`. -/
theorem matrixFreeEntropyBar_def (N : ℕ) (α σSq : ℝ) (C E : Matrix (Fin N) (Fin N) ℝ) :
    matrixFreeEntropyBar N α σSq C E =
      (let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • E;
      -(A⁻¹ * ((α * σSq) • 1 + C)).trace -
        α * Real.log A.det +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ∫ z : Fin N → ℂ,
            Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
              Real.exp (2 * ((A⁻¹ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) +
                2 * ((CFC.sqrt A⁻¹ *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
                (A⁻¹ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j))
            ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))) := by rfl

/-- Replica-symmetric two-parameter error covariance matrix
$\mathbf{E} = d\mathbf{I}_N + b\boldsymbol{\amalg}_N$ (`\label{symm}`, Eq. 14, with $d = a - b$). -/
def symmetricErrorMatrix (N : ℕ) (d b : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  d • (1 : Matrix (Fin N) (Fin N) ℝ) + b • allOnesMatrix N ℝ

/-- Definitional unfolding of `symmetricErrorMatrix`. -/
theorem symmetricErrorMatrix_def (N : ℕ) (d b : ℝ) :
    symmetricErrorMatrix N d b =
      d • (1 : Matrix (Fin N) (Fin N) ℝ) + b • allOnesMatrix N ℝ := by rfl

/-- Entry evaluation of `symmetricErrorMatrix`. -/
@[simp, grind =]
theorem symmetricErrorMatrix_apply (N : ℕ) (d b : ℝ) (i j : Fin N) :
    symmetricErrorMatrix N d b i j = (if i = j then d else 0) + b := by
  simp [symmetricErrorMatrix_def, Matrix.one_apply]

/-- `symmetricErrorMatrix` is symmetric under matrix transposition. -/
@[simp]
theorem symmetricErrorMatrix_transpose (N : ℕ) (d b : ℝ) :
    (symmetricErrorMatrix N d b)ᵀ = symmetricErrorMatrix N d b := by
  simp [symmetricErrorMatrix_def]

end Papers.arxiv_2306_15193

end
