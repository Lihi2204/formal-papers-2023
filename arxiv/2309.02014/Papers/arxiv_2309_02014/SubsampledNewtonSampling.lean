module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Papers.arxiv_2309_02014.EffectiveDimension

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Subsampled Newton Preconditioner Spectral Approximation via Uniform Sampling

Empirical subsampled Gram matrices, Loewner and whitening helpers, uniform ridge-leverage spectral
approximation via without-replacement intrinsic-dimension Matrix Bernstein concentration, and the
Subsampled Newton (SSN) preconditioner spectral approximation guarantee (`proposition:SSNPrecond`)
on regularized GLM carriers (`ssnPrecond`, `glmRegHessian`, `ridgeLeverageCoherence`,
`effectiveDim`), formalized from Zachary Frangella, Pratik Rathore, Shipu Zhao, and Madeleine Udell,
*PROMISE: Preconditioned Stochastic Optimization Methods by Incorporating Scalable Curvature
Estimates*, `arXiv:2309.02014` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_02014.subsampledGram`, `Papers.arxiv_2309_02014.subsampledGram_def`,
  `Papers.arxiv_2309_02014.subsampledGram_zero`,
  `Papers.arxiv_2309_02014.subsampledGram_zero_batch`,
  `Papers.arxiv_2309_02014.isSymm_subsampledGram`,
  `Papers.arxiv_2309_02014.posSemidef_subsampledGram`: empirical without-replacement subsampled
  Gram matrix and its symmetry and positive-semidefiniteness APIs.
* `Papers.arxiv_2309_02014.loewner_smul_le_smul_of_posSemidef`,
  `Papers.arxiv_2309_02014.loewner_smul_le_smul_left`: Loewner scalar monotonicity helpers.
* `Papers.arxiv_2309_02014.probReal_subsampledGram_spectralApprox`,
  `Papers.arxiv_2309_02014.probReal_subsampledGram_spectralApprox_shift`: uniform ridge-leverage
  spectral approximation ingredients via without-replacement intrinsic-dimension Matrix Bernstein
  concentration for all `0 ≤ L` and `0 < δ`.
* `Papers.arxiv_2309_02014.ssnPrecond_eq_subsampledGram_add`,
  `Papers.arxiv_2309_02014.proposition_SSNPrecond`,
  `Papers.arxiv_2309_02014.proposition_SSNPrecond_isSpectralApprox`: Subsampled Newton
  preconditioner $\zeta$-spectral approximation theorem (`proposition:SSNPrecond`) and its
  `IsSpectralApprox` corollary directly on `ssnPrecond`, `glmRegHessian`, `ridgeLeverageCoherence`,
  and `effectiveDim`.
* `Papers.arxiv_2309_02014.permFin2Equiv`, `Papers.arxiv_2309_02014.permFin2Equiv_zero`,
  `Papers.arxiv_2309_02014.permFin2Equiv_one`,
  `Papers.arxiv_2309_02014.permFin2Equiv_symm_apply`,
  `Papers.arxiv_2309_02014.exists_ssn_sampling_witness`: concrete permutation equivalence and
  strict-subsampling (`b_H = 2 < n = 3`, `p = 2`) non-vacuity witness invoking
  `proposition_SSNPrecond_isSpectralApprox`.

## Source correspondence

* `preconditioners.tex` (compiled `\preprintfalse` JMLR revision of
  `arXiv:2309.02014`, dated `2023-09-05`): `\label{proposition:SSNPrecond}`
  (`Papers.arxiv_2309_02014.proposition_SSNPrecond`,
  `Papers.arxiv_2309_02014.proposition_SSNPrecond_isSpectralApprox`, proved via
  `Papers.arxiv_2309_02014.probReal_subsampledGram_spectralApprox` and
  `Papers.arxiv_2309_02014.isSpectralApprox_shift_down`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2309_02014

/-! ### 1. Empirical Subsampled Gram Matrix -/

section SubsampledGram

/-- Empirical Gram matrix formed by averaging outer products over a permuted subsample of size
`b_H`. -/
def subsampledGram {n p b_H : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (perm : Equiv.Perm (Fin n)) (e : Fin b_H ↪ Fin n) : Matrix (Fin p) (Fin p) ℝ :=
  (b_H : ℝ)⁻¹ • ∑ t : Fin b_H, Matrix.vecMulVec (M (perm (e t))) (M (perm (e t)))

/-- Definitional unfolding of `subsampledGram`. -/
theorem subsampledGram_def {n p b_H : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (perm : Equiv.Perm (Fin n)) (e : Fin b_H ↪ Fin n) :
    subsampledGram M perm e =
      (b_H : ℝ)⁻¹ • ∑ t : Fin b_H, Matrix.vecMulVec (M (perm (e t))) (M (perm (e t))) := rfl

@[simp] theorem subsampledGram_zero {n p b_H : ℕ} (perm : Equiv.Perm (Fin n))
    (e : Fin b_H ↪ Fin n) : subsampledGram (0 : Matrix (Fin n) (Fin p) ℝ) perm e = 0 := by
  ext i j; simp [subsampledGram_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp] theorem subsampledGram_zero_batch {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (perm : Equiv.Perm (Fin n)) (e : Fin 0 ↪ Fin n) : subsampledGram M perm e = 0 := by
  simp [subsampledGram_def]

/-- Symmetry of the empirical subsampled Gram matrix `subsampledGram M perm e`. -/
theorem isSymm_subsampledGram {n p b_H : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (perm : Equiv.Perm (Fin n)) (e : Fin b_H ↪ Fin n) : (subsampledGram M perm e).IsSymm := by
  rw [subsampledGram_def]
  refine (Finset.sum_induction _ Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.isSymm_zero fun t _ ↦ ?_).smul _
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.posSemidef_vecMulVec_self_star (M (perm (e t)))).isHermitian

/-- Positive semidefiniteness of the empirical subsampled Gram matrix `subsampledGram M perm e`. -/
theorem posSemidef_subsampledGram {n p b_H : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (perm : Equiv.Perm (Fin n)) (e : Fin b_H ↪ Fin n) :
    (subsampledGram M perm e).PosSemidef := by
  rw [subsampledGram_def]
  refine (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun t _ ↦ ?_).smul (by positivity)
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (M (perm (e t)))

end SubsampledGram

/-! ### 2. Matrix Loewner and Whitening Helpers -/

section LoewnerAndWhitening

/-- Loewner scalar monotonicity for a PSD matrix: `a ≤ b → M.PosSemidef → a • M ≤ b • M`. -/
theorem loewner_smul_le_smul_of_posSemidef {d : Type*} {a b : ℝ} (hab : a ≤ b)
    {M : Matrix d d ℝ} (hM : M.PosSemidef) : a • M ≤ b • M := by
  rw [Matrix.le_iff, ← sub_smul]; exact hM.smul (sub_nonneg.mpr hab)

/-- Left Loewner scalar monotonicity: `0 ≤ c → X ≤ Y → c • X ≤ c • Y`. -/
theorem loewner_smul_le_smul_left {d : Type*} {c : ℝ} (hc : 0 ≤ c)
    {X Y : Matrix d d ℝ} (hXY : X ≤ Y) : c • X ≤ c • Y := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hXY).smul hc

private lemma sum_vecMulVec_rows {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    ∑ i : Fin n, Matrix.vecMulVec (M i) (M i) = Mᵀ * M := by
  ext j k; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]

private lemma posDef_add_smul_one {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {ρ : ℝ} (hρ : 0 < ρ) : (A + ρ • 1).PosDef := by
  rw [add_comm]; exact (Matrix.PosDef.one.smul hρ).add_posSemidef hA

private lemma isSymm_inv_cfcSqrt {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    ((CFC.sqrt A)⁻¹).IsSymm := by
  rw [hA.posSemidef.inv_sqrt]
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).isHermitian

private lemma cfcSqrt_inv_sq {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  rw [hA.posSemidef.inv_sqrt]; exact CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg

private lemma conjugate_le_iff {p : ℕ} {C X Y : Matrix (Fin p) (Fin p) ℝ}
    (hC_symm : C.IsSymm) (hC_unit : IsUnit C) : C * X * C ≤ C * Y * C ↔ X ≤ Y := by
  have hCT : Cᴴ = C := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hC_symm.eq]
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC_unit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same C⁻¹
    rw [Matrix.conjTranspose_nonsing_inv, hCT, ← Matrix.sub_mul, ← Matrix.mul_sub] at h1
    have h2 : C⁻¹ * (C * (Y - X) * C) * C⁻¹ = Y - X := by
      calc C⁻¹ * (C * (Y - X) * C) * C⁻¹ = (C⁻¹ * C) * (Y - X) * (C * C⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = Y - X := by
            rw [Matrix.nonsing_inv_mul C hdet, Matrix.mul_nonsing_inv C hdet,
              Matrix.one_mul, Matrix.mul_one]
    exact Matrix.le_iff.mpr (h2 ▸ h1)
  · exact Matrix.le_iff.mpr (by
      simpa only [hCT, Matrix.mul_sub, Matrix.sub_mul] using
        (Matrix.le_iff.mp h).conjTranspose_mul_mul_same C)

end LoewnerAndWhitening

/-! ### 3. Uniform Ridge-Leverage Matrix Sampling (`proposition:SSNPrecond`) -/

section UniformRidgeSampling

private lemma ridge_filter_bounds {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let H := A + ρ • 1; let S := (CFC.sqrt H)⁻¹; let D := S * A * S
    D.PosSemidef ∧ D.IsSymm ∧ D = 1 - ρ • H⁻¹ ∧ D ≤ 1 ∧ (1 - D).PosDef := by
  intro H S D
  have hH : H.PosDef := posDef_add_smul_one hA hρ
  have hST : Sᴴ = S := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_inv_cfcSqrt hH).eq]
  have hD_psd : D.PosSemidef := by have h1 := hA.conjTranspose_mul_mul_same S; rwa [hST] at h1
  have hSHS : S * H * S = 1 := by
    simpa using hH.inv_sqrt_mul_add_mul_inv_sqrt (0 : Matrix (Fin p) (Fin 0) ℝ) 0
  have hD_eq : D = 1 - ρ • H⁻¹ := by
    calc D = S * (H - ρ • 1) * S := by rw [← eq_sub_of_add_eq (rfl : A + ρ • 1 = H)]
      _ = S * H * S - ρ • (S * S) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
      _ = 1 - ρ • H⁻¹ := by rw [hSHS, cfcSqrt_inv_sq hH]
  have h1D_pd : (1 - D).PosDef := by rw [hD_eq, sub_sub_cancel]; exact hH.inv.smul hρ
  exact ⟨hD_psd, Matrix.isHermitian_iff_isSymm.mp hD_psd.isHermitian, hD_eq,
    Matrix.le_iff.mpr h1D_pd.posSemidef, h1D_pd⟩

private lemma rankOne_whitened_bounds {p : ℕ} (v : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosDef) :
    let S := (CFC.sqrt H)⁻¹; let Y := S * Matrix.vecMulVec v v * S
    Y.PosSemidef ∧ Y.IsSymm ∧ Y ^ 2 = (v ⬝ᵥ H⁻¹ *ᵥ v) • Y ∧ Y ≤ (v ⬝ᵥ H⁻¹ *ᵥ v) • 1 := by
  intro S Y
  have hST : Sᵀ = S := (isSymm_inv_cfcSqrt hH).eq
  let w := S *ᵥ v
  have hY_eq : Y = Matrix.vecMulVec w w := by
    ext i j
    have hwj : w j = ∑ l : Fin p, v l * S l j := by
      change (∑ l : Fin p, S j l * v l) = _
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← Matrix.transpose_apply S l j, hST, mul_comm]
    change (S * Matrix.vecMulVec v v * S) i j = w i * w j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, show w i = ∑ k, S i k * v k from rfl,
      hwj, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hY_psd : Y.PosSemidef := by
    rw [hY_eq]; simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star w
  have hY_symm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hY_psd.isHermitian
  have hw_dot : w ⬝ᵥ w = v ⬝ᵥ H⁻¹ *ᵥ v := by
    calc (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = (Sᵀ *ᵥ (S *ᵥ v)) ⬝ᵥ v := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = v ⬝ᵥ ((S * S) *ᵥ v) := by rw [hST, Matrix.mulVec_mulVec, dotProduct_comm]
      _ = v ⬝ᵥ H⁻¹ *ᵥ v := by rw [cfcSqrt_inv_sq hH]
  have hY_sq : Y ^ 2 = (v ⬝ᵥ H⁻¹ *ᵥ v) • Y := by
    rw [sq, hY_eq, ← hw_dot]; ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hY_le : Y ≤ (v ⬝ᵥ H⁻¹ *ᵥ v) • 1 := by
    rw [hY_eq, ← hw_dot, Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_one.smul _).sub (hY_eq ▸ hY_symm))) fun x ↦ ?_
    have hcs := real_inner_mul_inner_self_le (WithLp.toLp 2 w) (WithLp.toLp 2 x)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm x w] at hcs
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, op_smul_eq_smul, smul_eq_mul,
      dotProduct_comm x w, sub_nonneg] using hcs
  exact ⟨hY_psd, hY_symm, hY_sq, hY_le⟩

private lemma posSemidef_single_diag {p : ℕ} (i : Fin p) {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.single i i c).PosSemidef := by
  have heq : Matrix.single i i c = Matrix.diagonal (fun j ↦ if j = i then c else 0) := by
    ext j k; by_cases hjk : j = k
    · subst hjk; by_cases hji : j = i
      · subst hji; simp [Matrix.single]
      · simp [Matrix.single, hji, Ne.symm hji]
    · simp only [Matrix.single, Matrix.diagonal, Matrix.of_apply, hjk, ↓reduceIte]
      split_ifs with h1 <;> [exact absurd (h1.1.symm.trans h1.2) hjk; rfl]
  rw [heq, Matrix.posSemidef_diagonal_iff]; intro j; split_ifs <;> linarith

private lemma norm_add_single_bounds {p : ℕ} (hp : 0 < p) {D : Matrix (Fin p) (Fin p) ℝ}
    (hD_psd : D.PosSemidef) (hD_le1 : D ≤ 1) :
    let i₀ : Fin p := ⟨0, hp⟩; let E := Matrix.single i₀ i₀ (1 : ℝ)
    (D + E).PosSemidef ∧ 1 ≤ ‖D + E‖ ∧ ‖D + E‖ ≤ 2 ∧ (D + E).trace = D.trace + 1 := by
  intro i₀ E
  have : NeZero p := ⟨hp.ne'⟩; have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have hDE_psd : (D + E).PosSemidef := hD_psd.add (posSemidef_single_diag i₀ zero_le_one)
  have hE_le1 : E ≤ 1 := by
    have heq : (1 : Matrix (Fin p) (Fin p) ℝ) - E =
        Matrix.diagonal (fun j ↦ if j = i₀ then 0 else 1) := by
      ext j k; by_cases hjk : j = k
      · subst hjk; by_cases hji : j = i₀
        · subst hji; simp [E, Matrix.single]
        · simp [E, Matrix.single, hji, Ne.symm hji]
      · simp only [Matrix.sub_apply, Matrix.one_apply, E, Matrix.single, Matrix.diagonal,
          Matrix.of_apply, hjk, ↓reduceIte]
        split_ifs with h1 <;> [exact absurd (h1.1.symm.trans h1.2) hjk; simp]
    rw [Matrix.le_iff, heq, Matrix.posSemidef_diagonal_iff]; intro j; split_ifs <;> norm_num
  have hnorm_le2 : ‖D + E‖ ≤ 2 := by
    rw [← hDE_psd.lambdaMax_eq_norm,
      (Matrix.isHermitian_iff_isSymm.mp hDE_psd.isHermitian).lambdaMax_le_iff_le_smul_one]
    exact (add_le_add hD_le1 hE_le1).trans_eq (two_smul ℝ (1 : Matrix (Fin p) (Fin p) ℝ)).symm
  have h1_le_norm : 1 ≤ ‖D + E‖ := by
    have hdiag : 1 ≤ (D + E) i₀ i₀ := by
      have hd0 : 0 ≤ D i₀ i₀ := by simpa using hD_psd.diag_nonneg
      simp only [Matrix.add_apply, E, Matrix.single_apply_same]; linarith
    exact hdiag.trans ((le_abs_self _).trans (Matrix.norm_apply_le_l2_opNorm (D + E) i₀ i₀))
  have htr : (D + E).trace = D.trace + 1 := by
    rw [Matrix.trace_add]; simp [E, Matrix.trace, Matrix.diag_apply, Matrix.single]
  exact ⟨hDE_psd, h1_le_norm, hnorm_le2, htr⟩

/-- **Uniform Ridge-Leverage Spectral Approximation** (ingredient proving `proposition:SSNPrecond`):
for `M : Matrix (Fin n) (Fin p) ℝ`, regularization `ρ > 0`, accuracy `0 < ζ₀ < 1`, failure
parameter `0 < δ`, and leverage bound `0 ≤ L` (with no `1 ≤ L` restriction), if `b_H` satisfies
`32 * L * log (4 * (d_eff + 1) / δ) / ζ₀ ^ 2 ≤ b_H`, then with probability at least `1 - δ`,
`(1 - ζ₀) • (subsampledGram M (perm ω) e + ρ • 1) ≤ (n : ℝ)⁻¹ • (Mᵀ * M) + ρ • 1 ≤`
`(1 + ζ₀) • (subsampledGram M (perm ω) e + ρ • 1)`. -/
theorem probReal_subsampledGram_spectralApprox {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p b_H : ℕ} (hn : 0 < n) (hp : 0 < p) (hb : 0 < b_H)
    (M : Matrix (Fin n) (Fin p) ℝ) (e : Fin b_H ↪ Fin n)
    {perm : Ω → Equiv.Perm (Fin n)} (hperm : IsUniformFintype perm μ)
    {ρ ζ₀ δ L : ℝ} (hρ : 0 < ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hδ_pos : 0 < δ) (hL_nn : 0 ≤ L)
    (hL_lev : ∀ i : Fin n,
      (n : ℝ) * (M i ⬝ᵥ (Mᵀ * M + ((n : ℝ) * ρ) • 1)⁻¹ *ᵥ M i) ≤ L)
    (hb_size :
      let H := (n : ℝ)⁻¹ • (Mᵀ * M) + ρ • 1
      let d_eff := (((n : ℝ)⁻¹ • (Mᵀ * M)) * H⁻¹).trace
      32 * L * Real.log (4 * (d_eff + 1) / δ) / ζ₀ ^ 2 ≤ (b_H : ℝ)) :
    1 - δ ≤ μ.real {ω |
      (1 - ζ₀) • (subsampledGram M (perm ω) e + ρ • 1) ≤
          (n : ℝ)⁻¹ • (Mᵀ * M) + ρ • 1 ∧
        (n : ℝ)⁻¹ • (Mᵀ * M) + ρ • 1 ≤
          (1 + ζ₀) • (subsampledGram M (perm ω) e + ρ • 1)} := by
  have _ : IsProbabilityMeasure μ := hperm.isProbabilityMeasure
  have _ : NeZero p := ⟨hp.ne'⟩; have _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_pos : (0 : ℝ) < b_H := Nat.cast_pos.mpr hb
  rcases eq_or_lt_of_le hL_nn with rfl | hL_pos
  · have hM_zero : M = 0 := by
      have hG_pd : ((Mᵀ * M + ((n : ℝ) * ρ) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹).PosDef :=
        (posDef_transpose_mul_self_add_smul_one M (mul_pos hn_pos hρ)).inv
      ext i j
      have hi : M i = 0 := by
        by_contra hne
        have hpos : 0 < M i ⬝ᵥ (Mᵀ * M + ((n : ℝ) * ρ) • 1)⁻¹ *ᵥ M i := by
          simpa only [star_trivial] using hG_pd.dotProduct_mulVec_pos hne
        linarith [mul_pos hn_pos hpos, hL_lev i]
      exact congrFun hi j
    subst hM_zero
    have hset : {ω : Ω |
        (1 - ζ₀) • (subsampledGram (0 : Matrix (Fin n) (Fin p) ℝ) (perm ω) e + ρ • 1) ≤
            (n : ℝ)⁻¹ • ((0 : Matrix (Fin n) (Fin p) ℝ)ᵀ * (0 : Matrix (Fin n) (Fin p) ℝ)) +
              ρ • 1 ∧
          (n : ℝ)⁻¹ • ((0 : Matrix (Fin n) (Fin p) ℝ)ᵀ * (0 : Matrix (Fin n) (Fin p) ℝ)) +
              ρ • 1 ≤
            (1 + ζ₀) • (subsampledGram (0 : Matrix (Fin n) (Fin p) ℝ) (perm ω) e + ρ • 1)} =
        Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, subsampledGram_zero, zero_add,
        Matrix.transpose_zero, Matrix.zero_mul, smul_zero]
      have hρ1 : (ρ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
        (Matrix.PosDef.one.smul hρ).posSemidef
      exact ⟨(loewner_smul_le_smul_of_posSemidef (by linarith : 1 - ζ₀ ≤ 1) hρ1).trans_eq
          (one_smul _ _),
        (one_smul ℝ (ρ • (1 : Matrix (Fin p) (Fin p) ℝ))).symm.trans_le
          (loewner_smul_le_smul_of_posSemidef (by linarith : 1 ≤ 1 + ζ₀) hρ1)⟩
    rw [hset, probReal_univ]; linarith
  let A : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • (Mᵀ * M)
  have hA_psd : A.PosSemidef := (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M : (Mᵀ * M).PosSemidef).smul (by positivity)
  let H : Matrix (Fin p) (Fin p) ℝ := A + ρ • 1
  have hH_pd : H.PosDef := posDef_add_smul_one hA_psd hρ
  let S : Matrix (Fin p) (Fin p) ℝ := (CFC.sqrt H)⁻¹
  have hS_symm : S.IsSymm := isSymm_inv_cfcSqrt hH_pd
  have hS_unit : IsUnit S :=
    Matrix.isUnit_nonsing_inv_iff.mpr (hH_pd.isStrictlyPositive.isUnit_cfcSqrt H)
  let D : Matrix (Fin p) (Fin p) ℝ := S * A * S
  have ⟨hD_psd, hD_symm, hD_eq, hD_le1, _⟩ := ridge_filter_bounds hA_psd hρ
  have hD_tr : D.trace = (A * H⁻¹).trace := by
    have htr := hH_pd.inv.posSemidef.trace_sqrt_mul_mul_sqrt A
    rwa [← hH_pd.posSemidef.inv_sqrt] at htr
  let d_eff : ℝ := (A * H⁻¹).trace
  have hd_eff_nn : 0 ≤ d_eff := by
    change 0 ≤ (A * H⁻¹).trace; rw [← hD_tr, hD_psd.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hD_psd.eigenvalues_nonneg i
  have hlev_i (i : Fin n) : M i ⬝ᵥ H⁻¹ *ᵥ M i ≤ L := by
    have hH_inv_scale : (Mᵀ * M + ((n : ℝ) * ρ) • 1)⁻¹ = (n : ℝ)⁻¹ • H⁻¹ := by
      rw [show Mᵀ * M + ((n : ℝ) * ρ) • 1 = (n : ℝ) • H by
        simp only [H, A, smul_add, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]]
      exact inv_smul_posDef_real hH_pd hn_pos
    have hi := hL_lev i
    rwa [hH_inv_scale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      mul_inv_cancel_left₀ hn_pos.ne'] at hi
  let Y : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦ S * Matrix.vecMulVec (M i) (M i) * S
  let X : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦ (b_H : ℝ)⁻¹ • (Y i - D)
  have hY_sum : ∑ i : Fin n, Y i = (n : ℝ) • D := by
    have hMA : Mᵀ * M = (n : ℝ) • A := by
      simp only [A, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    simp only [Y, ← Finset.mul_sum, ← Finset.sum_mul, sum_vecMulVec_rows, D, hMA,
      Matrix.mul_smul, Matrix.smul_mul]
  have hD_le_L : D ≤ L • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have hsum_le : (n : ℝ) • D ≤ ∑ _j : Fin n, L • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [← hY_sum, Matrix.le_iff, ← Finset.sum_sub_distrib]
      refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun j _ ↦ Matrix.le_iff.mp <|
          (rankOne_whitened_bounds (M j) hH_pd).2.2.2.trans
            (loewner_smul_le_smul_of_posSemidef (hlev_i j) Matrix.PosDef.one.posSemidef)
    have h1 := loewner_smul_le_smul_left (inv_nonneg.mpr hn_pos.le) hsum_le
    rwa [inv_smul_smul₀ hn_pos.ne', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn_pos.ne'] at h1
  have hX_symm (i : Fin n) : (X i).IsSymm :=
    ((rankOne_whitened_bounds (M i) hH_pd).2.1.sub hD_symm).smul _
  have hX_sum : ∑ i : Fin n, X i = 0 := by
    simp only [X, ← Finset.smul_sum, Finset.sum_sub_distrib, hY_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul, sub_self, smul_zero]
  have hX_bdd (i : Fin n) : ‖X i‖ ≤ L / (b_H : ℝ) := by
    have ⟨hYi_psd, hYi_symm, _, hYi_le⟩ := rankOne_whitened_bounds (M i) hH_pd
    have hYD_upper : Y i - D ≤ L • 1 := (sub_le_self (Y i) hD_psd.nonneg).trans
      (hYi_le.trans (loewner_smul_le_smul_of_posSemidef (hlev_i i) Matrix.PosDef.one.posSemidef))
    have hYD_lower : -(L • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤ Y i - D :=
      (neg_le_neg hD_le_L).trans ((zero_sub D).symm ▸ sub_le_sub_right hYi_psd.nonneg D)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_le_iff_neg_smul_le_and_le_smul (hYi_symm.sub hD_symm) L).mpr ⟨hYD_lower, hYD_upper⟩)
      (inv_nonneg.mpr hb_pos.le)
  let E₀ : Matrix (Fin p) (Fin p) ℝ := Matrix.single ⟨0, hp⟩ ⟨0, hp⟩ 1
  have ⟨hDE_psd, hDE_ge1, hDE_le2, hDE_tr⟩ := norm_add_single_bounds hp hD_psd hD_le1
  let V : Matrix (Fin p) (Fin p) ℝ := (L / (b_H : ℝ)) • (D + E₀)
  have hLb_pos : 0 < L / (b_H : ℝ) := div_pos hL_pos hb_pos
  have hV_le : ((b_H : ℝ) / (n : ℝ)) • ∑ i : Fin n, (X i) ^ 2 ≤ V := by
    have hsum_sq : ∑ i : Fin n, (Y i - D) ^ 2 = ∑ i : Fin n, (Y i) ^ 2 - (n : ℝ) • D ^ 2 := by
      simp_rw [show ∀ i : Fin n, (Y i - D) ^ 2 = (Y i) ^ 2 - Y i * D - D * Y i + D ^ 2 from
        fun i ↦ by simp only [sq, Matrix.sub_mul, Matrix.mul_sub]; abel, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hY_sum, Matrix.smul_mul,
        Matrix.mul_smul, ← sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
      abel
    have hYsq_le : ∑ i : Fin n, (Y i) ^ 2 ≤ ((n : ℝ) * L) • D := by
      have h1 : ∑ i : Fin n, (Y i) ^ 2 ≤ ∑ i : Fin n, L • Y i := by
        rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
        refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
          Matrix.PosSemidef.zero fun i _ ↦ ?_
        have hrb := rankOne_whitened_bounds (M i) hH_pd
        change (L • Y i - (Y i) ^ 2).PosSemidef; rw [hrb.2.2.1]
        exact Matrix.le_iff.mp (loewner_smul_le_smul_of_posSemidef (hlev_i i) hrb.1)
      simpa only [← Finset.smul_sum, hY_sum, smul_smul, mul_comm L] using h1
    have hYD_sq_le : ∑ i : Fin n, (Y i - D) ^ 2 ≤ ((n : ℝ) * L) • D := by
      rw [hsum_sq, show D ^ 2 = Dᴴ * D by
        rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hD_symm.eq]]
      exact (sub_le_self _ ((Matrix.posSemidef_conjTranspose_mul_self D).smul
        hn_pos.le).nonneg).trans hYsq_le
    simp_rw [show ∀ i : Fin n, (X i) ^ 2 = ((b_H : ℝ)⁻¹ ^ 2) • (Y i - D) ^ 2 from fun i ↦ by
      simp only [X, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul], ← Finset.smul_sum, smul_smul,
      show (b_H : ℝ) / (n : ℝ) * (b_H : ℝ)⁻¹ ^ 2 = (b_H : ℝ)⁻¹ * (n : ℝ)⁻¹ by
        field_simp [hb_pos.ne', hn_pos.ne']]
    calc ((b_H : ℝ)⁻¹ * (n : ℝ)⁻¹) • ∑ i : Fin n, (Y i - D) ^ 2
        ≤ ((b_H : ℝ)⁻¹ * (n : ℝ)⁻¹) • (((n : ℝ) * L) • D) :=
          loewner_smul_le_smul_left (by positivity) hYD_sq_le
      _ = (L / (b_H : ℝ)) • D := by
          rw [smul_smul]; congr 1; field_simp [hb_pos.ne', hn_pos.ne']
      _ ≤ (L / (b_H : ℝ)) • (D + E₀) := by
          rw [Matrix.le_iff, ← smul_sub, add_sub_cancel_left]
          exact (posSemidef_single_diag ⟨0, hp⟩ zero_le_one).smul hLb_pos.le
  have hV_dim : V.intrinsicDim ≤ d_eff + 1 := by
    rw [Matrix.intrinsicDim_smul_of_pos _ hLb_pos, Matrix.intrinsicDim_def, hDE_tr, hD_tr]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) hDE_ge1)
  have hV_norm : ‖V‖ ≤ 2 * (L / (b_H : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg hLb_pos.le]
    linarith [mul_le_mul_of_nonneg_left hDE_le2 hLb_pos.le]
  let s : ℝ := ζ₀ / (1 + ζ₀)
  have hs_pos : 0 < s := div_pos hζ₀_pos (by linarith)
  have hbern := Matrix.probReal_norm_sum_withoutReplacement_ge_le e hperm hLb_pos.le X
    hX_symm hX_sum hX_bdd (hDE_psd.smul hLb_pos.le) hV_le hs_pos.le (Or.inl hs_pos)
  have htail_le_δ :
      4 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + (L / (b_H : ℝ)) * s / 3)) ≤ δ := by
    have hdenom_pos : 0 < ‖V‖ + (L / (b_H : ℝ)) * s / 3 := by positivity
    have hdenom_le : ‖V‖ + (L / (b_H : ℝ)) * s / 3 ≤ 4 * L / (b_H : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by linarith : (0 : ℝ) < 1 + ζ₀)).mpr (by linarith) : s ≤ 1) hLb_pos.le
      linarith [show 4 * (L / (b_H : ℝ)) = 4 * L / (b_H : ℝ) by ring]
    have hs_sq_ge : ζ₀ ^ 2 / 8 ≤ s ^ 2 / 2 := by
      have := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hζ₀_pos.le (by linarith) (by linarith) : ζ₀ / 2 ≤ s) 2
      linarith
    have hratio_ge : Real.log (4 * (d_eff + 1) / δ) ≤
        (s ^ 2 / 2) / (‖V‖ + (L / (b_H : ℝ)) * s / 3) := by
      calc Real.log (4 * (d_eff + 1) / δ)
          ≤ (b_H : ℝ) * ζ₀ ^ 2 / (32 * L) := by
            rw [le_div_iff₀ (by positivity)]
            linarith [(div_le_iff₀ (sq_pos_of_pos hζ₀_pos)).mp hb_size]
        _ = (ζ₀ ^ 2 / 8) / (4 * L / (b_H : ℝ)) := by field_simp [hb_pos.ne', hL_pos.ne']; ring
        _ ≤ (s ^ 2 / 2) / (4 * L / (b_H : ℝ)) := div_le_div_of_nonneg_right hs_sq_ge (by positivity)
        _ ≤ (s ^ 2 / 2) / (‖V‖ + (L / (b_H : ℝ)) * s / 3) :=
            div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
    calc 4 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + (L / (b_H : ℝ)) * s / 3))
        ≤ 4 * (d_eff + 1) * Real.exp (-Real.log (4 * (d_eff + 1) / δ)) :=
          mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
            (Real.exp_nonneg _) (by positivity)
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          field_simp [show (4 * (d_eff + 1) : ℝ) ≠ 0 by positivity]
  have hsum_ident (ω : Ω) :
      ∑ t : Fin b_H, X (perm ω (e t)) = S * (subsampledGram M (perm ω) e + ρ • 1) * S - 1 := by
    have hD_neg : -D = ρ • (S * S) - 1 := by
      change -(S * A * S) = _; rw [hD_eq, cfcSqrt_inv_sq hH_pd]; abel
    rw [show ∑ t : Fin b_H, X (perm ω (e t)) = (b_H : ℝ)⁻¹ • ∑ t : Fin b_H, Y (perm ω (e t)) - D
        by simp only [X, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
          inv_mul_cancel₀ hb_pos.ne', one_smul],
      show (b_H : ℝ)⁻¹ • ∑ t : Fin b_H, Y (perm ω (e t)) = S * subsampledGram M (perm ω) e * S by
        simp only [Y, subsampledGram_def, Matrix.mul_smul, Matrix.smul_mul, ← Finset.mul_sum,
          ← Finset.sum_mul], sub_eq_add_neg, hD_neg]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    abel
  let Good : Set Ω := {ω | (1 - ζ₀) • (subsampledGram M (perm ω) e + ρ • 1) ≤ H ∧
    H ≤ (1 + ζ₀) • (subsampledGram M (perm ω) e + ρ • 1)}
  have hGood_meas : MeasurableSet Good :=
    hperm.measurable_preimage {p : Equiv.Perm (Fin n) |
      (1 - ζ₀) • (subsampledGram M p e + ρ • 1) ≤ H ∧
        H ≤ (1 + ζ₀) • (subsampledGram M p e + ρ • 1)}
  have hcompl_sub : Goodᶜ ⊆ {ω | s ≤ ‖∑ t : Fin b_H, X (perm ω (e t))‖} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_ofPred_eq, not_le] at hnot
    let Pω := subsampledGram M (perm ω) e + ρ • 1
    have hPω_symm : Pω.IsSymm := (isSymm_subsampledGram M (perm ω) e).add (Matrix.isSymm_one.smul ρ)
    have hSPS_symm : (S * Pω * S - 1).IsSymm := (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq, hPω_symm.eq,
        Matrix.mul_assoc] : (S * Pω * S).IsSymm).sub Matrix.isSymm_one
    obtain ⟨hlow, hhigh⟩ := (norm_le_iff_neg_smul_le_and_le_smul hSPS_symm s).mp
      (hsum_ident ω ▸ hnot.le)
    have hSHS : S * H * S = 1 := by
      simpa using hH_pd.inv_sqrt_mul_add_mul_inv_sqrt (0 : Matrix (Fin p) (Fin 0) ℝ) 0
    have hPω_ge : (1 - s) • H ≤ Pω := (conjugate_le_iff hS_symm hS_unit).mp <| by
      rw [Matrix.mul_smul, Matrix.smul_mul, hSHS, sub_smul, one_smul, Matrix.le_iff,
        show S * Pω * S - (1 - s • 1) = S * Pω * S - 1 - -(s • 1) by abel]
      exact Matrix.le_iff.mp hlow
    have hPω_le : Pω ≤ (1 + s) • H := (conjugate_le_iff hS_symm hS_unit).mp <| by
      rw [Matrix.mul_smul, Matrix.smul_mul, hSHS, add_smul, one_smul, Matrix.le_iff,
        show (1 + s • 1) - S * Pω * S = s • 1 - (S * Pω * S - 1) by abel]
      exact Matrix.le_iff.mp hhigh
    have hprod1 : (1 - ζ₀) * (1 + s) ≤ 1 := by
      change (1 - ζ₀) * (1 + ζ₀ / (1 + ζ₀)) ≤ 1
      rw [show 1 + ζ₀ / (1 + ζ₀) = (1 + 2 * ζ₀) / (1 + ζ₀) by field_simp; ring,
        mul_div_assoc', div_le_one (by linarith)]
      nlinarith [sq_nonneg ζ₀]
    have hprod2 : 1 ≤ (1 + ζ₀) * (1 - s) := by
      change 1 ≤ (1 + ζ₀) * (1 - ζ₀ / (1 + ζ₀))
      rw [show 1 - ζ₀ / (1 + ζ₀) = (1 + ζ₀)⁻¹ by
        field_simp [show (1 + ζ₀ : ℝ) ≠ 0 by linarith]; ring, mul_inv_cancel₀ (by linarith)]
    exact hω ⟨(loewner_smul_le_smul_left (by linarith) hPω_le).trans <|
      (smul_smul (1 - ζ₀) (1 + s) H).trans_le <|
        (loewner_smul_le_smul_of_posSemidef hprod1 hH_pd.posSemidef).trans_eq (one_smul _ _),
      ((one_smul ℝ H).symm.trans_le
        (loewner_smul_le_smul_of_posSemidef hprod2 hH_pd.posSemidef)).trans <|
        (smul_smul (1 + ζ₀) (1 - s) H).symm.trans_le
          (loewner_smul_le_smul_left (by linarith) hPω_ge)⟩
  have hBad_le : μ.real Goodᶜ ≤ δ :=
    (measureReal_mono hcompl_sub).trans (hbern.trans htail_le_δ)
  rw [probReal_compl_eq_one_sub hGood_meas] at hBad_le; linarith

/-- Shifted regularization matrix-level spectral approximation (`ρ ≥ ν > 0`) for `subsampledGram`
without any `1 ≤ L` restriction. -/
theorem probReal_subsampledGram_spectralApprox_shift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p b_H : ℕ} (hn : 0 < n) (hp : 0 < p) (hb : 0 < b_H)
    (M : Matrix (Fin n) (Fin p) ℝ) (e : Fin b_H ↪ Fin n)
    {perm : Ω → Equiv.Perm (Fin n)} (hperm : IsUniformFintype perm μ)
    {ν ρ ζ₀ δ L : ℝ} (hν : 0 < ν) (hνρ : ν ≤ ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hδ_pos : 0 < δ) (hL_nn : 0 ≤ L)
    (hL_lev : ∀ i : Fin n,
      (n : ℝ) * (M i ⬝ᵥ (Mᵀ * M + ((n : ℝ) * ρ) • 1)⁻¹ *ᵥ M i) ≤ L)
    (hb_size :
      let H := (n : ℝ)⁻¹ • (Mᵀ * M) + ρ • 1
      let d_eff := (((n : ℝ)⁻¹ • (Mᵀ * M)) * H⁻¹).trace
      32 * L * Real.log (4 * (d_eff + 1) / δ) / ζ₀ ^ 2 ≤ (b_H : ℝ)) :
    let ζ := 1 - (1 - ζ₀) * (ν / ρ)
    1 - δ ≤ μ.real {ω |
      (1 - ζ) • (subsampledGram M (perm ω) e + ρ • 1) ≤
          (n : ℝ)⁻¹ • (Mᵀ * M) + ν • 1 ∧
        (n : ℝ)⁻¹ • (Mᵀ * M) + ν • 1 ≤
          (1 + ζ) • (subsampledGram M (perm ω) e + ρ • 1)} := by
  intro ζ
  have _ : IsProbabilityMeasure μ := hperm.isProbabilityMeasure
  have hρ : 0 < ρ := lt_of_lt_of_le hν hνρ
  have hA_psd : ((n : ℝ)⁻¹ • (Mᵀ * M)).PosSemidef := (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M : (Mᵀ * M).PosSemidef).smul (by positivity)
  refine (probReal_subsampledGram_spectralApprox hn hp hb M e hperm hρ hζ₀_pos hζ₀_lt
    hδ_pos hL_nn hL_lev hb_size).trans (measureReal_mono fun ω ⟨hlow, hhigh⟩ ↦ ?_)
  have hshift := isSpectralApprox_shift_down (posSemidef_subsampledGram M (perm ω) e) hA_psd
    hν hνρ (isSpectralApprox_iff.mpr ⟨hζ₀_pos, hζ₀_lt, hlow, hhigh⟩)
  exact ⟨hshift.lower, hshift.upper⟩

/-- Exact subsampled GLM Hessian identity: for `M = diag(√φ''(A w)) * A`,
`glmHessian (A.submatrix (fun t ↦ perm (e t)) id) (fun t ↦ φ'' (perm (e t))) w =`
`subsampledGram M perm e`. -/
theorem glmHessian_submatrix_eq_subsampledGram {n p b_H : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p))
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i))
    (perm : Equiv.Perm (Fin n)) (e : Fin b_H ↪ Fin n) :
    glmHessian (A.submatrix (fun t ↦ perm (e t)) id) (fun t ↦ φ'' (perm (e t))) w =
      subsampledGram (Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A)
        perm e := by
  rw [glmHessian_eq_sum_vecMulVec, subsampledGram_def]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  set idx := perm (e t)
  have hsub : (A.submatrix (fun s ↦ perm (e s)) id *ᵥ w.ofLp) t = (A *ᵥ w.ofLp) idx := by
    simp [Matrix.mulVec, dotProduct, idx]
  rw [hsub]
  ext j k
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.submatrix_apply, id_eq,
    Matrix.diagonal_mul]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hφ'' idx)]

/-- Exact SSN preconditioner identity (`eq:ssn_precond_glm`): for `M = diag(√φ''(A w)) * A`,
`ssnPrecond A φ'' (fun t ↦ perm (e t)) ρ w = subsampledGram M perm e + ρ • 1`. -/
theorem ssnPrecond_eq_subsampledGram_add {n p b_H : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p))
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i))
    (perm : Equiv.Perm (Fin n)) (e : Fin b_H ↪ Fin n) (ρ : ℝ) :
    ssnPrecond A φ'' (fun t ↦ perm (e t)) ρ w =
      subsampledGram (Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A)
        perm e + ρ • 1 := by
  rw [ssnPrecond_def, glmRegHessian_def, glmHessian_submatrix_eq_subsampledGram A w hφ'' perm e]

/-- Bridge identities relating `ridgeLeverageCoherence M ρ * effectiveDim M ρ` and
`effectiveDim M ρ` to the trace and row leverage expressions of `M`. -/
theorem ridgeLeverageCoherence_mul_effectiveDim_bounds {n p : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin p) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ ridgeLeverageCoherence M ρ * effectiveDim M ρ ∧
      (∀ i : Fin n,
        (n : ℝ) * (M i ⬝ᵥ (Mᵀ * M + ((n : ℝ) * ρ) • 1)⁻¹ *ᵥ M i) ≤
          ridgeLeverageCoherence M ρ * effectiveDim M ρ) ∧
      (((n : ℝ)⁻¹ • (Mᵀ * M)) * ((n : ℝ)⁻¹ • (Mᵀ * M) + ρ • 1)⁻¹).trace =
        effectiveDim M ρ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have htr :
      (((n : ℝ)⁻¹ • (Mᵀ * M)) * ((n : ℝ)⁻¹ • (Mᵀ * M) + ρ • 1)⁻¹).trace = effectiveDim M ρ := by
    rw [(effectiveDim_eq_sum_eigenvalues_and_singularValues M hn hρ).2.2, effectiveDimMat_def]
    have hA_psd : ((n : ℝ)⁻¹ • (Mᵀ * M)).PosSemidef := (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self M : (Mᵀ * M).PosSemidef).smul (by positivity)
    rw [Matrix.hermitianPseudoInverse_of_posDef (posDef_add_smul_one hA_psd hρ)]
  by_cases hd0 : effectiveDim M ρ = 0
  · refine ⟨by rw [hd0, mul_zero], fun i ↦ ?_, htr⟩
    have hsum0 : ∑ j : Fin n, ridgeLeverageScore M ρ j = 0 := by rwa [← effectiveDim_def]
    have hi0 : ridgeLeverageScore M ρ i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ridgeLeverageScore_nonneg M hρ.le j)).mp hsum0 i
        (Finset.mem_univ i)
    rw [← ridgeLeverageScore_eq_inv hn hρ i, hi0, hd0, mul_zero, mul_zero]
  · rw [ridgeLeverageCoherence_mul_effectiveDim hd0]
    refine ⟨mul_nonneg hn_pos.le (maxRidgeLeverageScore_nonneg M hρ.le), fun i ↦ ?_, htr⟩
    rw [← ridgeLeverageScore_eq_inv hn hρ i]
    exact mul_le_mul_of_nonneg_left (ridgeLeverageScore_le_maxRidgeLeverageScore M ρ i) hn_pos.le

/-- **Subsampled Newton Preconditioner Spectral Approximation (`proposition:SSNPrecond`)**:
for a generalized linear model with design matrix `A : Matrix (Fin n) (Fin p) ℝ`, nonnegative
scalar second derivatives `φ''`, regularization `ρ ≥ ν > 0`, accuracy `0 < ζ₀ < 1`, and failure
parameter `0 < δ`, if the without-replacement Hessian batch size `b_H` satisfies
`32 * (χ^ρ(M) * d_eff^ρ(M)) * log(4 * (d_eff^ρ(M) + 1) / δ) / ζ₀^2 ≤ b_H` for
`M = diag(√φ''(A w)) * A`, then `ssnPrecond A φ'' (fun t ↦ perm ω (e t)) ρ w` satisfies the
two-sided Loewner spectral approximation of `glmRegHessian A φ'' ν w` at
`ζ = 1 - (1 - ζ₀) * (ν / ρ)` with probability at least `1 - δ`. -/
theorem proposition_SSNPrecond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p b_H : ℕ} (hn : 0 < n) (hp : 0 < p) (hb : 0 < b_H)
    (A : Matrix (Fin n) (Fin p) ℝ) {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p))
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i))
    (e : Fin b_H ↪ Fin n) {perm : Ω → Equiv.Perm (Fin n)} (hperm : IsUniformFintype perm μ)
    {ν ρ ζ₀ δ : ℝ} (hν : 0 < ν) (hνρ : ν ≤ ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hδ_pos : 0 < δ)
    (hb_size :
      let M := Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
      32 * (ridgeLeverageCoherence M ρ * effectiveDim M ρ) *
        Real.log (4 * (effectiveDim M ρ + 1) / δ) / ζ₀ ^ 2 ≤ (b_H : ℝ)) :
    let ζ := 1 - (1 - ζ₀) * (ν / ρ)
    1 - δ ≤ μ.real {ω |
      (1 - ζ) • ssnPrecond A φ'' (fun t ↦ perm ω (e t)) ρ w ≤ glmRegHessian A φ'' ν w ∧
        glmRegHessian A φ'' ν w ≤ (1 + ζ) • ssnPrecond A φ'' (fun t ↦ perm ω (e t)) ρ w} := by
  intro ζ
  have _ : IsProbabilityMeasure μ := hperm.isProbabilityMeasure
  let M := Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
  have hρ : 0 < ρ := lt_of_lt_of_le hν hνρ
  obtain ⟨hL_nn, hL_lev, htr⟩ := ridgeLeverageCoherence_mul_effectiveDim_bounds hn M hρ
  have hreg : glmRegHessian A φ'' ν w = (n : ℝ)⁻¹ • (Mᵀ * M) + ν • 1 := by
    rw [glmRegHessian_def, glmHessian_def, transpose_mul_glmHessianDiag_mul_eq_gram hφ'']
  have hb_size' :
      32 * (ridgeLeverageCoherence M ρ * effectiveDim M ρ) *
        Real.log (4 * ((((n : ℝ)⁻¹ • (Mᵀ * M)) *
          ((n : ℝ)⁻¹ • (Mᵀ * M) + ρ • 1)⁻¹).trace + 1) / δ) / ζ₀ ^ 2 ≤ (b_H : ℝ) := by
    rwa [htr]
  refine (probReal_subsampledGram_spectralApprox_shift hn hp hb M e hperm hν hνρ hζ₀_pos hζ₀_lt
    hδ_pos hL_nn hL_lev hb_size').trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [ζ] at hω ⊢
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [ssnPrecond_eq_subsampledGram_add A w hφ'' (perm ω) e ρ, hreg]
  exact hω

/-- **`IsSpectralApprox` corollary of `proposition_SSNPrecond` (`proposition:SSNPrecond`)**. -/
theorem proposition_SSNPrecond_isSpectralApprox {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p b_H : ℕ} (hn : 0 < n) (hp : 0 < p) (hb : 0 < b_H)
    (A : Matrix (Fin n) (Fin p) ℝ) {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p))
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i))
    (e : Fin b_H ↪ Fin n) {perm : Ω → Equiv.Perm (Fin n)} (hperm : IsUniformFintype perm μ)
    {ν ρ ζ₀ δ : ℝ} (hν : 0 < ν) (hνρ : ν ≤ ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hδ_pos : 0 < δ)
    (hb_size :
      let M := Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
      32 * (ridgeLeverageCoherence M ρ * effectiveDim M ρ) *
        Real.log (4 * (effectiveDim M ρ + 1) / δ) / ζ₀ ^ 2 ≤ (b_H : ℝ)) :
    let ζ := 1 - (1 - ζ₀) * (ν / ρ)
    1 - δ ≤ μ.real {ω |
      IsSpectralApprox ζ (ssnPrecond A φ'' (fun t ↦ perm ω (e t)) ρ w)
        (glmRegHessian A φ'' ν w)} := by
  intro ζ
  have _ : IsProbabilityMeasure μ := hperm.isProbabilityMeasure
  have hρ : 0 < ρ := lt_of_lt_of_le hν hνρ
  have hζ_pos : 0 < ζ := by
    dsimp only [ζ]; linarith [mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ 1 - ζ₀)
      ((div_le_one hρ).mpr hνρ)]
  have hζ_lt : ζ < 1 := sub_lt_self _ (mul_pos (sub_pos.mpr hζ₀_lt) (div_pos hν hρ))
  exact (proposition_SSNPrecond hn hp hb A w hφ'' e hperm hν hνρ hζ₀_pos hζ₀_lt hδ_pos
    hb_size).trans (measureReal_mono fun _ hω ↦ ⟨hζ_pos, hζ_lt, hω.1, hω.2⟩)

end UniformRidgeSampling

/-! ### 4. Concrete Strict-Subsampling Non-Vacuity Witness -/

section Witnesses

/-- Explicit bijection `Fin 2 ≃ Equiv.Perm (Fin 2)` sending `0 ↦ 1` and `1 ↦ Equiv.swap 0 1`. -/
def permFin2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun := ![1, Equiv.swap 0 1]
  invFun p := p 0
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    ext j
    have h0 : p 0 = 0 ∨ p 0 = 1 := by omega
    have hne : p 1 ≠ p 0 := fun h ↦ absurd (p.injective h) (by decide)
    rcases h0 with h | h
    · have h1 : p 1 = 1 := by omega
      fin_cases j <;> simp [h, h1]
    · have h1 : p 1 = 0 := by omega
      fin_cases j <;> simp [h, h1]

@[simp] theorem permFin2Equiv_zero : permFin2Equiv 0 = 1 := rfl
@[simp] theorem permFin2Equiv_one : permFin2Equiv 1 = Equiv.swap 0 1 := rfl
@[simp] theorem permFin2Equiv_symm_apply (p : Equiv.Perm (Fin 2)) :
    permFin2Equiv.symm p = p 0 := rfl

/-- **Strict-subsampling (`b_H = 2 < n = 3`, `p = 2`) non-vacuity witness** directly invoking
`proposition_SSNPrecond_isSpectralApprox` on a concrete GLM (`A ≠ 0`, `φ'' = 1`, `ν = ρ = 1`,
`ζ₀ = 1 / 2`, `δ = 1 / 2`) where `ssnPrecond` is genuinely non-constant across permutations and
`hb_size` holds strictly. -/
theorem exists_ssn_sampling_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (perm : Ω → Equiv.Perm (Fin 3))
      (A : Matrix (Fin 3) (Fin 2) ℝ),
      let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
      let φ'' : Fin 3 → ℝ → ℝ := fun _ _ ↦ 1
      let M := Matrix.diagonal (fun i : Fin 3 ↦ Real.sqrt (φ'' i ((A *ᵥ (0 : Fin 2 → ℝ)) i))) * A
      IsUniformFintype perm μ ∧
        A ≠ 0 ∧
        (∃ ω₁ ω₂ : Ω, ssnPrecond A φ'' (fun t ↦ perm ω₁ (e t)) 1 0 ≠
          ssnPrecond A φ'' (fun t ↦ perm ω₂ (e t)) 1 0) ∧
        32 * (ridgeLeverageCoherence M 1 * effectiveDim M 1) *
          Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ 2 ∧
        1 - (1 / 2 : ℝ) ≤ μ.real {ω |
          IsSpectralApprox (1 - (1 - (1 / 2 : ℝ)) * (1 / 1))
            (ssnPrecond A φ'' (fun t ↦ perm ω (e t)) 1 0)
            (glmRegHessian A φ'' 1 0)} := by
  let mSpace : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let mSing : MeasurableSingletonClass (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, _, hperm⟩ := @exists_isUniformFintype _ _ _ mSpace mSing
  let A : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 / 100
      else if i.val = 1 ∧ j.val = 1 then 1 / 100 else 0
  let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
  let φ'' : Fin 3 → ℝ → ℝ := fun _ _ ↦ 1
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hdiff : ssnPrecond A φ'' (fun t ↦ (1 : Equiv.Perm (Fin 3)) (e t)) 1 0 ≠
      ssnPrecond A φ'' (fun t ↦ (Equiv.swap (0 : Fin 3) 2) (e t)) 1 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [ssnPrecond_eq_sum_vecMulVec, ssnPrecond_eq_sum_vecMulVec] at h00
    have hs0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := Equiv.swap_apply_left 0 2
    have hs1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.vecMulVec_apply, Equiv.Perm.one_apply, e, Fin.castLEEmb_apply,
      Fin.castLE_zero, show Fin.castLE (by decide : 2 ≤ 3) 1 = (1 : Fin 3) from rfl,
      hs0, hs1] at h00
    norm_num [A, φ''] at h00
  set M := Matrix.diagonal (fun i : Fin 3 ↦ Real.sqrt (φ'' i ((A *ᵥ (0 : Fin 2 → ℝ)) i))) * A
  have hcoh_le : ridgeLeverageCoherence M 1 * effectiveDim M 1 ≤ 1 / 10000 := by
    have h1 := ridgeLeverageCoherence_mul_effectiveDim_glm_le A (φ'' := φ'') 0 (ν := 1)
      (L_max := 1 / 10000) (by decide) one_pos (fun _ ↦ zero_le_one) fun i ↦ by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;> simp [A, φ''] <;> norm_num
    simpa [M] using h1
  have hdeff_le : effectiveDim M 1 ≤ 3 := by simpa using effectiveDim_le_samples M zero_le_one
  have hdeff_nn : 0 ≤ effectiveDim M 1 := effectiveDim_nonneg M zero_le_one
  have hlog_le : Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 : ℝ)) ≤ 5 := by
    have hexp5 : (32 : ℝ) ≤ Real.exp 5 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
      rw [← Real.exp_nat_mul] at hpow
      exact (by norm_num : (32 : ℝ) ≤ (2 : ℝ) ^ 5).trans (by simpa using hpow)
    refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
    linarith
  have hlog_nn : 0 ≤ Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hb_size : 32 * (ridgeLeverageCoherence M 1 * effectiveDim M 1) *
      Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) := by
    have hmul : (ridgeLeverageCoherence M 1 * effectiveDim M 1) *
        Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 : ℝ)) ≤ (1 / 10000 : ℝ) * 5 :=
      mul_le_mul hcoh_le hlog_le hlog_nn (by norm_num)
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_eq_mul_inv]
    linarith
  have hprob := @proposition_SSNPrecond_isSpectralApprox _ mSpace μ 3 2 2
    (by decide) (by decide) (by decide) A φ'' 0 (fun _ ↦ zero_le_one) e id hperm
    1 1 (1 / 2) (1 / 2) one_pos le_rfl (by norm_num) (by norm_num) (by norm_num) hb_size
  exact ⟨Equiv.Perm (Fin 3), mSpace, μ, id, A, hperm, hA_ne, ⟨1, Equiv.swap 0 2, hdiff⟩,
    hb_size, hprob⟩

end Witnesses

end Papers.arxiv_2309_02014
