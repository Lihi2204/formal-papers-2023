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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2306_15193.ReplicaSymmetryDet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Woodbury Matrix Reduction, Scalar Free Entropy, and Proposition 1

Formalizes the spectrum, positive-definiteness characterization, and Woodbury inverse and inverse
square-root identities for $\sigma^2 \mathbf{I}_N + \alpha^{-1}\mathbf{E}$ on
$\mathbf{E} = d\mathbf{I}_N + b\boldsymbol{\amalg}_N$ (`\label{woodburry1}`,
Eqs. 41–42), the two-parameter free entropy $\Phi_1(d, b)$ and real/complex Gaussian bridge
(`\label{phi1}`, Eq. 43), stationarity and unique global maximization over $b$ at $b^\star = -d / N$
(`\label{b_star}`, Eq. 44), the scalar free entropy $\Phi(d)$ (`\label{phi2}`, Eq. 15), MMSE
trace, and Proposition 1 (`a.tex:363-368`) of Jiang and Wang (`arXiv:2306.15193v1`), proved
under standard Lean axioms.

## Formalization Notes

- Appendix B, `\label{phi1}` (Eq. 43, `a.tex:854-857`): the printed sum includes $i = 1$ alongside
  the separate $i = 1$ active term ($2^L + 1$ terms instead of $2^L$); see
  `errata_eq43_summation_index_counterexample`.
- Section IV.A, Proposition 1 (`a.tex:363-368`) and Appendix B (`a.tex:868`): evaluating
  $\bar{\Phi}(\mathbf{E})$ at $b^\star = -d / 2^L$ yields
  $\Phi(d) - \alpha \log \sigma^2 - \log(2^L)$, omitting the $d$-independent offset; see
  `errata_prop1_constant_offset_counterexample`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2306_15193

section WoodburyAndSpectrum

/-- Linear combination form of $\sigma^2\mathbf{I}_N + \alpha^{-1}\mathbf{E}$ on
$\mathbf{E} = \mathrm{symmetricErrorMatrix}\,N\,d\,b$. -/
theorem add_smul_symmetricErrorMatrix (N : ℕ) (α σSq d b : ℝ) :
    σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • symmetricErrorMatrix N d b =
      (σSq + α⁻¹ * d) • (1 : Matrix (Fin N) (Fin N) ℝ) + (α⁻¹ * b) • allOnesMatrix N ℝ := by
  rw [symmetricErrorMatrix_def, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]

/-- Exact determinant of $\sigma^2\mathbf{I}_N + \alpha^{-1}\mathbf{E}$ for $N > 0$. -/
theorem det_add_smul_symmetricErrorMatrix {N : ℕ} (hN : 0 < N) (α σSq d b : ℝ) :
    (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • symmetricErrorMatrix N d b).det =
      (σSq + α⁻¹ * d) ^ (N - 1) * (σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) := by
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ α⁻¹ * b
  let D₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σSq + α⁻¹ * d
  let e : Fin N × Fin 1 ≃ Fin N :=
    { toFun := Prod.fst, invFun := fun i ↦ (i, 0),
      left_inv := fun ⟨_, j⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 j), right_inv := fun _ ↦ rfl }
  have hre : σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • symmetricErrorMatrix N d b =
      Matrix.reindex e e ((allOnesMatrix N ℝ ⊗ₖ B₁) + ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D₁)) := by
    ext i j; simp only [e, B₁, D₁, symmetricErrorMatrix_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, allOnesMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hre, Matrix.det_reindex_self e, det_kronecker_allOnes_add_one hN B₁ D₁]
  simp [D₁, B₁, mul_assoc]

private lemma sq_sum_le_card_mul_sum_sq {N : ℕ} (x : Fin N → ℝ) :
    (∑ i : Fin N, x i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, (x i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2) =
      2 * ((N : ℝ) * ∑ i : Fin N, (x i) ^ 2 - (∑ i : Fin N, x i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private lemma dotProduct_smul_one_add_smul_allOnes {N : ℕ} (r s : ℝ) (x : Fin N → ℝ) :
    star x ⬝ᵥ (r • (1 : Matrix (Fin N) (Fin N) ℝ) + s • allOnesMatrix N ℝ) *ᵥ x =
      r * (∑ i : Fin N, (x i) ^ 2) + s * (∑ i : Fin N, x i) ^ 2 := by
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  · simp [dotProduct, sq]
  · congr 1; simp only [dotProduct, mulVec, allOnesMatrix_apply, one_mul, ← Finset.sum_mul, ← sq]

private lemma isHermitian_smul_one_add_smul_allOnes (N : ℕ) (r s : ℝ) :
    (r • (1 : Matrix (Fin N) (Fin N) ℝ) + s • allOnesMatrix N ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp

/-- Positive definiteness of $\sigma^2\mathbf{I}_N + \alpha^{-1}\mathbf{E}$ when both eigenvalues
$\sigma^2 + \alpha^{-1} d$ and $\sigma^2 + \alpha^{-1} d + N\alpha^{-1} b$ are positive. -/
theorem posDef_add_smul_symmetricErrorMatrix {N : ℕ} {α σSq d b : ℝ}
    (hu : 0 < σSq + α⁻¹ * d) (hv : 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) :
    (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • symmetricErrorMatrix N d b).PosDef := by
  rw [add_smul_symmetricErrorMatrix]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_smul_one_add_smul_allOnes N _ _) fun x hx ↦ ?_
  rw [dotProduct_smul_one_add_smul_allOnes]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀))
  by_cases hsum : (∑ i : Fin N, x i) = 0
  · rw [hsum, sq, mul_zero, mul_zero, add_zero]
    exact mul_pos hu
      (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩)
  · refine pos_of_mul_pos_right ?_ hN_pos.le
    rw [show (N : ℝ) * ((σSq + α⁻¹ * d) * (∑ i : Fin N, (x i) ^ 2) +
          (α⁻¹ * b) * (∑ i : Fin N, x i) ^ 2) =
        (σSq + α⁻¹ * d) * ((N : ℝ) * (∑ i : Fin N, (x i) ^ 2) - (∑ i : Fin N, x i) ^ 2) +
          (σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) * (∑ i : Fin N, x i) ^ 2 by ring]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg hu.le (sub_nonneg.mpr (sq_sum_le_card_mul_sum_sq x)))
      (mul_pos hv (sq_pos_of_ne_zero hsum))

/-- Spectral characterization of positive definiteness of
$\sigma^2\mathbf{I}_N + \alpha^{-1}\mathbf{E}$ for $N \ge 2$. -/
theorem posDef_add_smul_symmetricErrorMatrix_iff {N : ℕ} (hN : 2 ≤ N) (α σSq d b : ℝ) :
    (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • symmetricErrorMatrix N d b).PosDef ↔
      0 < σSq + α⁻¹ * d ∧ 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b := by
  refine ⟨fun hPos ↦ ?_, fun ⟨hu, hv⟩ ↦ posDef_add_smul_symmetricErrorMatrix hu hv⟩
  rw [add_smul_symmetricErrorMatrix] at hPos
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have hv := congrArg Fin.val h; norm_num [i₀, i₁] at hv
  let x_diff : Fin N → ℝ := fun j ↦ oneHotCodeword N i₀ j - oneHotCodeword N i₁ j
  have hdiff_pos := hPos.dotProduct_mulVec_pos (x := x_diff) fun h0 ↦ by
    have h := congrFun h0 i₀; simp [x_diff, oneHotCodeword_apply, hi01] at h
  rw [dotProduct_smul_one_add_smul_allOnes] at hdiff_pos
  have hsum_diff : (∑ j : Fin N, x_diff j) = 0 := by
    simp [x_diff, Finset.sum_sub_distrib, oneHotCodeword_apply]
  have hsq_diff : (∑ j : Fin N, (x_diff j) ^ 2) = 2 := by
    have hterm : ∀ j : Fin N,
        (x_diff j) ^ 2 = (if j = i₀ then 1 else 0) + (if j = i₁ then 1 else 0) := fun j ↦ by
      simp only [x_diff, oneHotCodeword_apply]
      split_ifs with h0 h1
      · exact absurd (h0.symm.trans h1) hi01
      all_goals norm_num
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
  rw [hsum_diff, hsq_diff] at hdiff_pos
  have hones_pos := hPos.dotProduct_mulVec_pos (x := fun _ : Fin N ↦ (1 : ℝ)) fun h0 ↦ by
    have h := congrFun h0 i₀; simp at h
  rw [dotProduct_smul_one_add_smul_allOnes] at hones_pos
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hones_pos
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact ⟨by linarith, pos_of_mul_pos_right (by linarith : 0 < (N : ℝ) * _) hN_pos.le⟩

/-- Woodbury matrix inverse identity (`\label{woodburry1}`, Eq. 41). -/
theorem inv_add_smul_symmetricErrorMatrix {N : ℕ} {α σSq d b : ℝ}
    (hu : σSq + α⁻¹ * d ≠ 0) (hv : σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b ≠ 0) :
    (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • symmetricErrorMatrix N d b)⁻¹ =
      (σSq + α⁻¹ * d)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) -
        (α⁻¹ * b * (σSq + α⁻¹ * d)⁻¹ * (σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b)⁻¹) •
          allOnesMatrix N ℝ := by
  apply Matrix.inv_eq_left_inv
  rw [add_smul_symmetricErrorMatrix, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
  set u := σSq + α⁻¹ * d with hu_def
  set v := σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b with hv_def
  set w := α⁻¹ * b with hw_def
  simp only [smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, allOnesMatrix_mul_allOnesMatrix,
    smul_smul]
  have hcoeff : u⁻¹ * w - (w * u⁻¹ * v⁻¹ * u + w * u⁻¹ * v⁻¹ * w * N) = 0 := by
    have hv_eq : v = u + (N : ℝ) * w := by rw [hv_def, hu_def, hw_def]; ring
    field_simp [hu, hv]; linear_combination w * hv_eq
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply,
    smul_eq_mul, mul_one, inv_mul_cancel₀ hu, one_mul]; linarith

/-- Woodbury inverse square-root identity (`\label{woodburry2}`, Eq. 42). -/
theorem sqrt_inv_add_smul_symmetricErrorMatrix {N : ℕ} {α σSq d b : ℝ}
    (hu : 0 < σSq + α⁻¹ * d) (hv : 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) :
    CFC.sqrt (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) + α⁻¹ • symmetricErrorMatrix N d b)⁻¹ =
      (Real.sqrt (σSq + α⁻¹ * d))⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) -
        (α⁻¹ * b * (Real.sqrt (σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b))⁻¹ *
          (Real.sqrt (σSq + α⁻¹ * d))⁻¹ *
          (Real.sqrt (σSq + α⁻¹ * d) +
            Real.sqrt (σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b))⁻¹) • allOnesMatrix N ℝ := by
  let A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • symmetricErrorMatrix N d b
  have hAinv_nn : 0 ≤ A⁻¹ :=
    Matrix.nonneg_iff_posSemidef.mpr (posDef_add_smul_symmetricErrorMatrix hu hv).inv.posSemidef
  have hAinv_eq := inv_add_smul_symmetricErrorMatrix (N := N) hu.ne' hv.ne'
  set u := σSq + α⁻¹ * d with hu_def
  set v := σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b with hv_def
  set w := α⁻¹ * b with hw_def
  set su := Real.sqrt u; set sv := Real.sqrt v
  set β := w * sv⁻¹ * su⁻¹ * (su + sv)⁻¹ with hβ_def
  let S : Matrix (Fin N) (Fin N) ℝ := su⁻¹ • 1 - β • allOnesMatrix N ℝ
  have hsu_pos : 0 < su := Real.sqrt_pos.mpr hu
  have hsv_pos : 0 < sv := Real.sqrt_pos.mpr hv
  have hsu_ne : su ≠ 0 := hsu_pos.ne'
  have hsv_ne : sv ≠ 0 := hsv_pos.ne'
  have hsum_ne : su + sv ≠ 0 := (add_pos hsu_pos hsv_pos).ne'
  have hsu2 : su ^ 2 = u := Real.sq_sqrt hu.le
  have hsv2 : sv ^ 2 = v := Real.sq_sqrt hv.le
  have hNβ : (N : ℝ) * β = su⁻¹ - sv⁻¹ := by
    have hvu : (N : ℝ) * w = sv ^ 2 - su ^ 2 := by rw [hsu2, hsv2, hu_def, hv_def, hw_def]; ring
    rw [hβ_def]; field_simp [hsu_ne, hsv_ne, hsum_ne]; linear_combination hvu
  have hS_nn : 0 ≤ S := by
    rw [Matrix.nonneg_iff_posSemidef, show S = su⁻¹ • 1 + (-β) • allOnesMatrix N ℝ by
      simp [S, sub_eq_add_neg]]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_smul_one_add_smul_allOnes N _ _) fun x ↦ ?_
    rw [dotProduct_smul_one_add_smul_allOnes]
    by_cases hN0 : N = 0
    · subst hN0; simp
    · refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
      rw [show (N : ℝ) * (su⁻¹ * (∑ i : Fin N, (x i) ^ 2) + (-β) * (∑ i : Fin N, x i) ^ 2) =
          su⁻¹ * ((N : ℝ) * (∑ i : Fin N, (x i) ^ 2) - (∑ i : Fin N, x i) ^ 2) +
            (su⁻¹ - (N : ℝ) * β) * (∑ i : Fin N, x i) ^ 2 by ring, hNβ, sub_sub_cancel]
      exact add_nonneg
        (mul_nonneg (inv_nonneg.mpr hsu_pos.le) (sub_nonneg.mpr (sq_sum_le_card_mul_sum_sq x)))
        (mul_nonneg (inv_nonneg.mpr hsv_pos.le) (sq_nonneg _))
  refine (CFC.sqrt_eq_iff A⁻¹ S hAinv_nn hS_nn).mpr ?_
  dsimp only [A, S]; rw [hAinv_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, allOnesMatrix_mul_allOnesMatrix,
    smul_smul]
  have hdiag : su⁻¹ * su⁻¹ = u⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hu.le]
  have hoff : 2 * (su⁻¹ * β) - β * β * (N : ℝ) = w * u⁻¹ * v⁻¹ := by
    rw [show 2 * (su⁻¹ * β) - β * β * (N : ℝ) = β * (2 * su⁻¹ - (N : ℝ) * β) by ring, hNβ,
      show 2 * su⁻¹ - (su⁻¹ - sv⁻¹) = su⁻¹ + sv⁻¹ by ring, hβ_def, ← hsu2, ← hsv2]
    field_simp [hsu_ne, hsv_ne, hsum_ne]; ring
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply,
    smul_eq_mul, mul_one]; rw [hdiag, ← hoff]; ring

end WoodburyAndSpectrum

section TwoParameterReduction

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Pushforward of $\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ under
$z \mapsto (\sqrt{2}\,\mathrm{Re}(z_j))_j$ equals $\mathcal{N}(0, 1)^{\otimes N}$. -/
theorem map_sqrtTwo_re_properComplexGaussianMeasure (N : ℕ) :
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)).map
        (fun z : Fin N → ℂ ↦ fun j : Fin N ↦ Real.sqrt 2 * (z j).re) =
      Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1) := by
  let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
  let eE := EuclideanSpace.equiv (Fin N) ℝ; let eE2 := EuclideanSpace.equiv (Fin N ⊕ Fin N) ℝ
  let f₁ : (Fin N → ℂ) → EuclideanSpace ℝ (Fin N ⊕ Fin N) := complexToRealEuclidean (Fin N)
  let f₂ : EuclideanSpace ℝ (Fin N ⊕ Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ WithLp.toLp 2 (fun j : Fin N ↦ x (Sum.inl j))
  let f₃ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (0 : EuclideanSpace ℝ (Fin N)) + Real.sqrt 2 • x
  let f₄ : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ) := WithLp.ofLp
  have hf₁ : Measurable f₁ := (complexToRealEuclidean (Fin N)).continuous.measurable
  have hf₂ : Measurable f₂ := eE.symm.continuous.measurable.comp <|
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (Sum.inl j)).comp eE2.continuous.measurable
  have hf₃ : Measurable f₃ :=
    (Continuous.add continuous_const (Continuous.const_smul continuous_id (Real.sqrt 2))).measurable
  have hf₄ : Measurable f₄ := eE.continuous.measurable
  have htoLp : Measurable (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) :=
    eE.symm.continuous.measurable
  have h1 : μ.map f₁ = multivariateGaussian 0 (complexGaussianRealCovariance 1) := by
    have hm := map_complexToRealEuclidean_properComplexGaussianMeasure 0
      (1 : Matrix (Fin N) (Fin N) ℂ)
    have h0 : complexToRealEuclidean (Fin N) 0 = 0 := map_zero _
    rw [h0] at hm; exact hm
  have hcov_psd : (complexGaussianRealCovariance (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff _).mpr Matrix.PosDef.one.posSemidef
  have hsub_cov : (complexGaussianRealCovariance (1 : Matrix (Fin N) (Fin N) ℂ)).submatrix
      Sum.inl Sum.inl = (2⁻¹ : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; rw [Matrix.submatrix_apply, complexGaussianRealCovariance_inl_inl]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, div_eq_inv_mul]
  have h2 : (μ.map f₁).map f₂ = multivariateGaussian 0 ((2⁻¹ : ℝ) • 1) := by
    rw [h1]; have hm := map_comp_multivariateGaussian 0 hcov_psd (Sum.inl : Fin N → Fin N ⊕ Fin N)
    rw [hsub_cov] at hm; exact hm
  have h3 : ((μ.map f₁).map f₂).map f₃ = multivariateGaussian 0 1 := by
    rw [h2]; have hsmul := map_add_smul_multivariateGaussian 0
      ((Matrix.PosDef.one (n := Fin N)).posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)) 0
      (Real.sqrt 2)
    have hmat : (Real.sqrt 2) ^ 2 • ((2⁻¹ : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 := by
      rw [Real.sq_sqrt (by norm_num), smul_smul]; norm_num
    simpa [f₃, hmat] using hsmul
  have h4 :
      (((μ.map f₁).map f₂).map f₃).map f₄ = Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1) := by
    rw [h3, multivariateGaussian_one_eq_map_pi 0, Measure.map_map hf₄ htoLp]; exact Measure.map_id
  rw [Measure.map_map hf₄ hf₃, Measure.map_map (hf₄.comp hf₃) hf₂,
    Measure.map_map ((hf₄.comp hf₃).comp hf₂) hf₁] at h4
  convert h4 using 2; ext z j; simp [f₁, f₂, f₃, f₄, complexToRealEuclidean_apply]

private lemma integrable_log_sum_exp_re {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) (γ : ℝ) :
    Integrable (fun z : Fin N → ℂ ↦ Real.log (∑ j : Fin N, Real.exp (c j + γ * (z j).re)))
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
  let C : ℝ := ∑ j : Fin N, |c j|
  let bound : (Fin N → ℂ) → ℝ := fun z ↦ Real.log N + C + |γ| * ∑ j : Fin N, |(z j).re|
  have hbound_int : Integrable bound μ := (integrable_const _).add <|
    (integrable_finset_sum_real Finset.univ fun j _ ↦
      (Complex.reCLM.integrable_comp
        ((memLp_apply_properComplexGaussianMeasure 0 1 j 1 ENNReal.one_ne_top).integrable
          le_rfl)).norm).const_mul |γ|
  have hmeas : AEStronglyMeasurable
      (fun z : Fin N → ℂ ↦ Real.log (∑ j : Fin N, Real.exp (c j + γ * (z j).re))) μ :=
    (Real.measurable_log.comp (Finset.measurable_sum _ fun j _ ↦ Real.measurable_exp.comp
      (measurable_const.add (measurable_const.mul
        (Complex.continuous_re.measurable.comp (measurable_pi_apply j)))))).aestronglyMeasurable
  refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; let M : ℝ := C + |γ| * ∑ j : Fin N, |(z j).re|
  have hle_M : ∀ j : Fin N, |c j + γ * (z j).re| ≤ M := fun j ↦ by
    calc |c j + γ * (z j).re| ≤ |c j| + |γ| * |(z j).re| := by
          simpa [abs_mul] using abs_add_le (c j) (γ * (z j).re)
      _ ≤ C + |γ| * ∑ k : Fin N, |(z k).re| := add_le_add
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (c k)) (Finset.mem_univ j))
          (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ ↦ abs_nonneg (z k).re) (Finset.mem_univ j))
            (abs_nonneg γ))
  let hj0 : Fin N := ⟨0, hN⟩
  have hlow : Real.exp (-M) ≤ ∑ j : Fin N, Real.exp (c j + γ * (z j).re) :=
    (Real.exp_le_exp.mpr (abs_le.mp (hle_M hj0)).1).trans
      (Finset.single_le_sum (f := fun k : Fin N ↦ Real.exp (c k + γ * (z k).re))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ hj0))
  have hupp : ∑ j : Fin N, Real.exp (c j + γ * (z j).re) ≤ (N : ℝ) * Real.exp M := by
    simpa using (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Real.exp_le_exp.mpr (abs_le.mp (hle_M j)).2)
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  refine ⟨?_, ?_⟩
  · have h1 := Real.log_le_log (Real.exp_pos _) hlow
    rw [Real.log_exp] at h1; dsimp only [bound, M] at h1 ⊢; linarith
  · have h2 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow) hupp
    rw [Real.log_mul (Nat.cast_pos.mpr hN).ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    dsimp only [bound, M] at h2 ⊢; linarith

private lemma log_const_mul_sum_exp_add {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (s : ℝ)
    (x : Fin N → ℝ) :
    Real.log (a * ∑ j : Fin N, Real.exp (s + x j)) =
      s + Real.log (a * ∑ j : Fin N, Real.exp (x j)) := by
  have hpos : 0 < ∑ j : Fin N, Real.exp (x j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hfac : a * (∑ j : Fin N, Real.exp (s + x j)) =
      Real.exp s * (a * ∑ j : Fin N, Real.exp (x j)) := by
    simp_rw [Real.exp_add, ← Finset.mul_sum]; ring
  rw [hfac, Real.log_mul (Real.exp_pos s).ne' (mul_pos ha hpos).ne', Real.log_exp]

private lemma integrable_log_const_mul_sum_exp_re_div {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a)
    (c : Fin N → ℝ) (γ r : ℝ) :
    Integrable (fun z : Fin N → ℂ ↦ Real.log (a * ∑ j : Fin N, Real.exp (c j + γ * (z j).re / r)))
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have heq : (fun z : Fin N → ℂ ↦
      Real.log (a * ∑ j : Fin N, Real.exp (c j + γ * (z j).re / r))) =
    fun z ↦ Real.log a + Real.log (∑ j : Fin N, Real.exp (c j + (γ / r) * (z j).re)) := by
    ext z
    have hpos : 0 < ∑ j : Fin N, Real.exp (c j + γ * (z j).re / r) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    rw [Real.log_mul ha.ne' hpos.ne']; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ring
  rw [heq]; exact (integrable_const _).add (integrable_log_sum_exp_re hN c (γ / r))

private lemma integral_sum_re_properComplexGaussianMeasure_zero (N : ℕ) :
    (∫ z : Fin N → ℂ, (∑ k : Fin N, (z k).re)
      ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))) = 0 := by
  let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
  have hrot := properComplexGaussianMeasure_centered_rotation (1 : Matrix (Fin N) (Fin N) ℂ)
    (u := (-1 : ℂ)) (by norm_num)
  have hmeas_neg : Measurable (fun z : Fin N → ℂ ↦ (-1 : ℂ) • z) :=
    (Continuous.const_smul continuous_id (-1 : ℂ)).measurable
  have hmeas_sum : AEStronglyMeasurable (fun z : Fin N → ℂ ↦ ∑ k : Fin N, (z k).re) μ :=
    (Finset.measurable_sum _ fun k _ ↦
      Complex.continuous_re.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable
  have heq : (∫ z : Fin N → ℂ, (∑ k : Fin N, (z k).re) ∂μ) =
      -(∫ z : Fin N → ℂ, (∑ k : Fin N, (z k).re) ∂μ) := by
    calc (∫ z : Fin N → ℂ, (∑ k : Fin N, (z k).re) ∂μ)
        = ∫ z : Fin N → ℂ, (∑ k : Fin N, (z k).re) ∂(μ.map (fun w ↦ (-1 : ℂ) • w)) := by rw [hrot]
      _ = ∫ w : Fin N → ℂ, (∑ k : Fin N, (((-1 : ℂ) • w) k).re) ∂μ :=
          integral_map hmeas_neg.aemeasurable (hrot.symm ▸ hmeas_sum)
      _ = -(∫ w : Fin N → ℂ, (∑ k : Fin N, (w k).re) ∂μ) := by
          simp [Finset.sum_neg_distrib, integral_neg]
  linarith

/-- Two-parameter replica-symmetric free entropy $\Phi_1(d, b)$ (`\label{phi1}`, Eq. 43). -/
def twoParamFreeEntropyPhi1 (N : ℕ) (α σSq c d b : ℝ) : ℝ :=
  let u := σSq + α⁻¹ * d; let v := u + (N : ℝ) * α⁻¹ * b;
  (N : ℝ) * (b * (σSq + α⁻¹ * c) / (v * u) - (α * σSq + c) / u) -
    α * Real.log (v * u ^ (N - 1)) - (α⁻¹ * b) / (v * u) +
    ∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) + 2 * (z j).re / Real.sqrt u))
      ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))

/-- Definitional unfolding of `twoParamFreeEntropyPhi1`. -/
theorem twoParamFreeEntropyPhi1_def (N : ℕ) (α σSq c d b : ℝ) :
    twoParamFreeEntropyPhi1 N α σSq c d b =
      (let u := σSq + α⁻¹ * d; let v := u + (N : ℝ) * α⁻¹ * b;
      (N : ℝ) * (b * (σSq + α⁻¹ * c) / (v * u) - (α * σSq + c) / u) -
        α * Real.log (v * u ^ (N - 1)) - (α⁻¹ * b) / (v * u) +
        ∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
            Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) + 2 * (z j).re / Real.sqrt u))
          ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))) := by rfl

/-- Real-Gaussian formulation of `twoParamFreeEntropyPhi1` matching Eq. 43. -/
theorem twoParamFreeEntropyPhi1_eq_realGaussian {N : ℕ} (hN : 0 < N) (α σSq c d b : ℝ) :
    let u := σSq + α⁻¹ * d; let v := u + (N : ℝ) * α⁻¹ * b;
    twoParamFreeEntropyPhi1 N α σSq c d b =
      (N : ℝ) * (b * (σSq + α⁻¹ * c) / (v * u) - (α * σSq + c) / u) -
        α * Real.log (v * u ^ (N - 1)) +
        ∫ z : Fin N → ℝ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
            Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) - (α⁻¹ * b) / (v * u) +
              Real.sqrt 2 * z j / Real.sqrt u))
          ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  intro u v; rw [twoParamFreeEntropyPhi1_def]
  let T : (Fin N → ℂ) → (Fin N → ℝ) := fun z j ↦ Real.sqrt 2 * (z j).re
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun j ↦
    measurable_const.mul (Complex.continuous_re.measurable.comp (measurable_pi_apply j))
  let g : (Fin N → ℝ) → ℝ := fun z ↦ Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
    Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) - (α⁻¹ * b) / (v * u) +
      Real.sqrt 2 * z j / Real.sqrt u))
  have hg_meas : Measurable g := Real.measurable_log.comp (measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ Real.measurable_exp.comp
      (measurable_const.add ((measurable_const.mul (measurable_pi_apply j)).div_const _))))
  rw [← map_sqrtTwo_re_properComplexGaussianMeasure N,
    integral_map hT_meas.aemeasurable hg_meas.aestronglyMeasurable]
  have hN_inv : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hpt : ∀ z : Fin N → ℂ, g (T z) = -(α⁻¹ * b) / (v * u) +
      Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) + 2 * (z j).re / Real.sqrt u)) := fun z ↦ by
    dsimp only [g, T]; rw [← log_const_mul_sum_exp_add hN hN_inv]; congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc (Real.sqrt 2), Real.mul_self_sqrt (by norm_num)]; congr 1; ring
  simp_rw [hpt]
  rw [integral_add (integrable_const _) (integrable_log_const_mul_sum_exp_re_div hN hN_inv _ _ _),
    integral_const, probReal_univ, one_smul]; dsimp only [u, v]; ring

/-- Exact reduction of `matrixFreeEntropyBar` on $\mathbf{C} = c\mathbf{I}_N$ and
$\mathbf{E} = d\mathbf{I}_N + b\boldsymbol{\amalg}_N$ to `twoParamFreeEntropyPhi1`
(`\label{phi1}`, Eq. 43). -/
theorem matrixFreeEntropyBar_symmetric_eq_twoParam {N : ℕ} (hN : 0 < N) {α σSq c d b : ℝ}
    (hα : α ≠ 0) (hu : 0 < σSq + α⁻¹ * d) (hv : 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) :
    matrixFreeEntropyBar N α σSq (c • (1 : Matrix (Fin N) (Fin N) ℝ))
        (symmetricErrorMatrix N d b) =
      twoParamFreeEntropyPhi1 N α σSq c d b := by
  rw [matrixFreeEntropyBar_def, twoParamFreeEntropyPhi1_def]; dsimp only
  set u := σSq + α⁻¹ * d; set v := u + (N : ℝ) * α⁻¹ * b
  set A : Matrix (Fin N) (Fin N) ℝ := σSq • 1 + α⁻¹ • symmetricErrorMatrix N d b
  set μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
  have hA_inv : A⁻¹ = u⁻¹ • 1 - (α⁻¹ * b * u⁻¹ * v⁻¹) • allOnesMatrix N ℝ :=
    inv_add_smul_symmetricErrorMatrix hu.ne' hv.ne'
  let β := α⁻¹ * b * (Real.sqrt v)⁻¹ * (Real.sqrt u)⁻¹ * (Real.sqrt u + Real.sqrt v)⁻¹
  have hA_sqrt : CFC.sqrt A⁻¹ = (Real.sqrt u)⁻¹ • 1 - β • allOnesMatrix N ℝ :=
    sqrt_inv_add_smul_symmetricErrorMatrix hu hv
  have htrace : -(A⁻¹ * ((α * σSq) • (1 : Matrix (Fin N) (Fin N) ℝ) +
      c • (1 : Matrix (Fin N) (Fin N) ℝ))).trace =
      (N : ℝ) * (b * (σSq + α⁻¹ * c) / (v * u) - (α * σSq + c) / u) := by
    rw [← add_smul, Matrix.mul_smul, Matrix.mul_one, hA_inv, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      show (allOnesMatrix N ℝ).trace = (N : ℝ) by simp [Matrix.trace],
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hu_ne : u ≠ 0 := hu.ne'
    have hv_ne : v ≠ 0 := hv.ne'
    simp only [inv_eq_one_div]; field_simp; ring
  have hdet : Real.log A.det = Real.log (v * u ^ (N - 1)) := by
    rw [det_add_smul_symmetricErrorMatrix hN, mul_comm]
  have hexp_inner : ∀ (i j : Fin N) (z : Fin N → ℂ),
      2 * ((A⁻¹ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) +
        2 * ((CFC.sqrt A⁻¹ *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
        (A⁻¹ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j =
      (if j = i then u⁻¹ else -u⁻¹) - (α⁻¹ * b) / (v * u) +
        2 * (z j).re / Real.sqrt u - 2 * β * ∑ k : Fin N, (z k).re := fun i j z ↦ by
    have hq : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (a c : Fin N),
        (M *ᵥ oneHotCodeword N a) ⬝ᵥ oneHotCodeword N c = M c a := fun M a c ↦ by
      simp [dotProduct, mulVec, oneHotCodeword_apply]
    rw [hq, hq]
    have hsv : (CFC.sqrt A⁻¹ *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j =
        (Real.sqrt u)⁻¹ * (z j).re - β * ∑ k : Fin N, (z k).re := by
      simp only [dotProduct, mulVec, oneHotCodeword_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hA_sqrt,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul,
        Function.comp_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, ← Finset.mul_sum]
    rw [hsv, hA_inv]
    by_cases hji : j = i <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply,
        hji, eq_self, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, div_eq_mul_inv, mul_inv] <;>
      ring
  let i₀ : Fin N := ⟨0, hN⟩
  let F : Fin N → (Fin N → ℂ) → ℝ := fun i z ↦ Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
    Real.exp ((if j = i then u⁻¹ else -u⁻¹) - (α⁻¹ * b) / (v * u) +
      2 * (z j).re / Real.sqrt u - 2 * β * ∑ k : Fin N, (z k).re))
  have hF_meas : ∀ i : Fin N, Measurable (F i) := fun i ↦
    Real.measurable_log.comp (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      Real.measurable_exp.comp ((measurable_const.add ((measurable_const.mul
        (Complex.continuous_re.measurable.comp (measurable_pi_apply j))).div_const _)).sub
        (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
          Complex.continuous_re.measurable.comp (measurable_pi_apply k))))))
  have hperm : ∀ i : Fin N, (∫ z : Fin N → ℂ, F i z ∂μ) = ∫ z : Fin N → ℂ, F i₀ z ∂μ := fun i ↦ by
    let π : Fin N ≃ Fin N := Equiv.swap i i₀
    have hmap : μ.map (fun z : Fin N → ℂ ↦ z ∘ π) = μ := by
      have hm := map_comp_properComplexGaussianMeasure 0 Matrix.PosDef.one.posSemidef π
      have hsub1 : (1 : Matrix (Fin N) (Fin N) ℂ).submatrix π π = 1 := by
        ext k l; simp [Matrix.submatrix_apply, Matrix.one_apply, π.injective.eq_iff]
      simpa [μ, hsub1] using hm
    have hπ_meas : Measurable (fun z : Fin N → ℂ ↦ z ∘ π) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (π k)
    calc (∫ z : Fin N → ℂ, F i z ∂μ)
        = ∫ z : Fin N → ℂ, F i₀ (z ∘ π) ∂μ := integral_congr_ae <|
            Filter.Eventually.of_forall fun z ↦ by
              dsimp only [F, Function.comp_apply]; congr 2
              simp_rw [Equiv.sum_comp π (fun k ↦ (z k).re)]; rw [← Equiv.sum_comp π]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hji : (j = i₀) ↔ (π j = i) := by
                rw [← π.injective.eq_iff, Equiv.swap_apply_right]
              simp only [hji]
      _ = ∫ w : Fin N → ℂ, F i₀ w ∂(μ.map (fun z : Fin N → ℂ ↦ z ∘ π)) :=
          (integral_map hπ_meas.aemeasurable (hmap.symm ▸ (hF_meas i₀).aestronglyMeasurable)).symm
      _ = ∫ w : Fin N → ℂ, F i₀ w ∂μ := by rw [hmap]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_inv : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have havg_int : (N : ℝ)⁻¹ * (∑ i : Fin N, ∫ z : Fin N → ℂ,
      Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp (2 * ((A⁻¹ *ᵥ oneHotCodeword N i) ⬝ᵥ oneHotCodeword N j) +
          2 * ((CFC.sqrt A⁻¹ *ᵥ (Complex.re ∘ z)) ⬝ᵥ oneHotCodeword N j) -
          (A⁻¹ *ᵥ oneHotCodeword N j) ⬝ᵥ oneHotCodeword N j)) ∂μ) =
      ∫ z : Fin N → ℂ, F i₀ z ∂μ := by
    simp_rw [hexp_inner]
    change (N : ℝ)⁻¹ * (∑ i : Fin N, ∫ z : Fin N → ℂ, F i z ∂μ) = ∫ z : Fin N → ℂ, F i₀ z ∂μ
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hi0_split : (∫ z : Fin N → ℂ, F i₀ z ∂μ) = -(α⁻¹ * b) / (v * u) +
      ∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) + 2 * (z j).re / Real.sqrt u)) ∂μ := by
    let H : (Fin N → ℂ) → ℝ := fun z ↦ -(α⁻¹ * b) / (v * u) - 2 * β * ∑ k : Fin N, (z k).re
    have hFG : ∀ z : Fin N → ℂ, F i₀ z = H z + Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) + 2 * (z j).re / Real.sqrt u)) := fun z ↦ by
      dsimp only [F, H]
      simp_rw [show ∀ j : Fin N, (j = i₀) ↔ (j.1 = 0) from fun _ ↦ Fin.ext_iff,
        ← log_const_mul_sum_exp_add hN hN_inv]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
    have hsum_int : Integrable (fun z : Fin N → ℂ ↦ ∑ k : Fin N, (z k).re) μ :=
      integrable_finset_sum_real Finset.univ fun k _ ↦ Complex.reCLM.integrable_comp
        ((memLp_apply_properComplexGaussianMeasure 0 1 k 1 ENNReal.one_ne_top).integrable le_rfl)
    have hH_int : Integrable H μ := (integrable_const _).sub (hsum_int.const_mul _)
    simp_rw [hFG]
    rw [integral_add hH_int (integrable_log_const_mul_sum_exp_re_div hN hN_inv _ _ _)]
    dsimp only [H]
    rw [integral_sub (integrable_const _) (hsum_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_sum_re_properComplexGaussianMeasure_zero, mul_zero,
      sub_zero]
  rw [htrace, hdet, havg_int, hi0_split]; ring

end TwoParameterReduction

section OptimalOffDiagonalParameter

/-- General-$c$ stationary point $b^\star = (N c - N d - 1) / N^2$ (`\label{b_star}`, Eq. 44). -/
def bStarGeneral (N : ℕ) (c d : ℝ) : ℝ := ((N : ℝ) * c - (N : ℝ) * d - 1) / (N : ℝ) ^ 2

/-- Definitional unfolding of `bStarGeneral`. -/
theorem bStarGeneral_def (N : ℕ) (c d : ℝ) :
    bStarGeneral N c d = ((N : ℝ) * c - (N : ℝ) * d - 1) / (N : ℝ) ^ 2 := by rfl

/-- At $c = N^{-1}$ (`\label{b_star}`, Eq. 44), `bStarGeneral N (N : ℝ)⁻¹ d = -d / N`. -/
theorem bStarGeneral_uniformPrior {N : ℕ} (hN : 0 < N) (d : ℝ) :
    bStarGeneral N (N : ℝ)⁻¹ d = -d / (N : ℝ) := by
  rw [bStarGeneral_def]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [inv_eq_one_div]; field_simp; ring

/-- Exact derivative of `twoParamFreeEntropyPhi1 N α σSq c d` with respect to $b$. -/
theorem hasDerivAt_twoParamFreeEntropyPhi1_b {N : ℕ} {α σSq c d b : ℝ}
    (hα : α ≠ 0) (hu : 0 < σSq + α⁻¹ * d) (hv : 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) :
    HasDerivAt (fun b' ↦ twoParamFreeEntropyPhi1 N α σSq c d b')
      (α⁻¹ * ((N : ℝ) * c - (N : ℝ) * d - 1 - (N : ℝ) ^ 2 * b) /
        (σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) ^ 2) b := by
  let u := σSq + α⁻¹ * d; let v := u + (N : ℝ) * α⁻¹ * b
  let I_const : ℝ := ∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
      Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) + 2 * (z j).re / Real.sqrt u))
    ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
  have hv_deriv : HasDerivAt (fun b' ↦ u + (N : ℝ) * α⁻¹ * b') ((N : ℝ) * α⁻¹) b := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id b).const_mul ((N : ℝ) * α⁻¹)).const_add u)
  have hrat_deriv :
      HasDerivAt (fun b' ↦ b' / ((u + (N : ℝ) * α⁻¹ * b') * u)) (1 / v ^ 2) b := by
    simpa only [id_eq] using ((hasDerivAt_id b).fun_div (hv_deriv.mul_const u)
      (mul_pos hv hu).ne').congr_deriv (by
        have hu_ne : u ≠ 0 := hu.ne'
        have hv_ne : v ≠ 0 := hv.ne'
        dsimp only [v] at hv_ne ⊢; simp only [id_eq]; field_simp [hu_ne]; ring)
  have hlog_deriv :
      HasDerivAt (fun b' ↦ Real.log ((u + (N : ℝ) * α⁻¹ * b') * u ^ (N - 1)))
        ((N : ℝ) * α⁻¹ / v) b :=
    ((hv_deriv.mul_const (u ^ (N - 1))).log (mul_pos hv (pow_pos hu _)).ne').congr_deriv (by
      have hpow_ne : u ^ (N - 1) ≠ 0 := (pow_pos hu _).ne'
      have hv_ne : v ≠ 0 := hv.ne'
      dsimp only [v] at hv_ne ⊢; field_simp [hpow_ne])
  rw [show (fun b' ↦ twoParamFreeEntropyPhi1 N α σSq c d b') = fun b' ↦
      ((N : ℝ) * (σSq + α⁻¹ * c) - α⁻¹) * (b' / ((u + (N : ℝ) * α⁻¹ * b') * u)) -
        (N : ℝ) * ((α * σSq + c) / u) -
        α * Real.log ((u + (N : ℝ) * α⁻¹ * b') * u ^ (N - 1)) + I_const by
    ext b'; rw [twoParamFreeEntropyPhi1_def]; dsimp only [u, I_const]; ring]
  exact ((((hrat_deriv.const_mul ((N : ℝ) * (σSq + α⁻¹ * c) - α⁻¹)).sub_const
    ((N : ℝ) * ((α * σSq + c) / u))).sub (hlog_deriv.const_mul α)).add_const I_const).congr_deriv
    (by
      have hv_ne : v ≠ 0 := hv.ne'
      dsimp [u, v] at hv_ne ⊢; simp only [inv_eq_one_div] at hv_ne ⊢; field_simp; ring)

/-- Stationarity of `twoParamFreeEntropyPhi1 N α σSq c d` at `bStarGeneral N c d` (`\label{b_star}`,
Eq. 44). -/
theorem hasDerivAt_twoParamFreeEntropyPhi1_bStarGeneral {N : ℕ} (hN : 0 < N) {α σSq c d : ℝ}
    (hα : α ≠ 0) (hu : 0 < σSq + α⁻¹ * d)
    (hv : 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * bStarGeneral N c d) :
    HasDerivAt (fun b' ↦ twoParamFreeEntropyPhi1 N α σSq c d b') 0 (bStarGeneral N c d) := by
  refine (hasDerivAt_twoParamFreeEntropyPhi1_b (c := c) hα hu hv).congr_deriv ?_
  rw [bStarGeneral_def]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp; ring

private lemma eigval_allOnes_at_opt_b {N : ℕ} (hN : 0 < N) (α σSq d : ℝ) :
    σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * (-d / (N : ℝ)) = σSq := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp; ring

/-- Along the all-ones vector $\mathbf{1}_N$, the shifted covariance matrix
$\sigma^2\mathbf{I}_N + \alpha^{-1}\mathbf{E}(d, -d / N)$ has eigenvalue $\sigma^2$
(`a.tex:864-868`). -/
theorem mulVec_allOnes_add_smul_symmetricErrorMatrix_opt {N : ℕ} (hN : 0 < N)
    (α σSq d : ℝ) :
    (σSq • (1 : Matrix (Fin N) (Fin N) ℝ) +
        α⁻¹ • symmetricErrorMatrix N d (-d / (N : ℝ))) *ᵥ (fun _ ↦ 1) =
      σSq • (fun _ ↦ 1) := by
  ext i
  rw [add_smul_symmetricErrorMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  have hall : (allOnesMatrix N ℝ *ᵥ (fun _ ↦ (1 : ℝ))) i = (N : ℝ) := by
    simp [Matrix.mulVec, dotProduct, allOnesMatrix_apply]
  rw [hall]
  simp only [smul_eq_mul, mul_one, Pi.smul_apply]
  exact (by ring : σSq + α⁻¹ * d + α⁻¹ * (-d / (N : ℝ)) * (N : ℝ) =
      σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * (-d / (N : ℝ))).trans
    (eigval_allOnes_at_opt_b hN α σSq d)

/-- Exact Itakura–Saito identity for the free-entropy gap in $b$ at $c = N^{-1}$. -/
theorem matrixFreeEntropyBar_opt_b_sub_eq {N : ℕ} (hN : 0 < N) {α σSq d b : ℝ}
    (hα : 0 < α) (hσSq : 0 < σSq) (hu : 0 < σSq + α⁻¹ * d)
    (hv : 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) :
    let v := σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b;
    matrixFreeEntropyBar N α σSq ((N : ℝ)⁻¹ • 1) (symmetricErrorMatrix N d (-d / (N : ℝ))) -
        matrixFreeEntropyBar N α σSq ((N : ℝ)⁻¹ • 1) (symmetricErrorMatrix N d b) =
      α * ((σSq / v - 1) - Real.log (σSq / v)) := by
  intro v
  have hv_star : 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * (-d / (N : ℝ)) := by
    rwa [eigval_allOnes_at_opt_b hN]
  rw [matrixFreeEntropyBar_symmetric_eq_twoParam hN hα.ne' hu hv_star,
    matrixFreeEntropyBar_symmetric_eq_twoParam hN hα.ne' hu hv,
    twoParamFreeEntropyPhi1_def, twoParamFreeEntropyPhi1_def]; dsimp only [v]
  set u := σSq + α⁻¹ * d; set v' := u + (N : ℝ) * α⁻¹ * b
  have hv_opt_eq : u + (N : ℝ) * α⁻¹ * (-d / (N : ℝ)) = σSq := eigval_allOnes_at_opt_b hN α σSq d
  have hpow_ne : u ^ (N - 1) ≠ 0 := (pow_pos hu _).ne'
  have hrat :
      ((N : ℝ) * ((-d / (N : ℝ)) * (σSq + α⁻¹ * (N : ℝ)⁻¹) / (σSq * u) -
          (α * σSq + (N : ℝ)⁻¹) / u) - (α⁻¹ * (-d / (N : ℝ))) / (σSq * u)) -
      ((N : ℝ) * (b * (σSq + α⁻¹ * (N : ℝ)⁻¹) / (v' * u) - (α * σSq + (N : ℝ)⁻¹) / u) -
          (α⁻¹ * b) / (v' * u)) = α * (σSq / v' - 1) := by
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hσ_ne : σSq ≠ 0 := hσSq.ne'
    have hu_ne : u ≠ 0 := hu.ne'
    have hv_ne : v' ≠ 0 := hv.ne'
    have hd_eq : d = α * (u - σSq) := by
      have : u = σSq + α⁻¹ * d := rfl
      rw [this]; simp only [inv_eq_one_div]; field_simp; ring
    have hb_eq : b = α * (v' - u) / (N : ℝ) := by
      have : v' = u + (N : ℝ) * α⁻¹ * b := rfl
      rw [this]; simp only [inv_eq_one_div]; field_simp; ring
    rw [hd_eq, hb_eq]; simp only [inv_eq_one_div]; field_simp; ring
  rw [hv_opt_eq, Real.log_mul hσSq.ne' hpow_ne, Real.log_mul hv.ne' hpow_ne,
    Real.log_div hσSq.ne' hv.ne']; linear_combination hrat

/-- Unique global maximization of `matrixFreeEntropyBar` over $b$ on the positive-definite domain
at $c = N^{-1}$ (`\label{b_star}`, Eq. 44). -/
theorem twoParamFreeEntropy_unique_max_b {N : ℕ} (hN : 0 < N) {α σSq d : ℝ}
    (hα : 0 < α) (hσSq : 0 < σSq) (hu : 0 < σSq + α⁻¹ * d) :
    (0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * (-d / (N : ℝ))) ∧
      (∀ b : ℝ, 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b →
        matrixFreeEntropyBar N α σSq ((N : ℝ)⁻¹ • 1) (symmetricErrorMatrix N d b) ≤
          matrixFreeEntropyBar N α σSq ((N : ℝ)⁻¹ • 1)
            (symmetricErrorMatrix N d (-d / (N : ℝ)))) ∧
      (∀ b : ℝ, 0 < σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b → b ≠ -d / (N : ℝ) →
        matrixFreeEntropyBar N α σSq ((N : ℝ)⁻¹ • 1) (symmetricErrorMatrix N d b) <
          matrixFreeEntropyBar N α σSq ((N : ℝ)⁻¹ • 1)
            (symmetricErrorMatrix N d (-d / (N : ℝ)))) := by
  refine ⟨by rwa [eigval_allOnes_at_opt_b hN], fun b hv ↦ ?_, fun b hv hb_ne ↦ ?_⟩
  · have hdiff := matrixFreeEntropyBar_opt_b_sub_eq hN hα hσSq hu hv; dsimp only at hdiff
    have hnn := mul_nonneg hα.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hσSq hv)))
    linarith
  · have hdiff := matrixFreeEntropyBar_opt_b_sub_eq hN hα hσSq hu hv; dsimp only at hdiff
    have hratio_ne : σSq / (σSq + α⁻¹ * d + (N : ℝ) * α⁻¹ * b) ≠ 1 := fun h1 ↦ hb_ne <| by
      have hv_eq := ((div_eq_one_iff_eq hv.ne').mp h1).symm
      have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      have hα_ne : α ≠ 0 := hα.ne'
      simp only [inv_eq_one_div] at hv_eq; field_simp at hv_eq ⊢; linarith
    have hpos := mul_pos hα (sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos hσSq hv) hratio_ne))
    linarith

end OptimalOffDiagonalParameter

section ScalarFreeEntropyAndProposition1

/-- Single-scalar free entropy function $\Phi(d)$ (`\label{phi2}`, Eq. 15) on $2^L$ codewords. -/
def scalarFreeEntropyPhi (L : ℕ) (α σSq d : ℝ) : ℝ :=
  let u := σSq + α⁻¹ * d;
  -(d + ((2 ^ L : ℕ) : ℝ) * α * σSq + 1) / u - (((2 ^ L : ℕ) : ℝ) - 1) * α * Real.log u +
    ∫ z : Fin (2 ^ L) → ℂ, Real.log ((∑ i ∈ Finset.univ.erase (0 : Fin (2 ^ L)),
          Real.exp (-u⁻¹ + 2 * (z i).re / Real.sqrt u)) +
        Real.exp (u⁻¹ + 2 * (z 0).re / Real.sqrt u))
      ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ))

/-- Definitional unfolding of `scalarFreeEntropyPhi`. -/
theorem scalarFreeEntropyPhi_def (L : ℕ) (α σSq d : ℝ) :
    scalarFreeEntropyPhi L α σSq d =
      (let u := σSq + α⁻¹ * d;
      -(d + ((2 ^ L : ℕ) : ℝ) * α * σSq + 1) / u - (((2 ^ L : ℕ) : ℝ) - 1) * α * Real.log u +
        ∫ z : Fin (2 ^ L) → ℂ, Real.log ((∑ i ∈ Finset.univ.erase (0 : Fin (2 ^ L)),
              Real.exp (-u⁻¹ + 2 * (z i).re / Real.sqrt u)) +
            Real.exp (u⁻¹ + 2 * (z 0).re / Real.sqrt u))
          ∂(properComplexGaussianMeasure 0 (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ))) := by rfl

/-- Trace of `symmetricErrorMatrix N d b` equals $N(d + b)$. -/
theorem trace_symmetricErrorMatrix (N : ℕ) (d b : ℝ) :
    (symmetricErrorMatrix N d b).trace = (N : ℝ) * (d + b) := by
  rw [symmetricErrorMatrix_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin,
    show (allOnesMatrix N ℝ).trace = (N : ℝ) by simp [Matrix.trace], smul_eq_mul, smul_eq_mul]
  ring

/-- At $b^\star = -d / 2^L$, $\mathrm{Tr}(\mathbf{E}^\star) = (2^L - 1) d$. -/
theorem trace_symmetricErrorMatrix_opt (L : ℕ) (d : ℝ) :
    (symmetricErrorMatrix (2 ^ L) d (-d / ((2 ^ L : ℕ) : ℝ))).trace =
      (((2 ^ L : ℕ) : ℝ) - 1) * d := by
  rw [trace_symmetricErrorMatrix]
  have hN_ne : ((2 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- **Proposition 1 (exact scalar reduction)** (`a.tex:363-368`, Appendix B). -/
theorem proposition1_scalarFreeEntropy_reduction (L : ℕ) {α σSq d : ℝ}
    (hα : 0 < α) (hσSq : 0 < σSq) (hu : 0 < σSq + α⁻¹ * d) :
    matrixFreeEntropyBar (2 ^ L) α σSq (((2 ^ L : ℕ) : ℝ)⁻¹ • 1)
        (symmetricErrorMatrix (2 ^ L) d (-d / ((2 ^ L : ℕ) : ℝ))) =
      scalarFreeEntropyPhi L α σSq d - α * Real.log σSq - Real.log ((2 ^ L : ℕ) : ℝ) := by
  have hN : 0 < 2 ^ L := Nat.pos_of_ne_zero (by positivity)
  have hv : 0 < σSq + α⁻¹ * d + ((2 ^ L : ℕ) : ℝ) * α⁻¹ * (-d / ((2 ^ L : ℕ) : ℝ)) := by
    rwa [eigval_allOnes_at_opt_b hN]
  rw [matrixFreeEntropyBar_symmetric_eq_twoParam hN hα.ne' hu hv,
    twoParamFreeEntropyPhi1_def, scalarFreeEntropyPhi_def]; dsimp only
  set N := 2 ^ L; set u := σSq + α⁻¹ * d
  set μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
  have hv_eq : u + (N : ℝ) * α⁻¹ * (-d / (N : ℝ)) = σSq := eigval_allOnes_at_opt_b hN α σSq d
  have hrat : (N : ℝ) * ((-d / (N : ℝ)) * (σSq + α⁻¹ * (N : ℝ)⁻¹) / (σSq * u) -
      (α * σSq + (N : ℝ)⁻¹) / u) - (α⁻¹ * (-d / (N : ℝ))) / (σSq * u) =
      -(d + (N : ℝ) * α * σSq + 1) / u := by
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hσ_ne : σSq ≠ 0 := hσSq.ne'
    have hu_ne : u ≠ 0 := hu.ne'
    have hd_eq : d = α * (u - σSq) := by
      have : u = σSq + α⁻¹ * d := rfl
      rw [this]; simp only [inv_eq_one_div]; field_simp; ring
    rw [hd_eq]; simp only [inv_eq_one_div]; field_simp; ring
  have hlog_det : Real.log (σSq * u ^ (N - 1)) = Real.log σSq + ((N : ℝ) - 1) * Real.log u := by
    rw [Real.log_mul hσSq.ne' (pow_pos hu _).ne', Real.log_pow, Nat.cast_sub hN, Nat.cast_one]
  have hint_split : (∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
      Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) + 2 * (z j).re / Real.sqrt u)) ∂μ) =
      -Real.log (N : ℝ) + ∫ z : Fin N → ℂ, Real.log ((∑ i ∈ Finset.univ.erase (0 : Fin N),
          Real.exp (-u⁻¹ + 2 * (z i).re / Real.sqrt u)) +
          Real.exp (u⁻¹ + 2 * (z 0).re / Real.sqrt u)) ∂μ := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let S : (Fin N → ℂ) → ℝ := fun z ↦
      ∑ j : Fin N, Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) + 2 * (z j).re / Real.sqrt u)
    have hpt : ∀ z : Fin N → ℂ,
        Real.log ((N : ℝ)⁻¹ * S z) = -Real.log (N : ℝ) + Real.log (1 * S z) := fun z ↦ by
      have hS_pos : 0 < S z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
      rw [one_mul, Real.log_mul (inv_pos.mpr hN_pos).ne' hS_pos.ne', Real.log_inv]
    change (∫ z : Fin N → ℂ, Real.log ((N : ℝ)⁻¹ * S z) ∂μ) = _; simp_rw [hpt]
    rw [integral_add (integrable_const _)
        (integrable_log_const_mul_sum_exp_re_div hN zero_lt_one _ _ _),
      integral_const, probReal_univ, one_smul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [S]; rw [one_mul, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [show i.1 ≠ 0 from fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)]
  rw [hv_eq, hlog_det, hint_split]; linear_combination hrat

/-- **Proposition 1 (global-maximizer equivalence)** (`a.tex:363-368`). -/
theorem proposition1_globalMaximizer_iff {L : ℕ} (hL : 1 ≤ L) {α σSq : ℝ}
    (hα : 0 < α) (hσSq : 0 < σSq) (dStar : ℝ) :
    (0 < σSq + α⁻¹ * dStar ∧
      IsMaxOn (scalarFreeEntropyPhi L α σSq) {d : ℝ | 0 < σSq + α⁻¹ * d} dStar) ↔
    ((σSq • (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) +
        α⁻¹ • symmetricErrorMatrix (2 ^ L) dStar (-dStar / ((2 ^ L : ℕ) : ℝ))).PosDef ∧
      ∀ d b : ℝ, (σSq • (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) +
          α⁻¹ • symmetricErrorMatrix (2 ^ L) d b).PosDef →
        matrixFreeEntropyBar (2 ^ L) α σSq (((2 ^ L : ℕ) : ℝ)⁻¹ • 1)
            (symmetricErrorMatrix (2 ^ L) d b) ≤
          matrixFreeEntropyBar (2 ^ L) α σSq (((2 ^ L : ℕ) : ℝ)⁻¹ • 1)
            (symmetricErrorMatrix (2 ^ L) dStar (-dStar / ((2 ^ L : ℕ) : ℝ)))) := by
  have hN2 : 2 ≤ 2 ^ L := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hL)
  have hN : 0 < 2 ^ L := by omega
  constructor
  · rintro ⟨hdStar, hMax⟩
    have hvStar :
        0 < σSq + α⁻¹ * dStar + ((2 ^ L : ℕ) : ℝ) * α⁻¹ * (-dStar / ((2 ^ L : ℕ) : ℝ)) := by
      rwa [eigval_allOnes_at_opt_b hN]
    refine ⟨posDef_add_smul_symmetricErrorMatrix hdStar hvStar, fun d b hPos ↦ ?_⟩
    obtain ⟨hu, hv⟩ := (posDef_add_smul_symmetricErrorMatrix_iff hN2 α σSq d b).mp hPos
    have hle_b := (twoParamFreeEntropy_unique_max_b hN hα hσSq hu).2.1 b hv
    have hred_d := proposition1_scalarFreeEntropy_reduction L hα hσSq hu
    have hred_star := proposition1_scalarFreeEntropy_reduction L hα hσSq hdStar
    have hphi_le : scalarFreeEntropyPhi L α σSq d ≤ scalarFreeEntropyPhi L α σSq dStar := hMax hu
    linarith
  · rintro ⟨hPosStar, hMaxMat⟩
    obtain ⟨hdStar, _⟩ := (posDef_add_smul_symmetricErrorMatrix_iff hN2 α σSq dStar
      (-dStar / ((2 ^ L : ℕ) : ℝ))).mp hPosStar
    refine ⟨hdStar, fun d (hu : 0 < σSq + α⁻¹ * d) ↦ ?_⟩
    have hv : 0 < σSq + α⁻¹ * d + ((2 ^ L : ℕ) : ℝ) * α⁻¹ * (-d / ((2 ^ L : ℕ) : ℝ)) := by
      rwa [eigval_allOnes_at_opt_b hN]
    have hle := hMaxMat d (-d / ((2 ^ L : ℕ) : ℝ)) (posDef_add_smul_symmetricErrorMatrix hu hv)
    have hred_d := proposition1_scalarFreeEntropy_reduction L hα hσSq hu
    have hred_star := proposition1_scalarFreeEntropy_reduction L hα hσSq hdStar
    change scalarFreeEntropyPhi L α σSq d ≤ scalarFreeEntropyPhi L α σSq dStar; linarith

/-- **Proposition 1 (structural form of any global matrix maximizer)** (`a.tex:363-368`). -/
theorem proposition1_matrixMaximizer_eq_optForm {L : ℕ} (hL : 1 ≤ L) {α σSq d b : ℝ}
    (hα : 0 < α) (hσSq : 0 < σSq)
    (hPos : (σSq • (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) +
      α⁻¹ • symmetricErrorMatrix (2 ^ L) d b).PosDef)
    (hMax : ∀ d' b' : ℝ, (σSq • (1 : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) +
        α⁻¹ • symmetricErrorMatrix (2 ^ L) d' b').PosDef →
      matrixFreeEntropyBar (2 ^ L) α σSq (((2 ^ L : ℕ) : ℝ)⁻¹ • 1)
          (symmetricErrorMatrix (2 ^ L) d' b') ≤
        matrixFreeEntropyBar (2 ^ L) α σSq (((2 ^ L : ℕ) : ℝ)⁻¹ • 1)
          (symmetricErrorMatrix (2 ^ L) d b)) :
    b = -d / ((2 ^ L : ℕ) : ℝ) ∧
      symmetricErrorMatrix (2 ^ L) d b =
        symmetricErrorMatrix (2 ^ L) d (-d / ((2 ^ L : ℕ) : ℝ)) ∧
      IsMaxOn (scalarFreeEntropyPhi L α σSq) {d' : ℝ | 0 < σSq + α⁻¹ * d'} d := by
  have hN2 : 2 ≤ 2 ^ L := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hL)
  have hN : 0 < 2 ^ L := by omega
  obtain ⟨hu, hv⟩ := (posDef_add_smul_symmetricErrorMatrix_iff hN2 α σSq d b).mp hPos
  have hb_eq : b = -d / ((2 ^ L : ℕ) : ℝ) := by
    by_contra hb_ne
    have hlt := (twoParamFreeEntropy_unique_max_b hN hα hσSq hu).2.2 b hv hb_ne
    have hv_opt : 0 < σSq + α⁻¹ * d + ((2 ^ L : ℕ) : ℝ) * α⁻¹ * (-d / ((2 ^ L : ℕ) : ℝ)) := by
      rwa [eigval_allOnes_at_opt_b hN]
    have hle := hMax d (-d / ((2 ^ L : ℕ) : ℝ)) (posDef_add_smul_symmetricErrorMatrix hu hv_opt)
    linarith
  subst hb_eq
  exact ⟨rfl, rfl, ((proposition1_globalMaximizer_iff hL hα hσSq d).mpr ⟨hPos, hMax⟩).2⟩

end ScalarFreeEntropyAndProposition1

section WitnessesAndErrata

/-- Intended-domain witness for Proposition 1 and Woodbury identities at $L = 2$ ($2^L = 4$),
$\alpha = 1/5$, $\sigma^2 = 1/10$, and $d = 1/2 > 0$ ($b^\star = -1/8$). -/
theorem intendedDomain_proposition1_witness :
    let α : ℝ := 1 / 5; let σSq : ℝ := 1 / 10; let d : ℝ := 1 / 2; let bStar : ℝ := -1 / 8;
    let A : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ :=
      σSq • 1 + α⁻¹ • symmetricErrorMatrix (2 ^ 2) d bStar;
    A.PosDef ∧ A⁻¹ = (5 / 13 : ℝ) • 1 + (125 / 52 : ℝ) • allOnesMatrix (2 ^ 2) ℝ ∧
      CFC.sqrt A⁻¹ = (Real.sqrt (13 / 5))⁻¹ • 1 +
        ((5 / 8 : ℝ) * (Real.sqrt (1 / 10))⁻¹ * (Real.sqrt (13 / 5))⁻¹ *
          (Real.sqrt (13 / 5) + Real.sqrt (1 / 10))⁻¹) • allOnesMatrix (2 ^ 2) ℝ ∧
      matrixFreeEntropyBar (2 ^ 2) α σSq (((2 ^ 2 : ℕ) : ℝ)⁻¹ • 1)
          (symmetricErrorMatrix (2 ^ 2) d 0) <
        matrixFreeEntropyBar (2 ^ 2) α σSq (((2 ^ 2 : ℕ) : ℝ)⁻¹ • 1)
          (symmetricErrorMatrix (2 ^ 2) d bStar) ∧
      matrixFreeEntropyBar (2 ^ 2) α σSq (((2 ^ 2 : ℕ) : ℝ)⁻¹ • 1)
          (symmetricErrorMatrix (2 ^ 2) d bStar) =
        scalarFreeEntropyPhi 2 α σSq d - α * Real.log σSq - Real.log ((2 ^ 2 : ℕ) : ℝ) ∧
      (symmetricErrorMatrix (2 ^ 2) d bStar).trace = 3 / 2 := by
  dsimp only
  have hb_eq : (-1 / 8 : ℝ) = -(1 / 2 : ℝ) / ((2 ^ 2 : ℕ) : ℝ) := by norm_num
  have hα : (0 : ℝ) < 1 / 5 := by norm_num
  have hσ : (0 : ℝ) < 1 / 10 := by norm_num
  have hu : (0 : ℝ) < 1 / 10 + (1 / 5 : ℝ)⁻¹ * (1 / 2) := by norm_num
  have hv_star : (0 : ℝ) <
      1 / 10 + (1 / 5 : ℝ)⁻¹ * (1 / 2) + ((2 ^ 2 : ℕ) : ℝ) * (1 / 5 : ℝ)⁻¹ * (-1 / 8) := by
    norm_num
  have hv0 : (0 : ℝ) <
      1 / 10 + (1 / 5 : ℝ)⁻¹ * (1 / 2) + ((2 ^ 2 : ℕ) : ℝ) * (1 / 5 : ℝ)⁻¹ * 0 := by norm_num
  refine ⟨posDef_add_smul_symmetricErrorMatrix hu hv_star, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inv_add_smul_symmetricErrorMatrix hu.ne' hv_star.ne']; ext i j; simp; norm_num
  · rw [sqrt_inv_add_smul_symmetricErrorMatrix hu hv_star]
    have hv_val : (1 / 10 : ℝ) + (1 / 5 : ℝ)⁻¹ * (1 / 2) +
        ((2 ^ 2 : ℕ) : ℝ) * (1 / 5 : ℝ)⁻¹ * (-1 / 8) = 1 / 10 := by norm_num
    have hu_val : (1 / 10 : ℝ) + (1 / 5 : ℝ)⁻¹ * (1 / 2) = 13 / 5 := by norm_num
    rw [hv_val, hu_val]; ext i j; simp; ring
  · rw [hb_eq]
    exact (twoParamFreeEntropy_unique_max_b (by decide) hα hσ hu).2.2 0 hv0 (by norm_num)
  · rw [hb_eq]; exact proposition1_scalarFreeEntropy_reduction 2 hα hσ hu
  · rw [hb_eq, trace_symmetricErrorMatrix_opt]; norm_num

/-- Genuine-carrier counterexample for the summation-index erratum in `\label{phi1}` (Eq. 43,
`a.tex:854-857`) at $L = 2$ ($2^L = 4$), $\alpha = 1/5$, $\sigma^2 = 1/10$, $c = 1/4$, $d = 1/2$,
and $b = -1/8$. -/
theorem errata_eq43_summation_index_counterexample :
    let N : ℕ := 2 ^ 2; let α : ℝ := 1 / 5; let σSq : ℝ := 1 / 10; let c : ℝ := 1 / 4;
    let d : ℝ := 1 / 2; let b : ℝ := -1 / 8; let u : ℝ := σSq + α⁻¹ * d;
    let v : ℝ := u + (N : ℝ) * α⁻¹ * b;
    matrixFreeEntropyBar N α σSq (c • (1 : Matrix (Fin N) (Fin N) ℝ))
        (symmetricErrorMatrix N d b) <
      (N : ℝ) * (b * (σSq + α⁻¹ * c) / (v * u) - (α * σSq + c) / u) -
        α * Real.log (v * u ^ (N - 1)) +
        ∫ z : Fin N → ℝ, Real.log ((∑ j : Fin N, (N : ℝ)⁻¹ *
              Real.exp (-u⁻¹ - (α⁻¹ * b) / (v * u) + Real.sqrt 2 * z j / Real.sqrt u)) +
            (N : ℝ)⁻¹ * Real.exp (-(α⁻¹ * b) / (v * u) + u⁻¹ + Real.sqrt 2 * z 0 / Real.sqrt u))
          ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  intro N α σSq c d b u v
  have hN : 0 < N := by decide
  have hα : α ≠ 0 := by norm_num [α]
  have hu : 0 < u := by norm_num [u, σSq, α, d]
  have hv : 0 < v := by norm_num [v, u, N, σSq, α, d, b]
  rw [matrixFreeEntropyBar_symmetric_eq_twoParam hN hα hu hv,
    twoParamFreeEntropyPhi1_eq_realGaussian hN α σSq c d b]
  let ν := Measure.pi fun _ : Fin N ↦ gaussianReal (0 : ℝ) 1
  let T : (Fin N → ℂ) → (Fin N → ℝ) := fun z j ↦ Real.sqrt 2 * (z j).re
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun j ↦
    measurable_const.mul (Complex.continuous_re.measurable.comp (measurable_pi_apply j))
  let f : (Fin N → ℝ) → ℝ := fun z ↦ Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
    Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) - (α⁻¹ * b) / (v * u) +
      Real.sqrt 2 * z j / Real.sqrt u))
  let g : (Fin N → ℝ) → ℝ := fun z ↦ Real.log ((∑ j : Fin N, (N : ℝ)⁻¹ *
      Real.exp (-u⁻¹ - (α⁻¹ * b) / (v * u) + Real.sqrt 2 * z j / Real.sqrt u)) +
    (N : ℝ)⁻¹ * Real.exp (-(α⁻¹ * b) / (v * u) + u⁻¹ + Real.sqrt 2 * z 0 / Real.sqrt u))
  have hf_meas : Measurable f := Real.measurable_log.comp (measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ Real.measurable_exp.comp
      (measurable_const.add ((measurable_const.mul (measurable_pi_apply j)).div_const _))))
  have hg_meas : Measurable g := Real.measurable_log.comp <|
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.add ((measurable_const.mul (measurable_pi_apply j)).div_const _)))).add
    (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.add ((measurable_const.mul (measurable_pi_apply 0)).div_const _))))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hf_int : Integrable f ν := by
    dsimp only [ν]; rw [← map_sqrtTwo_re_properComplexGaussianMeasure N,
      integrable_map_measure hf_meas.aestronglyMeasurable hT_meas.aemeasurable]
    have hcomp : f ∘ T = fun z : Fin N → ℂ ↦ Real.log ((N : ℝ)⁻¹ * ∑ j : Fin N,
        Real.exp (((if j.1 = 0 then u⁻¹ else -u⁻¹) - (α⁻¹ * b) / (v * u)) +
          2 * (z j).re / Real.sqrt u)) := by
      ext z; dsimp only [Function.comp_apply, f, T]; congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc (Real.sqrt 2), Real.mul_self_sqrt (by norm_num)]
    rw [hcomp]; exact integrable_log_const_mul_sum_exp_re_div hN (inv_pos.mpr hN_pos) _ _ _
  have hpt_diff : ∀ z : Fin N → ℝ, 0 < g z - f z ∧ g z - f z ≤ Real.log 2 := fun z ↦ by
    dsimp only [f, g]
    let a0 := (N : ℝ)⁻¹ * Real.exp (-u⁻¹ - (α⁻¹ * b) / (v * u) + Real.sqrt 2 * z 0 / Real.sqrt u)
    let S_f := (N : ℝ)⁻¹ * ∑ j : Fin N,
      Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) - (α⁻¹ * b) / (v * u) +
        Real.sqrt 2 * z j / Real.sqrt u)
    have hSf_pos : 0 < S_f := mul_pos (inv_pos.mpr hN_pos)
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩)
    have ha0_pos : 0 < a0 := mul_pos (inv_pos.mpr hN_pos) (Real.exp_pos _)
    have hSg_eq : (∑ j : Fin N, (N : ℝ)⁻¹ *
        Real.exp (-u⁻¹ - (α⁻¹ * b) / (v * u) + Real.sqrt 2 * z j / Real.sqrt u)) +
      (N : ℝ)⁻¹ * Real.exp (-(α⁻¹ * b) / (v * u) + u⁻¹ + Real.sqrt 2 * z 0 / Real.sqrt u) =
      S_f + a0 := by
      dsimp only [S_f, a0]
      rw [Finset.mul_sum, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (0 : Fin N)),
        ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (0 : Fin N))]
      have herase : (∑ j ∈ Finset.univ.erase (0 : Fin N), (N : ℝ)⁻¹ *
          Real.exp (-u⁻¹ - (α⁻¹ * b) / (v * u) + Real.sqrt 2 * z j / Real.sqrt u)) =
        ∑ j ∈ Finset.univ.erase (0 : Fin N), (N : ℝ)⁻¹ *
          Real.exp ((if j.1 = 0 then u⁻¹ else -u⁻¹) - (α⁻¹ * b) / (v * u) +
            Real.sqrt 2 * z j / Real.sqrt u) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [show j.1 ≠ 0 from fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)]
      rw [herase]; simp only [Fin.val_zero, ↓reduceIte]
      rw [show -(α⁻¹ * b) / (v * u) + u⁻¹ + Real.sqrt 2 * z 0 / Real.sqrt u =
        u⁻¹ - (α⁻¹ * b) / (v * u) + Real.sqrt 2 * z 0 / Real.sqrt u by ring]; ring
    have ha0_le_Sf : a0 ≤ S_f := by
      dsimp only [S_f, a0]; rw [Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hN_pos.le)).trans
        (Finset.single_le_sum (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le) (Real.exp_pos _).le)
          (Finset.mem_univ (0 : Fin N)))
      simp only [Fin.val_zero, ↓reduceIte]; have := inv_nonneg.mpr hu.le; linarith
    change 0 < Real.log _ - Real.log S_f ∧ Real.log _ - Real.log S_f ≤ Real.log 2; rw [hSg_eq]
    refine ⟨sub_pos.mpr (Real.log_lt_log hSf_pos (lt_add_of_pos_right S_f ha0_pos)), ?_⟩
    have hle2 := Real.log_le_log (add_pos hSf_pos ha0_pos) (show S_f + a0 ≤ 2 * S_f by linarith)
    rw [Real.log_mul two_ne_zero hSf_pos.ne'] at hle2; linarith
  have hdiff_int : Integrable (fun z ↦ g z - f z) ν :=
    (integrable_const (Real.log 2)).mono' (hg_meas.sub hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hpt_diff z).1]; exact (hpt_diff z).2)
  have hg_int : Integrable g ν := by
    rw [show g = fun z ↦ (g z - f z) + f z by ext z; ring]; exact hdiff_int.add hf_int
  have hsupp : Function.support (fun z ↦ g z - f z) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (hpt_diff z).1.ne'
  have hpos_int : 0 < ∫ z : Fin N → ℝ, (g z - f z) ∂ν := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ (hpt_diff z).1.le) hdiff_int,
      hsupp, measure_univ]; exact zero_lt_one
  rw [integral_sub hg_int hf_int] at hpos_int
  change _ + (∫ z : Fin N → ℝ, f z ∂ν) < _ + (∫ z : Fin N → ℝ, g z ∂ν); linarith

/-- Genuine-carrier counterexample for the constant-offset omission in Proposition 1
(`a.tex:363-368` and `a.tex:868`) at $L = 2$ ($2^L = 4$), $\alpha = 1/5$, $\sigma^2 = 1/10$, and
$d = 1/2$. -/
theorem errata_prop1_constant_offset_counterexample :
    let α : ℝ := 1 / 5; let σSq : ℝ := 1 / 10; let d : ℝ := 1 / 2;
    matrixFreeEntropyBar (2 ^ 2) α σSq (((2 ^ 2 : ℕ) : ℝ)⁻¹ • 1)
        (symmetricErrorMatrix (2 ^ 2) d (-d / ((2 ^ 2 : ℕ) : ℝ))) ≠
      scalarFreeEntropyPhi 2 α σSq d := by
  intro α σSq d
  have hα : 0 < α := by norm_num [α]
  have hσ : 0 < σSq := by norm_num [σSq]
  have hu : 0 < σSq + α⁻¹ * d := by norm_num [σSq, α, d]
  rw [proposition1_scalarFreeEntropy_reduction 2 hα hσ hu]
  have hlog : -α * Real.log σSq - Real.log ((2 ^ 2 : ℕ) : ℝ) < 0 := by
    have h10 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by rw [one_div, Real.log_inv]
    have hlt : Real.log 10 < 5 * Real.log 4 := by
      rw [show (5 : ℝ) * Real.log 4 = Real.log ((4 : ℝ) ^ (5 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hcast : ((2 ^ 2 : ℕ) : ℝ) = 4 := by norm_num
    dsimp only [α, σSq]; rw [h10, hcast]; linarith
  linarith

end WitnessesAndErrata

end Papers.arxiv_2306_15193

end
