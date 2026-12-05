/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GershgorinRadius
public import Papers.arxiv_2312_05470.WeightedSpectrum

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Weighted Operator Norms, Minimum Eigenvalue Modulus, and Spectral–Frobenius Bounds

For finite-dimensional spaces `ι → ℝ` and `κ → ℝ` with strictly positive diagonal weights `π` and
`σ`, this module develops the weighted matrix operator norm `piOpNorm π σ A`, its whitening
bridge to Euclidean `L2Operator` norm, attainment and maximum-ratio characterizations, submatrix
contraction, Perron-root and extreme-eigenvalue characterizations, the minimum eigenvalue modulus
`minAbsEig` with Gershgorin lower bounds and inverse operator norm formulas, the
spectral–Frobenius trace bound (`lem:spectral-frobenius`), and concrete `Fin 2` witnesses.

## Main declarations

* **Operator norm and spectral characterizations**: `Papers.arxiv_2312_05470.piOpNorm`,
  `Papers.arxiv_2312_05470.piOpNorm_eq_l2_opNorm_piWhitenMat`,
  `Papers.arxiv_2312_05470.exists_piNorm_mulVec_eq_piOpNorm`,
  `Papers.arxiv_2312_05470.piOpNorm_eq_sSup`,
  `Papers.arxiv_2312_05470.piOpNorm_submatrix_le`,
  `Papers.arxiv_2312_05470.piOpNorm_eq_perronRoot_of_isPiSelfAdjoint`,
  `Papers.arxiv_2312_05470.piOpNorm_eq_piEigenvalues₀_zero_of_isPiPosSemidef`,
  `Papers.arxiv_2312_05470.piOpNorm_eq_sqrt_perronRoot_piAdjoint_mul_self`,
  `Papers.arxiv_2312_05470.piOpNorm_eq_sqrt_perronRoot_mul_piAdjoint_self`,
  `Papers.arxiv_2312_05470.piOpNorm_le_of_smul_one_piLoewnerLe`.
* **Minimum modulus, Frobenius bound, witnesses**: `Papers.arxiv_2312_05470.minAbsEig`,
  `Papers.arxiv_2312_05470.invGershgorinBound_le_minAbsEig`,
  `Papers.arxiv_2312_05470.piOpNorm_inv_eq_inv_minAbsEig`,
  `Papers.arxiv_2312_05470.minAbsEig_eq_piEigenvalues₀_last_of_isPiPosDef`,
  `Papers.arxiv_2312_05470.piOpNorm_le_sqrt_trace_piAdjoint_mul_self`,
  `Papers.arxiv_2312_05470.weightedSpace_pos_witness_fin_two`,
  `Papers.arxiv_2312_05470.weightedSpace_separation_witness_fin_two`.

## Source correspondence & formalization notes

Formalizes `main.tex` (§4.1, §4.3 `lem:spectral-frobenius`, §5) and `supplement.tex`
(§1.4 ):
* `supplement.tex:115` writes `‖A‖_π = ρ(A)`
  (`Papers.arxiv_2312_05470.piOpNorm_eq_perronRoot_of_isPiSelfAdjoint`);
  `‖A‖_π = λ₁(A)` holds for PSD `A`
  (`Papers.arxiv_2312_05470.piOpNorm_eq_piEigenvalues₀_zero_of_isPiPosSemidef`),
  both witnessed in `Papers.arxiv_2312_05470.weightedSpace_separation_witness_fin_two`.
-/

public section
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace
namespace Papers.arxiv_2312_05470

/-! ### 1. Operator Norm, Minimum Eigenvalue Modulus, and Spectral-Frobenius Bound -/

section OperatorNormSpectralFrobenius
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The `π`/`σ`-operator norm `‖A‖_{σ → π} = inf {C ≥ 0 | ∀ v, ‖A v‖_π ≤ C ‖v‖_σ}`. -/
def piOpNorm (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ v : κ → ℝ, piNorm π (A *ᵥ v) ≤ C * piNorm σ v}
theorem piOpNorm_def (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A = sInf {C : ℝ | 0 ≤ C ∧ ∀ v : κ → ℝ, piNorm π (A *ᵥ v) ≤ C * piNorm σ v} := by
  rfl
theorem piOpNorm_nonneg (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ) : 0 ≤ piOpNorm π σ A :=
  Real.sInf_nonneg fun _ ⟨hC, _⟩ ↦ hC

/-- Fundamental operator-norm whitening bridge: `piOpNorm π σ A = ‖Π_ι⁻¹/² A Π_κ¹/²‖_{2 → 2}`. -/
theorem piOpNorm_eq_l2_opNorm_piWhitenMat [DecidableEq κ] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A = ‖piWhitenMat π σ A‖ := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
    LinearMap.toContinuousLinearMap (piWhitenMat π σ A)
  have hset : {C : ℝ | 0 ≤ C ∧ ∀ v : κ → ℝ, piNorm π (A *ᵥ v) ≤ C * piNorm σ v} = Set.Ici ‖T‖ := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hC, hb⟩ ↦ T.opNorm_le_bound hC fun x ↦ ?_,
      fun hTC ↦ ⟨(norm_nonneg T).trans hTC, fun v ↦ ?_⟩⟩
    · have hx := hb (piUnwhiten σ x)
      rwa [← norm_piWhiten (fun i ↦ (hπ i).le), ← norm_piWhiten (fun j ↦ (hσ j).le),
        ← toEuclideanLin_piWhitenMat π hσ, piWhiten_piUnwhiten hσ] at hx
    · rw [← norm_piWhiten (fun i ↦ (hπ i).le), ← norm_piWhiten (fun j ↦ (hσ j).le),
        ← toEuclideanLin_piWhitenMat π hσ]
      exact (T.le_opNorm (piWhiten σ v)).trans (mul_le_mul_of_nonneg_right hTC (norm_nonneg _))
  rw [piOpNorm_def, hset, csInf_Ici, Matrix.l2_opNorm_def]
theorem piNorm_mulVec_le {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j)
    (A : Matrix ι κ ℝ) (v : κ → ℝ) : piNorm π (A *ᵥ v) ≤ piOpNorm π σ A * piNorm σ v := by classical
  rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ, ← norm_piWhiten (fun i ↦ (hπ i).le),
    ← norm_piWhiten (fun j ↦ (hσ j).le), ← toEuclideanLin_piWhitenMat π hσ]
  exact ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
    (piWhitenMat π σ A)).le_opNorm (piWhiten σ v)
theorem piOpNorm_le_iff {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j)
    {A : Matrix ι κ ℝ} {C : ℝ} (hC : 0 ≤ C) :
    piOpNorm π σ A ≤ C ↔ ∀ v : κ → ℝ, piNorm π (A *ᵥ v) ≤ C * piNorm σ v :=
  ⟨fun h v ↦ (piNorm_mulVec_le hπ hσ A v).trans (mul_le_mul_of_nonneg_right h (piNorm_nonneg σ v)),
    fun h ↦ by rw [piOpNorm_def]; exact csInf_le ⟨0, fun _ ⟨hc, _⟩ ↦ hc⟩ ⟨hC, h⟩⟩
/-- Attainment of the `π`/`σ`-operator norm on a `σ`-unit vector for nonempty domain. -/
theorem exists_piNorm_mulVec_eq_piOpNorm [Nonempty κ] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    ∃ v : κ → ℝ, piNorm σ v = 1 ∧ piNorm π (A *ᵥ v) = piOpNorm π σ A := by classical
  obtain ⟨x, hx1, -, hBx⟩ :=
    Matrix.exists_unit_eigenvector_conjTranspose_mul_self (piWhitenMat π σ A)
  exact ⟨piUnwhiten σ x, by rw [← norm_piWhiten (fun j ↦ (hσ j).le), piWhiten_piUnwhiten hσ, hx1],
    by rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ, ← norm_piWhiten (fun i ↦ (hπ i).le),
      ← toEuclideanLin_piWhitenMat π hσ, piWhiten_piUnwhiten hσ, hBx]⟩
/-- Maximum-ratio characterization of `piOpNorm`: `‖A‖_π = sSup {‖A v‖_π / ‖v‖_σ | v ≠ 0}`. -/
theorem piOpNorm_eq_sSup [Nonempty κ] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A = sSup {r : ℝ | ∃ v : κ → ℝ, v ≠ 0 ∧ r = piNorm π (A *ᵥ v) / piNorm σ v} := by
  obtain ⟨v₀, hv₀_norm, hv₀_att⟩ := exists_piNorm_mulVec_eq_piOpNorm hπ hσ A
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, piNorm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  have hbdd : ∀ r ∈ {r : ℝ | ∃ v : κ → ℝ, v ≠ 0 ∧ r = piNorm π (A *ᵥ v) / piNorm σ v},
      r ≤ piOpNorm π σ A := by
    rintro _ ⟨v, _, rfl⟩
    exact div_le_of_le_mul₀ (piNorm_nonneg σ v) (piOpNorm_nonneg π σ A) (piNorm_mulVec_le hπ hσ A v)
  refine le_antisymm ?_ (Real.sSup_le hbdd (piOpNorm_nonneg π σ A))
  rw [← hv₀_att]; exact le_csSup ⟨piOpNorm π σ A, hbdd⟩ ⟨v₀, hv₀_ne, by rw [hv₀_norm, div_one]⟩
@[simp, grind =] theorem piOpNorm_zero {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) : piOpNorm π σ (0 : Matrix ι κ ℝ) = 0 := by classical
  rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ, piWhitenMat_zero, norm_zero]
@[simp, grind =] theorem piOpNorm_one [DecidableEq ι] [Nonempty ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) : piOpNorm π π (1 : Matrix ι ι ℝ) = 1 := by
  rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hπ, piWhitenMat_one hπ]; simp
@[simp, grind =] theorem piOpNorm_smul {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) (c : ℝ) (A : Matrix ι κ ℝ) :
    piOpNorm π σ (c • A) = |c| * piOpNorm π σ A := by classical
  rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ, piWhitenMat_smul, norm_smul, Real.norm_eq_abs,
    ← piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ]
theorem piOpNorm_mul_le {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j)
    {μ : τ → ℝ} (hμ : ∀ t, 0 < μ t) (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) :
    piOpNorm π μ (A * B) ≤ piOpNorm π σ A * piOpNorm σ μ B := by classical
  rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hμ, piWhitenMat_mul π hσ μ,
    piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ, piOpNorm_eq_l2_opNorm_piWhitenMat hσ hμ]
  exact Matrix.l2_opNorm_mul _ _
/-- Submatrix restriction does not increase `piOpNorm` when the index embeddings are injective. -/
theorem piOpNorm_submatrix_le {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ)
    {f : ι' → ι} (hf : Function.Injective f) {g : κ' → κ} (hg : Function.Injective g) :
    piOpNorm (π ∘ f) (σ ∘ g) (A.submatrix f g) ≤ piOpNorm π σ A := by classical
  refine (piOpNorm_le_iff (fun i ↦ hπ (f i)) (fun j ↦ hσ (g j))
    (piOpNorm_nonneg π σ A)).mpr fun v ↦ ?_
  let w : κ → ℝ := Function.extend g v 0
  have hsum_eq (ϕ : κ → ℝ) (h0 : ∀ j ∉ Finset.univ.image g, ϕ j = 0) :
      ∑ j : κ, ϕ j = ∑ l : κ', ϕ (g l) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) (fun j _ hj ↦ h0 j hj),
      Finset.sum_image (fun a _ b _ h ↦ hg h)]
  have hw0 {j : κ} (hj : j ∉ Finset.univ.image g) : w j = 0 :=
    Function.extend_apply' v (0 : κ → ℝ) j (by simpa using hj)
  have hw_app (l : κ') : w (g l) = v l := hg.extend_apply v 0 l
  have hw_norm : piNorm σ w = piNorm (σ ∘ g) v := by
    rw [piNorm_def, piNorm_def]; congr 1; simp only [piInner_def, Function.comp_apply]
    rw [hsum_eq _ fun j hj ↦ by simp [hw0 hj]]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hw_app]
  have hAw (i : ι') : (A.submatrix f g *ᵥ v) i = (A *ᵥ w) (f i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [hsum_eq _ fun j hj ↦ by simp [hw0 hj]]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hw_app]
  have hsub : piNorm (π ∘ f) (A.submatrix f g *ᵥ v) ≤ piNorm π (A *ᵥ w) := by
    rw [piNorm_def, piNorm_def]; apply Real.sqrt_le_sqrt
    simp only [piInner_def, Function.comp_apply, hAw]
    exact (Finset.sum_image (f := fun j ↦ (A *ᵥ w) j * (A *ᵥ w) j / π j)
      (fun a _ b _ h ↦ hf h)).symm.trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ div_nonneg (mul_self_nonneg _) (hπ j).le)
  exact hsub.trans ((piNorm_mulVec_le hπ hσ A w).trans_eq (congrArg _ hw_norm))
@[simp, grind =] theorem piOpNorm_piAdjoint {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm σ π (piAdjoint π σ A) = piOpNorm π σ A := by classical
  rw [piOpNorm_eq_l2_opNorm_piWhitenMat hσ hπ, piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ,
    ← piWhitenMat_transpose hπ hσ]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose (piWhitenMat π σ A)
theorem piOpNorm_piAdjoint_mul_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm σ σ (piAdjoint π σ A * A) = piOpNorm π σ A ^ 2 := by classical
  rw [piOpNorm_eq_l2_opNorm_piWhitenMat hσ hσ, piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ,
    piWhitenMat_mul σ hπ σ, ← piWhitenMat_transpose hπ hσ]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
    Matrix.l2_opNorm_conjTranspose_mul_self (piWhitenMat π σ A)
theorem piOpNorm_mul_piAdjoint_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π π (A * piAdjoint π σ A) = piOpNorm π σ A ^ 2 := by
  have h := piOpNorm_piAdjoint_mul_self hσ hπ (piAdjoint π σ A)
  rwa [piAdjoint_piAdjoint (fun i ↦ (hπ i).ne') (fun j ↦ (hσ j).ne'),
    piOpNorm_piAdjoint hπ hσ] at h
private lemma perronRoot_zero_eq : (0 : Matrix ι ι ℝ).perronRoot = 0 :=
  le_antisymm ((0 : Matrix ι ι ℝ).perronRoot_le_gershgorinSpectralBound.trans_eq
    Matrix.gershgorinSpectralBound_zero) (Matrix.perronRoot_nonneg _)
private lemma perronRoot_le_l2_opNorm [DecidableEq ι] (B : Matrix ι ι ℝ) : B.perronRoot ≤ ‖B‖ := by
  by_cases hE : IsEmpty ι
  · rw [Subsingleton.elim B 0, perronRoot_zero_eq, norm_zero]
  have : Nonempty ι := not_isEmpty_iff.mp hE; rw [Matrix.perronRoot_def]
  have hspec : spectralRadius ℂ (B.map Complex.ofReal) ≤ ENNReal.ofReal ‖B‖ := by
    rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨v, hv, hBv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).re)
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).im)
    have hsq (z : ι → ℂ) : ‖WithLp.toLp 2 (fun i ↦ (z i).re)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun i ↦ (z i).im)‖ ^ 2 = ∑ i : ι, ‖z i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm,
          Complex.normSq_apply, sq, sq]
    have hBu : B.toEuclideanLin u = WithLp.toLp 2 (fun i ↦ ((B.map Complex.ofReal *ᵥ v) i).re) :=
      WithLp.ofLp_injective 2
        (funext fun i ↦ by simp [u, Matrix.mulVec, dotProduct, Complex.re_sum])
    have hBy : B.toEuclideanLin y = WithLp.toLp 2 (fun i ↦ ((B.map Complex.ofReal *ᵥ v) i).im) :=
      WithLp.ofLp_injective 2
        (funext fun i ↦ by simp [y, Matrix.mulVec, dotProduct, Complex.im_sum])
    have huy_pos : 0 < ‖u‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [hsq]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖v i‖)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    have hle_op (z : EuclideanSpace ℝ ι) : ‖B.toEuclideanLin z‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [Matrix.l2_opNorm_def] using
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B).le_opNorm z) 2
    have hnorm_sum : ‖B.toEuclideanLin u‖ ^ 2 + ‖B.toEuclideanLin y‖ ^ 2 =
        ‖μ‖ ^ 2 * (‖u‖ ^ 2 + ‖y‖ ^ 2) := by
      rw [hBu, hBy, hsq, hsq, hBv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_pow]
    exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg μ) (norm_nonneg B)).mp (le_of_mul_le_mul_right
        (hnorm_sum ▸ (add_le_add (hle_op u) (hle_op y)).trans_eq (by ring)) huy_pos)))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hspec).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg B))
private lemma isHermitian_perronRoot_eq_l2_opNorm [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) : B.perronRoot = ‖B‖ := by
  refine le_antisymm (perronRoot_le_l2_opNorm B) ?_
  by_cases hE : IsEmpty ι
  · rw [Subsingleton.elim B 0, norm_zero]; exact Matrix.perronRoot_nonneg _
  have : Nonempty ι := not_isEmpty_iff.mp hE; rw [hB.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (Matrix.perronRoot_nonneg B)).mpr fun i ↦ ?_
  obtain ⟨v, hv0, hv⟩ :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp (hB.eigenvalues_mem_spectrum_real i)
  have hmem : (hB.eigenvalues i : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨Complex.ofReal ∘ v,
      fun h0 ↦ hv0 (funext fun j ↦ Complex.ofReal_eq_zero.mp (congrFun h0 j)),
      funext fun j ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hv j)⟩
  have hle : ENNReal.ofReal ‖(hB.eigenvalues i : ℂ)‖ ≤ ENNReal.ofReal B.perronRoot := by
    rw [Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, spectralRadius_eq_of_unital,
      ofReal_norm]
    exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ ‖z‖ₑ) (hB.eigenvalues i : ℂ) hmem
  simpa [Complex.norm_real] using (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg B)).mp hle
/-- For every square real matrix `A`, `ρ(A) ≤ ‖A‖_π`. -/
theorem perronRoot_le_piOpNorm {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    A.perronRoot ≤ piOpNorm π π A := by classical
  rw [← piWhitenMat_perronRoot hπ, piOpNorm_eq_l2_opNorm_piWhitenMat hπ hπ]
  exact perronRoot_le_l2_opNorm (piWhitenMat π π A)
/-- For a `π`-self-adjoint matrix `A`, `‖A‖_π = ρ(A)`. -/
theorem piOpNorm_eq_perronRoot_of_isPiSelfAdjoint {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A) : piOpNorm π π A = A.perronRoot := by classical
  rw [← piWhitenMat_perronRoot hπ, piOpNorm_eq_l2_opNorm_piWhitenMat hπ hπ]
  exact (isHermitian_perronRoot_eq_l2_opNorm
    ((isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hA)).symm
/-- For `π`-PSD `A` on nonempty `ι`, `‖A‖_π = λ₁(A)` (the largest eigenvalue). -/
theorem piOpNorm_eq_piEigenvalues₀_zero_of_isPiPosSemidef [DecidableEq ι] [Nonempty ι]
    {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ} (hA : IsPiPosSemidef π A) :
    piOpNorm π π A = piEigenvalues₀ π A hπ hA.isPiSelfAdjoint ⟨0, Fintype.card_pos⟩ := by
  rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hπ, piEigenvalues₀_def]
  exact ((isPiPosSemidef_iff_posSemidef_piWhitenMat hπ A).mp hA).l2_opNorm_eq_eigenvalues₀_zero
/-- `‖A‖_π ^ 2 = ρ(A^* A)` for any `A : Matrix ι κ ℝ`. -/
theorem piOpNorm_sq_eq_perronRoot_piAdjoint_mul_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A ^ 2 = (piAdjoint π σ A * A).perronRoot := by
  rw [← piOpNorm_piAdjoint_mul_self hπ hσ A, piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hσ
    (isPiSelfAdjoint_piAdjoint_mul_self π (fun j ↦ (hσ j).ne') (fun i ↦ (hπ i).ne') A)]
/-- `‖A‖_π = √ρ(A^* A)` for any `A : Matrix ι κ ℝ`. -/
theorem piOpNorm_eq_sqrt_perronRoot_piAdjoint_mul_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A = Real.sqrt (piAdjoint π σ A * A).perronRoot := by
  rw [← piOpNorm_sq_eq_perronRoot_piAdjoint_mul_self hπ hσ A, Real.sqrt_sq (piOpNorm_nonneg π σ A)]
/-- `‖A‖_π ^ 2 = ρ(A A^*)` for any `A : Matrix ι κ ℝ`. -/
theorem piOpNorm_sq_eq_perronRoot_mul_piAdjoint_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A ^ 2 = (A * piAdjoint π σ A).perronRoot := by
  rw [← piOpNorm_mul_piAdjoint_self hπ hσ A, piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπ
    (isPiSelfAdjoint_mul_piAdjoint_self (fun i ↦ (hπ i).ne') (fun j ↦ (hσ j).ne') A)]
/-- `‖A‖_π = √ρ(A A^*)` for any `A : Matrix ι κ ℝ`. -/
theorem piOpNorm_eq_sqrt_perronRoot_mul_piAdjoint_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A = Real.sqrt (A * piAdjoint π σ A).perronRoot := by
  rw [← piOpNorm_sq_eq_perronRoot_mul_piAdjoint_self hπ hσ A, Real.sqrt_sq (piOpNorm_nonneg π σ A)]
/-- Operator-norm bound from a two-sided scalar Loewner sandwich `-c • I ⪯_π A ⪯_π c • I`. -/
theorem piOpNorm_le_of_smul_one_piLoewnerLe [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hlo : piLoewnerLe π (-(c • (1 : Matrix ι ι ℝ))) A)
    (hhi : piLoewnerLe π A (c • (1 : Matrix ι ι ℝ))) : piOpNorm π π A ≤ c := by
  obtain ⟨hsa, hspec_lo⟩ := (smul_one_piLoewnerLe_iff hπ (-c)).mp (by simpa [neg_smul] using hlo)
  have hspec_hi := ((piLoewnerLe_smul_one_iff hπ c).mp hhi).2
  rw [piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπ hsa]
  by_cases hE : IsEmpty ι
  · rw [Subsingleton.elim A 0, perronRoot_zero_eq]; exact hc
  have : Nonempty ι := not_isEmpty_iff.mp hE
  have hH := (isPiSelfAdjoint_iff_isHermitian_piWhitenMat hπ A).mp hsa
  rw [← piWhitenMat_perronRoot hπ, isHermitian_perronRoot_eq_l2_opNorm hH,
    hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i ↦ ?_; rw [Real.norm_eq_abs, abs_le]
  have hmem : hH.eigenvalues i ∈ spectrum ℝ A := by
    rw [← piEigenvalues_def π A hπ hsa]; exact piEigenvalues_mem_spectrum_real hπ hsa i
  exact ⟨hspec_lo _ hmem, hspec_hi _ hmem⟩
/-- Minimum eigenvalue modulus `σ(A) = (ρ(A⁻¹))⁻¹` of a real square matrix `A`. -/
def minAbsEig [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ := (A⁻¹.perronRoot)⁻¹
theorem minAbsEig_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    minAbsEig A = (A⁻¹.perronRoot)⁻¹ := by rfl
theorem minAbsEig_nonneg [DecidableEq ι] (A : Matrix ι ι ℝ) : 0 ≤ minAbsEig A :=
  inv_nonneg.mpr (Matrix.perronRoot_nonneg _)
theorem minAbsEig_eq_zero_of_not_isUnit [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ¬ IsUnit A) :
    minAbsEig A = 0 := by
  have hdet : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
  rw [minAbsEig_def, Matrix.nonsing_inv_apply_not_isUnit A hdet, perronRoot_zero_eq, inv_zero]
private lemma isUnit_map_ofReal [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    IsUnit (A.map Complex.ofReal) := by
  rw [Matrix.isUnit_iff_isUnit_det, show (A.map Complex.ofReal).det = Complex.ofRealHom A.det from
    (RingHom.map_det Complex.ofRealHom A).symm]
  exact (Complex.ofReal_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero).isUnit
theorem minAbsEig_pos_of_isUnit [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) : 0 < minAbsEig A := by
  have hinv : (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
    refine Matrix.inv_eq_right_inv ?_
    change Complex.ofRealHom.mapMatrix A * Complex.ofRealHom.mapMatrix A⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), map_one]
  have hpos := (Matrix.invGershgorinBound_le_inv_toReal_spectralRadius_inv (isUnit_map_ofReal hA)).1
  rw [hinv, ← Matrix.perronRoot_def] at hpos; exact inv_pos.mpr hpos
theorem minAbsEig_le_norm_of_mem_spectrum [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) : minAbsEig A ≤ ‖μ‖ := by
  by_cases hA : IsUnit A
  · have hμ0 : μ ≠ 0 := fun h0 ↦ (spectrum.zero_notMem ℂ (isUnit_map_ofReal hA)) (h0 ▸ hμ)
    have hmap {X Y : Matrix ι ι ℝ} (h : X * Y = 1) :
        X.map Complex.ofReal * Y.map Complex.ofReal = 1 := by
      change Complex.ofRealHom.mapMatrix X * Complex.ofRealHom.mapMatrix Y = 1
      rw [← map_mul, h, map_one]
    let u : (Matrix ι ι ℂ)ˣ := ⟨A.map Complex.ofReal, A⁻¹.map Complex.ofReal,
      hmap (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)),
      hmap (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA))⟩
    have hle : ENNReal.ofReal ‖μ‖⁻¹ ≤ ENNReal.ofReal A⁻¹.perronRoot := by
      rw [Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, spectralRadius_eq_of_unital,
        ← norm_inv, ofReal_norm]
      exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ ‖z‖ₑ) μ⁻¹
        ((spectrum.inv₀_mem_inv_iff (a := u) (r := μ)).mpr hμ)
    rw [minAbsEig_def]; exact inv_le_of_inv_le₀ (norm_pos_iff.mpr hμ0)
      ((ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg _)).mp hle)
  · rw [minAbsEig_eq_zero_of_not_isUnit hA]; exact norm_nonneg μ
/-- Gershgorin lower bound on the minimum eigenvalue modulus. -/
theorem invGershgorinBound_le_minAbsEig [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    A.invGershgorinBound ≤ minAbsEig A := by
  by_cases hA : IsUnit A
  · exact Matrix.invGershgorinBound_le_inv_perronRoot_inv (inv_pos.mp (minAbsEig_pos_of_isUnit hA))
  · rw [Matrix.invGershgorinBound_eq_zero_of_not_isUnit hA]; exact minAbsEig_nonneg A
/-- For a `π`-self-adjoint matrix `A`, `‖A⁻¹‖_π = σ(A)⁻¹` (both equal `0` via totalized `⁻¹`
when `A` is singular or `ι` is empty). -/
theorem piOpNorm_inv_eq_inv_minAbsEig [DecidableEq ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A) :
    piOpNorm π π A⁻¹ = (minAbsEig A)⁻¹ := by
  rw [piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπ (hA.inv fun i ↦ (hπ i).ne'), minAbsEig_def,
    inv_inv]
theorem minAbsEig_eq_piEigenvalues₀_last_of_isPiPosDef [DecidableEq ι] [Nonempty ι]
    {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {A : Matrix ι ι ℝ} (hA : IsPiPosDef π A) :
    minAbsEig A = piEigenvalues₀ π A hπ hA.isPiSelfAdjoint ⟨Fintype.card ι - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hB : (piWhitenMat π π A).PosDef := (isPiPosDef_iff_posDef_piWhitenMat hπ A).mp hA
  have hnorm_inv : piOpNorm π π A⁻¹ = (hB.isHermitian.minEigenvalue)⁻¹ := by
    rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hπ, piWhitenMat_inv hπ]
    exact hB.l2_opNorm_inv_eq_inv_minEigenvalue
  rw [piOpNorm_inv_eq_inv_minAbsEig hπ hA.isPiSelfAdjoint] at hnorm_inv
  rw [inv_inj.mp hnorm_inv, hB.isHermitian.minEigenvalue_eq_eigenvalues₀_last, piEigenvalues₀_def]
/-- **Spectral-Frobenius bound (`lem:spectral-frobenius`)**: `‖A‖_π^2 ≤ tr(A^* A)`. -/
theorem piOpNorm_sq_le_trace_piAdjoint_mul_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A ^ 2 ≤ (piAdjoint π σ A * A).trace := by classical
  by_cases hE : IsEmpty κ
  · rw [Subsingleton.elim A 0, piOpNorm_zero hπ hσ, zero_pow two_ne_zero, Matrix.mul_zero,
      Matrix.trace_zero]
  have : Nonempty κ := not_isEmpty_iff.mp hE; let B := piWhitenMat π σ A
  have hnorm : piOpNorm π σ A ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hσ]
    exact Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self B
  have htr : (Bᴴ * B).trace = (piAdjoint π σ A * A).trace := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, piWhitenMat_transpose hπ hσ,
      ← piWhitenMat_mul σ hπ σ, piWhitenMat_trace hσ]
  rw [hnorm, ← htr]; exact (Matrix.posSemidef_conjTranspose_mul_self B).eigenvalues₀_zero_le_trace
/-- **Spectral-Frobenius bound (`lem:spectral-frobenius`)**: `‖A‖_π ≤ √(tr(A^* A))`. -/
theorem piOpNorm_le_sqrt_trace_piAdjoint_mul_self {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    piOpNorm π σ A ≤ Real.sqrt (piAdjoint π σ A * A).trace := by
  rw [← Real.sqrt_sq (piOpNorm_nonneg π σ A)]
  exact Real.sqrt_le_sqrt (piOpNorm_sq_le_trace_piAdjoint_mul_self hπ hσ A)
end OperatorNormSpectralFrobenius

/-! ### 2. Non-Vacuity, Separation, and Sharpness Witnesses on `Fin 2` -/

section Witnesses
private lemma fin_two_isPiSelfAdjoint_of_offDiag {π : Fin 2 → ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : A 0 1 * π 1 = π 0 * A 1 0) : IsPiSelfAdjoint π A :=
  (isPiSelfAdjoint_def π A).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp_all [mul_comm]
/-- Non-vacuity witness on `Fin 2`. -/
theorem weightedSpace_pos_witness_fin_two :
    let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![2, 3]]
    Nontrivial (Fin 2) ∧ (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ piNorm π π = 1 ∧
      IsPiSelfAdjoint π A ∧ ¬ A.IsSymm ∧ IsPiPosDef π A ∧
      piOpNorm π π A < Real.sqrt (piAdjoint π π A * A).trace := by
  dsimp only
  let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![2, 3]]
  have hπ : ∀ i, 0 < π i := fun i ↦ by fin_cases i <;> norm_num [π]
  have hsum : ∑ i, π i = 1 := by simp [π, Fin.sum_univ_two]; norm_num
  have hsa : IsPiSelfAdjoint π A := fin_two_isPiSelfAdjoint_of_offDiag (by norm_num [A, π])
  have hpd : IsPiPosDef π A := (isPiPosDef_def π A).mpr ⟨hsa, fun a ha ↦ by
    simp only [piInner_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, π, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show a 0 * (2 * a 0 + 1 * a 1) / (1 / 3) + a 1 * (2 * a 0 + 3 * a 1) / (2 / 3) =
        3 * (a 0 + a 1) ^ 2 + 3 * a 0 ^ 2 + (3 / 2 : ℝ) * a 1 ^ 2 by ring]
    have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra h; push Not at h
      exact ha (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1 <;> [have := mul_self_pos.mpr h0; have := mul_self_pos.mpr h1] <;>
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 0 + a 1)]⟩
  have htr : (piAdjoint π π A * A).trace = 17 := by
    rw [(isPiSelfAdjoint_iff_piAdjoint (fun i ↦ (hπ i).ne') A).mp hsa]
    simp [Matrix.trace, Fin.sum_univ_two, A]; norm_num
  have hop : piOpNorm π π A ≤ 4 := (piOpNorm_le_iff hπ hπ (by norm_num)).mpr fun v ↦ by
    refine (sq_le_sq₀ (piNorm_nonneg π _) (mul_nonneg (by norm_num) (piNorm_nonneg π _))).mp ?_
    rw [piNorm_sq (fun i ↦ (hπ i).le), mul_pow, piNorm_sq (fun i ↦ (hπ i).le)]
    simp only [piInner_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, π,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [sq_nonneg (v 0 - v 1 / 2)]
  refine ⟨inferInstance, hπ, hsum, piNorm_weight_of_sum_eq_one hπ hsum, hsa,
    fun h ↦ by have h01 := congrFun (congrFun h 0) 1; norm_num [A] at h01, hpd, ?_⟩
  rw [htr]; rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]] at hop
  exact hop.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
/-- Separation and sharpness witness on `Fin 2`. -/
theorem weightedSpace_separation_witness_fin_two :
    let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![2, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-3, 1]
    (IsPiSelfAdjoint π A ∧ ¬ A.IsSymm ∧ piOpNorm π π A = Real.sqrt 2 ∧ piOpNorm π π A ≠ ‖A‖) ∧
      (IsPiPosSemidef π D ∧ IsPiPosDef π (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        piLoewnerLe π D 1 ∧ ¬ piLoewnerLe π (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ D⁻¹) ∧
      (IsPiSelfAdjoint π E ∧ piOpNorm π π E = 3 ∧
        (∀ i : Fin 2, piEigenvalues π E (fun i ↦ by fin_cases i <;> norm_num [π])
          (IsPiSelfAdjoint.diagonal π _) i ≤ 1)) := by
  dsimp only
  let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![2, 0]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-3, 1]
  have hπ : ∀ i, 0 < π i := fun i ↦ by fin_cases i <;> norm_num [π]
  have hsaA : IsPiSelfAdjoint π A := fin_two_isPiSelfAdjoint_of_offDiag (by norm_num [A, π])
  have hAA : piAdjoint π π A * A = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [(isPiSelfAdjoint_iff_piAdjoint (fun i ↦ (hπ i).ne') A).mp hsaA]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hopA : piOpNorm π π A = Real.sqrt 2 := by
    rw [piOpNorm_eq_sqrt_perronRoot_piAdjoint_mul_self hπ hπ A, hAA,
      ← piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hπ ((IsPiSelfAdjoint.one π).smul 2),
      piOpNorm_smul hπ hπ, piOpNorm_one hπ, abs_of_nonneg (by norm_num), mul_one]
  have hne_normA : piOpNorm π π A ≠ ‖A‖ := fun heq ↦ by
    have hvec := A.l2_opNorm_mulVec (EuclideanSpace.single (0 : Fin 2) 1)
    have hl : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
        (A *ᵥ (EuclideanSpace.single (0 : Fin 2) 1))‖ = 2 := by
      rw [EuclideanSpace.norm_eq]; simp [A, Fin.sum_univ_two, EuclideanSpace.single]
    have hr : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp [PiLp.norm_single]
    rw [hl, hr, mul_one, ← heq, hopA] at hvec
    have hsq := pow_le_pow_left₀ (by norm_num) hvec 2
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hD_psd : IsPiPosSemidef π D := by
    rw [isPiPosSemidef_iff_posSemidef_piWhitenMat hπ, piWhitenMat_diagonal hπ]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD_le : piLoewnerLe π D 1 := by
    rw [piLoewnerLe_iff_piWhitenMat_le hπ, piWhitenMat_one hπ, piWhitenMat_diagonal hπ,
      Matrix.le_iff, show (1 : Matrix (Fin 2) (Fin 2) ℝ) - D = Matrix.diagonal ![1, 0] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D]]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD_inv_not : ¬ piLoewnerLe π (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ D⁻¹ := fun hle ↦ by
    have hDinv : D⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit D (by simp [D, Matrix.det_diagonal])
    rw [inv_one, hDinv, piLoewnerLe_def, zero_sub] at hle
    have hquad := hle.piInner_nonneg (Pi.single 0 1)
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, piInner_neg_right, piInner_single_left,
      Pi.single_eq_same, neg_nonneg] at hquad
    linarith [div_pos (one_pos (α := ℝ)) (hπ 0)]
  have hsaE : IsPiSelfAdjoint π E := IsPiSelfAdjoint.diagonal π _
  have hopE : piOpNorm π π E = 3 := by
    rw [piOpNorm_eq_l2_opNorm_piWhitenMat hπ hπ, piWhitenMat_diagonal hπ, Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm (![(-3 : ℝ), 1]) 0)
  have hleE : ∀ i : Fin 2, piEigenvalues π E hπ hsaE i ≤ 1 := fun i ↦ by
    have hmem := piEigenvalues_mem_spectrum_real hπ hsaE i
    rw [← piWhitenMat_spectrum_real hπ, piWhitenMat_diagonal hπ] at hmem
    have hroots := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hmem
    have hchar : E.charpoly =
        (Polynomial.X - Polynomial.C (-3)) * (Polynomial.X - Polynomial.C 1) := by
      rw [show E = Matrix.diagonal ![-3, 1] from rfl, Matrix.charpoly_diagonal, Fin.prod_univ_two]
      rfl
    rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at hroots
    rcases hroots with h | h <;> linarith
  exact ⟨⟨hsaA, fun h ↦ by have h01 := congrFun (congrFun h 0) 1; norm_num [A] at h01,
      hopA, hne_normA⟩, ⟨hD_psd, IsPiPosDef.one hπ, hD_le, hD_inv_not⟩, ⟨hsaE, hopE, hleE⟩⟩
end Witnesses

end Papers.arxiv_2312_05470
