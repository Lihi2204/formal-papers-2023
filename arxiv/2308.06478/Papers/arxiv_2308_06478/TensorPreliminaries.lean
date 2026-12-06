module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang,
"Tail bounds for Multivariate Random Tensor Means", arXiv:2308.06478 (v1),
https://arxiv.org/abs/2308.06478. Original paper copyright (c) 2023 Shih-Yu Chang,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated, verified, and formalized in Lean 4 (with statement repairs documented in
README.md#formalization-notes); no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
public import TauCeti.Analysis.Matrix.Rpow

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Tensor Preliminaries, Extremal Eigenvalues, Unitarily Invariant Norms, and Loewner Tail Bounds

Section 2 of Shih-Yu Chang, *Tail bounds for Multivariate Random Tensor Means*
(`arXiv:2308.06478v1`), plus the extremal Hermitian eigenvalue calculus and Loewner Markov tail
inequality used in Sections 5–7.

## Main declarations

- `TensorIdx`, `nonempty_tensorIdx`, `EvenOrderTensor`, `einsteinProd`, `card_tensorIdx`,
  `exists_orthonormal_rankOne_einstein_sum`.
- `eigMax`, `eigMin`, `eigMax_le_iff`, `le_eigMin_iff`, `eigMax_inv`, `eigMin_inv`,
  `eigMax_rpow_of_nonneg`, `eigMin_rpow_of_nonneg`,
  `eigMin_rpow_sub_one_smul_le_rpow`, `continuousOn_eigMax_isHermitian`,
  `rpow_le_eigMax_rpow_sub_one_smul`, `continuousOn_eigMin_isHermitian`,
  `eigMax_rpow_sub_one_smul_le_rpow_of_le_one`, `measurable_eigMax`,
  `rpow_le_eigMin_rpow_sub_one_smul_of_le_one`, `measurable_eigMin`.
- `matrixAbs`, `uiNorm`, `uiNorm_eq_uiNorm_matrixAbs`, `TendstoInRTT`, `tendstoInRTT_iff`,
  `singularValues_toEuclideanLin_eq_eigenvalues₀_matrixAbs`, `IsDefiniteUINorm`,
  `uiNorm_eq_gauge_singularValues`, `IsDefiniteUINorm.exists_pos_norm_bounds`,
  `tendstoInRTT_of_ae_tendsto_of_le_bound`.
- `one_lt_re_trace_rpow_mul_rpow_neg_of_not_le`,
  `probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg`,
  `integrable_rpow_of_ae_posDef_le_smul_one`,
  `not_probReal_not_le_le_trace_mul_inv_fin_two`.

## Source correspondence

- Section 2: `TensorIdx`, `nonempty_tensorIdx`,
  `EvenOrderTensor`, `einsteinProd`, `card_tensorIdx`.
- Eq. (1): `eigMax`, `eigMin`,
  `exists_orthonormal_rankOne_einstein_sum`.
- Eq. (2): `matrixAbs`,
  `uiNorm`, `uiNorm_eq_uiNorm_matrixAbs`, `uiNorm_eq_gauge_singularValues`,
  `singularValues_toEuclideanLin_eq_eigenvalues₀_matrixAbs`,
  `uiNorm_eq_gauge_eigenvalues₀_matrixAbs`.
- Definition 1 (Eqs. 3–4): `TendstoInRTT`, `tendstoInRTT_iff`, `tendstoInRTT_const`,
  `tendstoInRTT_of_ae_tendsto_of_le_bound`.
- Theorem 3, Corollary 1: `one_lt_re_trace_rpow_mul_rpow_neg_of_not_le`,
  `probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg`,
  `integrable_rpow_of_ae_posDef_le_smul_one`,
  `not_probReal_not_le_le_trace_mul_inv_fin_two`.

## Formalization Notes

In Sections 5–7 of `arXiv:2308.06478v1`, the tail bounds
write $\mathrm{Tr}(\mathbb{E}[\mathcal{V}^r] \star_N \mathcal{C}^{-1})$ for $r \ge 1$. When $r > 1$,
homogeneity of $r$-th powers requires $\mathcal{C}^{-r}$:
`not_probReal_not_le_le_trace_mul_inv_fin_two` gives positive definite $2 \times 2$ scalar
matrices at $r = 2$ ($\mathcal{V} = \frac{1}{4} I_2$, $\mathcal{C} = \frac{1}{5} I_2$) with
$\mathrm{Pr}(\mathcal{V} \npreceq \mathcal{C}) = 1 > \frac{5}{8} =
\mathrm{Tr}(\mathbb{E}[\mathcal{V}^2] \mathcal{C}^{-1})$, while
`probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg` proves the $\mathcal{C}^{-r}$ bound
for all $r \ge 1$. See `Papers/arxiv_2308_06478/README.md` (`## Formalization Notes`).
-/
public section
noncomputable section
open Finset Filter Matrix MeasureTheory Set TauCeti Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder
namespace Papers.arxiv_2308_06478

/-! ### Multi-Index Einstein-Product Tensors -/

section EinsteinTensors
/-- Multi-index $\prod_{j=1}^N \{0, \dots, I_j - 1\}$ for an order-$N$ tensor of mode sizes `I`. -/
@[nolint defsWithUnderscore]
abbrev TensorIdx (N : ℕ) (I : Fin N → ℕ) : Type := ∀ j : Fin N, Fin (I j)
/-- Nonemptiness of `TensorIdx N I` when every mode dimension `I j` is nonzero. -/
theorem nonempty_tensorIdx {N : ℕ} {I : Fin N → ℕ} [∀ j, NeZero (I j)] :
    Nonempty (TensorIdx N I) := ⟨fun _ ↦ 0⟩
/-- Complex even-order tensor represented as a square matrix over `TensorIdx N I`. -/
@[nolint defsWithUnderscore]
abbrev EvenOrderTensor (N : ℕ) (I : Fin N → ℕ) : Type := Matrix (TensorIdx N I) (TensorIdx N I) ℂ
/-- Order-$N$ Einstein product contracting over `TensorIdx N I`. -/
@[nolint defsWithUnderscore]
def einsteinProd {N : ℕ} {I : Fin N → ℕ} {α β : Type*}
    (A : Matrix α (TensorIdx N I) ℂ) (B : Matrix (TensorIdx N I) β ℂ) : Matrix α β ℂ := A * B
lemma einsteinProd_def {N : ℕ} {I : Fin N → ℕ} {α β : Type*}
    (A : Matrix α (TensorIdx N I) ℂ) (B : Matrix (TensorIdx N I) β ℂ) :
    einsteinProd A B = A * B := by rfl
@[simp, grind =] theorem einsteinProd_eq_mul {N : ℕ} {I : Fin N → ℕ} {α β : Type*}
    (A : Matrix α (TensorIdx N I) ℂ) (B : Matrix (TensorIdx N I) β ℂ) :
    einsteinProd A B = A * B := by rfl
theorem einsteinProd_apply {N : ℕ} {I : Fin N → ℕ} {α β : Type*}
    (A : Matrix α (TensorIdx N I) ℂ) (B : Matrix (TensorIdx N I) β ℂ) (i : α) (j : β) :
    einsteinProd A B i j = ∑ k : TensorIdx N I, A i k * B k j := by
  rw [einsteinProd_eq_mul, Matrix.mul_apply]
/-- Total flattened dimension of `TensorIdx N I` as $\prod_j I_j$. -/
theorem card_tensorIdx (N : ℕ) (I : Fin N → ℕ) :
    Fintype.card (TensorIdx N I) = ∏ j : Fin N, I j := by simp [TensorIdx]

/-- **Hermitian tensor eigen-decomposition** via the order-1 Einstein product: every Hermitian
`H : EvenOrderTensor N I` decomposes as $\sum_i \lambda_i (\mathcal{U}_i \star_1 \mathcal{U}_i^H)$
with `lam = hH.eigenvalues₀` antitone and orthonormal slices `U i`. -/
theorem exists_orthonormal_rankOne_einstein_sum {N : ℕ} {I : Fin N → ℕ}
    {H : EvenOrderTensor N I} (hH : H.IsHermitian) :
    ∃ (lam : Fin (Fintype.card (TensorIdx N I)) → ℝ)
      (U : Fin (Fintype.card (TensorIdx N I)) → Matrix (TensorIdx N I) (TensorIdx 1 (fun _ ↦ 1)) ℂ),
      lam = hH.eigenvalues₀ ∧ Antitone lam ∧ (∀ i, (U i)ᴴ * U i = 1) ∧
        (∀ i j, i ≠ j → (U i)ᴴ * U j = 0) ∧
        H = ∑ i, (lam i : ℂ) • einsteinProd (U i) (U i)ᴴ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (TensorIdx N I)))
  let V : EvenOrderTensor N I := hH.eigenvectorUnitary
  have hVV : Vᴴ * V = 1 := by
    simpa [V, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let U : Fin (Fintype.card (TensorIdx N I)) →
      Matrix (TensorIdx N I) (TensorIdx 1 (fun _ ↦ 1)) ℂ := fun i ↦ Matrix.of fun r _ ↦ V r (e i)
  have hgram : ∀ i j p q, ((U i)ᴴ * U j) p q = (Vᴴ * V) (e i) (e j) :=
    fun i j p q ↦ by simp [U, Matrix.mul_apply]
  refine ⟨hH.eigenvalues₀, U, rfl, hH.eigenvalues₀_antitone, ?_, ?_, ?_⟩
  · intro i; ext p q
    rw [hgram, hVV, Matrix.one_apply_eq, Subsingleton.elim p q, Matrix.one_apply_eq]
  · intro i j hij; ext p q
    rw [hgram, hVV, Matrix.one_apply_ne (e.injective.ne hij), Matrix.zero_apply]
  · have hVdiag : V * diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
        Matrix.of fun r k ↦ V r k * (hH.eigenvalues k : ℂ) := by ext r k; simp [Matrix.mul_diagonal]
    have hspec : H = (Matrix.of fun r k ↦ V r k * (hH.eigenvalues k : ℂ)) * Vᴴ := by
      have h0 := hH.spectral_theorem
      rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, hVdiag] at h0
    ext r s; conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      einsteinProd_eq_mul, U, Matrix.of_apply, smul_eq_mul]
    rw [← e.sum_comp (fun k ↦ V r k * (hH.eigenvalues k : ℂ) * star (V s k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_unique, hH.eigenvalues_apply_equivOfCardEq]; ring
end EinsteinTensors

/-! ### Extremal Hermitian Eigenvalues `eigMax` and `eigMin` -/

section ExtremalEigenvalues
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Largest real eigenvalue $\lambda_{\max}(A)$ of a Hermitian matrix `A : Matrix n n 𝕜`
(defaulting to `0` if `n` is empty or `A` is not Hermitian). -/
@[nolint defsWithUnderscore]
def eigMax (A : Matrix n n 𝕜) : ℝ :=
  if hn : 0 < Fintype.card n then
    @dite ℝ A.IsHermitian (Classical.propDecidable _) (fun hA ↦ hA.eigenvalues₀ ⟨0, hn⟩) (fun _ ↦ 0)
  else 0
/-- Smallest real eigenvalue $\lambda_{\min}(A) = -\lambda_{\max}(-A)$ of a Hermitian matrix `A`. -/
@[nolint defsWithUnderscore]
def eigMin (A : Matrix n n 𝕜) : ℝ := -eigMax (-A)
lemma eigMax_def (A : Matrix n n 𝕜) :
    eigMax A = if hn : 0 < Fintype.card n then
      @dite ℝ A.IsHermitian (Classical.propDecidable _)
        (fun hA ↦ hA.eigenvalues₀ ⟨0, hn⟩) (fun _ ↦ 0) else 0 := by rfl
lemma eigMin_def (A : Matrix n n 𝕜) : eigMin A = -eigMax (-A) := by rfl
@[simp, grind =] theorem eigMax_of_isEmpty [IsEmpty n] (A : Matrix n n 𝕜) : eigMax A = 0 := by
  simp [eigMax_def]
@[simp, grind =] theorem eigMin_of_isEmpty [IsEmpty n] (A : Matrix n n 𝕜) : eigMin A = 0 := by
  simp [eigMin_def]
@[simp, grind =] theorem eigMin_neg (A : Matrix n n 𝕜) : eigMin (-A) = -eigMax A := by
  simp [eigMin_def]
@[simp, grind =] theorem eigMax_neg (A : Matrix n n 𝕜) : eigMax (-A) = -eigMin A := by
  simp [eigMin_def]
private lemma eigMax_of_not_isHermitian {A : Matrix n n 𝕜} (hA : ¬ A.IsHermitian) :
    eigMax A = 0 := by classical simp [eigMax_def, hA]
/-- On `[Nonempty n]`, `eigMax A` equals `hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem eigMax_eq_eigenvalues₀ [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    eigMax A = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  classical simp [eigMax_def, Fintype.card_pos, hA]
@[simp, grind =] theorem eigMax_zero : eigMax (0 : Matrix n n 𝕜) = 0 := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact eigMax_of_isEmpty 0
  rw [eigMax_eq_eigenvalues₀ isHermitian_zero]
  simpa only [IsHermitian.eigenvalues, Equiv.symm_apply_apply, Pi.zero_apply] using
    congrFun (isHermitian_zero.eigenvalues_eq_zero_iff.mpr rfl)
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩)
@[simp, grind =] theorem eigMin_zero : eigMin (0 : Matrix n n 𝕜) = 0 := by simp [eigMin_def]
/-- Every eigenvalue of a Hermitian matrix `A` is bounded above by `eigMax A`. -/
theorem le_eigMax_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ eigMax A := by
  let _ : Nonempty n := ⟨i⟩
  rw [eigMax_eq_eigenvalues₀ hA]; exact hA.eigenvalues₀_antitone (Fin.zero_le _)
/-- On `[Nonempty n]`, `eigMax A` is attained by `hA.eigenvalues`. -/
theorem exists_eigenvalues_eq_eigMax [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : ∃ i : n, hA.eigenvalues i = eigMax A :=
  ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩, by
    rw [hA.eigenvalues_apply_equivOfCardEq, eigMax_eq_eigenvalues₀ hA]⟩
private lemma isGreatest_spectrum_eigMax [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : IsGreatest (spectrum ℝ A) (eigMax A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact ⟨exists_eigenvalues_eq_eigMax hA, by rintro _ ⟨i, rfl⟩; exact le_eigMax_eigenvalues hA i⟩
/-- Loewner-order characterization of `eigMax` on `[Nonempty n]`: `eigMax A ≤ t ↔ A ≤ t • 1`. -/
theorem eigMax_le_iff [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (t : ℝ) :
    eigMax A ≤ t ↔ A ≤ t • (1 : Matrix n n 𝕜) := by
  rw [← Algebra.algebraMap_eq_smul_one,
    le_algebraMap_iff_spectrum_le (R := ℝ) (ha := hA.isSelfAdjoint)]
  obtain ⟨hmem, hmax⟩ := isGreatest_spectrum_eigMax hA
  exact ⟨fun ht x hx ↦ (hmax hx).trans ht, fun h ↦ h (eigMax A) hmem⟩
/-- Loewner-order characterization of `eigMin` on `[Nonempty n]`: `t ≤ eigMin A ↔ t • 1 ≤ A`. -/
theorem le_eigMin_iff [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (t : ℝ) :
    t ≤ eigMin A ↔ t • (1 : Matrix n n 𝕜) ≤ A := by
  have hneg : t ≤ eigMin A ↔ eigMax (-A) ≤ -t := by
    rw [eigMin_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hneg, eigMax_le_iff hA.neg (-t), Matrix.le_iff, Matrix.le_iff,
    show (-t) • (1 : Matrix n n 𝕜) - -A = A - t • 1 by
      rw [neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]]
/-- Every Hermitian matrix `A` satisfies `eigMin A • 1 ≤ A` in the Loewner order. -/
theorem eigMin_smul_one_le {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    eigMin A • (1 : Matrix n n 𝕜) ≤ A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  exact (le_eigMin_iff hA (eigMin A)).mp le_rfl
/-- Every Hermitian matrix `A` satisfies `A ≤ eigMax A • 1` in the Loewner order. -/
theorem le_eigMax_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A ≤ eigMax A • (1 : Matrix n n 𝕜) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  exact (eigMax_le_iff hA (eigMax A)).mp le_rfl
private lemma isLeast_spectrum_eigMin [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : IsLeast (spectrum ℝ A) (eigMin A) := by
  have hlow : ∀ x ∈ spectrum ℝ A, eigMin A ≤ x :=
    (algebraMap_le_iff_le_spectrum (R := ℝ) (ha := hA.isSelfAdjoint)).mp
      (by simpa [Algebra.algebraMap_eq_smul_one] using eigMin_smul_one_le hA)
  refine ⟨?_, hlow⟩
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  have hge : hA.eigenvalues i₀ ≤ eigMin A := (le_eigMin_iff hA (hA.eigenvalues i₀)).mpr <| by
    rw [← Algebra.algebraMap_eq_smul_one]
    refine (algebraMap_le_iff_le_spectrum (R := ℝ) (ha := hA.isSelfAdjoint)).mpr ?_
    rw [hA.spectrum_real_eq_range_eigenvalues]; rintro _ ⟨i, rfl⟩
    exact hi₀_min i (Finset.mem_univ i)
  have heq := le_antisymm hge
    (hlow _ (by rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i₀, rfl⟩))
  rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i₀, heq⟩
/-- Every eigenvalue of a Hermitian matrix `A` is bounded below by `eigMin A`. -/
theorem eigMin_le_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    eigMin A ≤ hA.eigenvalues i := by
  let _ : Nonempty n := ⟨i⟩
  exact (isLeast_spectrum_eigMin hA).2
    (by rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩)
/-- On `[Nonempty n]`, `eigMin A` is attained by `hA.eigenvalues`. -/
theorem exists_eigenvalues_eq_eigMin [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : ∃ i : n, hA.eigenvalues i = eigMin A := by
  have hmem := (isLeast_spectrum_eigMin hA).1; rwa [hA.spectrum_real_eq_range_eigenvalues] at hmem
/-- For every Hermitian matrix `A`, `eigMin A ≤ eigMax A`. -/
theorem eigMin_le_eigMax {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    eigMin A ≤ eigMax A := by
  rcases isEmpty_or_nonempty n with hE | ⟨⟨i⟩⟩; · simp
  exact (eigMin_le_eigenvalues hA i).trans (le_eigMax_eigenvalues hA i)
@[simp, grind =] theorem eigMin_one [Nonempty n] : eigMin (1 : Matrix n n 𝕜) = 1 := by
  linarith [(le_eigMin_iff isHermitian_one 1).mpr (by simp : (1 : ℝ) • (1 : Matrix n n 𝕜) ≤ 1),
    (eigMax_le_iff isHermitian_one 1).mpr (by simp : (1 : Matrix n n 𝕜) ≤ (1 : ℝ) • 1),
    eigMin_le_eigMax (isHermitian_one (n := n) (α := 𝕜))]
@[simp, grind =] theorem eigMax_one [Nonempty n] : eigMax (1 : Matrix n n 𝕜) = 1 := by
  linarith [(eigMax_le_iff isHermitian_one 1).mpr (by simp : (1 : Matrix n n 𝕜) ≤ (1 : ℝ) • 1),
    eigMin_le_eigMax (isHermitian_one (n := n) (α := 𝕜)), eigMin_one (n := n) (𝕜 := 𝕜)]
/-- Loewner monotonicity of `eigMax`: `A ≤ B` implies `eigMax A ≤ eigMax B`. -/
theorem eigMax_mono {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hAB : A ≤ B) :
    eigMax A ≤ eigMax B := by
  rcases isEmpty_or_nonempty n with hE | hNE; · simp
  have hB : B.IsHermitian := by simpa using hA.add (Matrix.le_iff.mp hAB).isHermitian
  exact (eigMax_le_iff hA (eigMax B)).mpr (hAB.trans (le_eigMax_smul_one hB))
/-- Loewner monotonicity of `eigMin`: `A ≤ B` implies `eigMin A ≤ eigMin B`. -/
theorem eigMin_mono {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hAB : A ≤ B) :
    eigMin A ≤ eigMin B := by
  rcases isEmpty_or_nonempty n with hE | hNE; · simp
  have hB : B.IsHermitian := by simpa using hA.add (Matrix.le_iff.mp hAB).isHermitian
  exact (le_eigMin_iff hB (eigMin A)).mpr ((eigMin_smul_one_le hA).trans hAB)
/-- Every positive semidefinite matrix has `0 ≤ eigMin A`. -/
theorem eigMin_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) : 0 ≤ eigMin A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · simp
  exact (le_eigMin_iff hA.isHermitian 0).mpr (by simpa using hA.nonneg)
/-- Every positive semidefinite matrix has `0 ≤ eigMax A`. -/
theorem eigMax_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) : 0 ≤ eigMax A :=
  (eigMin_nonneg hA).trans (eigMin_le_eigMax hA.isHermitian)
/-- On `[Nonempty n]`, every positive definite matrix has `0 < eigMin A`. -/
theorem eigMin_pos [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) : 0 < eigMin A := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_eigMin hA.isHermitian; exact hi ▸ hA.eigenvalues_pos i
/-- On `[Nonempty n]`, every positive definite matrix has `0 < eigMax A`. -/
theorem eigMax_pos [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) : 0 < eigMax A :=
  (eigMin_pos hA).trans_le (eigMin_le_eigMax hA.isHermitian)
omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_real_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), IsHermitian, conjTranspose_smul, RCLike.star_def,
    RCLike.conj_ofReal, hA.eq]
/-- Nonnegative real scaling of `eigMax` on Hermitian matrices. -/
theorem eigMax_smul_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) : eigMax (c • A) = c * eigMax A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · simp
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp
  have hcA := isHermitian_real_smul hA c
  refine le_antisymm ((eigMax_le_iff hcA _).mpr
      (by simpa [smul_smul] using smul_le_smul_of_nonneg_left (le_eigMax_smul_one hA) hc)) ?_
  have hle : A ≤ (c⁻¹ * eigMax (c • A)) • (1 : Matrix n n 𝕜) := by
    calc A = c⁻¹ • (c • A) := by rw [inv_smul_smul₀ hc_pos.ne']
      _ ≤ c⁻¹ • (eigMax (c • A) • 1) :=
          smul_le_smul_of_nonneg_left (le_eigMax_smul_one hcA) (inv_nonneg.mpr hc)
      _ = (c⁻¹ * eigMax (c • A)) • 1 := by rw [smul_smul]
  have hmul := mul_le_mul_of_nonneg_left ((eigMax_le_iff hA _).mpr hle) hc
  rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
/-- Nonnegative real scaling of `eigMin` on Hermitian matrices. -/
theorem eigMin_smul_of_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) : eigMin (c • A) = c * eigMin A := by
  rw [eigMin_def, ← smul_neg, eigMax_smul_of_nonneg hA.neg hc, eigMin_def]; ring
private lemma inv_pos_real_smul_one {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix n n 𝕜))⁻¹ = c⁻¹ • (1 : Matrix n n 𝕜) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
/-- On `[Nonempty n]`, `eigMax (A⁻¹) = (eigMin A)⁻¹` for positive definite `A`. -/
theorem eigMax_inv [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    eigMax (A⁻¹) = (eigMin A)⁻¹ := by
  have hm := eigMin_pos hA; have hMi := eigMax_pos hA.inv
  refine le_antisymm ?_ ?_
  · refine (eigMax_le_iff hA.inv.isHermitian (eigMin A)⁻¹).mpr ?_
    rw [← inv_pos_real_smul_one hm]
    exact (Matrix.PosDef.one.smul hm).inv_le_inv (eigMin_smul_one_le hA.isHermitian)
  · have hstep := hA.inv.inv_le_inv (le_eigMax_smul_one hA.inv.isHermitian)
    rw [inv_pos_real_smul_one hMi,
      Matrix.nonsing_inv_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)] at hstep
    exact (inv_le_comm₀ hMi hm).mp ((le_eigMin_iff hA.isHermitian _).mpr hstep)
/-- On `[Nonempty n]`, `eigMin (A⁻¹) = (eigMax A)⁻¹` for positive definite `A`. -/
theorem eigMin_inv [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    eigMin (A⁻¹) = (eigMax A)⁻¹ := by
  have h := eigMax_inv hA.inv
  rw [Matrix.nonsing_inv_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)] at h
  rw [h, inv_inv]
private lemma eigMax_rpow_le_of_nonneg [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef)
    {p : ℝ} (hp : 0 ≤ p) : eigMax (A ^ p) ≤ eigMax A ^ p := by
  have hM := eigMax_pos hA
  have hscaled : (eigMax A)⁻¹ • A ≤ 1 := by
    simpa [smul_smul, inv_mul_cancel₀ hM.ne'] using
      smul_le_smul_of_nonneg_left (le_eigMax_smul_one hA.isHermitian) (inv_nonneg.mpr hM.le)
  have hpow := (hA.smul (inv_pos.mpr hM)).posSemidef.rpow_le_one_of_le_one hscaled hp
  rw [hA.smul_rpow (inv_pos.mpr hM) p, Real.inv_rpow hM.le] at hpow
  have hm := smul_le_smul_of_nonneg_left hpow (Real.rpow_nonneg hM.le p)
  rw [smul_inv_smul₀ (Real.rpow_pos_of_pos hM p).ne'] at hm
  exact (eigMax_le_iff (hA.rpow_posDef p).isHermitian (eigMax A ^ p)).mpr hm
/-- On `[Nonempty n]`, `eigMax (A ^ p) = eigMax A ^ p` for `A.PosDef` and `0 ≤ p`. -/
theorem eigMax_rpow_of_nonneg [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) {p : ℝ}
    (hp : 0 ≤ p) : eigMax (A ^ p) = eigMax A ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [CFC.rpow_zero A hA.posSemidef.nonneg, eigMax_one, Real.rpow_zero]
  refine le_antisymm (eigMax_rpow_le_of_nonneg hA hp) ?_
  have hAp := hA.rpow_posDef p
  have hrev := eigMax_rpow_le_of_nonneg hAp (inv_nonneg.mpr hp)
  rw [CFC.rpow_rpow A p p⁻¹ hA.isStrictlyPositive, mul_inv_cancel₀ hp_pos.ne',
    CFC.rpow_one A hA.posSemidef.nonneg] at hrev
  exact (Real.rpow_le_rpow (eigMax_pos hA).le hrev hp).trans_eq
    (Real.rpow_inv_rpow (eigMax_pos hAp).le hp_pos.ne')
/-- On `[Nonempty n]`, `eigMin (A ^ p) = eigMin A ^ p` for `A.PosDef` and `0 ≤ p`. -/
theorem eigMin_rpow_of_nonneg [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) {p : ℝ}
    (hp : 0 ≤ p) : eigMin (A ^ p) = eigMin A ^ p := by
  have h := eigMax_inv (hA.rpow_posDef p)
  have hinv : (A ^ p)⁻¹ = A⁻¹ ^ p := by
    rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A p hA.isStrictlyPositive, hA.rpow_neg]
  rw [hinv, eigMax_rpow_of_nonneg hA.inv hp, eigMax_inv hA, Real.inv_rpow (eigMin_pos hA).le] at h
  exact inv_injective h.symm
private lemma cfc_smul_eq {A : Matrix n n 𝕜} (hA : A.PosDef) (c : ℝ) :
    c • A = cfc (fun x : ℝ ↦ c * x) A := by
  conv_lhs => enter [2]; rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  rw [← cfc_const_mul c (fun x : ℝ ↦ x) A (A.finite_real_spectrum.continuousOn _)]
private lemma smul_le_rpow_of_spectrum {A : Matrix n n 𝕜} (hA : A.PosDef) {c p : ℝ}
    (h : ∀ x ∈ spectrum ℝ A, c ≤ x ^ (p - 1)) : c • A ≤ A ^ p := by
  rw [cfc_smul_eq hA, CFC.rpow_eq_cfc_real hA.posSemidef.nonneg]
  refine (cfc_le_iff _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint).mpr fun x hx ↦ ?_
  have hx_pos := hA.isStrictlyPositive.spectrum_pos hx
  exact (mul_le_mul_of_nonneg_right (h x hx) hx_pos.le).trans_eq
    (by rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel])
private lemma rpow_le_smul_of_spectrum {A : Matrix n n 𝕜} (hA : A.PosDef) {c p : ℝ}
    (h : ∀ x ∈ spectrum ℝ A, x ^ (p - 1) ≤ c) : A ^ p ≤ c • A := by
  rw [cfc_smul_eq hA, CFC.rpow_eq_cfc_real hA.posSemidef.nonneg]
  refine (cfc_le_iff _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint).mpr fun x hx ↦ ?_
  have hx_pos := hA.isStrictlyPositive.spectrum_pos hx
  have hpow : x ^ p = x ^ (p - 1) * x := by rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
  exact hpow.trans_le (mul_le_mul_of_nonneg_right (h x hx) hx_pos.le)
/-- Lower spectral power sandwich for `1 ≤ p`: `eigMin A ^ (p - 1) • A ≤ A ^ p`. -/
theorem eigMin_rpow_sub_one_smul_le_rpow {A : Matrix n n 𝕜} (hA : A.PosDef) {p : ℝ}
    (hp : 1 ≤ p) : eigMin A ^ (p - 1) • A ≤ A ^ p := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  exact smul_le_rpow_of_spectrum hA fun x hx ↦ Real.rpow_le_rpow (eigMin_pos hA).le
    ((isLeast_spectrum_eigMin hA.isHermitian).2 hx) (sub_nonneg.mpr hp)
/-- Upper spectral power sandwich for `1 ≤ p`: `A ^ p ≤ eigMax A ^ (p - 1) • A`. -/
theorem rpow_le_eigMax_rpow_sub_one_smul {A : Matrix n n 𝕜} (hA : A.PosDef) {p : ℝ}
    (hp : 1 ≤ p) : A ^ p ≤ eigMax A ^ (p - 1) • A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  exact rpow_le_smul_of_spectrum hA fun x hx ↦ Real.rpow_le_rpow
    (hA.isStrictlyPositive.spectrum_pos hx).le ((isGreatest_spectrum_eigMax hA.isHermitian).2 hx)
    (sub_nonneg.mpr hp)
private lemma rpow_p_inv_cancel {A : Matrix n n 𝕜} (hA : A.PosDef) {p : ℝ} (hp0 : 0 < p) :
    (A ^ p) ^ p⁻¹ = A := by
  rw [CFC.rpow_rpow A p p⁻¹ hA.isStrictlyPositive, mul_inv_cancel₀ hp0.ne',
    CFC.rpow_one A hA.posSemidef.nonneg]
private lemma rpow_p_mul_inv_sub_one {c p : ℝ} (hc : 0 < c) (hp0 : 0 < p) :
    (c ^ p) ^ (p⁻¹ - 1) = c ^ (1 - p) := by
  rw [← Real.rpow_mul hc.le, show p * (p⁻¹ - 1) = 1 - p by field_simp [hp0.ne']]
/-- Lower spectral power sandwich for `0 < p ≤ 1`: `eigMax A ^ (p - 1) • A ≤ A ^ p`. -/
theorem eigMax_rpow_sub_one_smul_le_rpow_of_le_one {A : Matrix n n 𝕜} (hA : A.PosDef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : eigMax A ^ (p - 1) • A ≤ A ^ p := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hstep := rpow_le_eigMax_rpow_sub_one_smul (hA.rpow_posDef p) ((one_le_inv₀ hp0).mpr hp1)
  rw [rpow_p_inv_cancel hA hp0, eigMax_rpow_of_nonneg hA hp0.le,
    rpow_p_mul_inv_sub_one (eigMax_pos hA) hp0] at hstep
  have hm := smul_le_smul_of_nonneg_left hstep (Real.rpow_nonneg (eigMax_pos hA).le (p - 1))
  rwa [smul_smul, ← Real.rpow_add (eigMax_pos hA), sub_add_sub_cancel', sub_self,
    Real.rpow_zero, one_smul] at hm
/-- Upper spectral power sandwich for `0 < p ≤ 1`: `A ^ p ≤ eigMin A ^ (p - 1) • A`. -/
theorem rpow_le_eigMin_rpow_sub_one_smul_of_le_one {A : Matrix n n 𝕜} (hA : A.PosDef)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : A ^ p ≤ eigMin A ^ (p - 1) • A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hstep := eigMin_rpow_sub_one_smul_le_rpow (hA.rpow_posDef p) ((one_le_inv₀ hp0).mpr hp1)
  rw [rpow_p_inv_cancel hA hp0, eigMin_rpow_of_nonneg hA hp0.le,
    rpow_p_mul_inv_sub_one (eigMin_pos hA) hp0] at hstep
  have hm := smul_le_smul_of_nonneg_left hstep (Real.rpow_nonneg (eigMin_pos hA).le (p - 1))
  rwa [smul_smul, ← Real.rpow_add (eigMin_pos hA), sub_add_sub_cancel', sub_self,
    Real.rpow_zero, one_smul] at hm
/-- `eigMax` is continuous on `{A | A.IsHermitian}`. -/
theorem continuousOn_eigMax_isHermitian :
    ContinuousOn (eigMax : Matrix n n 𝕜 → ℝ) {A | A.IsHermitian} := by
  rw [continuousOn_iff_continuous_domRestrict]
  rcases isEmpty_or_nonempty n with hE | hNE
  · exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp
  · refine ((continuous_apply ⟨0, Fintype.card_pos⟩).comp
      (continuous_eigenvalues₀ (n := n) (𝕜 := 𝕜))).congr fun A ↦ ?_
    exact (eigMax_eq_eigenvalues₀ A.2).symm
/-- `eigMin` is continuous on `{A | A.IsHermitian}`. -/
theorem continuousOn_eigMin_isHermitian :
    ContinuousOn (eigMin : Matrix n n 𝕜 → ℝ) {A | A.IsHermitian} := by
  have hcomp : ContinuousOn (fun A : Matrix n n 𝕜 ↦ eigMax (-A)) {A | A.IsHermitian} :=
    continuousOn_eigMax_isHermitian.comp continuous_neg.continuousOn fun _ hA ↦ IsHermitian.neg hA
  exact hcomp.neg

section Measurable
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
/-- `eigMax` is Borel measurable on `Matrix n n 𝕜`. -/
@[fun_prop] theorem measurable_eigMax : Measurable (eigMax : Matrix n n 𝕜 → ℝ) := by
  classical
  have hpiece : (eigMax : Matrix n n 𝕜 → ℝ) = {A | A.IsHermitian}.piecewise eigMax 0 := by
    ext A; by_cases hA : A.IsHermitian <;> simp [hA, eigMax_of_not_isHermitian]
  rw [hpiece]
  exact continuousOn_eigMax_isHermitian.measurable_piecewise continuousOn_const
    (isClosed_eq (by fun_prop) continuous_id).measurableSet
/-- `eigMin` is Borel measurable on `Matrix n n 𝕜`. -/
@[fun_prop] theorem measurable_eigMin : Measurable (eigMin : Matrix n n 𝕜 → ℝ) :=
  (measurable_eigMax.comp measurable_neg).neg
end Measurable
end ExtremalEigenvalues

/-! ### Unitarily Invariant Tensor Norms and Random Tensor Topology -/

section UnitarilyInvariantNorms
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Matrix modulus $|A| = \sqrt{A^{\mathrm{H}} A}$ defined via `CFC.sqrt`. -/
@[nolint defsWithUnderscore]
def matrixAbs (A : Matrix n n 𝕜) : Matrix n n 𝕜 := CFC.sqrt (Aᴴ * A)
lemma matrixAbs_def (A : Matrix n n 𝕜) : matrixAbs A = CFC.sqrt (Aᴴ * A) := by rfl
/-- `matrixAbs A` is positive semidefinite for every square matrix `A`. -/
theorem posSemidef_matrixAbs (A : Matrix n n 𝕜) : (matrixAbs A).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
/-- `matrixAbs A` is Hermitian for every square matrix `A`. -/
theorem isHermitian_matrixAbs (A : Matrix n n 𝕜) : (matrixAbs A).IsHermitian :=
  (posSemidef_matrixAbs A).isHermitian
private lemma toEuclideanLin_matrixAbs_eq_operatorAbs (A : Matrix n n 𝕜) :
    toEuclideanLin (matrixAbs A) = (toEuclideanLin A).operatorAbs := by
  refine (isPositive_toEuclideanLin_iff.mpr (posSemidef_matrixAbs A)).eq_operatorAbs ?_
  rw [← toLpLin_mul_same, matrixAbs_def,
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) (posSemidef_conjTranspose_mul_self A).nonneg,
    toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint]
/-- Singular values of `toEuclideanLin A` equal `eigenvalues₀` of `matrixAbs A`. -/
theorem singularValues_toEuclideanLin_eq_eigenvalues₀_matrixAbs (A : Matrix n n 𝕜)
    (i : Fin (Fintype.card n)) :
    (toEuclideanLin A).singularValues i = (posSemidef_matrixAbs A).isHermitian.eigenvalues₀ i := by
  have hT := toEuclideanLin_matrixAbs_eq_operatorAbs A
  have hpos : (toEuclideanLin (matrixAbs A)).IsPositive :=
    hT.symm ▸ (toEuclideanLin A).isPositive_operatorAbs
  have hsymm := hpos.isSymmetric
  have hd := finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)
  let b := hsymm.eigenvectorBasis hd
  let μ : Fin (Fintype.card n) → ℝ := fun k ↦ hsymm.eigenvalues hd k ^ 2
  have hμ0 : ∀ k, 0 ≤ hsymm.eigenvalues hd k := fun k ↦ hpos.nonneg_eigenvalues hd k
  have hμ_anti : Antitone μ :=
    fun j k hjk ↦ pow_le_pow_left₀ (hμ0 k) (hsymm.eigenvalues_antitone hd hjk) 2
  have hb : ∀ k, ((toEuclideanLin (matrixAbs A)).adjoint ∘ₗ toEuclideanLin (matrixAbs A)) (b k) =
      (μ k : 𝕜) • b k := fun k ↦ by
    rw [hpos.adjoint_eq, LinearMap.comp_apply, hsymm.apply_eigenvectorBasis, map_smul,
      hsymm.apply_eigenvectorBasis, smul_smul, ← RCLike.ofReal_mul, ← sq]
  have hsq := (toEuclideanLin (matrixAbs A)).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    b hμ_anti hb i
  rw [← (toEuclideanLin A).singularValues_operatorAbs, ← hT,
    (sq_eq_sq₀ ((toEuclideanLin (matrixAbs A)).singularValues_nonneg i) (hμ0 i)).mp hsq]; rfl
end UnitarilyInvariantNorms
section DefiniteUINormClass
variable {n : Type*} [Fintype n]
/-- Definiteness property turning `ρ` into a norm (`ρ T = 0 → T = 0`). -/
class IsDefiniteUINorm
    (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n)) : Prop where
  /-- A definite unitarily invariant seminorm vanishes only at the zero operator. -/
  eq_zero_of_map_eq_zero : ∀ T, ρ T = 0 → T = 0
/-- The Euclidean operator norm is a definite unitarily invariant norm. -/
instance instIsDefiniteUINormOpNorm :
    IsDefiniteUINorm (UnitarilyInvariantSeminorm.opNorm ℂ
      (EuclideanSpace ℂ n) (EuclideanSpace ℂ n)) where
  eq_zero_of_map_eq_zero T hT := LinearMap.toContinuousLinearMap.injective
    (by rwa [UnitarilyInvariantSeminorm.opNorm_apply, norm_eq_zero] at hT)
/-- The Frobenius (Hilbert–Schmidt) norm is a definite unitarily invariant norm. -/
instance instIsDefiniteUINormFrobenius :
    IsDefiniteUINorm (UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ n) (EuclideanSpace ℂ n)) where
  eq_zero_of_map_eq_zero T hT := by
    classical
    have hsq : UnitarilyInvariantSeminorm.frobenius ℂ
        (EuclideanSpace ℂ n) (EuclideanSpace ℂ n) T ^ 2 = 0 := by rw [hT, zero_pow two_ne_zero]
    rw [UnitarilyInvariantSeminorm.sq_frobenius_apply (EuclideanSpace.basisFun n ℂ)] at hsq
    refine (EuclideanSpace.basisFun n ℂ).toBasis.ext fun i ↦ ?_
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i)
    simpa using hi
end DefiniteUINormClass
section ComplexUINorm
variable {n : Type*} [Fintype n] [DecidableEq n]
  (ρ : UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n))
/-- Unitarily invariant matrix/tensor seminorm $\|A\|_\rho = \rho(\mathrm{toEuclideanLin}(A))$. -/
@[nolint defsWithUnderscore]
def uiNorm (A : Matrix n n ℂ) : ℝ := ρ (toEuclideanLin A)
lemma uiNorm_def (A : Matrix n n ℂ) : uiNorm ρ A = ρ (toEuclideanLin A) := by rfl
/-- Every unitarily invariant seminorm is nonnegative. -/
theorem uiNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ uiNorm ρ A := apply_nonneg ρ (toEuclideanLin A)
@[simp, grind =] theorem uiNorm_zero : uiNorm ρ (0 : Matrix n n ℂ) = 0 := by simp [uiNorm_def]
/-- Triangle inequality for `uiNorm`. -/
theorem uiNorm_add_le (A B : Matrix n n ℂ) : uiNorm ρ (A + B) ≤ uiNorm ρ A + uiNorm ρ B := by
  rw [uiNorm_def, map_add]; exact map_add_le_add ρ _ _
/-- Complex scalar homogeneity of `uiNorm`. -/
theorem uiNorm_smul (c : ℂ) (A : Matrix n n ℂ) : uiNorm ρ (c • A) = ‖c‖ * uiNorm ρ A := by
  rw [uiNorm_def, uiNorm_def, map_smul, map_smul_eq_mul]
@[simp, grind =] theorem uiNorm_neg (A : Matrix n n ℂ) : uiNorm ρ (-A) = uiNorm ρ A := by
  rw [uiNorm_def, uiNorm_def, map_neg, map_neg_eq_map]
private lemma coe_unitary_toLinearIsometryEquiv {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    (UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩ : _ →ₗ[ℂ] _) = toEuclideanLin U := by
  ext x; simp [toLpLin_apply]
/-- Left unitary invariance of `uiNorm`. -/
theorem uiNorm_unitary_mul {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    uiNorm ρ (U * A) = uiNorm ρ A := by
  rw [uiNorm_def, uiNorm_def, toEuclideanLin, toLpLin_mul_same, ← toEuclideanLin,
    ← coe_unitary_toLinearIsometryEquiv hU, ρ.map_linearIsometryEquiv_comp]
/-- Right unitary invariance of `uiNorm`. -/
theorem uiNorm_mul_unitary (A : Matrix n n ℂ) {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    uiNorm ρ (A * U) = uiNorm ρ A := by
  rw [uiNorm_def, uiNorm_def, toEuclideanLin, toLpLin_mul_same, ← toEuclideanLin,
    ← coe_unitary_toLinearIsometryEquiv hU, ρ.map_comp_linearIsometryEquiv]
/-- Modulus invariance $\|A\|_\rho = \||A|\|_\rho$ for `uiNorm` and `matrixAbs`. -/
theorem uiNorm_eq_uiNorm_matrixAbs (A : Matrix n n ℂ) : uiNorm ρ A = uiNorm ρ (matrixAbs A) := by
  rw [uiNorm_def, uiNorm_def, toEuclideanLin_matrixAbs_eq_operatorAbs, ρ.map_operatorAbs]
/-- Gauge representation of `uiNorm` in terms of the singular values of `A`. -/
theorem uiNorm_eq_gauge_singularValues (A : Matrix n n ℂ) :
    uiNorm ρ A = ρ.gauge fun i ↦ (toEuclideanLin A).singularValues i :=
  ρ.map_eq_gauge_singularValues (toEuclideanLin A)
/-- Gauge representation $\|A\|_\rho = \rho(\vec{\lambda}(|A|))$ in modulus `eigenvalues₀`. -/
theorem uiNorm_eq_gauge_eigenvalues₀_matrixAbs (A : Matrix n n ℂ) :
    uiNorm ρ A = ρ.gauge fun i ↦ (posSemidef_matrixAbs A).isHermitian.eigenvalues₀
      (Fin.cast ((min_self _).trans (finrank_euclideanSpace (𝕜 := ℂ) (ι := n))) i) := by
  rw [uiNorm_eq_gauge_singularValues]; congr 1; ext i
  rw [← singularValues_toEuclideanLin_eq_eigenvalues₀_matrixAbs]; rfl
@[simp, grind =] theorem uiNorm_eq_zero_iff [IsDefiniteUINorm ρ] {A : Matrix n n ℂ} :
    uiNorm ρ A = 0 ↔ A = 0 :=
  ⟨fun h ↦ toEuclideanLin.injective
      (by simpa using IsDefiniteUINorm.eq_zero_of_map_eq_zero (toEuclideanLin A) h),
    fun h ↦ by simp [h]⟩

open scoped Matrix.Norms.L2Operator in
private lemma uiNorm_le_const_mul_l2_opNorm :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix n n ℂ, uiNorm ρ A ≤ C * ‖A‖ := by
  let S : ℝ := ∑ i : n, ∑ j : n, uiNorm ρ (Matrix.single i j 1)
  have hS0 : 0 ≤ S := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ uiNorm_nonneg ρ _
  refine ⟨S + 1, by linarith, fun A ↦ ?_⟩
  have hA : A = ∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℂ) := by
    ext r s; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single]
    rw [Finset.sum_eq_single r (fun i _ hir ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hir])
        (fun hr ↦ absurd (Finset.mem_univ r) hr),
      Finset.sum_eq_single s (fun j _ hjs ↦ by simp [hjs])
        (fun hs ↦ absurd (Finset.mem_univ s) hs)]; simp
  have h1 : uiNorm ρ A ≤ ∑ i : n, ∑ j : n, uiNorm ρ (A i j • Matrix.single i j (1 : ℂ)) := by
    conv_lhs => rw [hA]
    exact (le_sum_of_subadditive (uiNorm ρ) (uiNorm_zero ρ).le (uiNorm_add_le ρ) _ _).trans
      (sum_le_sum fun i _ ↦
        le_sum_of_subadditive (uiNorm ρ) (uiNorm_zero ρ).le (uiNorm_add_le ρ) _ _)
  have h2 : ∑ i : n, ∑ j : n, uiNorm ρ (A i j • Matrix.single i j (1 : ℂ)) ≤ S * ‖A‖ := by
    simp_rw [uiNorm_smul, S, sum_mul, mul_comm _ ‖A‖]
    exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (norm_apply_le_l2_opNorm A i j) (uiNorm_nonneg ρ _)
  nlinarith [norm_nonneg A]
/-- Every unitarily invariant seminorm `uiNorm ρ` is continuous on `Matrix n n ℂ`. -/
@[fun_prop] theorem continuous_uiNorm : Continuous (uiNorm ρ) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨C, hC, hbound⟩ := uiNorm_le_const_mul_l2_opNorm ρ
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC.le⟩) fun A B ↦ ?_).continuous
  change dist (uiNorm ρ A) (uiNorm ρ B) ≤ C * dist A B
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have h2 : uiNorm ρ B - uiNorm ρ A ≤ uiNorm ρ (A - B) := by
    have h := uiNorm_add_le ρ (B - A) A
    rw [sub_add_cancel, ← neg_sub A B, uiNorm_neg] at h; linarith
  exact ⟨(by linarith [sub_add_cancel A B ▸ uiNorm_add_le ρ (A - B) B] :
      uiNorm ρ A - uiNorm ρ B ≤ uiNorm ρ (A - B)).trans (hbound (A - B)),
    h2.trans (hbound (A - B))⟩
/-- Every unitarily invariant seminorm `uiNorm ρ` is Borel measurable on `Matrix n n ℂ`. -/
@[fun_prop] theorem measurable_uiNorm : Measurable (uiNorm ρ) := (continuous_uiNorm ρ).measurable
open scoped Matrix.Norms.L2Operator in
/-- Equivalence of any definite unitarily invariant norm `uiNorm ρ` with `‖·‖` on `Matrix n n ℂ`. -/
theorem IsDefiniteUINorm.exists_pos_norm_bounds [IsDefiniteUINorm ρ] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ A : Matrix n n ℂ, c₁ * ‖A‖ ≤ uiNorm ρ A ∧ uiNorm ρ A ≤ c₂ * ‖A‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun A ↦ ?_⟩
    rw [Subsingleton.elim A 0, norm_zero, uiNorm_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨c₂, hc₂, hupper⟩ := uiNorm_le_const_mul_l2_opNorm ρ
  have hone : ‖(1 : Matrix n n ℂ)‖ = 1 := by
    rw [(Matrix.PosDef.one (n := n) (R := ℂ)).posSemidef.l2_opNorm_eq_eigenvalues₀_zero,
      ← eigMax_eq_eigenvalues₀ isHermitian_one, eigMax_one]
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ := (isCompact_sphere (0 : Matrix n n ℂ) 1).exists_isMinOn
    ⟨1, by simp [hone]⟩ (continuous_uiNorm ρ).continuousOn
  have hA₀_norm : ‖A₀‖ = 1 := by simpa using hA₀_mem
  have hc₁ : 0 < uiNorm ρ A₀ := lt_of_le_of_ne (uiNorm_nonneg ρ A₀)
    (Ne.symm ((uiNorm_eq_zero_iff ρ).not.mpr fun h ↦ by simp [h] at hA₀_norm))
  refine ⟨uiNorm ρ A₀, c₂, hc₁, hc₂, fun A ↦ ⟨?_, hupper A⟩⟩
  by_cases hA0 : A = 0; · simp [hA0]
  have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  have hmin := isMinOn_iff.mp hA₀_min (((‖A‖⁻¹ : ℝ) : ℂ) • A)
    (by simp [norm_smul, inv_mul_cancel₀ hAn.ne'])
  rw [uiNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hAn.le)] at hmin
  have hmul := mul_le_mul_of_nonneg_left hmin hAn.le
  rwa [← mul_assoc, mul_inv_cancel₀ hAn.ne', one_mul, mul_comm] at hmul

/-- **Random Tensor Topology (RTT) convergence** (mean convergence in `uiNorm ρ`):
`X` and `X₀` are a.e. measurable random tensors, `‖X m ·‖_ρ`, `‖X₀ ·‖_ρ`, and
`‖X m · - X₀ ·‖_ρ` are `μ`-integrable, and `∫ ω, ‖X m ω - X₀ ω‖_ρ ∂μ → 0`. -/
@[nolint defsWithUnderscore]
def TendstoInRTT {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → Matrix n n ℂ) (X₀ : Ω → Matrix n n ℂ) : Prop :=
  (∀ m, AEMeasurable (X m) μ) ∧ AEMeasurable X₀ μ ∧
    (∀ m, Integrable (fun ω ↦ uiNorm ρ (X m ω)) μ) ∧
    Integrable (fun ω ↦ uiNorm ρ (X₀ ω)) μ ∧
    (∀ m, Integrable (fun ω ↦ uiNorm ρ (X m ω - X₀ ω)) μ) ∧
    Tendsto (fun m ↦ ∫ ω, uiNorm ρ (X m ω - X₀ ω) ∂μ) atTop (𝓝 0)
lemma tendstoInRTT_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → Matrix n n ℂ) (X₀ : Ω → Matrix n n ℂ) :
    TendstoInRTT ρ μ X X₀ = ((∀ m, AEMeasurable (X m) μ) ∧ AEMeasurable X₀ μ ∧
      (∀ m, Integrable (fun ω ↦ uiNorm ρ (X m ω)) μ) ∧
      Integrable (fun ω ↦ uiNorm ρ (X₀ ω)) μ ∧
      (∀ m, Integrable (fun ω ↦ uiNorm ρ (X m ω - X₀ ω)) μ) ∧
      Tendsto (fun m ↦ ∫ ω, uiNorm ρ (X m ω - X₀ ω) ∂μ) atTop (𝓝 0)) := by rfl
@[grind =] theorem tendstoInRTT_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → Matrix n n ℂ) (X₀ : Ω → Matrix n n ℂ) :
    TendstoInRTT ρ μ X X₀ ↔ (∀ m, AEMeasurable (X m) μ) ∧ AEMeasurable X₀ μ ∧
      (∀ m, Integrable (fun ω ↦ uiNorm ρ (X m ω)) μ) ∧
      Integrable (fun ω ↦ uiNorm ρ (X₀ ω)) μ ∧
      (∀ m, Integrable (fun ω ↦ uiNorm ρ (X m ω - X₀ ω)) μ) ∧
      Tendsto (fun m ↦ ∫ ω, uiNorm ρ (X m ω - X₀ ω) ∂μ) atTop (𝓝 0) := by exact Iff.rfl
/-- If `X` converges to `X₀` in RTT, then the limit `X₀` has `μ`-integrable `uiNorm ρ`. -/
theorem TendstoInRTT.integrable_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Matrix n n ℂ} {X₀ : Ω → Matrix n n ℂ}
    (h : TendstoInRTT ρ μ X X₀) : Integrable (fun ω ↦ uiNorm ρ (X₀ ω)) μ := h.2.2.2.1
/-- If `X` converges to `X₀` in RTT, then every difference `X m - X₀` has `μ`-integrable
`uiNorm ρ`. -/
theorem TendstoInRTT.integrable_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Matrix n n ℂ} {X₀ : Ω → Matrix n n ℂ}
    (h : TendstoInRTT ρ μ X X₀) (m : ℕ) :
    Integrable (fun ω ↦ uiNorm ρ (X m ω - X₀ ω)) μ := h.2.2.2.2.1 m
/-- Non-integrability of any difference `uiNorm ρ (X m · - X₀ ·)` rules out RTT convergence. -/
theorem not_tendstoInRTT_of_not_integrable_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Matrix n n ℂ} {X₀ : Ω → Matrix n n ℂ} {m : ℕ}
    (hnot : ¬ Integrable (fun ω ↦ uiNorm ρ (X m ω - X₀ ω)) μ) :
    ¬ TendstoInRTT ρ μ X X₀ := fun h ↦ hnot (h.integrable_sub ρ m)
/-- **Anti-`integral_undef` witness**: on `(ℕ, Measure.count)`, the integrable zero sequence
`X m k = 0` does not converge in RTT under any definite `uiNorm ρ` to the non-integrable
constant matrix `1` (even though `∫ k, uiNorm ρ (0 - 1) ∂Measure.count = 0` by `integral_undef`). -/
theorem not_tendstoInRTT_zero_one_count [Nonempty n] [IsDefiniteUINorm ρ] :
    ¬ TendstoInRTT ρ (Measure.count : Measure ℕ) (fun _ _ ↦ (0 : Matrix n n ℂ)) (fun _ ↦ 1) := by
  intro h
  rcases integrable_const_iff.mp (h.integrable_limit ρ) with h0 | hfin
  · exact (uiNorm_eq_zero_iff ρ).not.mpr one_ne_zero h0
  · have htop : (Measure.count (Set.univ : Set ℕ)) < ⊤ := hfin.measure_univ_lt_top
    simp at htop
/-- On a finite measure space, a constant deterministic sequence converges to itself in RTT. -/
theorem tendstoInRTT_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Matrix n n ℂ) : TendstoInRTT ρ μ (fun _ _ ↦ A) (fun _ ↦ A) :=
  ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, fun _ ↦ integrable_const (uiNorm ρ A),
    integrable_const (uiNorm ρ A), fun _ ↦ by simp, by simp⟩
/-- **Dominated almost-everywhere convergence in RTT** under an integrable `uiNorm ρ` bound. -/
theorem tendstoInRTT_of_ae_tendsto_of_le_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Matrix n n ℂ} {X₀ : Ω → Matrix n n ℂ} {bound : Ω → ℝ}
    (hX_meas : ∀ m, AEMeasurable (X m) μ) (hbound_int : Integrable bound μ)
    (hX_bound : ∀ m, ∀ᵐ ω ∂μ, uiNorm ρ (X m ω) ≤ bound ω)
    (h_lim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ X m ω) atTop (𝓝 (X₀ ω))) :
    TendstoInRTT ρ μ X X₀ := by
  open scoped Matrix.Norms.L2Operator in
  have hX₀_meas : AEMeasurable X₀ μ := aemeasurable_of_tendsto_metrizable_ae atTop hX_meas h_lim
  have hX_int : ∀ m, Integrable (fun ω ↦ uiNorm ρ (X m ω)) μ := fun m ↦ by
    refine hbound_int.mono'
      ((measurable_uiNorm ρ).comp_aemeasurable (hX_meas m)).aestronglyMeasurable ?_
    filter_upwards [hX_bound m] with ω hω; rwa [Real.norm_of_nonneg (uiNorm_nonneg ρ _)]
  have hX₀_bound : ∀ᵐ ω ∂μ, uiNorm ρ (X₀ ω) ≤ bound ω := by
    filter_upwards [ae_all_iff.mpr hX_bound, h_lim] with ω hω hlimω
    exact le_of_tendsto' (((continuous_uiNorm ρ).tendsto (X₀ ω)).comp hlimω) hω
  have hX₀_int : Integrable (fun ω ↦ uiNorm ρ (X₀ ω)) μ := by
    refine hbound_int.mono'
      ((measurable_uiNorm ρ).comp_aemeasurable hX₀_meas).aestronglyMeasurable ?_
    filter_upwards [hX₀_bound] with ω hω; rwa [Real.norm_of_nonneg (uiNorm_nonneg ρ _)]
  have hdiff_meas : ∀ m, AEStronglyMeasurable (fun ω ↦ uiNorm ρ (X m ω - X₀ ω)) μ := fun m ↦
    ((measurable_uiNorm ρ).comp_aemeasurable ((hX_meas m).sub hX₀_meas)).aestronglyMeasurable
  have hdiff_bound : ∀ m, ∀ᵐ ω ∂μ, ‖uiNorm ρ (X m ω - X₀ ω)‖ ≤ 2 * bound ω := fun m ↦ by
    filter_upwards [hX_bound m, hX₀_bound] with ω h1 h2
    rw [Real.norm_of_nonneg (uiNorm_nonneg ρ _), sub_eq_add_neg]
    have htri := uiNorm_add_le ρ (X m ω) (-X₀ ω); rw [uiNorm_neg] at htri; linarith
  have hdiff_int : ∀ m, Integrable (fun ω ↦ uiNorm ρ (X m ω - X₀ ω)) μ :=
    fun m ↦ (hbound_int.const_mul 2).mono' (hdiff_meas m) (hdiff_bound m)
  refine ⟨hX_meas, hX₀_meas, hX_int, hX₀_int, hdiff_int, ?_⟩
  rw [(integral_zero Ω ℝ).symm]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * bound ω) hdiff_meas
    (hbound_int.const_mul 2) hdiff_bound ?_
  filter_upwards [h_lim] with ω hlimω
  have hsub : Tendsto (fun m ↦ X m ω - X₀ ω) atTop (𝓝 0) := by
    simpa using hlimω.sub_const (X₀ ω)
  have hcomp := ((continuous_uiNorm ρ).tendsto (0 : Matrix n n ℂ)).comp hsub
  rwa [uiNorm_zero] at hcomp
end ComplexUINorm

/-! ### Loewner Markov Tail Inequality and `Fin 2` Counterexample -/

section LoewnerMarkovTrace
variable {n : Type*} [Fintype n]
private lemma nonneg_trace_posSemidef_mul {P Q : Matrix n n ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : (0 : ℂ) ≤ (P * Q).trace := by
  classical
  have hS_herm : (CFC.sqrt Q).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hconj : (CFC.sqrt Q * P * CFC.sqrt Q).PosSemidef := by
    simpa only [hS_herm.eq] using hP.mul_mul_conjTranspose_same (CFC.sqrt Q)
  rw [← hQ.trace_sqrt_mul_mul_sqrt P]; exact hconj.trace_nonneg
end LoewnerMarkovTrace
section LoewnerMarkov
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma nonneg_trace_rpow_mul_rpow_neg {V C : Matrix n n ℂ} (hV : V.PosSemidef)
    (hC : C.PosDef) (r : ℝ) : (0 : ℂ) ≤ (V ^ r * C ^ (-r)).trace := by
  have hVr : (V ^ r).PosSemidef := by
    rw [CFC.rpow_eq_cfc_real hV.nonneg]
    exact nonneg_iff_posSemidef.mp
      (cfc_nonneg fun x hx ↦ Real.rpow_nonneg (spectrum_nonneg_of_nonneg hV.nonneg hx) r)
  exact nonneg_trace_posSemidef_mul hVr (hC.rpow_posDef (-r)).posSemidef
/-- For positive semidefinite `V` and positive definite `C`, `Re Tr(V ^ r * C ^ (-r)) ≥ 0`. -/
theorem re_trace_rpow_mul_rpow_neg_nonneg {V C : Matrix n n ℂ} (hV : V.PosSemidef)
    (hC : C.PosDef) (r : ℝ) : 0 ≤ RCLike.re ((V ^ r * C ^ (-r)).trace) :=
  (RCLike.nonneg_iff.mp (nonneg_trace_rpow_mul_rpow_neg hV hC r)).1
/-- For positive semidefinite `V` and positive definite `C`, `Im Tr(V ^ r * C ^ (-r)) = 0`. -/
theorem im_trace_rpow_mul_rpow_neg_eq_zero {V C : Matrix n n ℂ} (hV : V.PosSemidef)
    (hC : C.PosDef) (r : ℝ) : RCLike.im ((V ^ r * C ^ (-r)).trace) = 0 :=
  (RCLike.nonneg_iff.mp (nonneg_trace_rpow_mul_rpow_neg hV hC r)).2
private lemma rpow_mul_rpow_neg_self {C : Matrix n n ℂ} (hC : C.PosDef) (s : ℝ) :
    C ^ s * C ^ (-s) = 1 := by
  rw [← CFC.rpow_add hC.isUnit, add_neg_cancel, CFC.rpow_zero C hC.posSemidef.nonneg]

/-- **Deterministic Loewner trace threshold**: for positive definite `V, C : Matrix n n ℂ` and
`1 ≤ r`, if `¬ (V ≤ C)` in the Loewner order, then `1 < Re Tr(V ^ r * C ^ (-r))`. -/
theorem one_lt_re_trace_rpow_mul_rpow_neg_of_not_le {V C : Matrix n n ℂ} (hV : V.PosDef)
    (hC : C.PosDef) {r : ℝ} (hr : 1 ≤ r) (hnot : ¬ (V ≤ C)) :
    1 < RCLike.re ((V ^ r * C ^ (-r)).trace) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hNE : Nonempty n := by
    by_contra hE; rw [not_nonempty_iff] at hE; exact hnot (le_of_eq (Subsingleton.elim V C))
  have hnot_r : ¬ (V ^ r ≤ C ^ r) := fun hle ↦ by
    have hq : r⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hr_pos.le, inv_le_one_of_one_le₀ hr⟩
    have hstep := (hV.rpow_posDef r).posSemidef.rpow_le_rpow_of_mem_Icc_zero_one hq hle
    rw [CFC.rpow_rpow V r r⁻¹ hV.isStrictlyPositive, CFC.rpow_rpow C r r⁻¹ hC.isStrictlyPositive,
      mul_inv_cancel₀ hr_pos.ne', CFC.rpow_one V hV.posSemidef.nonneg,
      CFC.rpow_one C hC.posSemidef.nonneg] at hstep
    exact hnot hstep
  let S : Matrix n n ℂ := C ^ (-(r / 2)) * V ^ r * C ^ (-(r / 2))
  have hCr2 := hC.rpow_posDef (-(r / 2)); have hCr2_pos := hC.rpow_posDef (r / 2)
  have hS : S.PosDef := (show S = (C ^ (-(r / 2)))ᴴ * V ^ r * C ^ (-(r / 2)) by
      rw [hCr2.isHermitian.eq]) ▸ (hV.rpow_posDef r).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hCr2.isUnit)
  have hS_not_le : ¬ (S ≤ (1 : ℝ) • 1) := by
    rw [one_smul]; intro hle; refine hnot_r ?_
    have hconj : C ^ (r / 2) * S * (C ^ (r / 2))ᴴ ≤ C ^ (r / 2) * 1 * (C ^ (r / 2))ᴴ :=
      Matrix.le_iff.mpr ((show C ^ (r / 2) * 1 * (C ^ (r / 2))ᴴ - C ^ (r / 2) * S * (C ^ (r / 2))ᴴ =
        C ^ (r / 2) * (1 - S) * (C ^ (r / 2))ᴴ by rw [Matrix.mul_sub, Matrix.sub_mul]) ▸
        (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same (C ^ (r / 2)))
    rw [hCr2_pos.isHermitian.eq, Matrix.mul_one, ← CFC.rpow_add hC.isUnit, add_halves] at hconj
    have hc2 : C ^ (-(r / 2)) * C ^ (r / 2) = 1 := by
      simpa using rpow_mul_rpow_neg_self hC (-(r / 2))
    have hlhs : C ^ (r / 2) * S * C ^ (r / 2) = V ^ r := by
      calc C ^ (r / 2) * (C ^ (-(r / 2)) * V ^ r * C ^ (-(r / 2))) * C ^ (r / 2)
          = (C ^ (r / 2) * C ^ (-(r / 2))) * V ^ r * (C ^ (-(r / 2)) * C ^ (r / 2)) := by
              simp only [Matrix.mul_assoc]
        _ = V ^ r := by rw [rpow_mul_rpow_neg_self hC (r / 2), hc2, Matrix.one_mul, Matrix.mul_one]
    rwa [hlhs] at hconj
  have h1_lt_max : 1 < eigMax S := lt_of_not_ge ((eigMax_le_iff hS.isHermitian 1).not.mpr hS_not_le)
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_eigMax hS.isHermitian
  have hStrace : S.trace = (V ^ r * C ^ (-r)).trace := by
    dsimp only [S]
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← CFC.rpow_add hC.isUnit,
      show -(r / 2) + -(r / 2) = -r by ring]
  have hre_sum : RCLike.re S.trace = ∑ i : n, hS.isHermitian.eigenvalues i := by
    rw [hS.isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp
  rw [← hStrace, hre_sum]
  exact h1_lt_max.trans_le (hi₀.symm ▸
    single_le_sum (fun i _ ↦ (hS.eigenvalues_pos i).le) (Finset.mem_univ i₀))

private lemma nonneg_trace_any_rpow_mul_rpow_neg (V : Matrix n n ℂ) {C : Matrix n n ℂ}
    (hC : C.PosDef) (r : ℝ) : (0 : ℂ) ≤ (V ^ r * C ^ (-r)).trace :=
  nonneg_trace_posSemidef_mul (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := V) (y := r)))
    (hC.rpow_posDef (-r)).posSemidef
open scoped Matrix.Norms.L2Operator in
private def traceMulCLM (B : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (M * B).trace
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mul, trace_add]
      map_smul' := fun _ _ ↦ by simp }
open scoped Matrix.Norms.L2Operator in
/-- Imaginary part of `Tr((∫ ω, (V ω) ^ r ∂μ) * C ^ (-r))` vanishes whenever `(V ω) ^ r` is
`μ`-integrable and `C` is positive definite. -/
theorem im_trace_integral_rpow_mul_rpow_neg_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} {V : Ω → Matrix n n ℂ} {C : Matrix n n ℂ} (hC : C.PosDef)
    (hV_int : Integrable (fun ω ↦ (V ω) ^ r) μ) :
    RCLike.im (((∫ ω, (V ω) ^ r ∂μ) * C ^ (-r)).trace) = 0 := by
  let L : Matrix n n ℂ →L[ℝ] ℝ := Complex.imCLM.comp (traceMulCLM (C ^ (-r)))
  have hzero : ∀ ω, L ((V ω) ^ r) = 0 :=
    fun ω ↦ (RCLike.nonneg_iff.mp (nonneg_trace_any_rpow_mul_rpow_neg (V ω) hC r)).2
  change L (∫ ω, (V ω) ^ r ∂μ) = 0; rw [(L.integral_comp_comm hV_int).symm]; simp [hzero]
open scoped Matrix.Norms.L2Operator in
/-- **Loewner Markov tail inequality** for random positive definite matrices/tensors (`1 ≤ r`). -/
theorem probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℝ} (hr : 1 ≤ r) {U V : Ω → Matrix n n ℂ}
    {C : Matrix n n ℂ} (hC : C.PosDef) (hV_int : Integrable (fun ω ↦ (V ω) ^ r) μ)
    (hUV : ∀ᵐ ω ∂μ, (V ω).PosDef ∧ U ω ≤ V ω) :
    μ.real {ω | ¬ (U ω ≤ C)} ≤ RCLike.re (((∫ ω, (V ω) ^ r ∂μ) * C ^ (-r)).trace) ∧
      RCLike.im (((∫ ω, (V ω) ^ r ∂μ) * C ^ (-r)).trace) = 0 := by
  refine ⟨?_, im_trace_integral_rpow_mul_rpow_neg_eq_zero hC hV_int⟩
  let L : Matrix n n ℂ →L[ℝ] ℝ := Complex.reCLM.comp (traceMulCLM (C ^ (-r)))
  let g : Ω → ℝ := fun ω ↦ L ((V ω) ^ r)
  have hg_int : Integrable g μ := L.integrable_comp hV_int
  have hg_nonneg : ∀ ω, 0 ≤ g ω :=
    fun ω ↦ (RCLike.nonneg_iff.mp (nonneg_trace_any_rpow_mul_rpow_neg (V ω) hC r)).1
  let g' : Ω → ℝ := hg_int.aemeasurable.mk g
  have hg_ae : g =ᵐ[μ] g' := hg_int.aemeasurable.ae_eq_mk
  let E : Set Ω := {ω | 1 ≤ g' ω}
  have hE_meas : MeasurableSet E := hg_int.aemeasurable.measurable_mk measurableSet_Ici
  have hae_imp : ∀ᵐ ω ∂μ, ω ∈ {ω | ¬ (U ω ≤ C)} → ω ∈ E := by
    filter_upwards [hUV, hg_ae] with ω ⟨hVω, hUVω⟩ hgω hnotU
    exact (one_lt_re_trace_rpow_mul_rpow_neg_of_not_le hVω hC hr
      (fun hVC ↦ hnotU (hUVω.trans hVC))).le.trans_eq hgω
  have hprob_le : μ.real {ω | ¬ (U ω ≤ C)} ≤ μ.real E := by
    have hnull : μ {ω | ¬ (ω ∈ {ω | ¬ (U ω ≤ C)} → ω ∈ E)} = 0 := mem_ae_iff.mp hae_imp
    have hsub : {ω | ¬ (U ω ≤ C)} ⊆ E ∪ {ω | ¬ (ω ∈ {ω | ¬ (U ω ≤ C)} → ω ∈ E)} := fun ω hω ↦
      by_cases Or.inl fun hnE ↦ Or.inr fun h ↦ hnE (h hω)
    exact ENNReal.toReal_mono (measure_ne_top μ E)
      ((measure_mono hsub).trans ((measure_union_le E _).trans_eq (by rw [hnull, add_zero])))
  have hind_le : E.indicator (1 : Ω → ℝ) ≤ᵐ[μ] g := by
    filter_upwards [hg_ae] with ω hgω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, Pi.one_apply]; have h1 : 1 ≤ g' ω := hω; linarith
    · rw [indicator_of_notMem hω]; exact hg_nonneg ω
  have hint_le : ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂μ ≤ ∫ ω, g ω ∂μ :=
    integral_mono_ae ((integrable_indicator_iff hE_meas).mpr integrableOn_const) hg_int hind_le
  rw [integral_indicator_one hE_meas] at hint_le
  exact hprob_le.trans (hint_le.trans_eq (L.integral_comp_comm hV_int))
open scoped Matrix.Norms.L2Operator in
/-- **Bounded real-power integrability**: on a finite measure space, if `V` is `μ`-a.e. measurable,
`0 ≤ M`, `0 ≤ r`, and a.e. `(V ω).PosDef ∧ V ω ≤ M • 1`, then `ω ↦ (V ω) ^ r` is `μ`-integrable. -/
theorem integrable_rpow_of_ae_posDef_le_smul_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {V : Ω → Matrix n n ℂ} {M r : ℝ} (hV_meas : AEMeasurable V μ)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hV_ae : ∀ᵐ ω ∂μ, (V ω).PosDef ∧ V ω ≤ M • (1 : Matrix n n ℂ)) :
    Integrable (fun ω ↦ (V ω) ^ r) μ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · refine (integrable_const (1 : Matrix n n ℂ)).congr ?_
    filter_upwards [hV_ae] with ω ⟨hVω, _⟩; exact (CFC.rpow_zero (V ω) hVω.posSemidef.nonneg).symm
  have haesm : AEStronglyMeasurable (fun ω ↦ (V ω) ^ r) μ :=
    ((TauCeti.measurable_matrix_cfc (Real.continuous_rpow_const hr)).comp_aemeasurable
      hV_meas).aestronglyMeasurable.congr <| by
      filter_upwards [hV_ae] with ω ⟨hVω, _⟩
      exact (CFC.rpow_eq_cfc_real hVω.posSemidef.nonneg).symm
  let M' : ℝ := M + 1
  have hM'_pos : 0 < M' := by linarith
  refine Integrable.of_bound haesm (M' ^ r) ?_
  filter_upwards [hV_ae] with ω ⟨hVω, hleω⟩
  rw [hVω.posSemidef.l2_opNorm_rpow hr_pos]
  have hle_M' : V ω ≤ M' • (1 : Matrix n n ℂ) := hleω.trans <| by
    rw [Matrix.le_iff]
    simpa [sub_smul] using
      ((Matrix.PosDef.one (n := n) (R := ℂ)).smul (by linarith : (0 : ℝ) < M' - M)).posSemidef
  have hscaled : M'⁻¹ • V ω ≤ 1 := by
    simpa [smul_smul, inv_mul_cancel₀ hM'_pos.ne'] using
      smul_le_smul_of_nonneg_left hle_M' (inv_nonneg.mpr hM'_pos.le)
  have hnorm1 : ‖M'⁻¹ • V ω‖ ≤ 1 :=
    (hVω.smul (inv_pos.mpr hM'_pos)).posSemidef.l2_opNorm_le_one_iff.mpr hscaled
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr hM'_pos), inv_mul_le_iff₀ hM'_pos, mul_one] at hnorm1
  exact Real.rpow_le_rpow (norm_nonneg _) hnorm1 hr
open scoped Matrix.Norms.L2Operator in
/-- **Sharp $2 \times 2$ counterexample to $\mathcal{C}^{-1}$ at $r = 2$**: on `Ω = Unit` with
`μ = Measure.dirac ()`, `V _ = (1 / 4 : ℝ) • 1` and `C = (1 / 5 : ℝ) • 1` in
`Matrix (Fin 2) (Fin 2) ℂ` satisfy `μ.real {ω | ¬ (V ω ≤ C)} = 1` whereas
`Re Tr((∫ ω, (V ω) ^ 2 ∂μ) * C⁻¹) = 5 / 8 < 1`. -/
theorem not_probReal_not_le_le_trace_mul_inv_fin_two :
    let μ : Measure Unit := Measure.dirac ()
    let V : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (1 / 4 : ℝ) • 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := (1 / 5 : ℝ) • 1
    (V ()).PosDef ∧ C.PosDef ∧ μ.real {ω | ¬ (V ω ≤ C)} = 1 ∧
      RCLike.re (((∫ ω, (V ω) ^ (2 : ℝ) ∂μ) * C⁻¹).trace) = 5 / 8 ∧
      ¬ (μ.real {ω | ¬ (V ω ≤ C)} ≤ RCLike.re (((∫ ω, (V ω) ^ (2 : ℝ) ∂μ) * C⁻¹).trace)) := by
  intro μ V C
  have hV_pd : (V ()).PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hC_pd : C.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 5)
  have hnot_le : ¬ (V () ≤ C) := fun hle ↦ by
    have hm := eigMax_mono hV_pd.isHermitian hle
    dsimp [V, C] at hm
    rw [eigMax_smul_of_nonneg isHermitian_one (by norm_num),
      eigMax_smul_of_nonneg isHermitian_one (by norm_num), eigMax_one, mul_one, mul_one] at hm
    norm_num at hm
  have hprob : μ.real {ω | ¬ (V ω ≤ C)} = 1 := by
    rw [show {ω : Unit | ¬ (V ω ≤ C)} = Set.univ by ext ⟨⟩; simp [hnot_le], probReal_univ]
  have hV_sq : (V ()) ^ (2 : ℝ) = (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [V]; rw [Matrix.PosDef.one.smul_rpow (by norm_num : (0 : ℝ) < 1 / 4) 2, CFC.one_rpow]
    norm_num
  have hC_inv : C⁻¹ = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [C]; rw [inv_pos_real_smul_one (by norm_num : (0 : ℝ) < 1 / 5)]; norm_num
  have htrace : RCLike.re (((∫ ω, (V ω) ^ (2 : ℝ) ∂μ) * C⁻¹).trace) = 5 / 8 := by
    rw [integral_dirac (fun ω ↦ (V ω) ^ (2 : ℝ)) (), hV_sq, hC_inv, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, trace_smul, trace_one, Fintype.card_fin]; norm_num
  exact ⟨hV_pd, hC_pd, hprob, htrace, by rw [hprob, htrace]; norm_num⟩
end LoewnerMarkov
end Papers.arxiv_2308_06478
