module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Leblanc, Mathias Hofer, Siddharth
   Sivankutty, Hervé Rigneault, Laurent Jacques, "Interferometric lensless imaging: rank-one
   projections of image frequencies with speckle illuminations", arXiv:2306.12698 (v1),
   https://arxiv.org/abs/2306.12698v1, DOI: https://doi.org/10.1109/TCI.2024.3359178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Papers.arxiv_2306_12698.SensingModel

/-!
# Working Assumptions, Fourier Discretization, and $\mathrm{BPDN}_{\ell_1}$ Instance Optimality

This module formalizes the working assumptions, 1-D/2-D DFT discretization, matrix-shaping operator
$\mathcal{T}$ and Frobenius-to-$\ell_2$ equivalence, visibility sampling
$\mathrm{RIP}_{\ell_2/\ell_2}$ and Section IV-B limitations, and $\mathrm{RIP}_{\ell_2/\ell_1}$
instance-optimal recovery for $\mathrm{BPDN}_{\ell_1}$ and noiseless constrained Lasso from
`arXiv:2306.12698v1` (Sections IV-A, IV-B, IV-D, IV-E, and Appendix B):

1. **Working Assumptions A.1–A.2 and 1-D/2-D DFT unitarity**: `fovSquare`, `IsBoundedFOV`,
   `IsBoundedFOV.support_mul_subset`, `IsBoundedFOV.mul_eq_zero_on_frontier`, `IsBoundedFOV.mul`,
   `IsBandlimitedImage`, `dftMatrix1D`, `dftMatrix2D`, `conjTranspose_mul_dftMatrix1D`,
   `dftMatrix1D_mul_conjTranspose`, `conjTranspose_mul_dftMatrix2D`,
   `dftMatrix2D_mul_conjTranspose`, `shannonScale`.
2. **Assumption A.3, Matrix-Shaping Operator $\mathcal{T}$, and Multiplicity**:
   `HasDistinctOnGridVisibilities`, `offDiagVisIndexSet`,
   `HasDistinctOnGridVisibilities.card_offDiagVisIndexSet`,
   `HasDistinctOnGridVisibilities.dc_notMem_offDiagVisIndexSet`, `shapingOp`,
   `discreteInterferoMatrix`, `restrictedCNormSq`,
   `HasDistinctOnGridVisibilities.sum_offDiag_norm_sq_shapingOp`,
   `HasDistinctOnGridVisibilities.inv_sq_mul_frobNormSq_discreteInterferoMatrix`,
   `visMultiplicity`, `sum_offDiag_norm_sq_eq_sum_visMultiplicity`.
3. **Assumptions A.4–A.5, Sparse Injectivity, and Constant-Vector Basis Obstruction**:
   `visibilitySampleNormSq`, `HasVisibilityRIP`, `HasVisibilityRIP.eq_of_forall_mem_mulVec_eq`,
   `HasVisibilityRIP.eq_of_shapingOp_eq`, `visibilitySampleNormSq_add_smul_single_eq`,
   `not_hasVisibilityRIP_one_of_dc_col`, `not_hasVisibilityRIP_of_dc_col`.
4. **$\mathrm{RIP}_{\ell_2/\ell_1}$, $\mathrm{BPDN}_{\ell_1}$, Proposition 1, and Noiseless Lasso**:
   `HasRIPL2L1`, `IsBPDNL1Solution`, `bpdnConstC0`, `bpdnConstD0`, `bpdnReloadedC0`,
   `bpdnReloadedD0`, `vecL2Norm_sub_le_of_isBPDNL1Solution_master`,
   `vecL2Norm_sub_le_of_isBPDNL1Solution`, `vecL2Norm_sub_le_of_isBPDNL1Solution_reloaded`,
   `IsConstrainedLassoSolution`, `IsConstrainedLassoSolution.apply_eq`,
   `IsConstrainedLassoSolution.isBPDNL1Solution_zero`,
   `IsConstrainedLassoSolution.isBPDNL1Solution_zero_of_isSparseVec`,
   `IsConstrainedLassoSolution.eq_of_isSparseVec`.

## Main declarations

- `Papers.arxiv_2306_12698.fovSquare`, `Papers.arxiv_2306_12698.IsBoundedFOV`,
  `Papers.arxiv_2306_12698.IsBandlimitedImage`, `Papers.arxiv_2306_12698.dftMatrix1D`,
  `Papers.arxiv_2306_12698.dftMatrix2D`, `Papers.arxiv_2306_12698.shannonScale`,
  `Papers.arxiv_2306_12698.conjTranspose_mul_dftMatrix1D`,
  `Papers.arxiv_2306_12698.conjTranspose_mul_dftMatrix2D`.
- `Papers.arxiv_2306_12698.HasDistinctOnGridVisibilities`,
  `Papers.arxiv_2306_12698.offDiagVisIndexSet`, `Papers.arxiv_2306_12698.shapingOp`,
  `Papers.arxiv_2306_12698.discreteInterferoMatrix`,
  `Papers.arxiv_2306_12698.restrictedCNormSq`, `Papers.arxiv_2306_12698.visMultiplicity`,
  `Papers.arxiv_2306_12698.sum_offDiag_norm_sq_eq_sum_visMultiplicity`.
- `Papers.arxiv_2306_12698.visibilitySampleNormSq`, `Papers.arxiv_2306_12698.HasVisibilityRIP`,
  `Papers.arxiv_2306_12698.HasVisibilityRIP.eq_of_forall_mem_mulVec_eq`,
  `Papers.arxiv_2306_12698.not_hasVisibilityRIP_of_dc_col`.
- `Papers.arxiv_2306_12698.HasRIPL2L1`, `Papers.arxiv_2306_12698.IsBPDNL1Solution`,
  `Papers.arxiv_2306_12698.bpdnConstC0`, `Papers.arxiv_2306_12698.bpdnConstD0`,
  `Papers.arxiv_2306_12698.bpdnReloadedC0`, `Papers.arxiv_2306_12698.bpdnReloadedD0`,
  `Papers.arxiv_2306_12698.vecL2Norm_sub_le_of_isBPDNL1Solution_master`,
  `Papers.arxiv_2306_12698.vecL2Norm_sub_le_of_isBPDNL1Solution`,
  `Papers.arxiv_2306_12698.vecL2Norm_sub_le_of_isBPDNL1Solution_reloaded`,
  `Papers.arxiv_2306_12698.IsConstrainedLassoSolution`,
  `Papers.arxiv_2306_12698.IsConstrainedLassoSolution.isBPDNL1Solution_zero_of_isSparseVec`,
  `Papers.arxiv_2306_12698.IsConstrainedLassoSolution.eq_of_isSparseVec`.

## Source correspondence

Corresponds to `paper.tex`: Section IV-A (`\label{sec:work-hyp}`,
Assumptions A.1–A.5, Eqs. (19)–(20)), Section IV-B, Section IV-D
(`\label{sec:rec-anl}`, Proposition 1 `\label{prop:L2L1}`), Section IV-E, and Appendix B.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2306_12698

/-! ### 1. Working Assumptions A.1–A.2 and 1-D/2-D DFT Unitarity -/

section WorkingAssumptionsAndDFT
/-- Square field-of-view domain $\mathcal{D}_L = [-L/2, L/2]^2 \subset \mathbb{R}^2$. -/
def fovSquare (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (-L / 2) (L / 2)}
/-- Definitional unfolding of `fovSquare`. -/
lemma fovSquare_def (L : ℝ) :
    fovSquare L = {x | ∀ i : Fin 2, x i ∈ Set.Icc (-L / 2) (L / 2)} := rfl
@[simp, grind =] lemma mem_fovSquare_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fovSquare L ↔ ∀ i : Fin 2, x i ∈ Set.Icc (-L / 2) (L / 2) := Iff.rfl
lemma zero_mem_fovSquare {L : ℝ} (hL : 0 ≤ L) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ fovSquare L := by
  intro i; simp only [PiLp.zero_apply, Set.mem_Icc]; constructor <;> linarith
/-- Bounded field-of-view hypothesis: $c, \lambda, z, d > 0$, $\mathrm{supp}(w) \subseteq
\mathcal{D}_L$ with $L = c \lambda z / d$, and $w$ vanishes on the frontier of $\mathcal{D}_L$. -/
def IsBoundedFOV (w : Plane2D → ℝ) (c lam z d : ℝ) : Prop :=
  0 < c ∧ 0 < lam ∧ 0 < z ∧ 0 < d ∧ Function.support w ⊆ fovSquare (c * lam * z / d) ∧
    ∀ x ∈ frontier (fovSquare (c * lam * z / d)), w x = 0
/-- Definitional unfolding of `IsBoundedFOV`. -/
lemma isBoundedFOV_def (w : Plane2D → ℝ) (c lam z d : ℝ) :
    IsBoundedFOV w c lam z d = (0 < c ∧ 0 < lam ∧ 0 < z ∧ 0 < d ∧
      Function.support w ⊆ fovSquare (c * lam * z / d) ∧
      ∀ x ∈ frontier (fovSquare (c * lam * z / d)), w x = 0) := rfl
@[simp, grind =] lemma isBoundedFOV_iff {w : Plane2D → ℝ} {c lam z d : ℝ} :
    IsBoundedFOV w c lam z d ↔ 0 < c ∧ 0 < lam ∧ 0 < z ∧ 0 < d ∧
      Function.support w ⊆ fovSquare (c * lam * z / d) ∧
      ∀ x ∈ frontier (fovSquare (c * lam * z / d)), w x = 0 := Iff.rfl
/-- Under `IsBoundedFOV w c lam z d`, the FOV side length $L = c \lambda z / d$ is positive. -/
lemma IsBoundedFOV.fovLength_pos {w : Plane2D → ℝ} {c lam z d : ℝ}
    (hw : IsBoundedFOV w c lam z d) : 0 < c * lam * z / d := by
  obtain ⟨hc, hlam, hz, hd, -⟩ := hw; positivity
/-- Under `IsBoundedFOV w c lam z d`, $\mathrm{supp}(w \cdot f) \subseteq \mathcal{D}_L$. -/
theorem IsBoundedFOV.support_mul_subset {w : Plane2D → ℝ} {c lam z d : ℝ}
    (hw : IsBoundedFOV w c lam z d) (f : Plane2D → ℝ) :
    Function.support (fun x ↦ w x * f x) ⊆ fovSquare (c * lam * z / d) := by
  intro x hx; apply hw.2.2.2.2.1; rw [Function.mem_support] at hx ⊢; exact left_ne_zero_of_mul hx
/-- Under `IsBoundedFOV w c lam z d`, $f^\circ(x) = w(x) f(x)$ vanishes on the frontier of
$\mathcal{D}_L$. -/
theorem IsBoundedFOV.mul_eq_zero_on_frontier {w : Plane2D → ℝ} {c lam z d : ℝ}
    (hw : IsBoundedFOV w c lam z d) (f : Plane2D → ℝ) :
    ∀ x ∈ frontier (fovSquare (c * lam * z / d)), w x * f x = 0 := by
  intro x hx; rw [hw.2.2.2.2.2 x hx, zero_mul]
/-- Under `IsBoundedFOV w c lam z d`, $x \mapsto w(x) f(x)$ itself satisfies `IsBoundedFOV`. -/
theorem IsBoundedFOV.mul {w : Plane2D → ℝ} {c lam z d : ℝ}
    (hw : IsBoundedFOV w c lam z d) (f : Plane2D → ℝ) :
    IsBoundedFOV (fun x ↦ w x * f x) c lam z d :=
  ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.support_mul_subset f, hw.mul_eq_zero_on_frontier f⟩
/-- Bounded and bandlimited vignetted image hypothesis: $f$ is bounded, $f^\circ = w \cdot f$
is integrable, $L, N_1 > 0$, and $\mathcal{F}[f^\circ](\boldsymbol{\chi}) = 0$ for
$\|\boldsymbol{\chi}\|_\infty \ge N_1 / (2L)$. -/
def IsBandlimitedImage (w f : Plane2D → ℝ) (L : ℝ) (N₁ : ℕ) : Prop :=
  (∃ B ≥ 0, ∀ x, |f x| ≤ B) ∧ MeasureTheory.Integrable (vignettedImage w f) ∧
    0 < L ∧ 0 < N₁ ∧ ∀ χ : Plane2D, (N₁ : ℝ) / L / 2 ≤ max |χ 0| |χ 1| →
      realFourierTransform2D (vignettedImage w f) χ = 0
/-- Definitional unfolding of `IsBandlimitedImage`. -/
lemma isBandlimitedImage_def (w f : Plane2D → ℝ) (L : ℝ) (N₁ : ℕ) :
    IsBandlimitedImage w f L N₁ = ((∃ B ≥ 0, ∀ x, |f x| ≤ B) ∧
      MeasureTheory.Integrable (vignettedImage w f) ∧ 0 < L ∧ 0 < N₁ ∧
      ∀ χ : Plane2D, (N₁ : ℝ) / L / 2 ≤ max |χ 0| |χ 1| →
        realFourierTransform2D (vignettedImage w f) χ = 0) := rfl
@[simp, grind =] lemma isBandlimitedImage_iff {w f : Plane2D → ℝ} {L : ℝ} {N₁ : ℕ} :
    IsBandlimitedImage w f L N₁ ↔ (∃ B ≥ 0, ∀ x, |f x| ≤ B) ∧
      MeasureTheory.Integrable (vignettedImage w f) ∧ 0 < L ∧ 0 < N₁ ∧
      ∀ χ : Plane2D, (N₁ : ℝ) / L / 2 ≤ max |χ 0| |χ 1| →
        realFourierTransform2D (vignettedImage w f) χ = 0 := Iff.rfl
/-- Under `IsBandlimitedImage w f L N₁`, the vignetted image $f^\circ = w \cdot f$ is integrable.
-/
lemma IsBandlimitedImage.integrable {w f : Plane2D → ℝ} {L : ℝ} {N₁ : ℕ}
    (h : IsBandlimitedImage w f L N₁) : MeasureTheory.Integrable (vignettedImage w f) := h.2.1
/-- Under `IsBandlimitedImage w f L N₁`, the bandwidth $W = N_1 / L$ is strictly positive. -/
lemma IsBandlimitedImage.bandwidth_pos {w f : Plane2D → ℝ} {L : ℝ} {N₁ : ℕ}
    (h : IsBandlimitedImage w f L N₁) : 0 < (N₁ : ℝ) / L :=
  div_pos (Nat.cast_pos.mpr h.2.2.2.1) h.2.2.1
/-- 1-D unitary DFT matrix $\boldsymbol{F}_1 \in \mathbb{C}^{N_1 \times N_1}$ with entries
$(\boldsymbol{F}_1)_{k, l} = N_1^{-1/2} e^{-\mathrm{i} 2\pi k l / N_1}$. -/
noncomputable def dftMatrix1D (N₁ : ℕ) : Matrix (Fin N₁) (Fin N₁) ℂ :=
  Matrix.of fun k l ↦ (Real.sqrt N₁ : ℂ)⁻¹ *
    Complex.exp (-Complex.I * (2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N₁ : ℝ)))
/-- Definitional unfolding of `dftMatrix1D`. -/
lemma dftMatrix1D_def (N₁ : ℕ) : dftMatrix1D N₁ = Matrix.of fun k l ↦ (Real.sqrt N₁ : ℂ)⁻¹ *
      Complex.exp (-Complex.I * (2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N₁ : ℝ))) := rfl
@[simp, grind =] lemma dftMatrix1D_apply (N₁ : ℕ) (k l : Fin N₁) : dftMatrix1D N₁ k l =
    (Real.sqrt N₁ : ℂ)⁻¹ *
      Complex.exp (-Complex.I * (2 * Real.pi * (k.1 : ℝ) * (l.1 : ℝ) / (N₁ : ℝ))) := rfl
/-- Symmetry of the 1-D DFT matrix: $\boldsymbol{F}_1^\top = \boldsymbol{F}_1$. -/
@[simp, grind =] lemma transpose_dftMatrix1D (N₁ : ℕ) : (dftMatrix1D N₁)ᵀ = dftMatrix1D N₁ := by
  ext k l; simp only [Matrix.transpose_apply, dftMatrix1D_apply]; congr 2; ring
private lemma dft_root_pow_eq_one {N₁ : ℕ} (hN₁ : 0 < N₁) (j l : Fin N₁) :
    (Complex.exp (Complex.I * (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) / (N₁ : ℝ)))) ^ N₁ = 1 := by
  have hN₁_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'; rw [← Complex.exp_nat_mul]
  have harg : (N₁ : ℂ) * (Complex.I * (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) / (N₁ : ℝ))) =
      (((j.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hN₁_ne]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]
private lemma dft_root_ne_one_of_ne {N₁ : ℕ} (hN₁ : 0 < N₁) {j l : Fin N₁} (hjl : j ≠ l) :
    Complex.exp (Complex.I * (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) / (N₁ : ℝ))) ≠ 1 := by
  intro hexp; rcases Complex.exp_eq_one_iff.mp hexp with ⟨m, hm⟩
  have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hdiv_c : (((j.1 : ℝ) - (l.1 : ℝ)) / (N₁ : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hm
  have hdiv_r : ((j.1 : ℝ) - (l.1 : ℝ)) / (N₁ : ℝ) = (m : ℝ) := by
    exact_mod_cast mul_right_cancel₀ hpi hdiv_c
  have hmul_z : (j.1 : ℤ) - (l.1 : ℤ) = m * (N₁ : ℤ) := by
    exact_mod_cast (div_eq_iff hN₁_pos.ne').mp hdiv_r
  have hj_lt : (j.1 : ℤ) < (N₁ : ℤ) := Nat.cast_lt.mpr j.2
  have hl_lt : (l.1 : ℤ) < (N₁ : ℤ) := Nat.cast_lt.mpr l.2
  have hm0 : m = 0 := by
    by_contra hm_ne; rcases lt_or_gt_of_ne hm_ne with hmlt | hmgt
    · have := Int.mul_le_mul_of_nonneg_right (by omega : m ≤ -1) (Nat.cast_nonneg N₁); omega
    · have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ m) (Nat.cast_nonneg N₁); omega
  rw [hm0, zero_mul, sub_eq_zero] at hmul_z; exact hjl (Fin.ext (by exact_mod_cast hmul_z))
private lemma star_dftMatrix1D_mul_dftMatrix1D (N₁ : ℕ) (k j l : Fin N₁) :
    star (dftMatrix1D N₁ k j) * dftMatrix1D N₁ k l = ((N₁ : ℂ)⁻¹) *
      (Complex.exp (Complex.I * (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) / (N₁ : ℝ)))) ^ k.1 := by
  simp only [dftMatrix1D_apply, star_mul']
  have hstar_sqrt : star ((Real.sqrt N₁ : ℂ)⁻¹) = (Real.sqrt N₁ : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsqrt_mul : (Real.sqrt N₁ : ℂ)⁻¹ * (Real.sqrt N₁ : ℂ)⁻¹ = (N₁ : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N₁),
      Complex.ofReal_natCast]
  have hstar_exp :
      star (Complex.exp (-Complex.I * (2 * Real.pi * (k.1 : ℝ) * (j.1 : ℝ) / (N₁ : ℝ)))) =
        Complex.exp (Complex.I * (2 * Real.pi * (k.1 : ℝ) * (j.1 : ℝ) / (N₁ : ℝ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    rw [show -Complex.I * (2 * Real.pi * (k.1 : ℝ) * (j.1 : ℝ) / (N₁ : ℝ)) =
      -Complex.I * ((2 * Real.pi * (k.1 : ℝ) * (j.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ) by push_cast; ring]
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]; push_cast; ring
  rw [hstar_sqrt, hstar_exp, mul_mul_mul_comm, hsqrt_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring
/-- Unitarity of the 1-D DFT matrix: $\boldsymbol{F}_1^* \boldsymbol{F}_1 = \boldsymbol{I}$. -/
@[simp, grind =]
theorem conjTranspose_mul_dftMatrix1D (N₁ : ℕ) : (dftMatrix1D N₁)ᴴ * dftMatrix1D N₁ = 1 := by
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · ext i; exact i.elim0
  · ext j l; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, star_dftMatrix1D_mul_dftMatrix1D, ← Finset.mul_sum]
    set r : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) / (N₁ : ℝ)))
    split_ifs with hjl
    · subst hjl; have hr1 : r = 1 := by simp [r]
      have hN₁_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
      simp [hr1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, inv_mul_cancel₀ hN₁_ne]
    · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ r ^ k),
        geom_sum_eq (dft_root_ne_one_of_ne hN₁ hjl), dft_root_pow_eq_one hN₁ j l,
        sub_self, zero_div, mul_zero]
/-- Right unitarity of 1-D DFT: $\boldsymbol{F}_1 \boldsymbol{F}_1^* = \boldsymbol{I}$. -/
@[simp, grind =]
theorem dftMatrix1D_mul_conjTranspose (N₁ : ℕ) : dftMatrix1D N₁ * (dftMatrix1D N₁)ᴴ = 1 := by
  have h := congrArg Matrix.transpose (conjTranspose_mul_dftMatrix1D N₁)
  have hH : (dftMatrix1D N₁)ᴴᵀ = (dftMatrix1D N₁)ᴴ := by
    ext i j; change star (dftMatrix1D N₁ i j) = star (dftMatrix1D N₁ j i)
    rw [← Matrix.transpose_apply (dftMatrix1D N₁) j i, transpose_dftMatrix1D]
  rwa [Matrix.transpose_mul, hH, transpose_dftMatrix1D, Matrix.transpose_one] at h
/-- 2-D unitary Discrete Fourier Transform (DFT) matrix $\boldsymbol{F} = \boldsymbol{F}_1 \otimes
\boldsymbol{F}_1 \in \mathbb{C}^{(N_1 \times N_1) \times (N_1 \times N_1)}$. -/
noncomputable def dftMatrix2D (N₁ : ℕ) : Matrix (Fin N₁ × Fin N₁) (Fin N₁ × Fin N₁) ℂ :=
  Matrix.kroneckerMap (· * ·) (dftMatrix1D N₁) (dftMatrix1D N₁)
/-- Definitional unfolding of `dftMatrix2D`. -/
lemma dftMatrix2D_def (N₁ : ℕ) :
    dftMatrix2D N₁ = Matrix.kroneckerMap (· * ·) (dftMatrix1D N₁) (dftMatrix1D N₁) := rfl
@[simp, grind =] lemma dftMatrix2D_apply (N₁ : ℕ) (p q : Fin N₁ × Fin N₁) :
    dftMatrix2D N₁ p q = dftMatrix1D N₁ p.1 q.1 * dftMatrix1D N₁ p.2 q.2 := rfl
/-- Symmetry of the 2-D DFT matrix: $\boldsymbol{F}^\top = \boldsymbol{F}$. -/
@[simp, grind =] lemma transpose_dftMatrix2D (N₁ : ℕ) : (dftMatrix2D N₁)ᵀ = dftMatrix2D N₁ := by
  ext p q
  change dftMatrix1D N₁ q.1 p.1 * dftMatrix1D N₁ q.2 p.2 =
    dftMatrix1D N₁ p.1 q.1 * dftMatrix1D N₁ p.2 q.2
  rw [← Matrix.transpose_apply (dftMatrix1D N₁) p.1 q.1,
    ← Matrix.transpose_apply (dftMatrix1D N₁) p.2 q.2, transpose_dftMatrix1D]
/-- Unitarity of the 2-D DFT matrix: $\boldsymbol{F}^* \boldsymbol{F} = \boldsymbol{I}_{N_1^2}$. -/
@[simp, grind =]
theorem conjTranspose_mul_dftMatrix2D (N₁ : ℕ) : (dftMatrix2D N₁)ᴴ * dftMatrix2D N₁ = 1 := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfactor : (∑ r₁ : Fin N₁, ∑ r₂ : Fin N₁,
        ((dftMatrix2D N₁)ᴴ (p₁, p₂) (r₁, r₂)) * dftMatrix2D N₁ (r₁, r₂) (q₁, q₂)) =
      (((dftMatrix1D N₁)ᴴ * dftMatrix1D N₁) p₁ q₁) *
        (((dftMatrix1D N₁)ᴴ * dftMatrix1D N₁) p₂ q₂) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, dftMatrix2D_apply, star_mul']; ring
  rw [hfactor, conjTranspose_mul_dftMatrix1D, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;> simp [h1, h2]
/-- Right unitarity of the 2-D DFT matrix: $\boldsymbol{F} \boldsymbol{F}^* = \boldsymbol{I}$. -/
@[simp, grind =]
theorem dftMatrix2D_mul_conjTranspose (N₁ : ℕ) : dftMatrix2D N₁ * (dftMatrix2D N₁)ᴴ = 1 := by
  have h := congrArg Matrix.transpose (conjTranspose_mul_dftMatrix2D N₁)
  have hH : (dftMatrix2D N₁)ᴴᵀ = (dftMatrix2D N₁)ᴴ := by
    ext i j; change star (dftMatrix2D N₁ i j) = star (dftMatrix2D N₁ j i)
    rw [← Matrix.transpose_apply (dftMatrix2D N₁) j i, transpose_dftMatrix2D]
  rwa [Matrix.transpose_mul, hH, transpose_dftMatrix2D, Matrix.transpose_one] at h
/-- Shannon-Nyquist continuous-to-discrete interpolation scale factor $\varpi = L^2 / \sqrt{N}$. -/
noncomputable def shannonScale (L : ℝ) (N : ℕ) : ℝ := L ^ 2 / Real.sqrt N
/-- Definitional unfolding of `shannonScale`. -/
lemma shannonScale_def (L : ℝ) (N : ℕ) : shannonScale L N = L ^ 2 / Real.sqrt N := rfl
lemma shannonScale_pos {L : ℝ} {N : ℕ} (hL : L ≠ 0) (hN : 0 < N) : 0 < shannonScale L N :=
  div_pos (sq_pos_of_ne_zero hL) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
end WorkingAssumptionsAndDFT

/-! ### 2. Assumption A.3, Matrix-Shaping Operator $\mathcal{T}$, and Multiplicity -/

section ShapingOpAndVisibilities
variable {Q : ℕ} {ι : Type*}
/-- Distinct on-grid non-zero visibilities hypothesis: $\bar{l}$ maps diagonal pairs to `dc`,
off-diagonal pairs to non-DC indices, and is injective on off-diagonal pairs. -/
def HasDistinctOnGridVisibilities (dc : ι) (lBar : Fin Q → Fin Q → ι) : Prop :=
  (∀ j : Fin Q, lBar j j = dc) ∧ (∀ j k : Fin Q, j ≠ k → lBar j k ≠ dc) ∧
    (∀ p₁ p₂ : Fin Q × Fin Q, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
      lBar p₁.1 p₁.2 = lBar p₂.1 p₂.2 → p₁ = p₂)
/-- Definitional unfolding of `HasDistinctOnGridVisibilities`. -/
lemma hasDistinctOnGridVisibilities_def (dc : ι) (lBar : Fin Q → Fin Q → ι) :
    HasDistinctOnGridVisibilities dc lBar = ((∀ j : Fin Q, lBar j j = dc) ∧
      (∀ j k : Fin Q, j ≠ k → lBar j k ≠ dc) ∧
      (∀ p₁ p₂ : Fin Q × Fin Q, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
        lBar p₁.1 p₁.2 = lBar p₂.1 p₂.2 → p₁ = p₂)) := rfl
@[simp, grind =] lemma hasDistinctOnGridVisibilities_iff {dc : ι} {lBar : Fin Q → Fin Q → ι} :
    HasDistinctOnGridVisibilities dc lBar ↔ (∀ j : Fin Q, lBar j j = dc) ∧
      (∀ j k : Fin Q, j ≠ k → lBar j k ≠ dc) ∧
      (∀ p₁ p₂ : Fin Q × Fin Q, p₁.1 ≠ p₁.2 → p₂.1 ≠ p₂.2 →
        lBar p₁.1 p₁.2 = lBar p₂.1 p₂.2 → p₁ = p₂) := Iff.rfl
/-- Off-diagonal visibility index set $\overline{\mathcal{V}}_0 = \{\bar{l}(j, k) : j \ne k\}$. -/
def offDiagVisIndexSet [DecidableEq ι] (lBar : Fin Q → Fin Q → ι) : Finset ι :=
  ((Finset.univ : Finset (Fin Q)).offDiag).image (fun jk ↦ lBar jk.1 jk.2)
/-- Definitional unfolding of `offDiagVisIndexSet`. -/
lemma offDiagVisIndexSet_def [DecidableEq ι] (lBar : Fin Q → Fin Q → ι) : offDiagVisIndexSet lBar =
      ((Finset.univ : Finset (Fin Q)).offDiag).image (fun jk ↦ lBar jk.1 jk.2) := rfl
@[simp, grind =]
lemma mem_offDiagVisIndexSet_iff [DecidableEq ι] {lBar : Fin Q → Fin Q → ι} {q : ι} :
    q ∈ offDiagVisIndexSet lBar ↔ ∃ j k : Fin Q, j ≠ k ∧ lBar j k = q := by
  simp only [offDiagVisIndexSet_def, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ,
    true_and, Prod.exists]
lemma HasDistinctOnGridVisibilities.injOn_offDiag {dc : ι} {lBar : Fin Q → Fin Q → ι}
    (h : HasDistinctOnGridVisibilities dc lBar) :
    Set.InjOn (fun jk : Fin Q × Fin Q ↦ lBar jk.1 jk.2)
      ((Finset.univ : Finset (Fin Q)).offDiag : Set (Fin Q × Fin Q)) := by
  intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_coe, Finset.mem_offDiag] at hp₁ hp₂
  exact h.2.2 p₁ p₂ hp₁.2.2 hp₂.2.2 heq
/-- Under `HasDistinctOnGridVisibilities dc lBar`, $|\overline{\mathcal{V}}_0| = Q(Q - 1)$. -/
theorem HasDistinctOnGridVisibilities.card_offDiagVisIndexSet [DecidableEq ι]
    {dc : ι} {lBar : Fin Q → Fin Q → ι} (h : HasDistinctOnGridVisibilities dc lBar) :
    (offDiagVisIndexSet lBar).card = Q * (Q - 1) := by
  rw [offDiagVisIndexSet_def, Finset.card_image_of_injOn h.injOn_offDiag,
    Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, Nat.mul_one]
/-- Under `HasDistinctOnGridVisibilities dc lBar`, `dc` is not in $\overline{\mathcal{V}}_0$. -/
theorem HasDistinctOnGridVisibilities.dc_notMem_offDiagVisIndexSet [DecidableEq ι]
    {dc : ι} {lBar : Fin Q → Fin Q → ι} (h : HasDistinctOnGridVisibilities dc lBar) :
    dc ∉ offDiagVisIndexSet lBar := by
  rw [mem_offDiagVisIndexSet_iff]; rintro ⟨j, k, hjk, heq⟩; exact h.2.1 j k hjk heq
/-- Matrix-shaping operator $\mathcal{T}(\boldsymbol{u}) \in \mathbb{C}^{Q \times Q}$ placing
$u_{\mathrm{dc}}$ on the diagonal and $u_{\bar{l}(j, k)}$ on off-diagonal entries $(j, k)$. -/
def shapingOp (dc : ι) (lBar : Fin Q → Fin Q → ι) (u : ι → ℂ) : Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.of fun j k ↦ if j = k then u dc else u (lBar j k)
/-- Definitional unfolding of `shapingOp`. -/
lemma shapingOp_def (dc : ι) (lBar : Fin Q → Fin Q → ι) (u : ι → ℂ) :
    shapingOp dc lBar u = Matrix.of fun j k ↦ if j = k then u dc else u (lBar j k) := rfl
@[simp, grind =]
lemma shapingOp_apply (dc : ι) (lBar : Fin Q → Fin Q → ι) (u : ι → ℂ) (j k : Fin Q) :
    shapingOp dc lBar u j k = if j = k then u dc else u (lBar j k) := rfl
lemma shapingOp_diag (dc : ι) (lBar : Fin Q → Fin Q → ι) (u : ι → ℂ) (j : Fin Q) :
    shapingOp dc lBar u j j = u dc := by simp
lemma shapingOp_offDiag (dc : ι) (lBar : Fin Q → Fin Q → ι) (u : ι → ℂ) {j k : Fin Q}
    (hjk : j ≠ k) : shapingOp dc lBar u j k = u (lBar j k) := by simp [hjk]
/-- Discrete interferometric matrix $\varpi\,\mathcal{T}(\boldsymbol{u})$. -/
noncomputable def discreteInterferoMatrix (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι)
    (u : ι → ℂ) : Matrix (Fin Q) (Fin Q) ℂ := (ϖ : ℂ) • shapingOp dc lBar u
/-- Definitional unfolding of `discreteInterferoMatrix`. -/
lemma discreteInterferoMatrix_def (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι) (u : ι → ℂ) :
    discreteInterferoMatrix ϖ dc lBar u = (ϖ : ℂ) • shapingOp dc lBar u := rfl
@[simp, grind =] lemma discreteInterferoMatrix_apply (ϖ : ℝ) (dc : ι) (lBar : Fin Q → Fin Q → ι)
    (u : ι → ℂ) (j k : Fin Q) : discreteInterferoMatrix ϖ dc lBar u j k =
      (ϖ : ℂ) * (if j = k then u dc else u (lBar j k)) := rfl
/-- Restricted squared $\ell_2$ norm $\|\boldsymbol{R}_{\mathcal{S}} \boldsymbol{u}\|_2^2$. -/
noncomputable def restrictedCNormSq (S : Finset ι) (u : ι → ℂ) : ℝ := ∑ l ∈ S, ‖u l‖ ^ 2
/-- Definitional unfolding of `restrictedCNormSq`. -/
lemma restrictedCNormSq_def (S : Finset ι) (u : ι → ℂ) :
    restrictedCNormSq S u = ∑ l ∈ S, ‖u l‖ ^ 2 := rfl
lemma restrictedCNormSq_nonneg (S : Finset ι) (u : ι → ℂ) : 0 ≤ restrictedCNormSq S u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp, grind =]
lemma restrictedCNormSq_zero (S : Finset ι) : restrictedCNormSq S (0 : ι → ℂ) = 0 := by
  simp [restrictedCNormSq_def]
private lemma sum_offDiag_pair_eq {α : Type*} [AddCommMonoid α] (g : Fin Q → Fin Q → α) :
    (∑ j : Fin Q, ∑ k : Fin Q, if j = k then 0 else g j k) =
      ∑ jk ∈ (Finset.univ : Finset (Fin Q)).offDiag, g jk.1 jk.2 := by
  have hoff : (Finset.univ : Finset (Fin Q)).offDiag =
      (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun jk ↦ jk.1 ≠ jk.2) := by
    ext jk; simp [Finset.mem_offDiag]
  rw [hoff, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j = k <;> simp [hjk]
/-- Under `HasDistinctOnGridVisibilities dc lBar`, the off-diagonal squared Frobenius norm of
$\mathcal{T}(\boldsymbol{u})$ equals $\|\boldsymbol{R}_{\overline{\mathcal{V}}_0} u\|_2^2$. -/
theorem HasDistinctOnGridVisibilities.sum_offDiag_norm_sq_shapingOp [DecidableEq ι]
    {dc : ι} {lBar : Fin Q → Fin Q → ι} (h : HasDistinctOnGridVisibilities dc lBar) (u : ι → ℂ) :
    (∑ j : Fin Q, ∑ k : Fin Q, if j = k then (0 : ℝ) else ‖shapingOp dc lBar u j k‖ ^ 2) =
      restrictedCNormSq (offDiagVisIndexSet lBar) u := by
  rw [restrictedCNormSq_def, offDiagVisIndexSet_def, Finset.sum_image h.injOn_offDiag,
    ← sum_offDiag_pair_eq (fun j k ↦ ‖u (lBar j k)‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j = k <;> simp [hjk]
/-- Frobenius-to-$\ell_2$ norm equivalence: under `HasDistinctOnGridVisibilities dc lBar`,
$u_{\mathrm{dc}} = 0$, and $\varpi \ne 0$,
$\varpi^{-2} \|\varpi\,\mathcal{T}(u)\|_F^2 = \|R_{\overline{\mathcal{V}}_0} u\|_2^2$. -/
theorem HasDistinctOnGridVisibilities.inv_sq_mul_frobNormSq_discreteInterferoMatrix [DecidableEq ι]
    {dc : ι} {lBar : Fin Q → Fin Q → ι} (h : HasDistinctOnGridVisibilities dc lBar)
    {ϖ : ℝ} (hϖ : ϖ ≠ 0) {u : ι → ℂ} (hdc : u dc = 0) :
    (1 / ϖ ^ 2) * (∑ j : Fin Q, ∑ k : Fin Q, ‖discreteInterferoMatrix ϖ dc lBar u j k‖ ^ 2) =
      restrictedCNormSq (offDiagVisIndexSet lBar) u := by
  rw [← h.sum_offDiag_norm_sq_shapingOp u]
  have hentry (j k : Fin Q) : ‖discreteInterferoMatrix ϖ dc lBar u j k‖ ^ 2 =
        ϖ ^ 2 * (if j = k then (0 : ℝ) else ‖shapingOp dc lBar u j k‖ ^ 2) := by
    by_cases hjk : j = k
    · subst hjk; simp [hdc]
    · simp [hjk, mul_pow, Complex.norm_real, sq_abs]
  simp_rw [hentry, ← Finset.mul_sum]; field_simp [hϖ]
/-- Off-diagonal visibility multiplicity
$W_{q, q} = |\{(j, k) : j \ne k \wedge \bar{l}(j, k) = q\}|$. -/
def visMultiplicity [DecidableEq ι] (lBar : Fin Q → Fin Q → ι) (q : ι) : ℕ :=
  (((Finset.univ : Finset (Fin Q)).offDiag).filter (fun jk ↦ lBar jk.1 jk.2 = q)).card
/-- Definitional unfolding of `visMultiplicity`. -/
lemma visMultiplicity_def [DecidableEq ι] (lBar : Fin Q → Fin Q → ι) (q : ι) :
    visMultiplicity lBar q =
      (((Finset.univ : Finset (Fin Q)).offDiag).filter (fun jk ↦ lBar jk.1 jk.2 = q)).card := rfl
/-- Visibility multiplicity identity: the off-diagonal squared Frobenius norm of
$\mathcal{T}(u)$ equals $\sum_{q \in \overline{\mathcal{V}}_0} W_{q, q} |u_q|^2$. -/
theorem sum_offDiag_norm_sq_eq_sum_visMultiplicity [DecidableEq ι]
    (lBar : Fin Q → Fin Q → ι) (u : ι → ℂ) :
    (∑ jk ∈ (Finset.univ : Finset (Fin Q)).offDiag, ‖u (lBar jk.1 jk.2)‖ ^ 2) =
      ∑ q ∈ offDiagVisIndexSet lBar, (visMultiplicity lBar q : ℝ) * ‖u q‖ ^ 2 := by
  rw [offDiagVisIndexSet_def,
    ← Finset.sum_fiberwise_of_maps_to (g := fun jk : Fin Q × Fin Q ↦ lBar jk.1 jk.2)
      (fun _ ↦ Finset.mem_image_of_mem _)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hcongr :
      (∑ jk ∈ ((Finset.univ : Finset (Fin Q)).offDiag).filter (fun jk ↦ lBar jk.1 jk.2 = q),
        ‖u (lBar jk.1 jk.2)‖ ^ 2) =
      (∑ _jk ∈ ((Finset.univ : Finset (Fin Q)).offDiag).filter (fun jk ↦ lBar jk.1 jk.2 = q),
        ‖u q‖ ^ 2) :=
    Finset.sum_congr rfl fun jk hjk ↦ by rw [(Finset.mem_filter.mp hjk).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, visMultiplicity_def]
end ShapingOpAndVisibilities

/-! ### 3. Assumptions A.4–A.5, Sparse Injectivity, and Constant-Vector Basis Obstruction -/

section VisibilityRIPAndLimitations
variable {ι : Type*} [Fintype ι]
/-- Visibility sampling squared norm $N \sum_{l \in V_0} |(\boldsymbol{F} \boldsymbol{v})_l|^2$. -/
noncomputable def visibilitySampleNormSq (F : Matrix ι ι ℂ) (V₀ : Finset ι) (v : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * ∑ l ∈ V₀, ‖(F *ᵥ fun i ↦ (v i : ℂ)) l‖ ^ 2
/-- Definitional unfolding of `visibilitySampleNormSq`. -/
lemma visibilitySampleNormSq_def (F : Matrix ι ι ℂ) (V₀ : Finset ι) (v : ι → ℝ) :
    visibilitySampleNormSq F V₀ v =
      (Fintype.card ι : ℝ) * ∑ l ∈ V₀, ‖(F *ᵥ fun i ↦ (v i : ℂ)) l‖ ^ 2 := rfl
lemma visibilitySampleNormSq_eq_card_mul_restrictedCNormSq (F : Matrix ι ι ℂ) (V₀ : Finset ι)
    (v : ι → ℝ) : visibilitySampleNormSq F V₀ v =
      (Fintype.card ι : ℝ) * restrictedCNormSq V₀ (F *ᵥ fun i ↦ (v i : ℂ)) := rfl
lemma visibilitySampleNormSq_nonneg (F : Matrix ι ι ℂ) (V₀ : Finset ι) (v : ι → ℝ) :
    0 ≤ visibilitySampleNormSq F V₀ v :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp, grind =] lemma visibilitySampleNormSq_zero (F : Matrix ι ι ℂ) (V₀ : Finset ι) :
    visibilitySampleNormSq F V₀ 0 = 0 := by
  have h0 : (fun i : ι ↦ ((0 : ι → ℝ) i : ℂ)) = 0 := by ext i; simp
  rw [visibilitySampleNormSq_def, h0, Matrix.mulVec_zero]; simp
/-- Visibility-sampling $\mathrm{RIP}_{\ell_2/\ell_2}(\Sigma_K, \delta)$: $\delta > 0$, $V_0$ is
nonempty, and for every $v \in \Sigma_K$,
$(1 - \delta)\|v\|_2^2 \le |V_0|^{-1} \|\boldsymbol{\Phi} v\|_2^2 \le (1 + \delta)\|v\|_2^2$. -/
def HasVisibilityRIP (F : Matrix ι ι ℂ) (V₀ : Finset ι) (K : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ V₀.Nonempty ∧ ∀ v : ι → ℝ, Matrix.IsSparseVec K v →
    (1 - δ) * Matrix.vecL2NormSq v ≤ (V₀.card : ℝ)⁻¹ * visibilitySampleNormSq F V₀ v ∧
      (V₀.card : ℝ)⁻¹ * visibilitySampleNormSq F V₀ v ≤ (1 + δ) * Matrix.vecL2NormSq v
/-- Definitional unfolding of `HasVisibilityRIP`. -/
lemma hasVisibilityRIP_def (F : Matrix ι ι ℂ) (V₀ : Finset ι) (K : ℕ) (δ : ℝ) :
    HasVisibilityRIP F V₀ K δ = (0 < δ ∧ V₀.Nonempty ∧ ∀ v : ι → ℝ, Matrix.IsSparseVec K v →
      (1 - δ) * Matrix.vecL2NormSq v ≤ (V₀.card : ℝ)⁻¹ * visibilitySampleNormSq F V₀ v ∧
        (V₀.card : ℝ)⁻¹ * visibilitySampleNormSq F V₀ v ≤ (1 + δ) * Matrix.vecL2NormSq v) := rfl
@[simp, grind =] lemma hasVisibilityRIP_iff {F : Matrix ι ι ℂ} {V₀ : Finset ι} {K : ℕ} {δ : ℝ} :
    HasVisibilityRIP F V₀ K δ ↔ 0 < δ ∧ V₀.Nonempty ∧ ∀ v : ι → ℝ, Matrix.IsSparseVec K v →
      (1 - δ) * Matrix.vecL2NormSq v ≤ (V₀.card : ℝ)⁻¹ * visibilitySampleNormSq F V₀ v ∧
        (V₀.card : ℝ)⁻¹ * visibilitySampleNormSq F V₀ v ≤ (1 + δ) * Matrix.vecL2NormSq v := Iff.rfl
lemma HasVisibilityRIP.nonempty {F : Matrix ι ι ℂ} {V₀ : Finset ι} {K : ℕ} {δ : ℝ}
    (h : HasVisibilityRIP F V₀ K δ) : V₀.Nonempty := h.2.1
lemma HasVisibilityRIP.mono {F : Matrix ι ι ℂ} {V₀ : Finset ι} {K₁ K₂ : ℕ} {δ : ℝ}
    (hK : K₁ ≤ K₂) (h : HasVisibilityRIP F V₀ K₂ δ) : HasVisibilityRIP F V₀ K₁ δ :=
  ⟨h.1, h.2.1, fun v hv ↦ h.2.2 v (hv.mono hK)⟩
omit [Fintype ι] in private lemma isSparseVec_sub {K₁ K₂ : ℕ} {v₁ v₂ : ι → ℝ}
    (hv₁ : Matrix.IsSparseVec K₁ v₁) (hv₂ : Matrix.IsSparseVec K₂ v₂) :
    Matrix.IsSparseVec (K₁ + K₂) (v₁ - v₂) := by
  classical
  rcases hv₁ with ⟨S₁, hS₁, h0₁⟩; rcases hv₂ with ⟨S₂, hS₂, h0₂⟩
  refine ⟨S₁ ∪ S₂, (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS₁ hS₂), fun j hj ↦ ?_⟩
  rw [Finset.mem_union, not_or] at hj; simp [h0₁ j hj.1, h0₂ j hj.2]
/-- Sparse visibility injectivity: under $\mathrm{RIP}_{\ell_2/\ell_2}(\Sigma_{2K}, \delta)$ with
$\delta < 1$, any two $K$-sparse images whose Fourier transforms agree on $V_0$ are equal. -/
theorem HasVisibilityRIP.eq_of_forall_mem_mulVec_eq
    {F : Matrix ι ι ℂ} {V₀ : Finset ι} {K : ℕ} {δ : ℝ}
    (hrip : HasVisibilityRIP F V₀ (2 * K) δ) (hδ : δ < 1)
    {v₁ v₂ : ι → ℝ} (hv₁ : Matrix.IsSparseVec K v₁) (hv₂ : Matrix.IsSparseVec K v₂)
    (heq : ∀ l ∈ V₀, (F *ᵥ fun i ↦ (v₁ i : ℂ)) l = (F *ᵥ fun i ↦ (v₂ i : ℂ)) l) : v₁ = v₂ := by
  have hsp : Matrix.IsSparseVec (2 * K) (v₁ - v₂) := by rw [two_mul]; exact isSparseVec_sub hv₁ hv₂
  have hvis0 : visibilitySampleNormSq F V₀ (v₁ - v₂) = 0 := by
    rw [visibilitySampleNormSq_def]
    have hcast : (fun i : ι ↦ ((v₁ - v₂) i : ℂ)) =
        (fun i ↦ (v₁ i : ℂ)) - (fun i ↦ (v₂ i : ℂ)) := by ext i; simp
    have hsum0 : (∑ l ∈ V₀, ‖(F *ᵥ fun i ↦ ((v₁ - v₂) i : ℂ)) l‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [hcast, Matrix.mulVec_sub, Pi.sub_apply, heq l hl, sub_self, norm_zero,
          zero_pow two_ne_zero]
    rw [hsum0, mul_zero]
  have hL := (hrip.2.2 (v₁ - v₂) hsp).1; rw [hvis0, mul_zero] at hL
  have hsq0 : Matrix.vecL2NormSq (v₁ - v₂) = 0 := by
    nlinarith [Matrix.vecL2NormSq_nonneg (v₁ - v₂)]
  exact sub_eq_zero.mp (Matrix.vecL2NormSq_eq_zero_iff.mp hsq0)
/-- Under $\mathrm{RIP}_{\ell_2/\ell_2}(\Sigma_{2K}, \delta)$ on `offDiagVisIndexSet lBar` with
$\delta < 1$, $K$-sparse images with equal shaped interferometric matrices are equal. -/
theorem HasVisibilityRIP.eq_of_shapingOp_eq [DecidableEq ι] {Q : ℕ}
    {dc : ι} {lBar : Fin Q → Fin Q → ι} {F : Matrix ι ι ℂ} {K : ℕ} {δ : ℝ}
    (hrip : HasVisibilityRIP F (offDiagVisIndexSet lBar) (2 * K) δ) (hδ : δ < 1)
    {v₁ v₂ : ι → ℝ} (hv₁ : Matrix.IsSparseVec K v₁) (hv₂ : Matrix.IsSparseVec K v₂)
    (hT : shapingOp dc lBar (F *ᵥ fun i ↦ (v₁ i : ℂ)) =
      shapingOp dc lBar (F *ᵥ fun i ↦ (v₂ i : ℂ))) :
    v₁ = v₂ := by
  refine hrip.eq_of_forall_mem_mulVec_eq hδ hv₁ hv₂ fun l hl ↦ ?_
  rcases mem_offDiagVisIndexSet_iff.mp hl with ⟨j, k, hjk, rfl⟩
  have hjk_eq := congrFun (congrFun hT j) k
  rwa [shapingOp_offDiag dc lBar _ hjk, shapingOp_offDiag dc lBar _ hjk] at hjk_eq
omit [Fintype ι] in private lemma isSparseVec_single [DecidableEq ι] (i₀ : ι) (c : ℝ) :
    Matrix.IsSparseVec 1 (Pi.single i₀ c : ι → ℝ) := by
  refine ⟨{i₀}, by simp, fun j hj ↦ ?_⟩; rw [Finset.mem_singleton] at hj; simp [hj]
private lemma vecL2NormSq_single [DecidableEq ι] (i₀ : ι) (c : ℝ) :
    Matrix.vecL2NormSq (Pi.single i₀ c : ι → ℝ) = c ^ 2 := by
  rw [Matrix.vecL2NormSq_def, Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ i₀)).elim
/-- Nullspace-column invariance: if column $i_0$ of $\boldsymbol{\Psi}$ maps outside $V_0$ under
$\boldsymbol{F}$, adding $\lambda \boldsymbol{e}_{i_0}$ leaves `visibilitySampleNormSq` unchanged.
-/
theorem visibilitySampleNormSq_add_smul_single_eq [DecidableEq ι]
    (F : Matrix ι ι ℂ) (Ψ : Matrix ι ι ℝ) (V₀ : Finset ι) (i₀ : ι) (hdc_col : ∀ l ∈ V₀,
      ((F * Ψ.map Complex.ofReal) *ᵥ fun i ↦ ((Pi.single i₀ (1 : ℝ) : ι → ℝ) i : ℂ)) l = 0)
    (lam : ℝ) (w : ι → ℝ) : visibilitySampleNormSq (F * Ψ.map Complex.ofReal) V₀
      (lam • (Pi.single i₀ (1 : ℝ) : ι → ℝ) + w) =
      visibilitySampleNormSq (F * Ψ.map Complex.ofReal) V₀ w := by
  rw [visibilitySampleNormSq_def, visibilitySampleNormSq_def]; congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hcast : (fun i : ι ↦ ((lam • (Pi.single i₀ (1 : ℝ) : ι → ℝ) + w) i : ℂ)) =
        (lam : ℂ) • (fun i ↦ ((Pi.single i₀ (1 : ℝ) : ι → ℝ) i : ℂ)) +
          fun i ↦ (w i : ℂ) := by ext i; simp
  rw [hcast, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    hdc_col l hl, smul_zero, zero_add]
/-- Sparsifying-basis obstruction on $\Sigma_1$: if column $i_0$ of $\boldsymbol{\Psi}$ maps outside
$V_0$, visibility sampling fails $\mathrm{RIP}_{\ell_2/\ell_2}(\Sigma_1, \delta)$ ($\delta < 1$). -/
theorem not_hasVisibilityRIP_one_of_dc_col [DecidableEq ι]
    {F : Matrix ι ι ℂ} {Ψ : Matrix ι ι ℝ} {V₀ : Finset ι} (i₀ : ι) (hdc_col : ∀ l ∈ V₀,
      ((F * Ψ.map Complex.ofReal) *ᵥ fun i ↦ ((Pi.single i₀ (1 : ℝ) : ι → ℝ) i : ℂ)) l = 0)
    {δ : ℝ} (hδ : δ < 1) : ¬ HasVisibilityRIP (F * Ψ.map Complex.ofReal) V₀ 1 δ := by
  intro hrip; have hL := (hrip.2.2 (Pi.single i₀ (1 : ℝ)) (isSparseVec_single i₀ 1)).1
  have hvis0 : visibilitySampleNormSq (F * Ψ.map Complex.ofReal) V₀ (Pi.single i₀ (1 : ℝ)) = 0 := by
    simpa using visibilitySampleNormSq_add_smul_single_eq F Ψ V₀ i₀ hdc_col 1 0
  rw [hvis0, mul_zero, vecL2NormSq_single, one_pow, mul_one] at hL; linarith
/-- Sparsifying-basis obstruction on $\Sigma_K$ ($K \ge 1$): if column $i_0$ of $\boldsymbol{\Psi}$
maps outside $V_0$, visibility sampling fails $\mathrm{RIP}_{\ell_2/\ell_2}(\Sigma_K, \delta)$. -/
theorem not_hasVisibilityRIP_of_dc_col [DecidableEq ι]
    {F : Matrix ι ι ℂ} {Ψ : Matrix ι ι ℝ} {V₀ : Finset ι} (i₀ : ι) (hdc_col : ∀ l ∈ V₀,
      ((F * Ψ.map Complex.ofReal) *ᵥ fun i ↦ ((Pi.single i₀ (1 : ℝ) : ι → ℝ) i : ℂ)) l = 0)
    {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : δ < 1) :
    ¬ HasVisibilityRIP (F * Ψ.map Complex.ofReal) V₀ K δ :=
  fun hrip ↦ not_hasVisibilityRIP_one_of_dc_col i₀ hdc_col hδ (hrip.mono hK)
end VisibilityRIPAndLimitations

/-! ### 4. $\mathrm{RIP}_{\ell_2/\ell_1}$, $\mathrm{BPDN}_{\ell_1}$, Proposition 1, and Lasso -/

section RIPL2L1AndBPDN
variable {ι : Type*} [Fintype ι] {M : ℕ}
/-- **$\mathrm{RIP}_{\ell_2/\ell_1}(\Sigma_k, \mathsf{m}_k, \mathsf{M}_k)$**: for $v \in \Sigma_k$,
$\mathsf{m}_k \|v\|_2 \le M^{-1} \|\mathcal{B}(v)\|_1 \le \mathsf{M}_k \|v\|_2$. -/
def HasRIPL2L1 (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (k : ℕ) (m_k M_k : ℝ) : Prop :=
  0 < m_k ∧ m_k < M_k ∧ ∀ v : ι → ℝ, Matrix.IsSparseVec k v →
    m_k * Matrix.vecL2Norm v ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ∧
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ≤ M_k * Matrix.vecL2Norm v
/-- Definitional unfolding of `HasRIPL2L1`. -/
lemma hasRIPL2L1_def (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (k : ℕ) (m_k M_k : ℝ) :
    HasRIPL2L1 B k m_k M_k = (0 < m_k ∧ m_k < M_k ∧ ∀ v : ι → ℝ, Matrix.IsSparseVec k v →
      m_k * Matrix.vecL2Norm v ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ∧
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ≤ M_k * Matrix.vecL2Norm v) := rfl
@[simp, grind =] lemma hasRIPL2L1_iff {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {k : ℕ} {m_k M_k : ℝ} :
    HasRIPL2L1 B k m_k M_k ↔ 0 < m_k ∧ m_k < M_k ∧ ∀ v : ι → ℝ, Matrix.IsSparseVec k v →
      m_k * Matrix.vecL2Norm v ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ∧
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ≤ M_k * Matrix.vecL2Norm v := Iff.rfl
lemma HasRIPL2L1.m_pos {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {k : ℕ} {m_k M_k : ℝ}
    (h : HasRIPL2L1 B k m_k M_k) : 0 < m_k := h.1
lemma HasRIPL2L1.m_lt_M {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {k : ℕ} {m_k M_k : ℝ}
    (h : HasRIPL2L1 B k m_k M_k) : m_k < M_k := h.2.1
lemma HasRIPL2L1.M_pos {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {k : ℕ} {m_k M_k : ℝ}
    (h : HasRIPL2L1 B k m_k M_k) : 0 < M_k := h.1.trans h.2.1
lemma HasRIPL2L1.lower_bound {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {k : ℕ} {m_k M_k : ℝ}
    (h : HasRIPL2L1 B k m_k M_k) {v : ι → ℝ} (hv : Matrix.IsSparseVec k v) :
    m_k * Matrix.vecL2Norm v ≤ (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) := (h.2.2 v hv).1
lemma HasRIPL2L1.upper_bound {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {k : ℕ} {m_k M_k : ℝ}
    (h : HasRIPL2L1 B k m_k M_k) {v : ι → ℝ} (hv : Matrix.IsSparseVec k v) :
    (M : ℝ)⁻¹ * Matrix.vecL1Norm (B v) ≤ M_k * Matrix.vecL2Norm v := (h.2.2 v hv).2
lemma HasRIPL2L1.mono {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {k₁ k₂ : ℕ} {m_k M_k : ℝ}
    (hk : k₁ ≤ k₂) (h : HasRIPL2L1 B k₂ m_k M_k) : HasRIPL2L1 B k₁ m_k M_k :=
  ⟨h.1, h.2.1, fun v hv ↦ h.2.2 v (hv.mono hk)⟩
/-- **$\mathrm{BPDN}_{\ell_1}$ solution**: $\tilde{\boldsymbol{f}}$ minimizes $\|\boldsymbol{v}\|_1$
subject to $\|\boldsymbol{y}^{\mathrm{c}} - \mathcal{B}(\boldsymbol{v})\|_1 \le \varepsilon$. -/
def IsBPDNL1Solution (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (y_c : Fin M → ℝ) (ε : ℝ)
    (f_tilde : ι → ℝ) : Prop :=
  Matrix.vecL1Norm (y_c - B f_tilde) ≤ ε ∧
    ∀ v : ι → ℝ, Matrix.vecL1Norm (y_c - B v) ≤ ε → Matrix.vecL1Norm f_tilde ≤ Matrix.vecL1Norm v
/-- Definitional unfolding of `IsBPDNL1Solution`. -/
lemma isBPDNL1Solution_def (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (y_c : Fin M → ℝ) (ε : ℝ)
    (f_tilde : ι → ℝ) :
    IsBPDNL1Solution B y_c ε f_tilde = (Matrix.vecL1Norm (y_c - B f_tilde) ≤ ε ∧
      ∀ v : ι → ℝ, Matrix.vecL1Norm (y_c - B v) ≤ ε →
        Matrix.vecL1Norm f_tilde ≤ Matrix.vecL1Norm v) := rfl
@[simp, grind =]
lemma isBPDNL1Solution_iff {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {y_c : Fin M → ℝ} {ε : ℝ}
    {f_tilde : ι → ℝ} : IsBPDNL1Solution B y_c ε f_tilde ↔ Matrix.vecL1Norm (y_c - B f_tilde) ≤ ε ∧
      ∀ v : ι → ℝ, Matrix.vecL1Norm (y_c - B v) ≤ ε →
        Matrix.vecL1Norm f_tilde ≤ Matrix.vecL1Norm v := Iff.rfl
/-- $\mathrm{BPDN}_{\ell_1}$ constant $C_0 = \frac{2 + \sqrt{2}}{\gamma} \mathsf{M}_{K'} + 2$. -/
noncomputable def bpdnConstC0 (M_K' γ : ℝ) : ℝ := ((2 + Real.sqrt 2) / γ) * M_K' + 2
/-- Definitional unfolding of `bpdnConstC0`. -/
lemma bpdnConstC0_def (M_K' γ : ℝ) : bpdnConstC0 M_K' γ = ((2 + Real.sqrt 2) / γ) * M_K' + 2 := rfl
/-- $\mathrm{BPDN}_{\ell_1}$ noise constant $D_0 = (2 + \sqrt{2}) / \gamma$. -/
noncomputable def bpdnConstD0 (γ : ℝ) : ℝ := (2 + Real.sqrt 2) / γ
/-- Definitional unfolding of `bpdnConstD0`. -/
lemma bpdnConstD0_def (γ : ℝ) : bpdnConstD0 γ = (2 + Real.sqrt 2) / γ := rfl
/-- Reloaded constant $C_0 = 2(\sqrt{2} + 1)(\mathsf{M}_{K'} / \mathsf{m}_{K+K'}) + 2$. -/
noncomputable def bpdnReloadedC0 (m_KK' M_K' : ℝ) : ℝ := 2 * (Real.sqrt 2 + 1) * (M_K' / m_KK') + 2
/-- Definitional unfolding of `bpdnReloadedC0`. -/
lemma bpdnReloadedC0_def (m_KK' M_K' : ℝ) :
    bpdnReloadedC0 m_KK' M_K' = 2 * (Real.sqrt 2 + 1) * (M_K' / m_KK') + 2 := rfl
/-- Reloaded noise constant $D_0 = 4(\sqrt{2} + 1) / \mathsf{m}_{K+K'}$. -/
noncomputable def bpdnReloadedD0 (m_KK' : ℝ) : ℝ := 4 * (Real.sqrt 2 + 1) / m_KK'
/-- Definitional unfolding of `bpdnReloadedD0`. -/
lemma bpdnReloadedD0_def (m_KK' : ℝ) : bpdnReloadedD0 m_KK' = 4 * (Real.sqrt 2 + 1) / m_KK' := rfl
lemma bpdnConstD0_eq_bpdnReloadedD0 {m_KK' : ℝ} (hm : m_KK' ≠ 0) :
    bpdnConstD0 ((2 * Real.sqrt 2)⁻¹ * m_KK') = bpdnReloadedD0 m_KK' := by
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [bpdnConstD0_def, bpdnReloadedD0_def]
  have h2 : (2 : ℝ) + Real.sqrt 2 = Real.sqrt 2 * (Real.sqrt 2 + 1) := by
    nlinarith [Real.sq_sqrt zero_le_two]
  rw [h2]; field_simp [hm, hsq2]; rw [Real.sq_sqrt zero_le_two]; ring

/-! #### Appendix B helper lemmas for Proposition 1 -/

private lemma vecL1Norm_sub_le {J : Type*} [Fintype J] (u v : J → ℝ) :
    Matrix.vecL1Norm (u - v) ≤ Matrix.vecL1Norm u + Matrix.vecL1Norm v := by
  rw [sub_eq_add_neg]
  exact (Matrix.vecL1Norm_add_le u (-v)).trans_eq (by rw [Matrix.vecL1Norm_neg])
omit [Fintype ι] in private lemma vecRestrict_list_sum_apply [DecidableEq ι] (h : ι → ℝ) :
    ∀ L : List (Finset ι), L.Pairwise Disjoint → ∀ j : ι,
      (L.map (fun S ↦ Matrix.vecRestrict S h)).sum j = if ∃ S ∈ L, j ∈ S then h j else 0
  | [], _, j => by simp
  | S :: rest, hpair, j => by
      rw [List.pairwise_cons] at hpair
      rw [List.map_cons, List.sum_cons, Pi.add_apply, Matrix.vecRestrict_apply,
        vecRestrict_list_sum_apply h rest hpair.2 j]
      by_cases hjS : j ∈ S
      · have hnot : ¬ ∃ S' ∈ rest, j ∈ S' := fun ⟨S', hS', hjS'⟩ ↦
          Finset.disjoint_left.mp (hpair.1 S' hS') hjS hjS'
        simp [hjS, hnot]
      · simp [hjS]
private lemma vecL2Norm_list_sum_le (L : List (ι → ℝ)) :
    Matrix.vecL2Norm L.sum ≤ (L.map Matrix.vecL2Norm).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact (Matrix.vecL2Norm_add_le x xs.sum).trans (add_le_add le_rfl ih)
omit [Fintype ι] in
private lemma exists_top_subset_of_finset [DecidableEq ι] (s : ℕ) (h : ι → ℝ) (R : Finset ι) :
    ∃ S : Finset ι, S ⊆ R ∧ S.card = min s R.card ∧ ∀ i ∈ S, ∀ j ∈ R \ S, |h j| ≤ |h i| := by
  obtain ⟨S, hS⟩ := Matrix.exists_isTopMagnitudeSupport s (fun i : R ↦ h i.1)
  obtain ⟨hScard, hSmax⟩ := Matrix.isTopMagnitudeSupport_iff.mp hS
  refine ⟨S.map (Function.Embedding.subtype _), fun x hx ↦ ?_, ?_, fun i hi j hj ↦ ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
  · rw [Finset.card_map, hScard, Fintype.card_coe]
  · rcases Finset.mem_map.mp hi with ⟨a, haS, rfl⟩; rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjS⟩
    exact hSmax a haS ⟨j, hjR⟩ fun hm ↦ hjS (Finset.mem_map.mpr ⟨⟨j, hjR⟩, hm, rfl⟩)
private lemma exists_decreasing_block_partition [DecidableEq ι] {s : ℕ} (hs : 0 < s)
    (h : ι → ℝ) (R : Finset ι) :
    ∃ L : List (Finset ι), (∀ S ∈ L, S ⊆ R ∧ S.card ≤ s) ∧ L.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ S ∈ L, j ∈ S) ∧
      (L.tail.map fun S ↦ Matrix.vecL2Norm (Matrix.vecRestrict S h)).sum ≤
        Matrix.vecL1NormOn R h / Real.sqrt s := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
      by_cases hR : R = ∅
      · exact ⟨[], by simp [hR], List.Pairwise.nil, by simp [hR], by simp [hR]⟩
      by_cases hle : R.card ≤ s
      · refine ⟨[R], fun S hS ↦ ?_, List.pairwise_singleton _ _, fun j hj ↦ ⟨R, by simp, hj⟩,
          div_nonneg (Matrix.vecL1NormOn_nonneg R h) (Real.sqrt_nonneg _)⟩
        rw [List.mem_singleton.mp hS]; exact ⟨Finset.Subset.rfl, hle⟩
      have hlt : s < R.card := Nat.lt_of_not_ge hle
      obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_subset_of_finset s h R
      have hB₁_eq : B₁.card = s := by rw [hB₁_card, min_eq_left hlt.le]
      set R' := R \ B₁
      have hR'_card : R'.card < k := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega
      have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega)
      obtain ⟨L', hL'_sub, hL'_disj, hL'_cov, hL'_sum⟩ := ih R'.card hR'_card R' rfl
      cases L' with
      | nil =>
          obtain ⟨j₀, hj₀⟩ := hR'_ne
          rcases hL'_cov j₀ hj₀ with ⟨_, hmem, _⟩; exact (List.not_mem_nil hmem).elim
      | cons B₂ rest =>
          have hB₂_sub : B₂ ⊆ R' := (hL'_sub B₂ (List.mem_cons_self ..)).1
          have hB₂_card : B₂.card ≤ s := (hL'_sub B₂ (List.mem_cons_self ..)).2
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
          have hB₂_le : Matrix.vecL2Norm (Matrix.vecRestrict B₂ h) ≤
              Matrix.vecL1NormOn B₁ h / Real.sqrt s := by
            have hpt : ∀ j ∈ B₂, |h j| ≤ Matrix.vecL1NormOn B₁ h / s := fun j hj ↦ by
              rw [le_div_iff₀ hs_pos]
              have hsum := Finset.card_nsmul_le_sum B₁ (fun i ↦ |h i|) |h j| fun i hi ↦
                hB₁_max i hi j (hB₂_sub hj)
              simp only [nsmul_eq_mul, hB₁_eq] at hsum; rw [Matrix.vecL1NormOn_def]; linarith
            have hsq : Matrix.vecL2NormSq (Matrix.vecRestrict B₂ h) ≤
                (Matrix.vecL1NormOn B₁ h / Real.sqrt s) ^ 2 := by
              rw [Matrix.vecL2NormSq_vecRestrict, div_pow, Real.sq_sqrt hs_pos.le]
              calc ∑ j ∈ B₂, h j ^ 2
                _ ≤ ∑ _j ∈ B₂, (Matrix.vecL1NormOn B₁ h / s) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
                      rw [← sq_abs (h j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
                _ = B₂.card * (Matrix.vecL1NormOn B₁ h / s) ^ 2 := by simp
                _ ≤ s * (Matrix.vecL1NormOn B₁ h / s) ^ 2 :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB₂_card) (sq_nonneg _)
                _ = (Matrix.vecL1NormOn B₁ h) ^ 2 / s := by field_simp [hs_pos.ne']
            rw [Matrix.vecL2Norm_def]; exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (div_nonneg (Matrix.vecL1NormOn_nonneg B₁ h) (Real.sqrt_nonneg _)))
          refine ⟨B₁ :: B₂ :: rest, fun S hS ↦ ?_, List.pairwise_cons.mpr ⟨fun S hS ↦ ?_, hL'_disj⟩,
            fun j hj ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hS with rfl | hS'
            · exact ⟨hB₁_sub, hB₁_eq.le⟩
            · exact ⟨(hL'_sub S hS').1.trans Finset.sdiff_subset, (hL'_sub S hS').2⟩
          · exact Finset.disjoint_left.mpr fun j hjB₁ hjS ↦
              (Finset.mem_sdiff.mp ((hL'_sub S hS).1 hjS)).2 hjB₁
          · by_cases hjB₁ : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
            · obtain ⟨S, hS, hjS⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
              exact ⟨S, List.mem_cons_of_mem _ hS, hjS⟩
          · have hsplit : Matrix.vecL1NormOn B₁ h + Matrix.vecL1NormOn R' h =
                Matrix.vecL1NormOn R h := by
              rw [Matrix.vecL1NormOn_def, Matrix.vecL1NormOn_def, Matrix.vecL1NormOn_def,
                ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
            rw [List.tail_cons, List.map_cons, List.sum_cons]; rw [List.tail_cons] at hL'_sum
            exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])
private lemma bpdn_cone_bound (T₀ : Finset ι) {f f_tilde : ι → ℝ}
    (hl1 : Matrix.vecL1Norm f_tilde ≤ Matrix.vecL1Norm f) :
    Matrix.vecL1NormCompl T₀ (f_tilde - f) ≤
      2 * Matrix.vecL1NormCompl T₀ f + Matrix.vecL1NormOn T₀ (f_tilde - f) := by
  classical
  have h1 := Matrix.vecL1NormOn_sub_le T₀ f f_tilde
  rw [show f - f_tilde = -(f_tilde - f) by abel, Matrix.vecL1NormOn_neg] at h1
  have h2 := Matrix.vecL1NormOn_sub_le T₀ᶜ (f_tilde - f) (-f)
  rw [Matrix.vecL1NormOn_neg, show (f_tilde - f) - (-f) = f_tilde by abel,
    ← Matrix.vecL1NormCompl_eq_vecL1NormOn_compl, ← Matrix.vecL1NormCompl_eq_vecL1NormOn_compl,
    ← Matrix.vecL1NormCompl_eq_vecL1NormOn_compl] at h2
  linarith [Matrix.vecL1NormOn_add_vecL1NormCompl T₀ f,
    Matrix.vecL1NormOn_add_vecL1NormCompl T₀ f_tilde]
private lemma bpdn_tail_decomposition [DecidableEq ι] {K' : ℕ} (hK' : 0 < K')
    (T₀ : Finset ι) (h : ι → ℝ) : ∃ (T₁ : Finset ι) (tail : List (Finset ι)),
      Disjoint T₀ T₁ ∧ T₁.card ≤ K' ∧ (∀ S ∈ tail, S.card ≤ K') ∧
      h = Matrix.vecRestrict (T₀ ∪ T₁) h + (tail.map fun S ↦ Matrix.vecRestrict S h).sum ∧
      (tail.map fun S ↦ Matrix.vecL2Norm (Matrix.vecRestrict S h)).sum ≤
        Matrix.vecL1NormCompl T₀ h / Real.sqrt K' := by
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ := exists_decreasing_block_partition hK' h T₀ᶜ
  set T₁ := L.headD ∅; set tail := L.tail
  have hT₁_sub : T₁ ⊆ T₀ᶜ := by
    cases L with | nil => exact Finset.empty_subset _ | cons S _ => exact (hL_sub S (by simp)).1
  have hT₁_card : T₁.card ≤ K' := by
    cases L with | nil => simp [T₁] | cons S _ => exact (hL_sub S (by simp)).2
  have hdisj01 : Disjoint T₀ T₁ :=
    Finset.disjoint_right.mpr fun j hj₁ ↦ Finset.mem_compl.mp (hT₁_sub hj₁)
  refine ⟨T₁, tail, hdisj01, hT₁_card, fun S hS ↦ ?_, ?_, ?_⟩
  · cases L with
    | nil => exact (List.not_mem_nil hS).elim
    | cons _ _ => exact (hL_sub S (List.mem_cons_of_mem _ hS)).2
  · have hL_eq : Matrix.vecRestrict T₀ᶜ h = (L.map fun S ↦ Matrix.vecRestrict S h).sum := by
      ext j; rw [vecRestrict_list_sum_apply h L hL_disj j, Matrix.vecRestrict_apply]
      by_cases hj : j ∈ T₀ᶜ
      · simp [hj, hL_cov j hj]
      · have hnot : ¬ ∃ S ∈ L, j ∈ S := fun ⟨S, hS, hjS⟩ ↦ hj ((hL_sub S hS).1 hjS); simp [hj, hnot]
    have hsplit : Matrix.vecRestrict (T₀ ∪ T₁) h =
        Matrix.vecRestrict T₀ h + Matrix.vecRestrict T₁ h := by
      ext j; by_cases hj0 : j ∈ T₀ <;> by_cases hj1 : j ∈ T₁ <;>
        first | exact (Finset.disjoint_left.mp hdisj01 hj0 hj1).elim | simp [hj0, hj1]
    have hht : (L.map fun S ↦ Matrix.vecRestrict S h).sum =
        Matrix.vecRestrict T₁ h + (tail.map fun S ↦ Matrix.vecRestrict S h).sum := by
      cases L <;> simp [T₁, tail]
    nth_rw 1 [← Matrix.vecRestrict_add_compl T₀ h]; rw [hL_eq, hht, ← add_assoc, ← hsplit]
  · rwa [Matrix.vecL1NormCompl_eq_vecL1NormOn_compl]
private lemma inv_mul_vecL1Norm_map_sum_le [DecidableEq ι]
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K' : ℕ} {m_K' M_K' : ℝ}
    (hRIP_K' : HasRIPL2L1 B K' m_K' M_K') (h : ι → ℝ) :
    ∀ (tail : List (Finset ι)), (∀ S ∈ tail, S.card ≤ K') →
      (M : ℝ)⁻¹ * Matrix.vecL1Norm (B ((tail.map fun S ↦ Matrix.vecRestrict S h).sum)) ≤
        M_K' * (tail.map fun S ↦ Matrix.vecL2Norm (Matrix.vecRestrict S h)).sum
  | [], _ => by simp
  | S :: rest, hcard => by
      have hM_nn : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
      rw [List.map_cons, List.sum_cons, map_add, List.map_cons, List.sum_cons, mul_add]
      have htri := mul_le_mul_of_nonneg_left (Matrix.vecL1Norm_add_le (B (Matrix.vecRestrict S h))
          (B ((rest.map fun S' ↦ Matrix.vecRestrict S' h).sum))) hM_nn
      rw [mul_add] at htri
      exact htri.trans (add_le_add (hRIP_K'.upper_bound
          ((Matrix.isSparseVec_vecRestrict S h).mono (hcard S (List.mem_cons_self ..))))
        (inv_mul_vecL1Norm_map_sum_le hRIP_K' h rest
          (fun S' hS' ↦ hcard S' (List.mem_cons_of_mem _ hS'))))
private lemma vecL2Norm_sub_le_master [DecidableEq ι]
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K K' : ℕ} {m_K' M_K' m_KK' M_KK' γ' ε : ℝ}
    {f f_tilde : ι → ℝ} {y_c : Fin M → ℝ} (hM : 0 < M) (hK'_pos : 0 < K')
    (hRIP_K' : HasRIPL2L1 B K' m_K' M_K') (hRIP_KK' : HasRIPL2L1 B (K + K') m_KK' M_KK')
    (hγ'_pos : 0 < γ') (hγ'_le : γ' ≤ m_KK' - M_K' * (Real.sqrt K / Real.sqrt K'))
    (hf_feas : Matrix.vecL1Norm (y_c - B f) ≤ ε)
    (hft_feas : Matrix.vecL1Norm (y_c - B f_tilde) ≤ ε)
    (hl1 : Matrix.vecL1Norm f_tilde ≤ Matrix.vecL1Norm f) : Matrix.vecL2Norm (f - f_tilde) ≤
      (2 * (1 + Real.sqrt K / Real.sqrt K') / γ' * M_K' + 2) *
          (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
        (2 * (1 + Real.sqrt K / Real.sqrt K') / γ') * (ε / (M : ℝ)) := by
  have hK'_rpos : (0 : ℝ) < Real.sqrt K' := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK'_pos)
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set T₀ := Classical.choose (Matrix.exists_isTopMagnitudeSupport K f)
  have hT₀_card : T₀.card ≤ K := (Matrix.isTopMagnitudeSupport_iff.mp
      (Classical.choose_spec (Matrix.exists_isTopMagnitudeSupport K f))).1.le.trans
      (min_le_left K (Fintype.card ι))
  set e₀ := Matrix.vecL1NormCompl T₀ f; set h : ι → ℝ := f_tilde - f
  have hfK_eq : Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) = e₀ := by
    rw [Matrix.bestSparseApprox_def, Matrix.vecL1Norm_sub_vecRestrict]
  obtain ⟨T₁, tail, hdisj01, hT₁_card, htail_card, hdecomp, hL_sum⟩ :=
    bpdn_tail_decomposition hK'_pos T₀ h
  set H₀₁ := Matrix.vecL2Norm (Matrix.vecRestrict (T₀ ∪ T₁) h)
  set h₀ := Matrix.vecL2Norm (Matrix.vecRestrict T₀ h)
  set S_tail := (tail.map fun S ↦ Matrix.vecL2Norm (Matrix.vecRestrict S h)).sum
  have hh₀_le_H₀₁ : h₀ ≤ H₀₁ := by
    dsimp only [h₀, H₀₁]; rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def,
      Matrix.vecL2NormSq_vecRestrict, Matrix.vecL2NormSq_vecRestrict]
    exact Real.sqrt_le_sqrt
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ sq_nonneg _)
  have heq2 : Matrix.vecL1NormCompl T₀ h ≤ 2 * e₀ + Real.sqrt K * h₀ := by
    have hcone := bpdn_cone_bound T₀ hl1
    have hcs : Matrix.vecL1NormOn T₀ h ≤ Real.sqrt K * h₀ := by
      rw [← Matrix.vecL1NormOn_vecRestrict T₀ h]
      exact (Matrix.vecL1NormOn_le_sqrt_card_mul_vecL2Norm T₀ _).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hT₀_card))
          (Matrix.vecL2Norm_nonneg _))
    linarith
  have heq3 : S_tail ≤ 2 * (e₀ / Real.sqrt K') + (Real.sqrt K / Real.sqrt K') * H₀₁ := by
    have h1 := hL_sum.trans (div_le_div_of_nonneg_right heq2 hK'_rpos.le)
    have h2 := mul_le_mul_of_nonneg_left hh₀_le_H₀₁ (by positivity : 0 ≤ Real.sqrt K / Real.sqrt K')
    linarith [show (2 * e₀ + Real.sqrt K * h₀) / Real.sqrt K' =
      2 * (e₀ / Real.sqrt K') + (Real.sqrt K / Real.sqrt K') * h₀ by ring]
  have hBh_le : (M : ℝ)⁻¹ * Matrix.vecL1Norm (B h) ≤ 2 * (ε / (M : ℝ)) := by
    have h1 := vecL1Norm_sub_le (y_c - B f) (y_c - B f_tilde)
    rw [show (y_c - B f) - (y_c - B f_tilde) = B h by simp only [h, map_sub]; abel] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : Matrix.vecL1Norm (B h) ≤ 2 * ε)
      (inv_nonneg.mpr hM_rpos.le)
    linarith [show (M : ℝ)⁻¹ * (2 * ε) = 2 * (ε / (M : ℝ)) by ring]
  have hsp01 : Matrix.IsSparseVec (K + K') (Matrix.vecRestrict (T₀ ∪ T₁) h) := by
    refine (Matrix.isSparseVec_vecRestrict (T₀ ∪ T₁) h).mono ?_
    rw [Finset.card_union_of_disjoint hdisj01]; exact Nat.add_le_add hT₀_card hT₁_card
  have hB01_lower : m_KK' * H₀₁ ≤ _ := hRIP_KK'.lower_bound hsp01
  have hBtail_upper : _ ≤ M_K' * S_tail := inv_mul_vecL1Norm_map_sum_le hRIP_K' h tail htail_card
  have hB01_le_Bh_add_tail : (M : ℝ)⁻¹ * Matrix.vecL1Norm (B (Matrix.vecRestrict (T₀ ∪ T₁) h)) ≤
        (M : ℝ)⁻¹ * Matrix.vecL1Norm (B h) +
          (M : ℝ)⁻¹ * Matrix.vecL1Norm (B ((tail.map fun S ↦ Matrix.vecRestrict S h).sum)) := by
    have htri := vecL1Norm_sub_le (B h) (B ((tail.map fun S ↦ Matrix.vecRestrict S h).sum))
    rw [← map_sub, sub_eq_of_eq_add hdecomp] at htri
    linarith [mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hM_rpos.le)]
  have hH₀₁_bound : H₀₁ ≤ (2 / γ') * (ε / (M : ℝ) + M_K' * (e₀ / Real.sqrt K')) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ'_pos]
    have hM_S_tail := mul_le_mul_of_nonneg_left heq3 hRIP_K'.M_pos.le
    have hcoeff : H₀₁ * γ' ≤ (m_KK' - M_K' * (Real.sqrt K / Real.sqrt K')) * H₀₁ := by
      rw [mul_comm H₀₁ γ']; exact mul_le_mul_of_nonneg_right hγ'_le (Matrix.vecL2Norm_nonneg _)
    linarith
  have htri_total : Matrix.vecL2Norm (f - f_tilde) ≤
        (1 + Real.sqrt K / Real.sqrt K') * H₀₁ + 2 * (e₀ / Real.sqrt K') := by
    rw [Matrix.vecL2Norm_sub_comm]
    have hsum_le := vecL2Norm_list_sum_le (tail.map fun S ↦ Matrix.vecRestrict S h)
    rw [List.map_map] at hsum_le
    have htri1 : Matrix.vecL2Norm h ≤ H₀₁ + S_tail := by
      have h1 := (Matrix.vecL2Norm_add_le (Matrix.vecRestrict (T₀ ∪ T₁) h)
        ((tail.map fun S ↦ Matrix.vecRestrict S h).sum)).trans (add_le_add le_rfl hsum_le)
      rwa [← hdecomp] at h1
    linarith
  have hstep := mul_le_mul_of_nonneg_left hH₀₁_bound
    (by positivity : 0 ≤ 1 + Real.sqrt K / Real.sqrt K')
  rw [hfK_eq]; linarith [show (1 + Real.sqrt K / Real.sqrt K') *
    ((2 / γ') * (ε / (M : ℝ) + M_K' * (e₀ / Real.sqrt K'))) + 2 * (e₀ / Real.sqrt K') =
    (2 * (1 + Real.sqrt K / Real.sqrt K') / γ' * M_K' + 2) * (e₀ / Real.sqrt K') +
    (2 * (1 + Real.sqrt K / Real.sqrt K') / γ') * (ε / (M : ℝ)) by ring]
private lemma vecL2Norm_sub_le_of_l1_le [DecidableEq ι]
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K K' : ℕ} {m_K' M_K' m_KK' M_KK' γ ε : ℝ}
    {f f_tilde : ι → ℝ} {y_c : Fin M → ℝ} (hM : 0 < M) (hKK' : 2 * K < K')
    (hRIP_K' : HasRIPL2L1 B K' m_K' M_K') (hRIP_KK' : HasRIPL2L1 B (K + K') m_KK' M_KK')
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (Real.sqrt 2)⁻¹ * m_KK' - M_K' * (Real.sqrt K / Real.sqrt K'))
    (hf_feas : Matrix.vecL1Norm (y_c - B f) ≤ ε)
    (hft_feas : Matrix.vecL1Norm (y_c - B f_tilde) ≤ ε)
    (hl1 : Matrix.vecL1Norm f_tilde ≤ Matrix.vecL1Norm f) : Matrix.vecL2Norm (f - f_tilde) ≤
      bpdnConstC0 M_K' γ * (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
        bpdnConstD0 γ * (ε / (M : ℝ)) := by
  have hK'_pos := Nat.lt_of_le_of_lt (Nat.zero_le _) hKK'
  have hK'_rpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK'_pos)
  have hsq2_pos := Real.sqrt_pos.mpr zero_lt_two
  have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have hγ_le' : γ ≤ m_KK' - M_K' * (Real.sqrt K / Real.sqrt K') := by
    have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1_le_sq2) hRIP_KK'.m_pos.le; linarith
  have hratio_le : Real.sqrt K / Real.sqrt K' ≤ (Real.sqrt 2)⁻¹ := by
    rw [div_le_iff₀ hK'_rpos, le_inv_mul_iff₀ hsq2_pos, ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hKK'.le)
  have hD_le : 2 * (1 + Real.sqrt K / Real.sqrt K') / γ ≤ bpdnConstD0 γ := by
    rw [bpdnConstD0_def]; refine div_le_div_of_nonneg_right ?_ hγ_pos.le
    have h2_inv : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      field_simp [hsq2_pos.ne']; exact (Real.sq_sqrt zero_le_two).symm
    linarith
  have hC_le : 2 * (1 + Real.sqrt K / Real.sqrt K') / γ * M_K' + 2 ≤ bpdnConstC0 M_K' γ :=
    add_le_add (mul_le_mul_of_nonneg_right hD_le hRIP_K'.M_pos.le) le_rfl
  have hε_nn := (Matrix.vecL1Norm_nonneg _).trans hf_feas
  exact (vecL2Norm_sub_le_master hM hK'_pos hRIP_K' hRIP_KK' hγ_pos hγ_le'
    hf_feas hft_feas hl1).trans (add_le_add
      (mul_le_mul_of_nonneg_right hC_le (div_nonneg (Matrix.vecL1Norm_nonneg _) hK'_rpos.le))
      (mul_le_mul_of_nonneg_right hD_le (div_nonneg hε_nn (Nat.cast_nonneg M))))
/-- Tight $\ell_2/\ell_1$ instance optimality of $\mathrm{BPDN}_{\ell_1}$: under $M, K' > 0$,
$\mathrm{RIP}_{\ell_2/\ell_1}$ at $K'$ and $K + K'$,
$\mathsf{m}_{K+K'} - \mathsf{M}_{K'} \frac{\sqrt{K}}{\sqrt{K'}} \ge \gamma' > 0$, and
$\boldsymbol{y}^{\mathrm{c}} = \mathcal{B}(\boldsymbol{f}) + \boldsymbol{n}^{\mathrm{c}}$ with
$\|\boldsymbol{n}^{\mathrm{c}}\|_1 \le \varepsilon$, every $\mathrm{BPDN}_{\ell_1}$ solution
$\tilde{\boldsymbol{f}}$ satisfies the unrelaxed instance-optimality bound. -/
theorem vecL2Norm_sub_le_of_isBPDNL1Solution_master [DecidableEq ι]
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K K' : ℕ} {m_K' M_K' m_KK' M_KK' γ' ε : ℝ}
    {f f_tilde : ι → ℝ} {y_c n_c : Fin M → ℝ} (hM : 0 < M) (hK'_pos : 0 < K')
    (hRIP_K' : HasRIPL2L1 B K' m_K' M_K') (hRIP_KK' : HasRIPL2L1 B (K + K') m_KK' M_KK')
    (hγ'_pos : 0 < γ') (hγ'_le : γ' ≤ m_KK' - M_K' * (Real.sqrt K / Real.sqrt K'))
    (hy_c : y_c = B f + n_c) (hn_c : Matrix.vecL1Norm n_c ≤ ε)
    (hsol : IsBPDNL1Solution B y_c ε f_tilde) : Matrix.vecL2Norm (f - f_tilde) ≤
      (2 * (1 + Real.sqrt K / Real.sqrt K') / γ' * M_K' + 2) *
          (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
        (2 * (1 + Real.sqrt K / Real.sqrt K') / γ') * (ε / (M : ℝ)) := by
  have hf_feas : Matrix.vecL1Norm (y_c - B f) ≤ ε := by rwa [hy_c, add_sub_cancel_left]
  exact vecL2Norm_sub_le_master hM hK'_pos hRIP_K' hRIP_KK' hγ'_pos hγ'_le
    hf_feas hsol.1 (hsol.2 f hf_feas)
/-- Instance optimality of $\mathrm{BPDN}_{\ell_1}$: under $M > 0$, $K' > 2K$,
$\mathrm{RIP}_{\ell_2/\ell_1}$ at $K'$ and $K + K'$,
$\frac{1}{\sqrt{2}} \mathsf{m}_{K+K'} - \mathsf{M}_{K'} \frac{\sqrt{K}}{\sqrt{K'}} \ge \gamma > 0$,
and $\boldsymbol{y}^{\mathrm{c}} = \mathcal{B}(\boldsymbol{f}) + \boldsymbol{n}^{\mathrm{c}}$ with
$\|\boldsymbol{n}^{\mathrm{c}}\|_1 \le \varepsilon$, every $\mathrm{BPDN}_{\ell_1}$ solution
$\tilde{\boldsymbol{f}}$ satisfies $\|\boldsymbol{f} - \tilde{\boldsymbol{f}}\|_2 \le
C_0 \|\boldsymbol{f} - \boldsymbol{f}_K\|_1 / \sqrt{K'} + D_0 \varepsilon / M$. -/
theorem vecL2Norm_sub_le_of_isBPDNL1Solution [DecidableEq ι]
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K K' : ℕ} {m_K' M_K' m_KK' M_KK' γ ε : ℝ}
    {f f_tilde : ι → ℝ} {y_c n_c : Fin M → ℝ} (hM : 0 < M) (hKK' : 2 * K < K')
    (hRIP_K' : HasRIPL2L1 B K' m_K' M_K') (hRIP_KK' : HasRIPL2L1 B (K + K') m_KK' M_KK')
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (Real.sqrt 2)⁻¹ * m_KK' - M_K' * (Real.sqrt K / Real.sqrt K'))
    (hy_c : y_c = B f + n_c) (hn_c : Matrix.vecL1Norm n_c ≤ ε)
    (hsol : IsBPDNL1Solution B y_c ε f_tilde) : Matrix.vecL2Norm (f - f_tilde) ≤
      bpdnConstC0 M_K' γ * (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
        bpdnConstD0 γ * (ε / (M : ℝ)) := by
  have hf_feas : Matrix.vecL1Norm (y_c - B f) ≤ ε := by rwa [hy_c, add_sub_cancel_left]
  exact vecL2Norm_sub_le_of_l1_le hM hKK' hRIP_K' hRIP_KK' hγ_pos hγ_le
    hf_feas hsol.1 (hsol.2 f hf_feas)
private lemma reloaded_gamma_pos {m_KK' : ℝ} (hm : 0 < m_KK') :
    0 < (2 * Real.sqrt 2)⁻¹ * m_KK' := by positivity
private theorem reloaded_gamma_le {K K' : ℕ} {m_KK' M_K' : ℝ} (hm : 0 < m_KK') (hM : 0 < M_K')
    (hK' : 8 * (M_K' / m_KK') ^ 2 * (K : ℝ) < (K' : ℝ)) : (2 * Real.sqrt 2)⁻¹ * m_KK' ≤
      (Real.sqrt 2)⁻¹ * m_KK' - M_K' * (Real.sqrt K / Real.sqrt K') := by
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := lt_of_le_of_lt (by positivity) hK'
  have hsqrtK'_pos : 0 < Real.sqrt K' := Real.sqrt_pos.mpr hK'_pos
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsub : (Real.sqrt 2)⁻¹ * m_KK' - (2 * Real.sqrt 2)⁻¹ * m_KK' =
        (2 * Real.sqrt 2)⁻¹ * m_KK' := by field_simp [hsq2_pos.ne']; ring
  suffices h : M_K' * (Real.sqrt K / Real.sqrt K') ≤ (2 * Real.sqrt 2)⁻¹ * m_KK' by linarith
  rw [mul_div_assoc', div_le_iff₀ hsqrtK'_pos, inv_mul_eq_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have hsq_lhs : (M_K' * Real.sqrt K * (2 * Real.sqrt 2)) ^ 2 = 8 * M_K' ^ 2 * (K : ℝ) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), Real.sq_sqrt zero_le_two]; ring
  rw [hsq_lhs, mul_pow, Real.sq_sqrt hK'_pos.le]
  have hmul := (mul_lt_mul_of_pos_left hK' (sq_pos_of_pos hm)).le
  have hsimp : m_KK' ^ 2 * (8 * (M_K' / m_KK') ^ 2 * (K : ℝ)) = 8 * M_K' ^ 2 * (K : ℝ) := by
    field_simp [hm.ne']
  linarith
/-- Reloaded $\ell_2/\ell_1$ instance optimality: under $2K < K'$ and
$8 (\mathsf{M}_{K'} / \mathsf{m}_{K+K'})^2 K < K'$, every $\mathrm{BPDN}_{\ell_1}$ solution
satisfies the reloaded bound with constants `bpdnReloadedC0` and `bpdnReloadedD0`. -/
theorem vecL2Norm_sub_le_of_isBPDNL1Solution_reloaded [DecidableEq ι]
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K K' : ℕ} {m_K' M_K' m_KK' M_KK' ε : ℝ}
    {f f_tilde : ι → ℝ} {y_c n_c : Fin M → ℝ} (hM : 0 < M) (hKK' : 2 * K < K')
    (hRIP_K' : HasRIPL2L1 B K' m_K' M_K') (hRIP_KK' : HasRIPL2L1 B (K + K') m_KK' M_KK')
    (hreloaded : 8 * (M_K' / m_KK') ^ 2 * (K : ℝ) < (K' : ℝ))
    (hy_c : y_c = B f + n_c) (hn_c : Matrix.vecL1Norm n_c ≤ ε)
    (hsol : IsBPDNL1Solution B y_c ε f_tilde) : Matrix.vecL2Norm (f - f_tilde) ≤
      bpdnReloadedC0 m_KK' M_K' *
          (Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) / Real.sqrt K') +
        bpdnReloadedD0 m_KK' * (ε / (M : ℝ)) := by
  have hK'_pos := Nat.lt_of_le_of_lt (Nat.zero_le _) hKK'
  have hK'_rpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK'_pos)
  have hf_feas : Matrix.vecL1Norm (y_c - B f) ≤ ε := by rwa [hy_c, add_sub_cancel_left]
  have hε_nn := (Matrix.vecL1Norm_nonneg _).trans hf_feas
  have hm_pos := hRIP_KK'.m_pos; have hM_K'_pos := hRIP_K'.M_pos
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm_le_M : m_KK' ≤ M_K' := by
      have hv₀ : Matrix.vecL2Norm (Pi.single i₀ (1 : ℝ)) = 1 := by
        rw [Matrix.vecL2Norm_def, vecL2NormSq_single, one_pow, Real.sqrt_one]
      have hL := hRIP_KK'.lower_bound ((isSparseVec_single i₀ 1).mono (by omega))
      have hU := hRIP_K'.upper_bound ((isSparseVec_single i₀ 1).mono (by omega))
      rw [hv₀, mul_one] at hL hU; exact hL.trans hU
    have hMr_le : M_K' * (Real.sqrt K / Real.sqrt K') ≤ (2 * Real.sqrt 2)⁻¹ * m_KK' := by
      have hγ := reloaded_gamma_le hm_pos hM_K'_pos hreloaded
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      linarith [show (Real.sqrt 2)⁻¹ * m_KK' - (2 * Real.sqrt 2)⁻¹ * m_KK' =
        (2 * Real.sqrt 2)⁻¹ * m_KK' by field_simp [hsq2]; ring]
    have hr_le : Real.sqrt K / Real.sqrt K' ≤ (2 * Real.sqrt 2)⁻¹ := by
      have h2 := (mul_le_mul_of_nonneg_right hm_le_M (by positivity)).trans hMr_le
      rw [mul_comm (2 * Real.sqrt 2)⁻¹ m_KK'] at h2; exact le_of_mul_le_mul_left h2 hm_pos
    have hrad_ineq : 1 + (2 * Real.sqrt 2)⁻¹ ≤ (Real.sqrt 2 + 1) * (1 - (2 * Real.sqrt 2)⁻¹) := by
      have hsq2_pos := Real.sqrt_pos.mpr zero_lt_two
      have hlt := (Real.sqrt_lt_sqrt zero_le_two (by norm_num : (2 : ℝ) < 2 ^ 2)).trans_eq
        (Real.sqrt_sq zero_le_two)
      have hdiff : ((Real.sqrt 2 + 1) * (1 - (2 * Real.sqrt 2)⁻¹) - (1 + (2 * Real.sqrt 2)⁻¹)) *
          (2 * Real.sqrt 2) = 2 - Real.sqrt 2 := by
        field_simp [hsq2_pos.ne']; nlinarith [Real.sq_sqrt zero_le_two]
      linarith [pos_of_mul_pos_left (by linarith : 0 < ((Real.sqrt 2 + 1) *
        (1 - (2 * Real.sqrt 2)⁻¹) - (1 + (2 * Real.sqrt 2)⁻¹)) * (2 * Real.sqrt 2)) (by positivity)]
    have h1_sub_pos : 0 < 1 - (2 * Real.sqrt 2)⁻¹ := by
      nlinarith [show (0 : ℝ) < 1 + (2 * Real.sqrt 2)⁻¹ by positivity,
        show (0 : ℝ) < Real.sqrt 2 + 1 by positivity]
    set γ' := (1 - (2 * Real.sqrt 2)⁻¹) * m_KK'; have hγ'_pos := mul_pos h1_sub_pos hm_pos
    have hγ'_le : γ' ≤ m_KK' - M_K' * (Real.sqrt K / Real.sqrt K') := by dsimp [γ']; linarith
    have hcoeff_le :
        2 * (1 + Real.sqrt K / Real.sqrt K') / γ' ≤ 2 * (Real.sqrt 2 + 1) / m_KK' := by
      rw [div_le_iff₀ hγ'_pos]
      have heq : 2 * ((Real.sqrt 2 + 1) * (1 - (2 * Real.sqrt 2)⁻¹)) =
          2 * (Real.sqrt 2 + 1) / m_KK' * γ' := by dsimp [γ']; field_simp [hm_pos.ne']
      linarith
    have hC_le :
        2 * (1 + Real.sqrt K / Real.sqrt K') / γ' * M_K' + 2 ≤ bpdnReloadedC0 m_KK' M_K' := by
      rw [bpdnReloadedC0_def]; have hmul := mul_le_mul_of_nonneg_right hcoeff_le hM_K'_pos.le
      linarith [show 2 * (Real.sqrt 2 + 1) / m_KK' * M_K' =
        2 * (Real.sqrt 2 + 1) * (M_K' / m_KK') by ring]
    have hD_le : 2 * (1 + Real.sqrt K / Real.sqrt K') / γ' ≤ bpdnReloadedD0 m_KK' := by
      rw [bpdnReloadedD0_def]; have hnn : 0 ≤ (Real.sqrt 2 + 1) / m_KK' := by positivity
      linarith [show 4 * (Real.sqrt 2 + 1) / m_KK' - 2 * (Real.sqrt 2 + 1) / m_KK' =
        2 * ((Real.sqrt 2 + 1) / m_KK') by ring]
    exact (vecL2Norm_sub_le_master hM hK'_pos hRIP_K' hRIP_KK' hγ'_pos hγ'_le
      hf_feas hsol.1 (hsol.2 f hf_feas)).trans
      (add_le_add
        (mul_le_mul_of_nonneg_right hC_le (div_nonneg (Matrix.vecL1Norm_nonneg _) hK'_rpos.le))
        (mul_le_mul_of_nonneg_right hD_le (by positivity)))
  · have hdiff0 : f - f_tilde = 0 := by ext i; exact (hι ⟨i⟩).elim
    have he0_nn := Matrix.vecL1Norm_nonneg (f - Matrix.bestSparseApprox K f)
    rw [hdiff0, Matrix.vecL2Norm_zero, bpdnReloadedC0_def, bpdnReloadedD0_def]; positivity
/-- Constrained Lasso solution: minimizes $\frac{1}{2} \|y^{\mathrm{c}} - \mathcal{B}(v)\|_2^2$
subject to $\|v\|_1 \le \tau$. -/
def IsConstrainedLassoSolution (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (y_c : Fin M → ℝ) (τ : ℝ)
    (f_tilde : ι → ℝ) : Prop :=
  Matrix.vecL1Norm f_tilde ≤ τ ∧ ∀ v : ι → ℝ, Matrix.vecL1Norm v ≤ τ →
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (y_c - B f_tilde) ≤
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (y_c - B v)
/-- Definitional unfolding of `IsConstrainedLassoSolution`. -/
lemma isConstrainedLassoSolution_def (B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (y_c : Fin M → ℝ) (τ : ℝ)
    (f_tilde : ι → ℝ) :
    IsConstrainedLassoSolution B y_c τ f_tilde = (Matrix.vecL1Norm f_tilde ≤ τ ∧
      ∀ v : ι → ℝ, Matrix.vecL1Norm v ≤ τ → (1 / 2 : ℝ) * Matrix.vecL2NormSq (y_c - B f_tilde) ≤
          (1 / 2 : ℝ) * Matrix.vecL2NormSq (y_c - B v)) := rfl
@[simp, grind =]
lemma isConstrainedLassoSolution_iff {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {y_c : Fin M → ℝ}
    {τ : ℝ} {f_tilde : ι → ℝ} :
    IsConstrainedLassoSolution B y_c τ f_tilde ↔ Matrix.vecL1Norm f_tilde ≤ τ ∧
      ∀ v : ι → ℝ, Matrix.vecL1Norm v ≤ τ → (1 / 2 : ℝ) * Matrix.vecL2NormSq (y_c - B f_tilde) ≤
          (1 / 2 : ℝ) * Matrix.vecL2NormSq (y_c - B v) := Iff.rfl
/-- For noiseless $y^{\mathrm{c}} = \mathcal{B}(f)$ and $\tau \ge \|f\|_1$, any constrained Lasso
solution satisfies $\mathcal{B}(\tilde{f}) = \mathcal{B}(f)$. -/
theorem IsConstrainedLassoSolution.apply_eq
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {f f_tilde : ι → ℝ} {τ : ℝ} (hτ : Matrix.vecL1Norm f ≤ τ)
    (hlasso : IsConstrainedLassoSolution B (B f) τ f_tilde) : B f_tilde = B f := by
  have hle := hlasso.2 f hτ; rw [sub_self, Matrix.vecL2NormSq_zero, mul_zero] at hle
  have hsq0 : Matrix.vecL2NormSq (B f - B f_tilde) = 0 := by
    linarith [Matrix.vecL2NormSq_nonneg (B f - B f_tilde)]
  exact (sub_eq_zero.mp (Matrix.vecL2NormSq_eq_zero_iff.mp hsq0)).symm
/-- Noiseless Lasso to $\mathrm{BPDN}_{\ell_1}$ reduction: if $\tau = \|f\|_1$ and $f$ has minimal
$\ell_1$ norm over $\{v : \mathcal{B}(v) = \mathcal{B}(f)\}$, any constrained Lasso solution solves
$\mathrm{BPDN}_{\ell_1}$ at $\varepsilon = 0$. -/
theorem IsConstrainedLassoSolution.isBPDNL1Solution_zero
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {f f_tilde : ι → ℝ}
    (hlasso : IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) f_tilde)
    (hmin : ∀ v : ι → ℝ, B v = B f → Matrix.vecL1Norm f ≤ Matrix.vecL1Norm v) :
    IsBPDNL1Solution B (B f) 0 f_tilde := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [hlasso.apply_eq le_rfl, sub_self, Matrix.vecL1Norm_zero]
  · have hv0 : Matrix.vecL1Norm (B f - B v) = 0 := le_antisymm hv (Matrix.vecL1Norm_nonneg _)
    have hBv : B v = B f := (sub_eq_zero.mp (Matrix.vecL1Norm_eq_zero_iff.mp hv0)).symm
    exact hlasso.1.trans (hmin v hBv)
/-- Exact noiseless $K$-sparse recovery via constrained Lasso: under $M > 0$, $2K < K'$,
$\mathrm{RIP}_{\ell_2/\ell_1}$ at $K'$ and $K + K'$ with positive margin $\gamma$, and
$f \in \Sigma_K$ ($\tau = \|f\|_1$), any constrained Lasso solution equals $f$. -/
theorem IsConstrainedLassoSolution.eq_of_isSparseVec
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K K' : ℕ} {m_K' M_K' m_KK' M_KK' γ : ℝ} {f f_tilde : ι → ℝ}
    (hM : 0 < M) (hKK' : 2 * K < K') (hRIP_K' : HasRIPL2L1 B K' m_K' M_K')
    (hRIP_KK' : HasRIPL2L1 B (K + K') m_KK' M_KK') (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ (Real.sqrt 2)⁻¹ * m_KK' - M_K' * (Real.sqrt K / Real.sqrt K'))
    (hf_sparse : Matrix.IsSparseVec K f)
    (hlasso : IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) f_tilde) : f_tilde = f := by
  classical
  have hf_feas : Matrix.vecL1Norm (B f - B f) ≤ 0 := by rw [sub_self, Matrix.vecL1Norm_zero]
  have hft_feas : Matrix.vecL1Norm (B f - B f_tilde) ≤ 0 := by
    rw [hlasso.apply_eq le_rfl, sub_self, Matrix.vecL1Norm_zero]
  have hbound := vecL2Norm_sub_le_of_l1_le hM hKK' hRIP_K' hRIP_KK' hγ_pos hγ_le
    hf_feas hft_feas hlasso.1
  have happrox0 : Matrix.vecL1Norm (f - Matrix.bestSparseApprox K f) = 0 := by
    have hle := Matrix.vecL1Norm_sub_bestSparseApprox_le_of_isSparseVec f hf_sparse
    rw [sub_self, Matrix.vecL1Norm_zero] at hle; exact le_antisymm hle (Matrix.vecL1Norm_nonneg _)
  rw [happrox0, zero_div, mul_zero, zero_div, mul_zero, add_zero] at hbound
  have h0 : Matrix.vecL2Norm (f - f_tilde) = 0 := le_antisymm hbound (Matrix.vecL2Norm_nonneg _)
  exact (sub_eq_zero.mp (Matrix.vecL2Norm_eq_zero_iff.mp h0)).symm
/-- Under $M > 0$, $2K < K'$, $\mathrm{RIP}_{\ell_2/\ell_1}$ at $K'$ and $K + K'$ with positive
margin $\gamma$, and $\boldsymbol{f} \in \Sigma_K$, every noiseless constrained Lasso solution with
$\tau = \|\boldsymbol{f}\|_1$ solves $\mathrm{BPDN}_{\ell_1}$ at $\varepsilon = 0$. -/
theorem IsConstrainedLassoSolution.isBPDNL1Solution_zero_of_isSparseVec
    {B : (ι → ℝ) →ₗ[ℝ] (Fin M → ℝ)} {K K' : ℕ} {m_K' M_K' m_KK' M_KK' γ : ℝ} {f f_tilde : ι → ℝ}
    (hM : 0 < M) (hKK' : 2 * K < K') (hRIP_K' : HasRIPL2L1 B K' m_K' M_K')
    (hRIP_KK' : HasRIPL2L1 B (K + K') m_KK' M_KK') (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ (Real.sqrt 2)⁻¹ * m_KK' - M_K' * (Real.sqrt K / Real.sqrt K'))
    (hf_sparse : Matrix.IsSparseVec K f)
    (hlasso : IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) f_tilde) :
    IsBPDNL1Solution B (B f) 0 f_tilde := by
  refine hlasso.isBPDNL1Solution_zero fun v hBv ↦ ?_
  by_contra hlt; push Not at hlt
  have hv_lasso : IsConstrainedLassoSolution B (B f) (Matrix.vecL1Norm f) v := by
    refine ⟨hlt.le, fun w _ ↦ ?_⟩
    rw [hBv, sub_self, Matrix.vecL2NormSq_zero, mul_zero]
    exact mul_nonneg (by norm_num) (Matrix.vecL2NormSq_nonneg _)
  have hveq := hv_lasso.eq_of_isSparseVec hM hKK' hRIP_K' hRIP_KK' hγ_pos hγ_le hf_sparse
  subst hveq; exact lt_irrefl _ hlt
end RIPL2L1AndBPDN
end Papers.arxiv_2306_12698
