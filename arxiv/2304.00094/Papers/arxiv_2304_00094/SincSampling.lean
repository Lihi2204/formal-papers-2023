module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, "Optimal
   density compensation factors for the reconstruction of the Fourier transform of bandlimited
   functions", arXiv:2304.00094, https://arxiv.org/abs/2304.00094. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00094.TrigPoly
public import Papers.arxiv_2304_00094.FourierKernel
public import Papers.arxiv_2304_00094.Bandlimited
public import PaperLib.Analysis.Fourier.ExponentialBasis.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Algebra.Order.Star.Real

import PaperLib.Analysis.Fourier.SpectralMeasure.Lattice
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Sinc Matrix Least Squares, Shannon Sampling, and Triangular Pulse Example

This module formalizes the connection to sinc-based density compensation, the multivariate
Shannon–Whittaker–Kotelnikov sampling expansion, and the two-dimensional tensorized triangular
pulse test function under standard Lean axioms:

1. **Bandlimited extension and nonequispaced sinc matrix (`bandlimitedExt`, `nonequiSincMatrix`,
   `card_mul_nonequiSincMatrix_mul_diagonal_eq_one_iff`, `not_exists_weights_of_sinc_ne_zero`,
   `not_exists_weights_of_card_gt_pow`,
   `equispaced_card_mul_nonequiSincMatrix_mul_diagonal_eq_one`)**: inverse Fourier integral of the
   weighted exponential extension on `halfOpenFreqCube d M`, entrywise characterization of
   `M ^ d • (C_n * diagonal w) = 1`, impossibility of exact diagonal inversion whenever any
   off-diagonal sinc entry is nonzero or `M ^ d < N` inside `centeredCube d`, and an explicit
   positive witness on the equispaced grid for `N = M ^ d`.
2. **Greengard–Lee–Inati least-squares weights (`greengardWeights`, `greengard_denom_ge_one`,
   `greengard_frobenius_norm_sq_eq`, `existsUnique_greengard_frobenius_min`,
   `greengardWeights_eq_pinv`)**: exact Pythagorean completion-of-squares expansion of
   `‖M ^ d • (C_n * diagonal w) - 1‖_F ^ 2`, global existence and uniqueness of the Frobenius
   minimizer, and equivalence with the columnwise Moore–Penrose pseudoinverse formula.
3. **Multivariate Shannon–Whittaker–Kotelnikov sampling (`scaledFreqBasis`,
   `shannon_whittaker_kotelnikov`, `hasSum_sinc_mul_sinc`, `sincRowLp`, `sincOperator`,
   `sincOperator_comp_adjoint_eq_nonequiSincMatrix`)**: dilated orthonormal Hilbert basis on
   `L^2(halfOpenFreqCube d M)`, `L^2`-bandlimited cardinal series expansion, sinc reproducing
   series identity, and operator factorization `C_n = C ∘ C^*`.
4. **Two-dimensional tensorized triangular pulse (`tensorTriangularSpectrum`,
   `tensorTriangularSpatial`, `tensorTriangularC0`, `fourierInv_tensorTriangularSpectrum`,
   `fourier_tensorTriangularSpatial`, `fourier_tensorTriangularSpatial_eq_zero_of_notMem`,
   `periodizeBandlimited_tensorTriangularSpatial`, `reconstr_exact_tensorTriangularSpatial`)**:
   explicit `L^1(ℝ^2) ∩ C₀(ℝ^2)` Fejér-squared test function, its compactly supported bandlimited
   Fourier transform, and its periodization and exact doubled-grid reconstruction.
-/

public section

open scoped ComplexConjugate FourierTransform InnerProductSpace Matrix Pointwise ZeroAtInfty

namespace Papers.arxiv_2304_00094

/-! ### Bandlimited extension and nonequispaced sinc matrix -/

section BandlimitedExtAndSincMatrix

private lemma integrableOn_halfOpenFreqCube_of_continuous {d M : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (hg : Continuous g) :
    MeasureTheory.IntegrableOn g (halfOpenFreqCube d M) := by
  let box : Set (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(M : ℝ) / 2) ((M : ℝ) / 2))
  have hsub : halfOpenFreqCube d M ⊆ box := by
    intro v hv i _
    exact Set.Ico_subset_Icc_self (mem_halfOpenFreqCube_iff.mp hv i)
  have hcompact : IsCompact box :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact (hg.continuousOn.integrableOn_compact hcompact).mono_set hsub

/-- Volume of `halfOpenFreqCube d M` is finite (`≠ ⊤`) for all `d, M : ℕ`. -/
theorem volume_halfOpenFreqCube_ne_top (d M : ℕ) :
    MeasureTheory.volume (halfOpenFreqCube d M) ≠ ⊤ := by
  let box : Set (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-(M : ℝ) / 2) ((M : ℝ) / 2))
  have hsub : halfOpenFreqCube d M ⊆ box := by
    intro v hv i _
    exact Set.Ico_subset_Icc_self (mem_halfOpenFreqCube_iff.mp hv i)
  have hcompact : IsCompact box :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact ((MeasureTheory.measure_mono hsub).trans_lt hcompact.measure_lt_top).ne

/-- Weighted exponential extension `v ↦ ∑ j, w j * y j * exp (-2 * π * i * ⟨v, x j⟩)`
associated with sampling nodes `x`, density compensation weights `w`, and values `y`. -/
@[expose]
noncomputable def bandlimitedExt {d : ℕ} (_M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w y : Fin N → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ j : Fin N, w j * y j * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ v (x j) : ℝ))

/-- Definitional formula for `bandlimitedExt`. -/
theorem bandlimitedExt_def {d : ℕ} (M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w y : Fin N → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    bandlimitedExt M x w y v =
      ∑ j : Fin N, w j * y j * Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ v (x j) : ℝ)) :=
  rfl

/-- Inverse Fourier integral of `bandlimitedExt M x w y` over `halfOpenFreqCube d M` evaluates to
the cardinal sinc sum `∑ j, w j * y j * M ^ d * dSinc ((M * π) • (x j - z))`. -/
theorem integral_bandlimitedExt_mul_exp {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w y : Fin N → ℂ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (∫ v in halfOpenFreqCube d M,
        bandlimitedExt M x w y v *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v z : ℝ))) =
      ∑ j : Fin N, w j * y j *
        (((M ^ d : ℕ) * dSinc ((M * Real.pi) • (x j - z)) : ℝ) : ℂ) := by
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) ↦
      bandlimitedExt M x w y v *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v z : ℝ))) =
      fun v : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin N, (w j * y j) •
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v (z - x j) : ℝ)) := by
    ext v
    rw [bandlimitedExt_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, mul_assoc, ← Complex.exp_add, inner_sub_right]
    congr 2
    push_cast
    ring
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      MeasureTheory.IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) ↦
        (w j * y j) • Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v (z - x j) : ℝ)))
        (halfOpenFreqCube d M) := by
    intro j _
    exact integrableOn_halfOpenFreqCube_of_continuous _ (by fun_prop)
  rw [hfun, MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_smul, integral_halfOpenFreqCube_exp hM (z - x j), smul_eq_mul]
  have hsinc : dSinc ((M * Real.pi) • (z - x j)) = dSinc ((M * Real.pi) • (x j - z)) := by
    rw [← dSinc_neg, ← smul_neg, neg_sub]
  rw [hsinc]

/-- Nonequispaced sinc matrix `C_n = (dSinc ((M * π) • (x j - x s)))_{j, s}` of size `N × N`. -/
@[expose]
noncomputable def nonequiSincMatrix (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j s ↦ dSinc ((M * Real.pi) • (x j - x s))

/-- Definitional formula for `nonequiSincMatrix`. -/
theorem nonequiSincMatrix_def (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    nonequiSincMatrix d M N x = Matrix.of fun j s ↦ dSinc ((M * Real.pi) • (x j - x s)) :=
  rfl

/-- Entrywise evaluation of `nonequiSincMatrix`. -/
@[simp]
theorem nonequiSincMatrix_apply (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (j s : Fin N) :
    nonequiSincMatrix d M N x j s = dSinc ((M * Real.pi) • (x j - x s)) :=
  rfl

/-- Diagonal entries of `nonequiSincMatrix` equal `1`. -/
theorem nonequiSincMatrix_diag (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (j : Fin N) :
    nonequiSincMatrix d M N x j j = 1 := by
  simp [nonequiSincMatrix_apply]

/-- Symmetry of `nonequiSincMatrix`: `C_n s j = C_n j s`. -/
theorem nonequiSincMatrix_symm (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (j s : Fin N) :
    nonequiSincMatrix d M N x s j = nonequiSincMatrix d M N x j s := by
  simp only [nonequiSincMatrix_apply]
  rw [← dSinc_neg, ← smul_neg, neg_sub]

/-- Entrywise characterization of `M ^ d • (nonequiSincMatrix d M N x * diagonal w) = 1`:
each weight `w j` must equal `(M ^ d)⁻¹` and all off-diagonal sinc entries must vanish. -/
theorem card_mul_nonequiSincMatrix_mul_diagonal_eq_one_iff {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    ((M ^ d : ℕ) : ℝ) • (nonequiSincMatrix d M N x * Matrix.diagonal w) = 1 ↔
      (∀ j, w j = ((M ^ d : ℕ) : ℝ)⁻¹) ∧
        (∀ j s, j ≠ s → dSinc ((M * Real.pi) • (x j - x s)) = 0) := by
  have hc : ((M ^ d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero d hM.ne')
  refine ⟨fun h ↦ ?_, fun ⟨hw, hoff⟩ ↦ ?_⟩
  · have hdiag : ∀ j : Fin N, w j = ((M ^ d : ℕ) : ℝ)⁻¹ := by
      intro j
      have hjj := congrFun (congrFun h j) j
      simp only [Matrix.smul_apply, Matrix.mul_diagonal, nonequiSincMatrix_diag, one_mul,
        smul_eq_mul, Matrix.one_apply_eq] at hjj
      exact eq_inv_of_mul_eq_one_right hjj
    refine ⟨hdiag, fun j s hjs ↦ ?_⟩
    have hjs' := congrFun (congrFun h j) s
    simp only [Matrix.smul_apply, Matrix.mul_diagonal, nonequiSincMatrix_apply, smul_eq_mul,
      Matrix.one_apply_ne hjs] at hjs'
    have hws : w s ≠ 0 := by
      rw [hdiag s]
      exact inv_ne_zero hc
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hjs').resolve_left hc)).resolve_right hws
  · ext j s
    rcases eq_or_ne j s with rfl | hjs
    · simp only [Matrix.smul_apply, Matrix.mul_diagonal, nonequiSincMatrix_diag, one_mul,
        smul_eq_mul, hw j, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ hc
    · simp only [Matrix.smul_apply, Matrix.mul_diagonal, nonequiSincMatrix_apply, hoff j s hjs,
        zero_mul, smul_zero, Matrix.one_apply_ne hjs]

/-- If any off-diagonal entry `dSinc ((M * π) • (x j - x s))` (`j ≠ s`) is nonzero, no diagonal
weight matrix `w` can satisfy `M ^ d • (nonequiSincMatrix d M N x * diagonal w) = 1`. -/
theorem not_exists_weights_of_sinc_ne_zero {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hne : ∃ j s, j ≠ s ∧ dSinc ((M * Real.pi) • (x j - x s)) ≠ 0) :
    ¬ ∃ w : Fin N → ℝ,
      ((M ^ d : ℕ) : ℝ) • (nonequiSincMatrix d M N x * Matrix.diagonal w) = 1 := by
  rintro ⟨w, hw⟩
  obtain ⟨j, s, hjs, hsinc⟩ := hne
  exact hsinc (((card_mul_nonequiSincMatrix_mul_diagonal_eq_one_iff hM x w).mp hw).2 j s hjs)

/-- Pigeonhole impossibility: if `0 < M`, `M ^ d < N`, and all nodes `x j` lie in
`centeredCube d`, then no diagonal weight matrix `w` can satisfy
`M ^ d • (nonequiSincMatrix d M N x * diagonal w) = 1`. -/
theorem not_exists_weights_of_card_gt_pow {d M N : ℕ} (hM : 0 < M) (hcard : M ^ d < N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (hx : ∀ j, x j ∈ MeasureTheory.centeredCube d) :
    ¬ ∃ w : Fin N → ℝ,
      ((M ^ d : ℕ) : ℝ) • (nonequiSincMatrix d M N x * Matrix.diagonal w) = 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcell_lt : ∀ (j : Fin N) (i : Fin d),
      Nat.floor ((M : ℝ) * (x j i + 1 / 2)) < M := by
    intro j i
    have hxi := (MeasureTheory.mem_centeredCube_iff.mp (hx j) i)
    have hnonneg : 0 ≤ (M : ℝ) * (x j i + 1 / 2) := by
      have : 0 ≤ x j i + 1 / 2 := by linarith [hxi.1]
      positivity
    have hlt_M : (M : ℝ) * (x j i + 1 / 2) < (M : ℝ) := by
      have : x j i + 1 / 2 < 1 := by linarith [hxi.2]
      calc (M : ℝ) * (x j i + 1 / 2) < (M : ℝ) * 1 := mul_lt_mul_of_pos_left this hM_pos
        _ = (M : ℝ) := mul_one _
    exact (Nat.floor_lt hnonneg).mpr hlt_M
  let cell : Fin N → (Fin d → Fin M) :=
    fun j i ↦ ⟨Nat.floor ((M : ℝ) * (x j i + 1 / 2)), hcell_lt j i⟩
  have hcard' : Fintype.card (Fin d → Fin M) < Fintype.card (Fin N) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  obtain ⟨j, s, hjs, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard'
  refine not_exists_weights_of_sinc_ne_zero hM x ⟨j, s, hjs, ?_⟩
  rw [dSinc_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hfloor_eq : Nat.floor ((M : ℝ) * (x j i + 1 / 2)) =
      Nat.floor ((M : ℝ) * (x s i + 1 / 2)) :=
    congrArg Fin.val (congrFun hcell_eq i)
  set k : ℕ := Nat.floor ((M : ℝ) * (x j i + 1 / 2))
  have hj_nn : 0 ≤ (M : ℝ) * (x j i + 1 / 2) := by
    have : 0 ≤ x j i + 1 / 2 := by linarith [(MeasureTheory.mem_centeredCube_iff.mp (hx j) i).1]
    positivity
  have hs_nn : 0 ≤ (M : ℝ) * (x s i + 1 / 2) := by
    have : 0 ≤ x s i + 1 / 2 := by linarith [(MeasureTheory.mem_centeredCube_iff.mp (hx s) i).1]
    positivity
  have hj_lo : (k : ℝ) ≤ (M : ℝ) * (x j i + 1 / 2) := Nat.floor_le hj_nn
  have hj_hi : (M : ℝ) * (x j i + 1 / 2) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_lo : (k : ℝ) ≤ (M : ℝ) * (x s i + 1 / 2) := hfloor_eq ▸ Nat.floor_le hs_nn
  have hs_hi : (M : ℝ) * (x s i + 1 / 2) < (k : ℝ) + 1 :=
    hfloor_eq ▸ Nat.lt_floor_add_one _
  have hdiff : |(M : ℝ) * (x j i - x s i)| < 1 := by
    have heq : (M : ℝ) * (x j i - x s i) =
        (M : ℝ) * (x j i + 1 / 2) - (M : ℝ) * (x s i + 1 / 2) := by ring
    rw [heq, abs_lt]
    constructor <;> linarith
  have harg : |((M * Real.pi) • (x j - x s)) i| < Real.pi := by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have heq : M * Real.pi * (x j i - x s i) = Real.pi * ((M : ℝ) * (x j i - x s i)) := by ring
    rw [heq, abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |(M : ℝ) * (x j i - x s i)| < Real.pi * 1 :=
          mul_lt_mul_of_pos_left hdiff Real.pi_pos
      _ = Real.pi := mul_one _
  exact (Real.sinc_pos harg).ne'

/-- Positive equispaced grid witness for `N = M ^ d`: on the regular grid in `centeredCube d`,
constant weights `w j = (M ^ d)⁻¹` satisfy
`M ^ d • (nonequiSincMatrix d M (M ^ d) x * diagonal w) = 1`. -/
theorem equispaced_card_mul_nonequiSincMatrix_mul_diagonal_eq_one {d M : ℕ} (hM : 0 < M) :
    ∃ x : Fin (M ^ d) → EuclideanSpace ℝ (Fin d),
      (∀ j, x j ∈ MeasureTheory.centeredCube d) ∧
        ∃ w : Fin (M ^ d) → ℝ,
          ((M ^ d : ℕ) : ℝ) •
            (nonequiSincMatrix d M (M ^ d) x * Matrix.diagonal w) = 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let e : Fin (M ^ d) ≃ (Fin d → Fin M) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let x : Fin (M ^ d) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ WithLp.toLp 2 (fun i : Fin d ↦ -(1 / 2 : ℝ) + ((e j i : ℕ) : ℝ) / (M : ℝ))
  refine ⟨x, fun j i ↦ ?_, fun _ ↦ ((M ^ d : ℕ) : ℝ)⁻¹, ?_⟩
  · simp only [x, Set.mem_Ico]
    have h1 : (0 : ℝ) ≤ ((e j i : ℕ) : ℝ) / (M : ℝ) := by positivity
    have h2 : ((e j i : ℕ) : ℝ) / (M : ℝ) < 1 := by
      rw [div_lt_one hM_pos]
      exact Nat.cast_lt.mpr (e j i).isLt
    exact ⟨by linarith, by linarith⟩
  · rw [card_mul_nonequiSincMatrix_mul_diagonal_eq_one_iff hM]
    refine ⟨fun _ ↦ rfl, fun j s hjs ↦ ?_⟩
    have hejs : e j ≠ e s := fun h ↦ hjs (e.injective h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hejs
    rw [dSinc_def]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    let m : ℤ := ((e j i : ℕ) : ℤ) - ((e s i : ℕ) : ℤ)
    have hm_ne : m ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hi))
    have harg : ((M * Real.pi) • (x j - x s)) i = (m : ℝ) * Real.pi := by
      simp only [x, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, m]
      push_cast
      field_simp [hM_pos.ne']
      ring
    rw [harg, Real.sinc_of_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm_ne) Real.pi_ne_zero),
      Real.sin_int_mul_pi, zero_div]

end BandlimitedExtAndSincMatrix

/-! ### Greengard–Lee–Inati least-squares weights -/

section GreengardLeastSquares

/-- Greengard–Lee–Inati least-squares density compensation weights
`w j = (M ^ d * ∑ s, dSinc ((M * π) • (x j - x s)) ^ 2)⁻¹`. -/
@[expose]
noncomputable def greengardWeights {d : ℕ} (M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) : ℝ :=
  (((M ^ d : ℕ) : ℝ) * ∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2)⁻¹

/-- Definitional formula for `greengardWeights`. -/
theorem greengardWeights_def {d : ℕ} (M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    greengardWeights M x j =
      (((M ^ d : ℕ) : ℝ) * ∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2)⁻¹ :=
  rfl

/-- Each row sum of squared sinc entries is at least `1` (from the diagonal term `s = j`). -/
theorem greengard_denom_ge_one {d : ℕ} (M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    1 ≤ ∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2 := by
  have hle := Finset.single_le_sum (f := fun s : Fin N ↦ dSinc ((M * Real.pi) • (x j - x s)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  simpa using hle

/-- For `0 < M`, every Greengard–Lee–Inati weight is strictly positive. -/
theorem greengardWeights_pos {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    0 < greengardWeights M x j := by
  rw [greengardWeights_def, inv_pos]
  have h1 : (0 : ℝ) < ((M ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hM d)
  have h2 : (0 : ℝ) < ∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2 :=
    lt_of_lt_of_le zero_lt_one (greengard_denom_ge_one M x j)
  exact mul_pos h1 h2

open scoped Matrix.Norms.Frobenius in
private lemma real_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma col_sq_err_eq {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) (j : Fin N) :
    (∑ s : Fin N,
        (((M ^ d : ℕ) : ℝ) * (nonequiSincMatrix d M N x s j * w j) -
          (if s = j then (1 : ℝ) else 0)) ^ 2) =
      (1 - (∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2)⁻¹) +
        ((M ^ d : ℕ) : ℝ) ^ 2 *
          (∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2) *
          (w j - greengardWeights M x j) ^ 2 := by
  let c : ℝ := ((M ^ d : ℕ) : ℝ)
  let S : ℝ := ∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero d hM.ne')
  have hS : S ≠ 0 := (lt_of_lt_of_le zero_lt_one (greengard_denom_ge_one M x j)).ne'
  have hexp : ∀ s : Fin N,
      (c * (nonequiSincMatrix d M N x s j * w j) - (if s = j then (1 : ℝ) else 0)) ^ 2 =
        (c ^ 2 * w j ^ 2) * dSinc ((M * Real.pi) • (x j - x s)) ^ 2 -
          (if s = j then 2 * c * w j else 0) +
          (if s = j then (1 : ℝ) else 0) := by
    intro s
    rcases eq_or_ne s j with rfl | hsj
    · simp only [↓reduceIte, nonequiSincMatrix_diag, one_mul, sub_self, smul_zero, dSinc_zero]
      ring
    · simp only [hsj, ↓reduceIte, nonequiSincMatrix_symm d M N x j s, nonequiSincMatrix_apply]
      ring
  rw [Finset.sum_congr rfl fun s _ ↦ hexp s]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  change c ^ 2 * w j ^ 2 * S - 2 * c * w j + 1 =
    (1 - S⁻¹) + c ^ 2 * S * (w j - (c * S)⁻¹) ^ 2
  field_simp [hc, hS]
  ring

open scoped Matrix.Norms.Frobenius in
/-- Closed-form minimum value of the Frobenius norm objective attained by `greengardWeights`. -/
theorem greengard_frobenius_norm_sq_min_eq {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖((M ^ d : ℕ) : ℝ) •
        (nonequiSincMatrix d M N x * Matrix.diagonal (greengardWeights M x)) - 1‖ ^ 2 =
      ∑ j : Fin N, (1 - (∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2)⁻¹) := by
  rw [real_frobenius_norm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol := col_sq_err_eq hM x (greengardWeights M x) j
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hcol
  convert hcol using 2 with s
  simp [Matrix.one_apply]

open scoped Matrix.Norms.Frobenius in
/-- Exact Pythagorean completion-of-squares expansion of
`‖M ^ d • (nonequiSincMatrix d M N x * diagonal w) - 1‖_F ^ 2` around `greengardWeights M x`. -/
theorem greengard_frobenius_norm_sq_eq {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    ‖((M ^ d : ℕ) : ℝ) • (nonequiSincMatrix d M N x * Matrix.diagonal w) - 1‖ ^ 2 =
      ‖((M ^ d : ℕ) : ℝ) •
          (nonequiSincMatrix d M N x * Matrix.diagonal (greengardWeights M x)) - 1‖ ^ 2 +
        ∑ j : Fin N, ((M ^ d : ℕ) : ℝ) ^ 2 *
          (∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2) *
          (w j - greengardWeights M x j) ^ 2 := by
  rw [real_frobenius_norm_sq, Finset.sum_comm, greengard_frobenius_norm_sq_min_eq hM x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  convert col_sq_err_eq hM x w j using 2 with s
  simp [Matrix.one_apply]

open scoped Matrix.Norms.Frobenius in
/-- Existence and uniqueness of the global Frobenius norm minimizer `greengardWeights M x`. -/
theorem existsUnique_greengard_frobenius_min {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃! w : Fin N → ℝ,
      ∀ u : Fin N → ℝ,
        ‖((M ^ d : ℕ) : ℝ) • (nonequiSincMatrix d M N x * Matrix.diagonal w) - 1‖ ^ 2 ≤
          ‖((M ^ d : ℕ) : ℝ) • (nonequiSincMatrix d M N x * Matrix.diagonal u) - 1‖ ^ 2 := by
  refine ⟨greengardWeights M x, fun u ↦ ?_, fun w hw ↦ ?_⟩
  · rw [greengard_frobenius_norm_sq_eq hM x u]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ by positivity)
  · have hle := hw (greengardWeights M x)
    rw [greengard_frobenius_norm_sq_eq hM x w] at hle
    have hzero : ∑ j : Fin N, ((M ^ d : ℕ) : ℝ) ^ 2 *
        (∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2) *
        (w j - greengardWeights M x j) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun j _ ↦ by positivity)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity] at hzero
    ext j
    have hj := hzero j (Finset.mem_univ j)
    have hc : (0 : ℝ) < ((M ^ d : ℕ) : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (pow_pos hM d))
    have hS : (0 : ℝ) < ∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2 :=
      lt_of_lt_of_le zero_lt_one (greengard_denom_ge_one M x j)
    have hsq : (w j - greengardWeights M x j) ^ 2 = 0 :=
      (mul_eq_zero.mp hj).resolve_left (mul_pos hc hS).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Columnwise Moore–Penrose pseudoinverse and least-squares characterization of
`greengardWeights`. -/
theorem greengardWeights_eq_pinv {d M N : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    let colMat : Matrix (Fin N) (Fin 1) ℝ :=
      Matrix.of fun s _ ↦ nonequiSincMatrix d M N x s j
    let e_j : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j (1 : ℝ)
    greengardWeights M x j = ((M ^ d : ℕ) : ℝ)⁻¹ * (colMat.pinv.toEuclideanLin e_j) 0 ∧
      colMat.pinv = (colMatᴴ * colMat)⁻¹ * colMatᴴ ∧
      (∀ u : EuclideanSpace ℝ (Fin 1),
        (((M ^ d : ℕ) : ℝ) • colMat).IsLeastSquaresSol e_j u ↔
          u = WithLp.toLp 2 fun _ : Fin 1 ↦ greengardWeights M x j) := by
  intro colMat e_j
  have hinj : Function.Injective colMat.mulVec := by
    intro u₁ u₂ hu
    have hj := congrFun hu j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, colMat, Matrix.of_apply,
      nonequiSincMatrix_diag, one_mul] at hj
    ext k
    fin_cases k
    exact hj
  have hpinv : colMat.pinv = (colMatᴴ * colMat)⁻¹ * colMatᴴ :=
    Matrix.pinv_eq_of_mulVec_injective hinj
  let S : ℝ := ∑ s : Fin N, dSinc ((M * Real.pi) • (x j - x s)) ^ 2
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (greengard_denom_ge_one M x j)
  have hgram : (colMatᴴ * colMat) 0 0 = S := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [colMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [nonequiSincMatrix_symm d M N x j s, nonequiSincMatrix_apply, sq]
  have hdet : IsUnit (colMatᴴ * colMat).det := by
    rw [Matrix.det_fin_one, hgram]
    exact hS_pos.ne'.isUnit
  have hinv00 : (colMatᴴ * colMat)⁻¹ 0 0 = S⁻¹ := by
    have hmul := congrFun (congrFun ((colMatᴴ * colMat).mul_nonsing_inv hdet) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, hgram, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  have hrhs0 : (colMatᴴ *ᵥ e_j.ofLp) 0 = 1 := by
    rw [Matrix.mulVec, dotProduct]
    simp [e_j, colMat]
  have hpinv_eval : (colMat.pinv.toEuclideanLin e_j) 0 = S⁻¹ := by
    change (colMat.pinv *ᵥ e_j.ofLp) 0 = S⁻¹
    rw [hpinv, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      hinv00, hrhs0, mul_one]
  refine ⟨?_, hpinv, fun u ↦ ?_⟩
  · rw [hpinv_eval, greengardWeights_def, mul_inv_rev, mul_comm]
  · let c : ℝ := ((M ^ d : ℕ) : ℝ)
    have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero d hM.ne')
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    have hmat : ((c • colMat)ᴴ * (c • colMat)) 0 0 = c ^ 2 * S := by
      rw [Matrix.mul_apply]
      calc (∑ s : Fin N, (c • colMat)ᴴ 0 s * (c • colMat) s 0)
          = ∑ s : Fin N, c ^ 2 * (colMatᴴ 0 s * colMat s 0) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
                star_trivial]
              ring
        _ = c ^ 2 * S := by rw [← Finset.mul_sum, ← Matrix.mul_apply, hgram]
    have hrhs : ((c • colMat)ᴴ *ᵥ e_j.ofLp) 0 = c := by
      calc ((c • colMat)ᴴ *ᵥ e_j.ofLp) 0
          = ∑ s : Fin N, c * (colMatᴴ 0 s * e_j.ofLp s) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.smul_apply,
                smul_eq_mul, star_trivial]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
        _ = c := by rw [← Finset.mul_sum, ← dotProduct, ← Matrix.mulVec, hrhs0, mul_one]
    constructor
    · intro h
      have h0 := congrFun h 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hmat, hrhs] at h0
      ext k
      fin_cases k
      dsimp
      change u 0 = (c * S)⁻¹
      calc u 0 = (c ^ 2 * S)⁻¹ * (c ^ 2 * S * u 0) := by field_simp [hc_ne, hS_pos.ne']
        _ = (c ^ 2 * S)⁻¹ * c := by rw [h0]
        _ = (c * S)⁻¹ := by field_simp [hc_ne, hS_pos.ne']
    · rintro rfl
      ext k
      fin_cases k
      dsimp
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hmat, hrhs]
      change c ^ 2 * S * (c * S)⁻¹ = c
      field_simp [hc_ne, hS_pos.ne']

end GreengardLeastSquares

/-! ### Multivariate Shannon–Whittaker–Kotelnikov sampling and sinc operator -/

section ShannonSampling

private lemma halfOpenFreqCube_eq_smul_centeredCube {d M : ℕ} (hM : 0 < M) :
    (M : ℝ) • MeasureTheory.centeredCube d = halfOpenFreqCube d M := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  ext v
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hM_pos.ne', mem_halfOpenFreqCube_iff,
    MeasureTheory.mem_centeredCube_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := mul_le_mul_of_nonneg_left h1 hM_pos.le
    have h2' := mul_lt_mul_of_pos_left h2 hM_pos
    rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at h1' h2'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hinv : 0 < (M : ℝ)⁻¹ := inv_pos.mpr hM_pos
    have h1' := mul_le_mul_of_nonneg_left h1 hinv.le
    have h2' := mul_lt_mul_of_pos_left h2 hinv
    have h1'' : -(1 / 2 : ℝ) = (↑M)⁻¹ * (-↑M / 2) := by field_simp [hM_pos.ne']
    have h2'' : (1 / 2 : ℝ) = (↑M)⁻¹ * (↑M / 2) := by field_simp [hM_pos.ne']
    rw [← h1''] at h1'
    rw [← h2''] at h2'
    exact ⟨h1', h2'⟩

private lemma eLpNorm_smul_measure_two {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {a : ℝ} (ha : 0 < a) (f : α → ℂ) :
    MeasureTheory.eLpNorm f 2 (ENNReal.ofReal a • μ) =
      ENNReal.ofReal (Real.sqrt a) * MeasureTheory.eLpNorm f 2 μ := by
  have hc0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  rw [MeasureTheory.eLpNorm_smul_measure_of_ne_zero hc0 f 2 μ]
  congr 1
  have h2 : (1 / 2 : ENNReal).toReal = (1 / 2 : ℝ) := by simp
  rw [h2, ENNReal.ofReal_rpow_of_pos ha, Real.sqrt_eq_rpow]

private lemma memLp_smul_measure_iff {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {a : ℝ} (ha : 0 < a) {f : α → ℂ} :
    MeasureTheory.MemLp f 2 (ENNReal.ofReal a • μ) ↔ MeasureTheory.MemLp f 2 μ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.smul_measure ENNReal.ofReal_ne_top⟩
  rw [MeasureTheory.MemLp] at hf ⊢
  rw [eLpNorm_smul_measure_two ha f] at hf
  have hrt0 : ENNReal.ofReal (Real.sqrt a) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr ha)).ne'
  by_contra htop
  rw [not_lt_top_iff.mp htop, ENNReal.mul_top hrt0] at hf
  exact lt_irrefl ⊤ hf

private noncomputable def lpSmulMeasureEquiv {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Lp ℂ 2 (ENNReal.ofReal a • μ) ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 μ := by
  have hc0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hrtC : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt.ne'
  let toFun : MeasureTheory.Lp ℂ 2 (ENNReal.ofReal a • μ) → MeasureTheory.Lp ℂ 2 μ :=
    fun f ↦ (Real.sqrt a : ℂ) • ((memLp_smul_measure_iff ha).mp (MeasureTheory.Lp.memLp f)).toLp f
  let invFun : MeasureTheory.Lp ℂ 2 μ → MeasureTheory.Lp ℂ 2 (ENNReal.ofReal a • μ) :=
    fun g ↦ ((Real.sqrt a : ℂ)⁻¹) •
      ((memLp_smul_measure_iff ha).mpr (MeasureTheory.Lp.memLp g)).toLp g
  have hto_ae : ∀ f : MeasureTheory.Lp ℂ 2 (ENNReal.ofReal a • μ),
      (toFun f : α → ℂ) =ᵐ[μ] fun x ↦ (Real.sqrt a : ℂ) * f x := fun f ↦ by
    filter_upwards [MeasureTheory.Lp.coeFn_smul (Real.sqrt a : ℂ)
        (((memLp_smul_measure_iff ha).mp (MeasureTheory.Lp.memLp f)).toLp f),
      MeasureTheory.MemLp.coeFn_toLp
        ((memLp_smul_measure_iff ha).mp (MeasureTheory.Lp.memLp f))] with x h1 h2
    dsimp only [toFun]
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2]
  have hinv_ae : ∀ g : MeasureTheory.Lp ℂ 2 μ,
      (invFun g : α → ℂ) =ᵐ[μ] fun x ↦ (Real.sqrt a : ℂ)⁻¹ * g x := fun g ↦ by
    have h1 := MeasureTheory.Lp.coeFn_smul ((Real.sqrt a : ℂ)⁻¹)
      (((memLp_smul_measure_iff ha).mpr (MeasureTheory.Lp.memLp g)).toLp g)
    have h2 := MeasureTheory.MemLp.coeFn_toLp
      ((memLp_smul_measure_iff ha).mpr (MeasureTheory.Lp.memLp g))
    rw [MeasureTheory.Measure.ae_ennreal_smul_measure_eq hc0] at h1 h2
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [invFun]
    rw [hx1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx2]
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun f₁ f₂ ↦ MeasureTheory.Lp.ext <| by
        have hadd := MeasureTheory.Lp.coeFn_add f₁ f₂
        rw [MeasureTheory.Measure.ae_ennreal_smul_measure_eq hc0] at hadd
        filter_upwards [hto_ae (f₁ + f₂), MeasureTheory.Lp.coeFn_add (toFun f₁) (toFun f₂),
          hto_ae f₁, hto_ae f₂, hadd] with x hx hta h1 h2 ha'
        simp only [Pi.add_apply] at hta ha' ⊢
        rw [hx, hta, h1, h2, ha', mul_add]
      map_smul' := fun r f ↦ MeasureTheory.Lp.ext <| by
        have hsm := MeasureTheory.Lp.coeFn_smul r f
        rw [MeasureTheory.Measure.ae_ennreal_smul_measure_eq hc0] at hsm
        filter_upwards [hto_ae (r • f), MeasureTheory.Lp.coeFn_smul r (toFun f),
          hto_ae f, hsm] with x hx hts h1 hs
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hts hs ⊢
        rw [hx, hts, h1, hs]
        ring
      left_inv := fun f ↦ MeasureTheory.Lp.ext <| by
        rw [MeasureTheory.Measure.ae_ennreal_smul_measure_eq hc0]
        filter_upwards [hinv_ae (toFun f), hto_ae f] with x hx1 hx2
        rw [hx1, hx2, ← mul_assoc, inv_mul_cancel₀ hrtC, one_mul]
      right_inv := fun g ↦ MeasureTheory.Lp.ext <| by
        filter_upwards [hto_ae (invFun g), hinv_ae g] with x hx1 hx2
        rw [hx1, hx2, ← mul_assoc, mul_inv_cancel₀ hrtC, one_mul]
      norm_map' := fun f ↦ by
        change ‖(Real.sqrt a : ℂ) •
          ((memLp_smul_measure_iff ha).mp (MeasureTheory.Lp.memLp f)).toLp f‖ = ‖f‖
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hrt.le,
          MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def,
          MeasureTheory.eLpNorm_congr_ae (MeasureTheory.MemLp.coeFn_toLp
            ((memLp_smul_measure_iff ha).mp (MeasureTheory.Lp.memLp f))),
          eLpNorm_smul_measure_two ha f, ENNReal.toReal_mul, ENNReal.toReal_ofReal hrt.le] }

private lemma measurePreserving_smul_centeredCube (d M : ℕ) (hM : 0 < M) :
    MeasureTheory.MeasurePreserving
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ) • v)
      (ENNReal.ofReal ((M : ℝ) ^ d) • MeasureTheory.volume.restrict (MeasureTheory.centeredCube d))
      (MeasureTheory.volume.restrict (halfOpenFreqCube d M)) := by
  have hc : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hpos : 0 < (M : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hM) d
  have habs : |(M : ℝ)| = (M : ℝ) := abs_of_pos (Nat.cast_pos.mpr hM)
  have hmp : MeasureTheory.MeasurePreserving
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ) • v)
      (ENNReal.ofReal ((M : ℝ) ^ d) • MeasureTheory.volume)
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨measurable_const_smul (M : ℝ), ?_⟩
    rw [MeasureTheory.Measure.map_smul _ (measurable_const_smul (M : ℝ)).aemeasurable,
      MeasureTheory.Measure.map_addHaar_smul _ hc, smul_smul, hfin, abs_inv, abs_pow, habs,
      ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]
  have hemb : MeasurableEmbedding
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ) • v) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hc).unit).measurableEmbedding
  have hres := hmp.restrict_image_emb hemb (MeasureTheory.centeredCube d)
  have himg : (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ) • v) ''
      MeasureTheory.centeredCube d = halfOpenFreqCube d M :=
    halfOpenFreqCube_eq_smul_centeredCube hM
  rwa [MeasureTheory.Measure.restrict_smul, himg] at hres

private noncomputable def scaledCubeLpEquiv (d M : ℕ) (hM : 0 < M) :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (halfOpenFreqCube d M)) ≃ₗᵢ[ℂ]
      MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (MeasureTheory.centeredCube d)) := by
  have hc : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hpos : 0 < (M : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hM) d
  have hf := measurePreserving_smul_centeredCube d M hM
  have hg : MeasureTheory.MeasurePreserving
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ)⁻¹ • v)
      (MeasureTheory.volume.restrict (halfOpenFreqCube d M))
      (ENNReal.ofReal ((M : ℝ) ^ d) •
        MeasureTheory.volume.restrict (MeasureTheory.centeredCube d)) := by
    have hmap : MeasureTheory.Measure.map
        (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ)⁻¹ • v)
        (MeasureTheory.volume.restrict (halfOpenFreqCube d M)) =
        ENNReal.ofReal ((M : ℝ) ^ d) •
          MeasureTheory.volume.restrict (MeasureTheory.centeredCube d) := by
      rw [← hf.map_eq, MeasureTheory.Measure.map_map
        (measurable_const_smul (M : ℝ)⁻¹) (measurable_const_smul (M : ℝ))]
      have hid : ((fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ)⁻¹ • v) ∘
          (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ) • v)) = id :=
        funext fun v ↦ by simp [smul_smul, inv_mul_cancel₀ hc]
      rw [hid, MeasureTheory.Measure.map_id]
    exact ⟨measurable_const_smul (M : ℝ)⁻¹, hmap⟩
  let e1 : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (halfOpenFreqCube d M)) ≃ₗᵢ[ℂ]
      MeasureTheory.Lp ℂ 2 (ENNReal.ofReal ((M : ℝ) ^ d) •
        MeasureTheory.volume.restrict (MeasureTheory.centeredCube d)) :=
    { toLinearMap := (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ
        (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ) • v) hf).toLinearMap
      invFun := MeasureTheory.Lp.compMeasurePreserving
        (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ)⁻¹ • v) hg
      left_inv := fun f ↦ MeasureTheory.Lp.ext <| by
        have h1 := MeasureTheory.Lp.coeFn_compMeasurePreserving
          (MeasureTheory.Lp.compMeasurePreserving
            (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ) • v) hf f) hg
        have h2 := hg.quasiMeasurePreserving.ae_eq_comp
          (MeasureTheory.Lp.coeFn_compMeasurePreserving f hf)
        filter_upwards [h1, h2] with v hv1 hv2
        change (MeasureTheory.Lp.compMeasurePreserving _ hg
          (MeasureTheory.Lp.compMeasurePreserving _ hf f) :
          EuclideanSpace ℝ (Fin d) → ℂ) v = f v
        rw [hv1]
        simp only [Function.comp_apply] at hv2 ⊢
        rw [hv2, smul_smul, mul_inv_cancel₀ hc, one_smul]
      right_inv := fun g ↦ MeasureTheory.Lp.ext <| by
        have h1 := MeasureTheory.Lp.coeFn_compMeasurePreserving
          (MeasureTheory.Lp.compMeasurePreserving
            (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ)⁻¹ • v) hg g) hf
        have h2 := hf.quasiMeasurePreserving.ae_eq_comp
          (MeasureTheory.Lp.coeFn_compMeasurePreserving g hg)
        filter_upwards [h1, h2] with v hv1 hv2
        change (MeasureTheory.Lp.compMeasurePreserving _ hf
          (MeasureTheory.Lp.compMeasurePreserving _ hg g) :
          EuclideanSpace ℝ (Fin d) → ℂ) v = g v
        rw [hv1]
        simp only [Function.comp_apply] at hv2 ⊢
        rw [hv2, smul_smul, inv_mul_cancel₀ hc, one_smul]
      norm_map' := fun f ↦ MeasureTheory.Lp.norm_compMeasurePreserving f hf }
  exact e1.trans (lpSmulMeasureEquiv
    (MeasureTheory.volume.restrict (MeasureTheory.centeredCube d)) hpos)

private lemma scaledCubeLpEquiv_expBasisLp (d M : ℕ) (hM : 0 < M) (ℓ : Fin d → ℤ) :
    scaledCubeLpEquiv d M hM
        (MeasureTheory.expBasisLp (halfOpenFreqCube d M) (volume_halfOpenFreqCube_ne_top d M)
          (equispacedGrid d M ℓ)) =
      ((Real.sqrt ((M ^ d : ℕ) : ℝ) : ℝ) : ℂ) •
        MeasureTheory.expBasisLp (MeasureTheory.centeredCube d) (by simp)
          (MeasureTheory.zLatticeVec ℓ) := by
  have hc : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hpos : 0 < (M : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hM) d
  have hc0 : ENNReal.ofReal ((M : ℝ) ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hf := measurePreserving_smul_centeredCube d M hM
  set g : MeasureTheory.Lp ℂ 2 (ENNReal.ofReal ((M : ℝ) ^ d) •
      MeasureTheory.volume.restrict (MeasureTheory.centeredCube d)) :=
    MeasureTheory.Lp.compMeasurePreserving (fun v : EuclideanSpace ℝ (Fin d) ↦ (M : ℝ) • v) hf
      (MeasureTheory.expBasisLp (halfOpenFreqCube d M) (volume_halfOpenFreqCube_ne_top d M)
        (equispacedGrid d M ℓ))
  have hg_ae : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[
      MeasureTheory.volume.restrict (MeasureTheory.centeredCube d)]
      MeasureTheory.expBasisFun (MeasureTheory.zLatticeVec ℓ) := by
    have h1 := MeasureTheory.Lp.coeFn_compMeasurePreserving
      (MeasureTheory.expBasisLp (halfOpenFreqCube d M) (volume_halfOpenFreqCube_ne_top d M)
        (equispacedGrid d M ℓ)) hf
    have h2 := hf.quasiMeasurePreserving.ae_eq_comp
      (MeasureTheory.coeFn_expBasisLp (halfOpenFreqCube d M) (volume_halfOpenFreqCube_ne_top d M)
        (equispacedGrid d M ℓ))
    rw [MeasureTheory.Measure.ae_ennreal_smul_measure_eq hc0] at h1 h2
    filter_upwards [h1, h2] with v hv1 hv2
    rw [hv1, hv2]
    have hgrid : equispacedGrid d M ℓ = (M : ℝ)⁻¹ • MeasureTheory.zLatticeVec ℓ := by
      ext i
      simp [equispacedGrid_apply, MeasureTheory.zLatticeVec_apply, div_eq_inv_mul]
    dsimp only [Function.comp_apply]
    rw [hgrid, MeasureTheory.expBasisFun_inv_smul_smul hc]
  refine MeasureTheory.Lp.ext ?_
  have hsm1 := MeasureTheory.Lp.coeFn_smul (Real.sqrt ((M : ℝ) ^ d) : ℂ)
    (((memLp_smul_measure_iff hpos).mp (MeasureTheory.Lp.memLp g)).toLp g)
  have hto := MeasureTheory.MemLp.coeFn_toLp
    ((memLp_smul_measure_iff hpos).mp (MeasureTheory.Lp.memLp g))
  have hsm2 := MeasureTheory.Lp.coeFn_smul ((Real.sqrt ((M ^ d : ℕ) : ℝ) : ℝ) : ℂ)
    (MeasureTheory.expBasisLp (MeasureTheory.centeredCube d) (by simp)
      (MeasureTheory.zLatticeVec ℓ))
  have h4 := MeasureTheory.coeFn_expBasisLp (MeasureTheory.centeredCube d) (by simp)
    (MeasureTheory.zLatticeVec ℓ)
  filter_upwards [hsm1, hto, hg_ae, hsm2, h4] with v hv1 hv2 hv3 hv4 hv5
  change (((Real.sqrt ((M : ℝ) ^ d) : ℂ) •
    ((memLp_smul_measure_iff hpos).mp (MeasureTheory.Lp.memLp g)).toLp g :
    MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (MeasureTheory.centeredCube d))) :
    EuclideanSpace ℝ (Fin d) → ℂ) v = _
  rw [hv1, hv4]
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
  rw [hv2, hv3, hv5]

/-- Scaled orthonormal Hilbert basis of `L^2(halfOpenFreqCube d M)` obtained by dilating
`MeasureTheory.centeredCubeExpHilbertBasis d` by `v ↦ (M : ℝ) • v`. -/
noncomputable def scaledFreqBasis (d M : ℕ) (hM : 0 < M) :
    HilbertBasis (Fin d → ℤ) ℂ
      (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (halfOpenFreqCube d M))) :=
  ⟨(scaledCubeLpEquiv d M hM).trans (MeasureTheory.centeredCubeExpHilbertBasis d).repr⟩

/-- Explicit formula for the `ℓ`-th element of `scaledFreqBasis d M hM`. -/
@[simp]
theorem scaledFreqBasis_apply (d M : ℕ) (hM : 0 < M) (ℓ : Fin d → ℤ) :
    scaledFreqBasis d M hM ℓ =
      (((Real.sqrt ((M ^ d : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        MeasureTheory.expBasisLp (halfOpenFreqCube d M)
          (volume_halfOpenFreqCube_ne_top d M) (equispacedGrid d M ℓ) := by
  have hs_pos : 0 < Real.sqrt ((M ^ d : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hM d))
  apply (scaledCubeLpEquiv d M hM).injective
  have h1 : scaledCubeLpEquiv d M hM (scaledFreqBasis d M hM ℓ) =
      MeasureTheory.centeredCubeExpHilbertBasis d ℓ := by
    apply (MeasureTheory.centeredCubeExpHilbertBasis d).repr.injective
    have hs := (scaledFreqBasis d M hM).repr_self ℓ
    rw [(MeasureTheory.centeredCubeExpHilbertBasis d).repr_self ℓ]
    exact hs
  rw [h1, MeasureTheory.centeredCubeExpHilbertBasis_apply, map_smul,
    scaledCubeLpEquiv_expBasisLp d M hM ℓ, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one, one_smul]

private lemma inner_expBasisLp_neg_toLp {d M : ℕ}
    (fHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (hfHat : MeasureTheory.MemLp fHat 2
      (MeasureTheory.volume.restrict (halfOpenFreqCube d M)))
    (z : EuclideanSpace ℝ (Fin d)) :
    ⟪MeasureTheory.expBasisLp (halfOpenFreqCube d M) (volume_halfOpenFreqCube_ne_top d M) (-z),
      hfHat.toLp fHat⟫_ℂ =
      ∫ v in halfOpenFreqCube d M,
        fHat v * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v z : ℝ)) := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.coeFn_expBasisLp (halfOpenFreqCube d M)
      (volume_halfOpenFreqCube_ne_top d M) (-z),
    hfHat.coeFn_toLp] with v hv1 hv2
  rw [hv1, hv2, RCLike.inner_apply]
  change fHat v * star (MeasureTheory.expBasisFun (-z) v) = _
  rw [MeasureTheory.star_expBasisFun, neg_neg, MeasureTheory.expBasisFun_eq_exp, real_inner_comm]

/-- **Multivariate Shannon–Whittaker–Kotelnikov sampling theorem**: any `L^2`-bandlimited function
`f x = ∫ v in halfOpenFreqCube d M, fHat v * exp (2 * π * i * ⟨v, x⟩)` is reconstructed
pointwise by its cardinal sinc series over the equispaced grid `equispacedGrid d M ℓ`. -/
theorem shannon_whittaker_kotelnikov {d M : ℕ} (hM : 0 < M)
    (fHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (hfHat : MeasureTheory.MemLp fHat 2 (MeasureTheory.volume.restrict (halfOpenFreqCube d M)))
    (x : EuclideanSpace ℝ (Fin d)) :
    let f : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦
      ∫ v in halfOpenFreqCube d M,
        fHat v * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v z : ℝ))
    HasSum (fun ℓ : Fin d → ℤ ↦
      f (equispacedGrid d M ℓ) *
        (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ)) (f x) := by
  intro f
  let Ω := halfOpenFreqCube d M
  let hvol := volume_halfOpenFreqCube_ne_top d M
  let F : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict Ω) := hfHat.toLp fHat
  let G : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict Ω) :=
    MeasureTheory.expBasisLp Ω hvol (-x)
  have hGF : ⟪G, F⟫_ℂ = f x := inner_expBasisLp_neg_toLp fHat hfHat x
  have hparseval := (scaledFreqBasis d M hM).hasSum_inner_mul_inner G F
  rw [hGF] at hparseval
  replace hparseval := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hparseval
  refine hparseval.congr_fun fun ℓ ↦ ?_
  change _ = ⟪G, scaledFreqBasis d M hM (-ℓ)⟫_ℂ * ⟪scaledFreqBasis d M hM (-ℓ), F⟫_ℂ
  have hgrid_neg : equispacedGrid d M (-ℓ) = -equispacedGrid d M ℓ := by
    ext i
    simp [equispacedGrid_apply, neg_div]
  rw [scaledFreqBasis_apply, hgrid_neg]
  let s : ℝ := Real.sqrt ((M ^ d : ℕ) : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hM d))
  have hs_sq : s ^ 2 = ((M ^ d : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have h1 : ⟪G, (((s⁻¹ : ℝ) : ℂ) •
      MeasureTheory.expBasisLp Ω hvol (-equispacedGrid d M ℓ))⟫_ℂ =
      ((s⁻¹ : ℝ) : ℂ) * (((M ^ d : ℕ) *
        dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℝ) : ℂ) := by
    rw [inner_smul_right]
    congr 1
    dsimp only [G]
    rw [MeasureTheory.inner_expBasisLp_eq_integral]
    have hint : (∫ v in Ω,
        MeasureTheory.expBasisFun (-equispacedGrid d M ℓ - -x) v) =
        ∫ v in Ω, Complex.exp
          (2 * Real.pi * Complex.I * (inner ℝ v (x - equispacedGrid d M ℓ) : ℝ)) := by
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun v ↦ ?_)
      rw [neg_sub_neg, MeasureTheory.expBasisFun_eq_exp, real_inner_comm]
    rw [hint, integral_halfOpenFreqCube_exp hM (x - equispacedGrid d M ℓ)]
  have h2 : ⟪(((s⁻¹ : ℝ) : ℂ) •
      MeasureTheory.expBasisLp Ω hvol (-equispacedGrid d M ℓ)), F⟫_ℂ =
      ((s⁻¹ : ℝ) : ℂ) * f (equispacedGrid d M ℓ) := by
    rw [inner_smul_left, Complex.conj_ofReal, inner_expBasisLp_neg_toLp fHat hfHat]
  rw [h1, h2]
  have hscale : (s⁻¹ : ℝ) * (s⁻¹ * ((M ^ d : ℕ) : ℝ)) = 1 := by
    rw [← mul_assoc, ← mul_inv, ← sq, hs_sq, inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr (pow_ne_zero d hM.ne'))]
  refine (Eq.symm ?_)
  calc (((s⁻¹ : ℝ) : ℂ) * (((M ^ d : ℕ) *
        dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℝ) : ℂ)) *
        (((s⁻¹ : ℝ) : ℂ) * f (equispacedGrid d M ℓ))
      = f (equispacedGrid d M ℓ) *
          ((((s⁻¹ : ℝ) * (s⁻¹ * ((M ^ d : ℕ) : ℝ)) : ℝ) : ℂ) *
            (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ)) := by
          push_cast
          ring
    _ = f (equispacedGrid d M ℓ) *
          (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ) := by
          rw [hscale, Complex.ofReal_one, one_mul]

/-- Reproducing sinc kernel series identity:
`∑' ℓ, dSinc ((M * π) • (x - y_ℓ)) * dSinc ((M * π) • (y - y_ℓ)) = dSinc ((M * π) • (x - y))`. -/
theorem hasSum_sinc_mul_sinc {d M : ℕ} (hM : 0 < M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun ℓ : Fin d → ℤ ↦
      dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) *
        dSinc ((M * Real.pi) • (y - equispacedGrid d M ℓ)))
      (dSinc ((M * Real.pi) • (x - y))) := by
  let Ω := halfOpenFreqCube d M
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Ω) :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr (volume_halfOpenFreqCube_ne_top d M)⟩
  let fHat : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun v ↦ Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ v y : ℝ))
  have hfHat : MeasureTheory.MemLp fHat 2 (MeasureTheory.volume.restrict Ω) := by
    refine MeasureTheory.MemLp.of_bound (by fun_prop : Continuous fHat).aestronglyMeasurable 1
      (MeasureTheory.ae_of_all _ fun v ↦ ?_)
    have heq : fHat v = MeasureTheory.expBasisFun (-y) v := by
      rw [MeasureTheory.expBasisFun_eq_exp, real_inner_comm]
      dsimp only [fHat]
      congr 1
      simp only [inner_neg_right, Complex.ofReal_neg]
      ring
    rw [heq, MeasureTheory.norm_expBasisFun]
  have heval : ∀ z : EuclideanSpace ℝ (Fin d),
      (∫ v in Ω, fHat v * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v z : ℝ))) =
        (((M ^ d : ℕ) * dSinc ((M * Real.pi) • (y - z)) : ℝ) : ℂ) := by
    intro z
    have hfun : (fun v : EuclideanSpace ℝ (Fin d) ↦
        fHat v * Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v z : ℝ))) =
        fun v : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v (z - y) : ℝ)) := by
      ext v
      dsimp only [fHat]
      rw [← Complex.exp_add, inner_sub_right]
      congr 2
      push_cast
      ring
    rw [hfun, integral_halfOpenFreqCube_exp hM (z - y)]
    have hsinc : dSinc ((M * Real.pi) • (z - y)) = dSinc ((M * Real.pi) • (y - z)) := by
      rw [← dSinc_neg, ← smul_neg, neg_sub]
    rw [hsinc]
  have hsum := shannon_whittaker_kotelnikov hM fHat hfHat x
  dsimp only at hsum
  rw [heval x] at hsum
  replace hsum := hsum.congr_fun fun ℓ ↦ by rw [heval]
  have hc : ((M : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hM.ne')
  have hsum' := hsum.mul_left (((((M ^ d : ℕ) : ℝ) : ℂ))⁻¹)
  have hsum_re : HasSum (fun ℓ : Fin d → ℤ ↦
      dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) *
        dSinc ((M * Real.pi) • (y - equispacedGrid d M ℓ)))
      (dSinc ((M * Real.pi) • (y - x))) := by
    have hmap := hsum'.mapL Complex.reCLM
    refine hmap.congr_fun ?_ |>.trans_eq ?_
    · intro ℓ
      simp only [Complex.reCLM_apply]
      have hprod : ((((M ^ d : ℕ) : ℝ) : ℂ))⁻¹ *
          ((((M ^ d : ℕ) * dSinc ((M * Real.pi) • (y - equispacedGrid d M ℓ)) : ℝ) : ℂ) *
            (dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) : ℂ)) =
          ((dSinc ((M * Real.pi) • (x - equispacedGrid d M ℓ)) *
            dSinc ((M * Real.pi) • (y - equispacedGrid d M ℓ)) : ℝ) : ℂ) := by
        push_cast
        field_simp [hc]
      rw [hprod, Complex.ofReal_re]
    · simp only [Complex.reCLM_apply]
      have hlim : ((((M ^ d : ℕ) : ℝ) : ℂ))⁻¹ *
          (((M ^ d : ℕ) * dSinc ((M * Real.pi) • (y - x)) : ℝ) : ℂ) =
          (dSinc ((M * Real.pi) • (y - x)) : ℂ) := by
        push_cast
        field_simp [hc]
      rw [hlim, Complex.ofReal_re]
  have hsinc_xy : dSinc ((M * Real.pi) • (y - x)) = dSinc ((M * Real.pi) • (x - y)) := by
    rw [← dSinc_neg, ← smul_neg, neg_sub]
  exact hsinc_xy ▸ hsum_re

/-- Row vector `(dSinc ((M * π) • (z - equispacedGrid d M ℓ)))_{ℓ ∈ ℤ^d}` in `ℓ^2(ℤ^d, ℝ)`. -/
@[expose]
noncomputable def sincRowLp (d M : ℕ) (hM : 0 < M) (z : EuclideanSpace ℝ (Fin d)) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) 2 :=
  ⟨fun ℓ : Fin d → ℤ ↦ dSinc ((M * Real.pi) • (z - equispacedGrid d M ℓ)), by
    have h2 : ((2 : ENNReal).toReal : ℝ) = 2 := by norm_num
    refine memℓp_gen ?_
    have hsum := (hasSum_sinc_mul_sinc hM z z).summable
    simpa [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq] using hsum⟩

/-- Entrywise evaluation of `sincRowLp`. -/
@[simp]
theorem sincRowLp_apply (d M : ℕ) (hM : 0 < M) (z : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin d → ℤ) :
    (sincRowLp d M hM z : (Fin d → ℤ) → ℝ) ℓ =
      dSinc ((M * Real.pi) • (z - equispacedGrid d M ℓ)) :=
  rfl

/-- Inner product of two rows `sincRowLp d M hM y` and `sincRowLp d M hM z` equals
`dSinc ((M * π) • (y - z))`. -/
theorem inner_sincRowLp {d M : ℕ} (hM : 0 < M) (y z : EuclideanSpace ℝ (Fin d)) :
    ⟪sincRowLp d M hM y, sincRowLp d M hM z⟫_ℝ = dSinc ((M * Real.pi) • (y - z)) := by
  have h1 := lp.hasSum_inner (𝕜 := ℝ) (sincRowLp d M hM y) (sincRowLp d M hM z)
  have h1' : HasSum (fun ℓ : Fin d → ℤ ↦
      dSinc ((M * Real.pi) • (y - equispacedGrid d M ℓ)) *
        dSinc ((M * Real.pi) • (z - equispacedGrid d M ℓ)))
      ⟪sincRowLp d M hM y, sincRowLp d M hM z⟫_ℝ := by
    simpa [RCLike.inner_apply, mul_comm] using h1
  exact h1'.unique (hasSum_sinc_mul_sinc hM y z)

/-- Infinite-dimensional sinc synthesis operator
`C : ℓ^2(ℤ^d, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)` mapping `a` to
`(∑' ℓ, dSinc ((M * π) • (x j - equispacedGrid d M ℓ)) * a ℓ)_{j = 1}^N`. -/
@[expose]
noncomputable def sincOperator (d M N : ℕ) (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun a := WithLp.toLp 2 (fun j : Fin N ↦ ⟪sincRowLp d M hM (x j), a⟫_ℝ)
  map_add' a b := by
    ext j
    simp [inner_add_right]
  map_smul' c a := by
    ext j
    simp [inner_smul_right]
  cont := by fun_prop

/-- Coordinatewise evaluation of `sincOperator`. -/
@[simp]
theorem sincOperator_apply (d M N : ℕ) (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (a : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) (j : Fin N) :
    sincOperator d M N hM x a j = ⟪sincRowLp d M hM (x j), a⟫_ℝ :=
  rfl

/-- Explicit action of the Hilbert-space adjoint `(sincOperator d M N hM x).adjoint`. -/
theorem sincOperator_adjoint_apply (d M N : ℕ) (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin N)) :
    (sincOperator d M N hM x).adjoint y = ∑ j : Fin N, y j • sincRowLp d M hM (x j) := by
  refine ext_inner_right ℝ fun a ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, inner_smul_left, mul_comm]

/-- Operator factorization `C ∘L C.adjoint = toEuclideanCLM C_n` for `nonequiSincMatrix`. -/
theorem sincOperator_comp_adjoint_eq_nonequiSincMatrix (d M N : ℕ) (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sincOperator d M N hM x ∘L (sincOperator d M N hM x).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (nonequiSincMatrix d M N x) := by
  ext y j
  rw [ContinuousLinearMap.comp_apply, sincOperator_adjoint_apply, sincOperator_apply, inner_sum]
  simp_rw [inner_smul_right, inner_sincRowLp hM]
  change ∑ s : Fin N, y s * dSinc ((M * Real.pi) • (x j - x s)) =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (nonequiSincMatrix d M N x) y).ofLp j
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, mul_comm]

end ShannonSampling

/-! ### Two-dimensional tensorized triangular pulse example -/

section TensorTriangularExample

/-- Two-dimensional tensorized triangular pulse
`v ↦ triangularPulse1D b (v 0) * triangularPulse1D b (v 1)` in frequency space. -/
@[expose]
noncomputable def tensorTriangularSpectrum (b : ℕ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((triangularPulse1D b (v 0) * triangularPulse1D b (v 1) : ℝ) : ℂ)

/-- Definitional formula for `tensorTriangularSpectrum`. -/
theorem tensorTriangularSpectrum_def (b : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    tensorTriangularSpectrum b v =
      ((triangularPulse1D b (v 0) * triangularPulse1D b (v 1) : ℝ) : ℂ) :=
  rfl

/-- Two-dimensional tensorized Fejér sinc-squared pulse
`x ↦ b ^ 2 * Real.sinc (b * π * x 0) ^ 2 * Real.sinc (b * π * x 1) ^ 2` in spatial coordinates. -/
@[expose]
noncomputable def tensorTriangularSpatial (b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((b : ℝ) ^ 2 * Real.sinc (b * Real.pi * x 0) ^ 2 *
    Real.sinc (b * Real.pi * x 1) ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `tensorTriangularSpatial`. -/
theorem tensorTriangularSpatial_def (b : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    tensorTriangularSpatial b x =
      (((b : ℝ) ^ 2 * Real.sinc (b * Real.pi * x 0) ^ 2 *
        Real.sinc (b * Real.pi * x 1) ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Inverse Fourier transform of `tensorTriangularSpectrum b` is `tensorTriangularSpatial b`. -/
theorem fourierInv_tensorTriangularSpectrum {b : ℕ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 2)) :
    𝓕⁻ (tensorTriangularSpectrum b) x = tensorTriangularSpatial b x := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hprod : tensorTriangularSpectrum b =
      fun v : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, (triangularPulse1D b (v i) : ℂ) := by
    ext v
    rw [tensorTriangularSpectrum_def, Fin.prod_univ_two, Complex.ofReal_mul]
  rw [hprod, fourierInvIntegral_prod_euclidean (g := fun _ t ↦ (triangularPulse1D b t : ℂ))]
  simp_rw [fourierInv_triangularPulse1D hb_pos]
  rw [Fin.prod_univ_two, tensorTriangularSpatial_def]
  push_cast
  ring

/-- `tensorTriangularSpatial b` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)` for `0 < b`. -/
theorem integrable_tensorTriangularSpatial {b : ℕ} (hb : 0 < b) :
    MeasureTheory.Integrable (tensorTriangularSpatial b) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hprod : tensorTriangularSpatial b =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∏ i : Fin 2, (((b : ℝ) * Real.sinc (b * Real.pi * x i) ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [tensorTriangularSpatial_def, Fin.prod_univ_two]
    push_cast
    ring
  rw [hprod]
  refine integrable_prod_euclidean
    (fun (_ : Fin 2) (t : ℝ) ↦ (((b : ℝ) * Real.sinc (b * Real.pi * t) ^ 2 : ℝ) : ℂ))
    fun _ ↦ ?_
  exact ((integrable_sinc_sq hb_pos).const_mul (b : ℝ)).ofReal

/-- `tensorTriangularSpatial b` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem continuous_tensorTriangularSpatial (b : ℕ) :
    Continuous (tensorTriangularSpatial b) := by
  unfold tensorTriangularSpatial
  fun_prop

/-- `tensorTriangularSpatial b` vanishes at infinity (`Tendsto` along `cocompact`) for `0 < b`. -/
theorem tendsto_cocompact_tensorTriangularSpatial {b : ℕ} (hb : 0 < b) :
    Filter.Tendsto (tensorTriangularSpatial b)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (nhds 0) := by
  have heq : tensorTriangularSpatial b =
      (𝓕 (tensorTriangularSpectrum b)) ∘ (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    change tensorTriangularSpatial b x = 𝓕 (tensorTriangularSpectrum b) (-x)
    rw [← fourierInv_tensorTriangularSpectrum hb x, Real.fourierInv_eq_fourier_neg]
  rw [heq]
  exact (tendsto_integral_exp_inner_smul_cocompact (tensorTriangularSpectrum b)).comp
    (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).toCocompactMap.cocompact_tendsto'

/-- `tensorTriangularSpatial b` bundled as an element of `C₀(EuclideanSpace ℝ (Fin 2), ℂ)`
for `0 < b`. -/
@[expose]
noncomputable def tensorTriangularC0 (b : ℕ) (hb : 0 < b) :
    C₀(EuclideanSpace ℝ (Fin 2), ℂ) where
  toFun := tensorTriangularSpatial b
  continuous_toFun := continuous_tensorTriangularSpatial b
  zero_at_infty' := tendsto_cocompact_tensorTriangularSpatial hb

/-- Evaluation of `tensorTriangularC0 b hb` at `x`. -/
@[simp]
theorem tensorTriangularC0_apply (b : ℕ) (hb : 0 < b) (x : EuclideanSpace ℝ (Fin 2)) :
    tensorTriangularC0 b hb x = tensorTriangularSpatial b x :=
  rfl

/-- Fourier transform of `tensorTriangularSpatial b` recovers `tensorTriangularSpectrum b`. -/
theorem fourier_tensorTriangularSpatial {b : ℕ} (hb : 0 < b)
    (v : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (tensorTriangularSpatial b) v = tensorTriangularSpectrum b v := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hprod : tensorTriangularSpatial b =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∏ i : Fin 2, (((b : ℝ) * Real.sinc (b * Real.pi * x i) ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [tensorTriangularSpatial_def, Fin.prod_univ_two]
    push_cast
    ring
  rw [hprod, fourierIntegral_prod_euclidean
    (g := fun _ t ↦ (((b : ℝ) * Real.sinc (b * Real.pi * t) ^ 2 : ℝ) : ℂ))]
  simp_rw [fourier_sinc_sq hb_pos]
  rw [Fin.prod_univ_two, tensorTriangularSpectrum_def, Complex.ofReal_mul]

/-- Bandlimitedness of `tensorTriangularSpatial b`: for `0 < b` and `2 * b ≤ M`, its Fourier
transform vanishes outside `halfOpenFreqCube 2 M`. -/
theorem fourier_tensorTriangularSpatial_eq_zero_of_notMem {b M : ℕ} (hb : 0 < b)
    (hM : 2 * b ≤ M) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∉ halfOpenFreqCube 2 M) :
    𝓕 (tensorTriangularSpatial b) v = 0 := by
  rw [fourier_tensorTriangularSpatial hb v, tensorTriangularSpectrum_def]
  rw [mem_halfOpenFreqCube_iff, not_forall] at hv
  obtain ⟨i, hi⟩ := hv
  have hM_real : 2 * (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have habs : (b : ℝ) ≤ |v i| := by
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := abs_lt.mp hlt
    exact hi ⟨by linarith, by linarith⟩
  have hzero : triangularPulse1D b (v i) = 0 :=
    triangularPulse1D_eq_zero_of_abs_ge (Nat.cast_pos.mpr hb) habs
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi0 | hi1
  · rw [hi0] at hzero
    simp [hzero]
  · rw [hi1] at hzero
    simp [hzero]

/-- Periodization of `tensorTriangularSpatial b` equals the degree-`M` trigonometric polynomial
whose coefficients are the samples of `tensorTriangularSpectrum b` on `multiIndexBox 2 M`. -/
theorem periodizeBandlimited_tensorTriangularSpatial {b M : ℕ} (hb : 0 < b)
    (hM_even : Even M) (hM : 2 * b ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    periodizeBandlimited (tensorTriangularSpatial b) (toTorus x) =
      trigPoly 2 M
        (fun k ↦ tensorTriangularSpectrum b (WithLp.toLp 2 (fun i ↦ (k i : ℝ)))) x := by
  have hM_pos : 0 < M := by omega
  rw [periodizeBandlimited_eq_trigPoly hM_pos hM_even (continuous_tensorTriangularSpatial b)
    (integrable_tensorTriangularSpatial hb)
    (fun v hv ↦ fourier_tensorTriangularSpatial_eq_zero_of_notMem hb hM hv) x]
  simp_rw [fourier_tensorTriangularSpatial hb]

/-- Exact reconstruction of Fourier samples of `tensorTriangularSpectrum b` on `multiIndexBox 2 M`
from periodized samples of `tensorTriangularSpatial b` and doubled-grid exact weights. -/
theorem reconstr_exact_tensorTriangularSpatial {b M N : ℕ} (hb : 0 < b)
    (hM_even : Even M) (hM : 2 * b ≤ M)
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} {w : Fin N → ℂ} (hw : IsDoubleExactWeights M x w)
    (k : Fin 2 → ℤ) (hk : k ∈ multiIndexBox 2 M) :
    tensorTriangularSpectrum b (WithLp.toLp 2 (fun i ↦ (k i : ℝ))) =
      ∑ j : Fin N,
        w j * periodizeBandlimited (tensorTriangularSpatial b) (toTorus (x j)) *
          fourierExp (-k) (x j) := by
  have hM_pos : 0 < M := by omega
  rw [← fourier_tensorTriangularSpatial hb (WithLp.toLp 2 (fun i ↦ (k i : ℝ)))]
  exact reconstr_exact_bandlimited hM_pos hM_even hw (continuous_tensorTriangularSpatial b)
    (integrable_tensorTriangularSpatial hb)
    (fun v hv ↦ fourier_tensorTriangularSpatial_eq_zero_of_notMem hb hM hv) k hk

end TensorTriangularExample

end Papers.arxiv_2304_00094
