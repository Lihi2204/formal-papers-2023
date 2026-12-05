module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisca Vasconcelos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Panayotis Mertikopoulos, Georgios Piliouras, Michael I. Jordan, "A
   Quadratic Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games", arXiv:2311.10859
   (v1), https://arxiv.org/abs/2311.10859, DOI: https://doi.org/10.22331/q-2025-05-06-1737.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2311_10859.ConvexDuality

import PaperLib.Analysis.Matrix.NumericalRange
import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Structural Properties of Quantum Zero-Sum Games (`arXiv:2311.10859v1`)

This module establishes the core structural and variational properties of finite-valued quantum
zero-sum games from Vasconcelos–Vlatakis-Gkaragkounis–Mertikopoulos–Piliouras–Jordan (*A Quadratic
Speedup in Finding Nash Equilibria of Quantum Zero-Sum Games*, `arXiv:2311.10859v1`, Section 2,
Section 4, Appendix A, and Appendix C), proved under standard Lean axioms:

- **Complex matrix differentiation (Appendix A)**: trace orthogonality of symmetric and
  skew-symmetric matrices and the Wirtinger directional derivative identity along Hermitian curves;
- **Payoff observable, gradients, duality gap, and VI error (Section 2)**: Hermiticity and spectral
  norm bound `‖U‖ ≤ 1`, superoperator equivalence, inner-product identities, `Error = DG`,
  equivalence of Nash equilibria with strong variational inequality solutions, linearity of `F`,
  and exact skew-symmetry/monotonicity `⟨F(X) - F(Y), X - Y⟩ = 0`;
- **Strong vs. weak variational inequality solutions (Section 2, Appendix C.2)**: explicit
  counterexample showing monotone operators do not satisfy strong-to-weak max-VI in general,
  repaired versions for anti-monotone max-VI, monotone min-VI, and quantum zero-sum games, and
  weak-to-strong equivalence for continuous operators.
-/

public section

namespace Papers.arxiv_2311_10859

open Matrix Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Appendix A — Symmetric/Skew-Symmetric Trace and Wirtinger Derivative -/

/-- For a real symmetric matrix `A` and real skew-symmetric matrix `B`,
`Tr(A B) = Tr(Aᵀ B) = ∑ i, ∑ j, A i j * B i j = 0`. -/
theorem trace_mul_eq_zero_of_isSymm_of_isSkewSymm {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : Aᵀ = A) (hB : Bᵀ = -B) :
    (A * B).trace = 0 ∧ (Aᵀ * B).trace = 0 ∧ ∑ i : ι, ∑ j : ι, A i j * B i j = 0 := by
  have h1 : (A * B).trace = 0 := by
    have htr : (A * B).trace = -(A * B).trace := by
      calc (A * B).trace = ((A * B)ᵀ).trace := (Matrix.trace_transpose (A * B)).symm
        _ = (Bᵀ * Aᵀ).trace := by rw [Matrix.transpose_mul]
        _ = ((-B) * A).trace := by rw [hA, hB]
        _ = -(B * A).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
        _ = -(A * B).trace := by rw [Matrix.trace_mul_comm]
    linarith
  have h2 : (Aᵀ * B).trace = 0 := by simpa [hA] using h1
  have h3 : ∑ i : ι, ∑ j : ι, A i j * B i j = 0 := by
    have hsum : (Aᵀ * B).trace = ∑ j : ι, ∑ i : ι, A i j * B i j := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm] at hsum
    linarith
  exact ⟨h1, h2, h3⟩

/-- Wirtinger gradient matrix `W_{ij} = ∂u/∂X_{ij} - i ∂u/∂Y_{ij}` of a real-valued function on
complex matrices, evaluated via the real Fréchet derivative along coordinate basis matrices. -/
noncomputable def wirtingerGrad {ι : Type*} [DecidableEq ι]
    (u : Matrix ι ι ℂ → ℝ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦
    ((fderiv ℝ u M (Matrix.single i j (1 : ℂ)) : ℝ) : ℂ) -
      Complex.I * ((fderiv ℝ u M (Matrix.single i j Complex.I) : ℝ) : ℂ)

theorem wirtingerGrad_def {ι : Type*} [DecidableEq ι]
    (u : Matrix ι ι ℂ → ℝ) (M : Matrix ι ι ℂ) :
    wirtingerGrad u M =
      Matrix.of fun i j ↦
        ((fderiv ℝ u M (Matrix.single i j (1 : ℂ)) : ℝ) : ℂ) -
          Complex.I * ((fderiv ℝ u M (Matrix.single i j Complex.I) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem wirtingerGrad_apply {ι : Type*} [DecidableEq ι]
    (u : Matrix ι ι ℂ → ℝ) (M : Matrix ι ι ℂ) (i j : ι) :
    wirtingerGrad u M i j =
      ((fderiv ℝ u M (Matrix.single i j (1 : ℂ)) : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ u M (Matrix.single i j Complex.I) : ℝ) : ℂ) := by
  rfl

private lemma matrix_eq_sum_re_im_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M = ∑ i : ι, ∑ j : ι,
      ((M i j).re • Matrix.single i j (1 : ℂ) + (M i j).im • Matrix.single i j Complex.I) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
    Complex.real_smul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Complex.re_add_im]
    · intro j _ hjb; simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma conjTranspose_continuousLinearMap_apply {ι : Type*} [Finite ι] :
    ∃ T : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ, ∀ M, T M = Mᴴ := by
  let L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun M ↦ Mᴴ
      map_add' := fun A B ↦ Matrix.conjTranspose_add A B
      map_smul' := fun r A ↦ by
        ext i j
        simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  exact ⟨L.toContinuousLinearMap, fun _ ↦ rfl⟩

/-- Wirtinger directional derivative identity: for a differentiable curve `Z : ℝ → Matrix ι ι ℂ`
and a function `u : Matrix ι ι ℂ → ℝ` differentiable at `Z t`,
`deriv (u ∘ Z) t = Re Tr(Wᵀ * deriv Z t)` where `W = wirtingerGrad u (Z t)`. -/
theorem deriv_hermitian_curve_eq_trace_wirtinger {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : Matrix ι ι ℂ → ℝ} {Z : ℝ → Matrix ι ι ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u (Z t)) (hZ : DifferentiableAt ℝ Z t) :
    deriv (u ∘ Z) t = Complex.re ((wirtingerGrad u (Z t))ᵀ * deriv Z t).trace := by
  have hcomp : HasDerivAt (u ∘ Z) (fderiv ℝ u (Z t) (deriv Z t)) t :=
    hu.hasFDerivAt.comp_hasDerivAt t hZ.hasDerivAt
  rw [hcomp.deriv]
  set M : Matrix ι ι ℂ := deriv Z t
  set L : Matrix ι ι ℂ →L[ℝ] ℝ := fderiv ℝ u (Z t)
  have hLM : L M = ∑ i : ι, ∑ j : ι,
      ((M i j).re * L (Matrix.single i j (1 : ℂ)) +
        (M i j).im * L (Matrix.single i j Complex.I)) := by
    conv_lhs => rw [matrix_eq_sum_re_im_single M]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rw [hLM]
  have htr : ((wirtingerGrad u (Z t))ᵀ * M).trace =
      ∑ j : ι, ∑ i : ι, wirtingerGrad u (Z t) i j * M i j := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr, Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [wirtingerGrad_apply, L, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im]
  ring

/-- Full complex Wirtinger directional derivative identity along a Hermitian curve `Z` for a
Hermitian-invariant function `u` (`∀ M, u Mᴴ = u M`): the imaginary cross terms vanish by
`trace_mul_eq_zero_of_isSymm_of_isSkewSymm`, so
`(deriv (u ∘ Z) t : ℂ) = Tr((wirtingerGrad u (Z t))ᵀ * deriv Z t)`. -/
theorem ofReal_deriv_hermitian_curve_eq_trace_wirtinger {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : Matrix ι ι ℂ → ℝ} {Z : ℝ → Matrix ι ι ℂ} {t : ℝ}
    (hZ_herm : ∀ s, (Z s).IsHermitian) (hu_sym : ∀ M, u Mᴴ = u M)
    (hu : DifferentiableAt ℝ u (Z t)) (hZ : DifferentiableAt ℝ Z t) :
    ((deriv (u ∘ Z) t : ℝ) : ℂ) = ((wirtingerGrad u (Z t))ᵀ * deriv Z t).trace := by
  apply Complex.ext
  · simpa using deriv_hermitian_curve_eq_trace_wirtinger hu hZ
  · rw [Complex.ofReal_im]
    obtain ⟨T, hT⟩ := conjTranspose_continuousLinearMap_apply (ι := ι)
    have hM_herm : (deriv Z t).IsHermitian := by
      have hTZ : (fun s ↦ T (Z s)) = Z := by
        funext s; rw [hT]; exact hZ_herm s
      have hderiv : HasDerivAt (fun s ↦ T (Z s)) (T (deriv Z t)) t :=
        T.hasFDerivAt.comp_hasDerivAt t hZ.hasDerivAt
      rw [hTZ] at hderiv
      have heq := hderiv.deriv
      rw [hT] at heq
      exact heq.symm
    have hL_sym : ∀ V : Matrix ι ι ℂ, fderiv ℝ u (Z t) Vᴴ = fderiv ℝ u (Z t) V := by
      intro V
      have huT : u ∘ T = u := by funext M; simp [hT, hu_sym]
      have hf : HasFDerivAt (u ∘ T) ((fderiv ℝ u (Z t)).comp T) (Z t) := by
        have h1 : HasFDerivAt u (fderiv ℝ u (Z t)) (T (Z t)) := by
          rw [hT, (hZ_herm t).eq]; exact hu.hasFDerivAt
        exact h1.comp (Z t) T.hasFDerivAt
      rw [huT] at hf
      have huniq := hf.fderiv
      have := ContinuousLinearMap.ext_iff.mp huniq V
      simpa [hT] using this.symm
    let dX : Matrix ι ι ℝ := Matrix.of fun i j ↦ fderiv ℝ u (Z t) (Matrix.single i j (1 : ℂ))
    let dY : Matrix ι ι ℝ := Matrix.of fun i j ↦ fderiv ℝ u (Z t) (Matrix.single i j Complex.I)
    let X' : Matrix ι ι ℝ := Matrix.of fun i j ↦ (deriv Z t i j).re
    let Y' : Matrix ι ι ℝ := Matrix.of fun i j ↦ (deriv Z t i j).im
    have hdX : dXᵀ = dX := by
      ext i j
      simp only [dX, Matrix.transpose_apply, Matrix.of_apply]
      have hsing : (Matrix.single j i (1 : ℂ))ᴴ = Matrix.single i j (1 : ℂ) := by
        ext a b
        simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
      rw [← hsing, hL_sym]
    have hdY : dYᵀ = -dY := by
      ext i j
      simp only [dY, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      have hsing : (Matrix.single j i Complex.I)ᴴ = -Matrix.single i j Complex.I := by
        ext a b
        have hiff : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.single_apply, hiff]
        split_ifs <;> simp
      have := hL_sym (Matrix.single j i Complex.I)
      rw [hsing, map_neg] at this
      linarith
    have hX' : X'ᵀ = X' := by
      ext i j
      simp only [X', Matrix.transpose_apply, Matrix.of_apply]
      have h := congr_fun (congr_fun hM_herm.eq i) j
      have hre := congr_arg Complex.re h
      simpa [Matrix.conjTranspose_apply] using hre
    have hY' : Y'ᵀ = -Y' := by
      ext i j
      simp only [Y', Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      have h := congr_fun (congr_fun hM_herm.eq i) j
      have him := congr_arg Complex.im h
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
      linarith
    have hc1 := (trace_mul_eq_zero_of_isSymm_of_isSkewSymm hdX hY').2.2
    have hc2 := (trace_mul_eq_zero_of_isSymm_of_isSkewSymm hX' hdY).2.2
    have htr : ((wirtingerGrad u (Z t))ᵀ * deriv Z t).trace =
        ∑ j : ι, ∑ i : ι, wirtingerGrad u (Z t) i j * deriv Z t i j := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [htr, Finset.sum_comm, Complex.im_sum]
    have him : ∑ i : ι, (∑ j : ι, wirtingerGrad u (Z t) i j * deriv Z t i j).im =
        (∑ i : ι, ∑ j : ι, dX i j * Y' i j) - ∑ i : ι, ∑ j : ι, X' i j * dY i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.im_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [wirtingerGrad_apply, dX, dY, X', Y', Matrix.of_apply, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_re]
      ring
    rw [him, hc1, hc2, sub_self]

/-! ### Section 2: Payoff Observable, Gradients, Duality Gap, VI Error, and Linearity -/

section GameBasics

variable {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype Ω]

/-- Alice's payoff observable `U = ∑ ω, U(ω) P_ω` is Hermitian. -/
theorem QuantumZeroSumGame.payoffObservable_isHermitian (G : QuantumZeroSumGame ιA ιB Ω) :
    G.payoffObservable.IsHermitian := by
  rw [QuantumZeroSumGame.payoffObservable_def]
  change (∑ ω : Ω, (G.utility ω : ℂ) • G.povm ω)ᴴ = ∑ ω : Ω, (G.utility ω : ℂ) • G.povm ω
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (G.povm_posSemidef ω).isHermitian.eq]

/-- The L2 operator norm of the payoff observable satisfies `‖U‖ ≤ 1`. -/
theorem QuantumZeroSumGame.l2_opNorm_payoffObservable_le_one (G : QuantumZeroSumGame ιA ιB Ω) :
    ‖G.payoffObservable‖ ≤ 1 := by
  rw [← G.payoffObservable_isHermitian.numericalRadius_eq_l2_opNorm,
    Matrix.numericalRadius_le_iff zero_le_one]
  intro z hz
  rw [Matrix.mem_numericalRange_iff_exists_dotProduct] at hz
  rcases hz with ⟨x, hx, rfl⟩
  have hsum : star x.ofLp ⬝ᵥ G.payoffObservable *ᵥ x.ofLp =
      ∑ ω : Ω, (G.utility ω : ℂ) * (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp) := by
    rw [QuantumZeroSumGame.payoffObservable_def]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hsum]
  have hnonneg : ∀ ω : Ω, 0 ≤ (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp).re ∧
      (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp).im = 0 := fun ω ↦ by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (G.povm_posSemidef ω)).2 x.ofLp
    exact ⟨(Complex.le_def.mp h).1, (Complex.le_def.mp h).2.symm⟩
  have hnorm_p : ∀ ω : Ω, ‖star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp‖ =
      (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp).re := fun ω ↦ by
    have h := hnonneg ω
    conv_lhs => rw [← Complex.re_add_im (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp)]
    rw [h.2, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg h.1]
  have hsum_one : ∑ ω : Ω, (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp).re = 1 := by
    have h1 : ∑ ω : Ω, star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp = 1 := by
      have hdot : ∑ ω : Ω, star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp =
          star x.ofLp ⬝ᵥ (∑ ω : Ω, G.povm ω) *ᵥ x.ofLp := by
        simp [Matrix.sum_mulVec, dotProduct_sum]
      rw [hdot, G.povm_sum_eq_one, Matrix.one_mulVec]
      have hinner : star x.ofLp ⬝ᵥ x.ofLp = ⟪x, x⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner, inner_self_eq_norm_sq_to_K, hx]
      simp
    have := congr_arg Complex.re h1
    simpa [Complex.re_sum] using this
  calc ‖∑ ω : Ω, (G.utility ω : ℂ) * (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp)‖
      ≤ ∑ ω : Ω, ‖(G.utility ω : ℂ) * (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp)‖ := norm_sum_le _ _
    _ = ∑ ω : Ω, |G.utility ω| * (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp).re := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_p ω]
    _ ≤ ∑ ω : Ω, 1 * (star x.ofLp ⬝ᵥ G.povm ω *ᵥ x.ofLp).re := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        have hub : |G.utility ω| ≤ 1 := abs_le.mpr (G.utility_mem_Icc ω)
        exact mul_le_mul_of_nonneg_right hub (hnonneg ω).1
    _ = 1 := by simpa using hsum_one

/-- Expected payoff equals the utility-weighted sum of POVM outcome probabilities. -/
theorem QuantumZeroSumGame.expectedPayoff_eq_sum_outcomeProb (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) (β : Matrix ιB ιB ℂ) :
    G.expectedPayoff α β = ∑ ω : Ω, G.utility ω * G.outcomeProb ω α β := by
  rw [QuantumZeroSumGame.expectedPayoff_def, QuantumZeroSumGame.payoffObservable_def]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, QuantumZeroSumGame.outcomeProb_def]

private lemma re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (A * B).trace := by
  classical
  obtain ⟨U, hU⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  obtain ⟨V, hV⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hB
  have htr : (A * B).trace = ((U * Vᴴ)ᴴ * (U * Vᴴ)).trace := by
    rw [hU, hV, ← Matrix.mul_assoc (Uᴴ * U) Vᴴ V, Matrix.trace_mul_comm _ V,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [htr]
  change 0 ≤ RCLike.re ((U * Vᴴ)ᴴ * (U * Vᴴ)).trace
  rw [← Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  exact sq_nonneg _

/-- For valid density matrices `α ∈ A` and `β ∈ B`, Alice's expected payoff lies in `[-1, 1]`. -/
theorem QuantumZeroSumGame.expectedPayoff_mem_Icc (G : QuantumZeroSumGame ιA ιB Ω)
    {α : Matrix ιA ιA ℂ} {β : Matrix ιB ιB ℂ}
    (hα : α ∈ spectraplex ιA) (hβ : β ∈ spectraplex ιB) :
    G.expectedPayoff α β ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [G.expectedPayoff_eq_sum_outcomeProb]
  have hα_dm : α.IsDensityMatrix := mem_spectraplex_iff.mp hα
  have hβ_dm : β.IsDensityMatrix := mem_spectraplex_iff.mp hβ
  have hp_nonneg : ∀ ω : Ω, 0 ≤ G.outcomeProb ω α β := fun ω ↦ by
    rw [QuantumZeroSumGame.outcomeProb_def, (G.povm_posSemidef ω).isHermitian.eq]
    exact re_trace_mul_nonneg_of_posSemidef (G.povm_posSemidef ω)
      (hα_dm.posSemidef.kronecker hβ_dm.posSemidef)
  have hp_sum : ∑ ω : Ω, G.outcomeProb ω α β = 1 := by
    simp only [QuantumZeroSumGame.outcomeProb_def]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.conjTranspose_sum,
      G.povm_sum_eq_one, Matrix.conjTranspose_one, one_mul, Matrix.trace_kronecker,
      hα_dm.trace, hβ_dm.trace, mul_one, Complex.one_re]
  constructor
  · calc (-1 : ℝ) = ∑ ω : Ω, (-1) * G.outcomeProb ω α β := by
          rw [← Finset.mul_sum, hp_sum, mul_one]
      _ ≤ ∑ ω : Ω, G.utility ω * G.outcomeProb ω α β :=
          Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_right (G.utility_mem_Icc ω).1 (hp_nonneg ω)
  · calc ∑ ω : Ω, G.utility ω * G.outcomeProb ω α β
        ≤ ∑ ω : Ω, 1 * G.outcomeProb ω α β :=
          Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_right (G.utility_mem_Icc ω).2 (hp_nonneg ω)
      _ = 1 := by simpa using hp_sum

/-- Alice's payoff gradient equals Jain–Watrous's superoperator applied to `βᵀ`. -/
theorem QuantumZeroSumGame.aliceGrad_eq_aliceSuperop_transpose (G : QuantumZeroSumGame ιA ιB Ω)
    (β : Matrix ιB ιB ℂ) :
    G.aliceGrad β = G.aliceSuperop βᵀ := by
  rw [QuantumZeroSumGame.aliceGrad_def, QuantumZeroSumGame.aliceSuperop_def,
    G.payoffObservable_isHermitian.eq, Matrix.transpose_transpose]

/-- Bob's payoff gradient equals the negated adjoint superoperator applied to `αᵀ`. -/
theorem QuantumZeroSumGame.bobGrad_eq_neg_bobSuperop_transpose (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) :
    G.bobGrad α = -G.bobSuperop αᵀ := by
  rw [QuantumZeroSumGame.bobGrad_def, QuantumZeroSumGame.bobSuperop_def,
    G.payoffObservable_isHermitian.eq, Matrix.transpose_transpose]

private lemma partialTraceRight_one_kronecker_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (B : Matrix n n ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    (((1 : Matrix m m ℂ) ⊗ₖ B) * Y).partialTraceRight =
      (Y * ((1 : Matrix m m ℂ) ⊗ₖ B)).partialTraceRight := by
  ext i j
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hL : ∀ k : n,
      (∑ x : m, ∑ y : n, (if i = x then (1 : ℂ) else 0) * B k y * Y (x, y) (j, k)) =
        ∑ y : n, B k y * Y (i, y) (j, k) := fun k ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi; simp [hxi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hR : ∀ k : n,
      (∑ x : m, ∑ y : n, Y (i, k) (x, y) * ((if x = j then (1 : ℂ) else 0) * B y k)) =
        ∑ y : n, Y (i, k) (j, y) * B y k := fun k ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; simp [hxj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

private lemma partialTraceLeft_kronecker_one_mul {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    ((A ⊗ₖ (1 : Matrix n n ℂ)) * Y).partialTraceLeft =
      (Y * (A ⊗ₖ (1 : Matrix n n ℂ))).partialTraceLeft := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hL : ∀ k : m,
      (∑ x : m, ∑ y : n, A k x * (if i = y then (1 : ℂ) else 0) * Y (x, y) (k, j)) =
        ∑ x : m, A k x * Y (x, i) (k, j) := fun k ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro y _ hyi; simp [hyi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hR : ∀ k : m,
      (∑ x : m, ∑ y : n, Y (k, i) (x, y) * (A x k * if y = j then (1 : ℂ) else 0)) =
        ∑ x : m, Y (k, i) (x, j) * A x k := fun k ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hyj; simp [hyj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Alice's payoff gradient is Hermitian whenever Bob's matrix `β` is Hermitian. -/
theorem QuantumZeroSumGame.aliceGrad_isHermitian (G : QuantumZeroSumGame ιA ιB Ω)
    {β : Matrix ιB ιB ℂ} (hβ : β.IsHermitian) : (G.aliceGrad β).IsHermitian := by
  rw [QuantumZeroSumGame.aliceGrad_def]
  change ((G.payoffObservableᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ β)).partialTraceRight)ᴴ =
    (G.payoffObservableᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ β)).partialTraceRight
  rw [← Matrix.partialTraceRight_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hβ.eq,
    Matrix.conjTranspose_conjTranspose, G.payoffObservable_isHermitian.eq]
  exact partialTraceRight_one_kronecker_mul β G.payoffObservable

/-- Bob's payoff gradient is Hermitian whenever Alice's matrix `α` is Hermitian. -/
theorem QuantumZeroSumGame.bobGrad_isHermitian (G : QuantumZeroSumGame ιA ιB Ω)
    {α : Matrix ιA ιA ℂ} (hα : α.IsHermitian) : (G.bobGrad α).IsHermitian := by
  rw [QuantumZeroSumGame.bobGrad_def]
  have h : ((G.payoffObservableᴴ * (α ⊗ₖ (1 : Matrix ιB ιB ℂ))).partialTraceLeft).IsHermitian := by
    change ((G.payoffObservableᴴ * (α ⊗ₖ (1 : Matrix ιB ιB ℂ))).partialTraceLeft)ᴴ =
      (G.payoffObservableᴴ * (α ⊗ₖ (1 : Matrix ιB ιB ℂ))).partialTraceLeft
    rw [← Matrix.partialTraceLeft_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hα.eq,
      Matrix.conjTranspose_conjTranspose, G.payoffObservable_isHermitian.eq]
    exact partialTraceLeft_kronecker_one_mul α G.payoffObservable
  exact h.neg

/-- The joint payoff gradient preserves componentwise Hermiticity. -/
theorem QuantumZeroSumGame.jointGrad_isJointHermitian (G : QuantumZeroSumGame ιA ιB Ω)
    {Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hΨ : IsJointHermitian Ψ) :
    IsJointHermitian (G.jointGrad Ψ) := by
  rw [isJointHermitian_iff, G.jointGrad_fst, G.jointGrad_snd]
  exact ⟨G.aliceGrad_isHermitian (isJointHermitian_iff.mp hΨ).2,
    G.bobGrad_isHermitian (isJointHermitian_iff.mp hΨ).1⟩

/-- Expected payoff expressed via Alice's payoff gradient:
`u(α, β) = Re Tr(αᴴ F_α(β))` for Hermitian `α`. -/
theorem QuantumZeroSumGame.expectedPayoff_eq_re_trace_aliceGrad (G : QuantumZeroSumGame ιA ιB Ω)
    {α : Matrix ιA ιA ℂ} (hα : α.IsHermitian) (β : Matrix ιB ιB ℂ) :
    G.expectedPayoff α β = Complex.re (αᴴ * G.aliceGrad β).trace := by
  rw [QuantumZeroSumGame.expectedPayoff_def, QuantumZeroSumGame.aliceGrad_def, hα.eq,
    ← Matrix.partialTraceRight_kronecker_one_mul, Matrix.trace_partialTraceRight,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    Matrix.trace_mul_comm]

/-- Expected payoff expressed via Bob's payoff gradient:
`u(α, β) = -Re Tr(βᴴ F_β(α))` for Hermitian `β`. -/
theorem QuantumZeroSumGame.expectedPayoff_eq_neg_re_trace_bobGrad (G : QuantumZeroSumGame ιA ιB Ω)
    (α : Matrix ιA ιA ℂ) {β : Matrix ιB ιB ℂ} (hβ : β.IsHermitian) :
    G.expectedPayoff α β = -Complex.re (βᴴ * G.bobGrad α).trace := by
  rw [QuantumZeroSumGame.expectedPayoff_def, QuantumZeroSumGame.bobGrad_def, hβ.eq,
    Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re, neg_neg,
    ← Matrix.partialTraceLeft_one_kronecker_mul, Matrix.trace_partialTraceLeft,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
    Matrix.trace_mul_comm]

/-- For any componentwise Hermitian `Ψ`, `⟨Ψ, F(Ψ)⟩ = 0`. -/
theorem QuantumZeroSumGame.jointInner_self_jointGrad_eq_zero (G : QuantumZeroSumGame ιA ιB Ω)
    {Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hΨ : IsJointHermitian Ψ) :
    jointInner Ψ (G.jointGrad Ψ) = 0 := by
  have hΨ' := isJointHermitian_iff.mp hΨ
  rw [jointInner_def, G.jointGrad_fst, G.jointGrad_snd,
    ← G.expectedPayoff_eq_re_trace_aliceGrad hΨ'.1 Ψ.2]
  have hbob := G.expectedPayoff_eq_neg_re_trace_bobGrad Ψ.1 hΨ'.2
  linarith

/-- For componentwise Hermitian `Ψ` and `Ψ̃`,
`⟨Ψ - Ψ̃, F(Ψ)⟩ = u(Ψ.1, Ψ̃.2) - u(Ψ̃.1, Ψ.2)`. -/
theorem QuantumZeroSumGame.jointInner_sub_jointGrad_eq_expectedPayoff_sub
    (G : QuantumZeroSumGame ιA ιB Ω)
    {Ψ ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hΨ : IsJointHermitian Ψ) (hΨTilde : IsJointHermitian ΨTilde) :
    jointInner (Ψ - ΨTilde) (G.jointGrad Ψ) =
      G.expectedPayoff Ψ.1 ΨTilde.2 - G.expectedPayoff ΨTilde.1 Ψ.2 := by
  have hT' := isJointHermitian_iff.mp hΨTilde
  rw [jointInner_sub_left, G.jointInner_self_jointGrad_eq_zero hΨ, zero_sub,
    jointInner_def, G.jointGrad_fst, G.jointGrad_snd,
    ← G.expectedPayoff_eq_re_trace_aliceGrad hT'.1 Ψ.2]
  have hbob := G.expectedPayoff_eq_neg_re_trace_bobGrad Ψ.1 hT'.2
  linarith

/-- For componentwise Hermitian `Ψ` and `ΨStar`,
`⟨Ψ - ΨStar, F(ΨStar)⟩ = u(Ψ.1, ΨStar.2) - u(ΨStar.1, Ψ.2)`. -/
theorem QuantumZeroSumGame.jointInner_sub_jointGrad_right_eq_expectedPayoff_sub
    (G : QuantumZeroSumGame ιA ιB Ω)
    {Ψ ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hΨ : IsJointHermitian Ψ) (hΨStar : IsJointHermitian ΨStar) :
    jointInner (Ψ - ΨStar) (G.jointGrad ΨStar) =
      G.expectedPayoff Ψ.1 ΨStar.2 - G.expectedPayoff ΨStar.1 Ψ.2 := by
  have hΨ' := isJointHermitian_iff.mp hΨ
  rw [jointInner_sub_left, G.jointInner_self_jointGrad_eq_zero hΨStar, sub_zero,
    jointInner_def, G.jointGrad_fst, G.jointGrad_snd,
    ← G.expectedPayoff_eq_re_trace_aliceGrad hΨ'.1 ΨStar.2]
  have hbob := G.expectedPayoff_eq_neg_re_trace_bobGrad ΨStar.1 hΨ'.2
  linarith

private lemma bddAbove_expectedPayoff_left (G : QuantumZeroSumGame ιA ιB Ω)
    {β : Matrix ιB ιB ℂ} (hβ : β ∈ spectraplex ιB) :
    BddAbove ((fun α ↦ G.expectedPayoff α β) '' spectraplex ιA) :=
  ⟨1, by rintro _ ⟨α, hα, rfl⟩; exact (G.expectedPayoff_mem_Icc hα hβ).2⟩

private lemma bddBelow_expectedPayoff_right (G : QuantumZeroSumGame ιA ιB Ω)
    {α : Matrix ιA ιA ℂ} (hα : α ∈ spectraplex ιA) :
    BddBelow ((fun β ↦ G.expectedPayoff α β) '' spectraplex ιB) :=
  ⟨-1, by rintro _ ⟨β, hβ, rfl⟩; exact (G.expectedPayoff_mem_Icc hα hβ).1⟩

private lemma bddAbove_viError_image (G : QuantumZeroSumGame ιA ιB Ω)
    {ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hΨTilde : ΨTilde ∈ jointSpectraplex ιA ιB) :
    BddAbove ((fun Ψ ↦ jointInner (Ψ - ΨTilde) (G.jointGrad Ψ)) '' jointSpectraplex ιA ιB) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨Ψ, hΨ, rfl⟩
  dsimp only
  rw [G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
    (isJointHermitian_of_mem_jointSpectraplex hΨ)
    (isJointHermitian_of_mem_jointSpectraplex hΨTilde)]
  have hΨ' := mem_jointSpectraplex_iff.mp hΨ
  have hT' := mem_jointSpectraplex_iff.mp hΨTilde
  have h1 := (G.expectedPayoff_mem_Icc (mem_spectraplex_iff.mpr hΨ'.1)
    (mem_spectraplex_iff.mpr hT'.2)).2
  have h2 := (G.expectedPayoff_mem_Icc (mem_spectraplex_iff.mpr hT'.1)
    (mem_spectraplex_iff.mpr hΨ'.2)).1
  linarith

/-- For any feasible joint state `Ψ̃ ∈ C`, the VI error function equals the duality gap:
`Error(Ψ̃) = DG(Ψ̃)`. -/
theorem QuantumZeroSumGame.viError_eq_dualityGap (G : QuantumZeroSumGame ιA ιB Ω)
    [Nonempty ιA] [Nonempty ιB]
    {ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hΨTilde : ΨTilde ∈ jointSpectraplex ιA ιB) :
    G.viError ΨTilde = G.dualityGap ΨTilde := by
  rw [QuantumZeroSumGame.viError_def, QuantumZeroSumGame.dualityGap_def]
  have hT' := mem_jointSpectraplex_iff.mp hΨTilde
  have hA_ne : ((fun α ↦ G.expectedPayoff α ΨTilde.2) '' spectraplex ιA).Nonempty :=
    ⟨_, ⟨maximallyMixed ιA, maximallyMixed_mem_spectraplex ιA, rfl⟩⟩
  have hB_ne : ((fun β ↦ G.expectedPayoff ΨTilde.1 β) '' spectraplex ιB).Nonempty :=
    ⟨_, ⟨maximallyMixed ιB, maximallyMixed_mem_spectraplex ιB, rfl⟩⟩
  have hAB_ne : ((fun Ψ ↦ jointInner (Ψ - ΨTilde) (G.jointGrad Ψ)) ''
      jointSpectraplex ιA ιB).Nonempty :=
    ⟨_, ⟨ΨTilde, hΨTilde, rfl⟩⟩
  have hA_bdd := bddAbove_expectedPayoff_left G (mem_spectraplex_iff.mpr hT'.2)
  have hB_bdd := bddBelow_expectedPayoff_right G (mem_spectraplex_iff.mpr hT'.1)
  have hAB_bdd := bddAbove_viError_image G hΨTilde
  apply le_antisymm
  · refine csSup_le hAB_ne ?_
    rintro _ ⟨Ψ, hΨ, rfl⟩
    dsimp only
    have hΨ' := mem_jointSpectraplex_iff.mp hΨ
    rw [G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
      (isJointHermitian_of_mem_jointSpectraplex hΨ)
      (isJointHermitian_of_mem_jointSpectraplex hΨTilde)]
    have h1 : G.expectedPayoff Ψ.1 ΨTilde.2 ≤
        sSup ((fun α ↦ G.expectedPayoff α ΨTilde.2) '' spectraplex ιA) :=
      le_csSup hA_bdd ⟨Ψ.1, mem_spectraplex_iff.mpr hΨ'.1, rfl⟩
    have h2 : sInf ((fun β ↦ G.expectedPayoff ΨTilde.1 β) '' spectraplex ιB) ≤
        G.expectedPayoff ΨTilde.1 Ψ.2 :=
      csInf_le hB_bdd ⟨Ψ.2, mem_spectraplex_iff.mpr hΨ'.2, rfl⟩
    linarith
  · rw [sub_le_iff_le_add]
    refine csSup_le hA_ne ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [← sub_le_iff_le_add']
    refine le_csInf hB_ne ?_
    rintro _ ⟨β, hβ, rfl⟩
    rw [sub_le_iff_le_add']
    have hαβ : (α, β) ∈ jointSpectraplex ιA ιB :=
      mem_jointSpectraplex_iff.mpr ⟨mem_spectraplex_iff.mp hα, mem_spectraplex_iff.mp hβ⟩
    have hle : jointInner ((α, β) - ΨTilde) (G.jointGrad (α, β)) ≤
        sSup ((fun Ψ ↦ jointInner (Ψ - ΨTilde) (G.jointGrad Ψ)) '' jointSpectraplex ιA ιB) :=
      le_csSup hAB_bdd ⟨(α, β), hαβ, rfl⟩
    rw [G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
      (isJointHermitian_of_mem_jointSpectraplex hαβ)
      (isJointHermitian_of_mem_jointSpectraplex hΨTilde)] at hle
    linarith

/-- The VI error function is nonnegative on the joint spectraplex. -/
theorem QuantumZeroSumGame.viError_nonneg (G : QuantumZeroSumGame ιA ιB Ω)
    {ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hΨTilde : ΨTilde ∈ jointSpectraplex ιA ιB) :
    0 ≤ G.viError ΨTilde := by
  rw [QuantumZeroSumGame.viError_def]
  have hmem : jointInner (ΨTilde - ΨTilde) (G.jointGrad ΨTilde) ∈
      (fun Ψ ↦ jointInner (Ψ - ΨTilde) (G.jointGrad Ψ)) '' jointSpectraplex ιA ιB :=
    ⟨ΨTilde, hΨTilde, rfl⟩
  have hzero : jointInner (ΨTilde - ΨTilde) (G.jointGrad ΨTilde) = 0 := by
    rw [sub_self, jointInner_zero_left]
  rw [← hzero]
  exact le_csSup (bddAbove_viError_image G hΨTilde) hmem

/-- A feasible joint state `Ψ̃ ∈ C` has zero VI error iff it is an exact Nash equilibrium. -/
theorem QuantumZeroSumGame.viError_eq_zero_iff_isNashEquilibrium (G : QuantumZeroSumGame ιA ιB Ω)
    {ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} (hΨTilde : ΨTilde ∈ jointSpectraplex ιA ιB) :
    G.viError ΨTilde = 0 ↔ G.IsNashEquilibrium ΨTilde := by
  have hbdd := bddAbove_viError_image G hΨTilde
  have hT' := mem_jointSpectraplex_iff.mp hΨTilde
  have hne : ((fun Ψ ↦ jointInner (Ψ - ΨTilde) (G.jointGrad Ψ)) ''
      jointSpectraplex ιA ιB).Nonempty := ⟨_, ⟨ΨTilde, hΨTilde, rfl⟩⟩
  constructor
  · intro h0
    rw [QuantumZeroSumGame.isNashEquilibrium_def]
    refine ⟨hΨTilde, fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · have hmem : (α, ΨTilde.2) ∈ jointSpectraplex ιA ιB :=
        mem_jointSpectraplex_iff.mpr ⟨mem_spectraplex_iff.mp hα, hT'.2⟩
      have hle : jointInner ((α, ΨTilde.2) - ΨTilde) (G.jointGrad (α, ΨTilde.2)) ≤
          G.viError ΨTilde := by
        rw [QuantumZeroSumGame.viError_def]
        exact le_csSup hbdd ⟨(α, ΨTilde.2), hmem, rfl⟩
      rw [h0, G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
        (isJointHermitian_of_mem_jointSpectraplex hmem)
        (isJointHermitian_of_mem_jointSpectraplex hΨTilde)] at hle
      linarith
    · have hmem : (ΨTilde.1, β) ∈ jointSpectraplex ιA ιB :=
        mem_jointSpectraplex_iff.mpr ⟨hT'.1, mem_spectraplex_iff.mp hβ⟩
      have hle : jointInner ((ΨTilde.1, β) - ΨTilde) (G.jointGrad (ΨTilde.1, β)) ≤
          G.viError ΨTilde := by
        rw [QuantumZeroSumGame.viError_def]
        exact le_csSup hbdd ⟨(ΨTilde.1, β), hmem, rfl⟩
      rw [h0, G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
        (isJointHermitian_of_mem_jointSpectraplex hmem)
        (isJointHermitian_of_mem_jointSpectraplex hΨTilde)] at hle
      linarith
  · intro hNE
    rw [QuantumZeroSumGame.isNashEquilibrium_def] at hNE
    apply le_antisymm _ (G.viError_nonneg hΨTilde)
    rw [QuantumZeroSumGame.viError_def]
    refine csSup_le hne ?_
    rintro _ ⟨Ψ, hΨ, rfl⟩
    dsimp only
    have hΨ' := mem_jointSpectraplex_iff.mp hΨ
    rw [G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
      (isJointHermitian_of_mem_jointSpectraplex hΨ)
      (isJointHermitian_of_mem_jointSpectraplex hΨTilde)]
    have h1 := hNE.2.1 Ψ.1 (mem_spectraplex_iff.mpr hΨ'.1)
    have h2 := hNE.2.2 Ψ.2 (mem_spectraplex_iff.mpr hΨ'.2)
    linarith

/-- Bounding the VI error by `ε` certifies an additive `ε`-approximate Nash equilibrium. -/
theorem QuantumZeroSumGame.isAdditiveEpsNash_of_viError_le (G : QuantumZeroSumGame ιA ιB Ω)
    {ε : ℝ} {ΨTilde : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hΨTilde : ΨTilde ∈ jointSpectraplex ιA ιB) (herr : G.viError ΨTilde ≤ ε) :
    G.IsAdditiveEpsNash ε ΨTilde := by
  have hbdd := bddAbove_viError_image G hΨTilde
  have hT' := mem_jointSpectraplex_iff.mp hΨTilde
  rw [QuantumZeroSumGame.isAdditiveEpsNash_def]
  refine ⟨hΨTilde, fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
  · have hmem : (α, ΨTilde.2) ∈ jointSpectraplex ιA ιB :=
      mem_jointSpectraplex_iff.mpr ⟨mem_spectraplex_iff.mp hα, hT'.2⟩
    have hle : jointInner ((α, ΨTilde.2) - ΨTilde) (G.jointGrad (α, ΨTilde.2)) ≤ ε := by
      refine le_trans ?_ herr
      rw [QuantumZeroSumGame.viError_def]
      exact le_csSup hbdd ⟨(α, ΨTilde.2), hmem, rfl⟩
    rw [G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
      (isJointHermitian_of_mem_jointSpectraplex hmem)
      (isJointHermitian_of_mem_jointSpectraplex hΨTilde)] at hle
    linarith
  · have hmem : (ΨTilde.1, β) ∈ jointSpectraplex ιA ιB :=
      mem_jointSpectraplex_iff.mpr ⟨hT'.1, mem_spectraplex_iff.mp hβ⟩
    have hle : jointInner ((ΨTilde.1, β) - ΨTilde) (G.jointGrad (ΨTilde.1, β)) ≤ ε := by
      refine le_trans ?_ herr
      rw [QuantumZeroSumGame.viError_def]
      exact le_csSup hbdd ⟨(ΨTilde.1, β), hmem, rfl⟩
    rw [G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
      (isJointHermitian_of_mem_jointSpectraplex hmem)
      (isJointHermitian_of_mem_jointSpectraplex hΨTilde)] at hle
    linarith

/-- Exact Nash equilibria coincide with strong solutions of the maximization variational
inequality. -/
theorem QuantumZeroSumGame.isNashEquilibrium_iff_isStrongVI (G : QuantumZeroSumGame ιA ιB Ω)
    {ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ} :
    G.IsNashEquilibrium ΨStar ↔ G.IsStrongVI ΨStar := by
  rw [QuantumZeroSumGame.isNashEquilibrium_def, QuantumZeroSumGame.isStrongVI_def]
  constructor
  · rintro ⟨hmem, hA, hB⟩
    refine ⟨hmem, fun Ψ hΨ ↦ ?_⟩
    have hΨ' := mem_jointSpectraplex_iff.mp hΨ
    rw [G.jointInner_sub_jointGrad_right_eq_expectedPayoff_sub
      (isJointHermitian_of_mem_jointSpectraplex hΨ)
      (isJointHermitian_of_mem_jointSpectraplex hmem)]
    linarith [hA Ψ.1 (mem_spectraplex_iff.mpr hΨ'.1), hB Ψ.2 (mem_spectraplex_iff.mpr hΨ'.2)]
  · rintro ⟨hmem, hVI⟩
    have hM' := mem_jointSpectraplex_iff.mp hmem
    refine ⟨hmem, fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · have hpair : (α, ΨStar.2) ∈ jointSpectraplex ιA ιB :=
        mem_jointSpectraplex_iff.mpr ⟨mem_spectraplex_iff.mp hα, hM'.2⟩
      have h := hVI (α, ΨStar.2) hpair
      rw [G.jointInner_sub_jointGrad_right_eq_expectedPayoff_sub
        (isJointHermitian_of_mem_jointSpectraplex hpair)
        (isJointHermitian_of_mem_jointSpectraplex hmem)] at h
      linarith
    · have hpair : (ΨStar.1, β) ∈ jointSpectraplex ιA ιB :=
        mem_jointSpectraplex_iff.mpr ⟨hM'.1, mem_spectraplex_iff.mp hβ⟩
      have h := hVI (ΨStar.1, β) hpair
      rw [G.jointInner_sub_jointGrad_right_eq_expectedPayoff_sub
        (isJointHermitian_of_mem_jointSpectraplex hpair)
        (isJointHermitian_of_mem_jointSpectraplex hmem)] at h
      linarith

/-- Alice's payoff gradient commutes with complex scalar multiplication. -/
theorem QuantumZeroSumGame.aliceGrad_smul (G : QuantumZeroSumGame ιA ιB Ω)
    (c : ℂ) (β : Matrix ιB ιB ℂ) : G.aliceGrad (c • β) = c • G.aliceGrad β := by
  rw [QuantumZeroSumGame.aliceGrad_def, QuantumZeroSumGame.aliceGrad_def,
    Matrix.kronecker_smul, Matrix.mul_smul, Matrix.partialTraceRight_smul]

/-- Alice's payoff gradient is additive. -/
theorem QuantumZeroSumGame.aliceGrad_add (G : QuantumZeroSumGame ιA ιB Ω)
    (β₁ β₂ : Matrix ιB ιB ℂ) : G.aliceGrad (β₁ + β₂) = G.aliceGrad β₁ + G.aliceGrad β₂ := by
  rw [QuantumZeroSumGame.aliceGrad_def, QuantumZeroSumGame.aliceGrad_def,
    QuantumZeroSumGame.aliceGrad_def, Matrix.kronecker_add, Matrix.mul_add,
    Matrix.partialTraceRight_add]

/-- Alice's payoff gradient preserves subtraction. -/
theorem QuantumZeroSumGame.aliceGrad_sub (G : QuantumZeroSumGame ιA ιB Ω)
    (β₁ β₂ : Matrix ιB ιB ℂ) : G.aliceGrad (β₁ - β₂) = G.aliceGrad β₁ - G.aliceGrad β₂ := by
  rw [sub_eq_add_neg, G.aliceGrad_add, ← neg_one_smul ℂ β₂, G.aliceGrad_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Bob's payoff gradient commutes with complex scalar multiplication. -/
theorem QuantumZeroSumGame.bobGrad_smul (G : QuantumZeroSumGame ιA ιB Ω)
    (c : ℂ) (α : Matrix ιA ιA ℂ) : G.bobGrad (c • α) = c • G.bobGrad α := by
  rw [QuantumZeroSumGame.bobGrad_def, QuantumZeroSumGame.bobGrad_def,
    Matrix.smul_kronecker, Matrix.mul_smul, Matrix.partialTraceLeft_smul, smul_neg]

/-- Bob's payoff gradient is additive. -/
theorem QuantumZeroSumGame.bobGrad_add (G : QuantumZeroSumGame ιA ιB Ω)
    (α₁ α₂ : Matrix ιA ιA ℂ) : G.bobGrad (α₁ + α₂) = G.bobGrad α₁ + G.bobGrad α₂ := by
  rw [QuantumZeroSumGame.bobGrad_def, QuantumZeroSumGame.bobGrad_def,
    QuantumZeroSumGame.bobGrad_def, Matrix.add_kronecker, Matrix.mul_add,
    Matrix.partialTraceLeft_add, neg_add]

/-- Bob's payoff gradient preserves subtraction. -/
theorem QuantumZeroSumGame.bobGrad_sub (G : QuantumZeroSumGame ιA ιB Ω)
    (α₁ α₂ : Matrix ιA ιA ℂ) : G.bobGrad (α₁ - α₂) = G.bobGrad α₁ - G.bobGrad α₂ := by
  rw [sub_eq_add_neg, G.bobGrad_add, ← neg_one_smul ℂ α₂, G.bobGrad_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- The joint payoff gradient commutes with complex scalar multiplication. -/
theorem QuantumZeroSumGame.jointGrad_smul (G : QuantumZeroSumGame ιA ιB Ω)
    (c : ℂ) (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.jointGrad (c • Ψ) = c • G.jointGrad Ψ := by
  ext <;> simp [G.aliceGrad_smul, G.bobGrad_smul]

/-- The joint payoff gradient commutes with real scalar multiplication. -/
theorem QuantumZeroSumGame.jointGrad_smul_real (G : QuantumZeroSumGame ιA ιB Ω)
    (r : ℝ) (Ψ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.jointGrad (r • Ψ) = r • G.jointGrad Ψ := by
  have h : r • Ψ = (r : ℂ) • Ψ := by
    ext <;> simp [Complex.real_smul]
  have h2 : r • G.jointGrad Ψ = (r : ℂ) • G.jointGrad Ψ := by
    ext <;> simp [Complex.real_smul]
  rw [h, h2, G.jointGrad_smul]

/-- The joint payoff gradient is additive. -/
theorem QuantumZeroSumGame.jointGrad_add (G : QuantumZeroSumGame ιA ιB Ω)
    (Ψ₁ Ψ₂ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.jointGrad (Ψ₁ + Ψ₂) = G.jointGrad Ψ₁ + G.jointGrad Ψ₂ := by
  ext <;> simp [G.aliceGrad_add, G.bobGrad_add]

/-- The joint payoff gradient preserves subtraction. -/
theorem QuantumZeroSumGame.jointGrad_sub (G : QuantumZeroSumGame ιA ιB Ω)
    (Ψ₁ Ψ₂ : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    G.jointGrad (Ψ₁ - Ψ₂) = G.jointGrad Ψ₁ - G.jointGrad Ψ₂ := by
  ext <;> simp [G.aliceGrad_sub, G.bobGrad_sub]

/-- Exact skew-symmetry of the payoff gradient operator for any componentwise Hermitian `X, Y`:
`⟨F(X) - F(Y), X - Y⟩ = 0`. -/
theorem QuantumZeroSumGame.jointInner_jointGrad_sub_eq_zero (G : QuantumZeroSumGame ιA ιB Ω)
    {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : IsJointHermitian X) (hY : IsJointHermitian Y) :
    jointInner (G.jointGrad X - G.jointGrad Y) (X - Y) = 0 := by
  have hX' := isJointHermitian_iff.mp hX
  have hY' := isJointHermitian_iff.mp hY
  rw [← G.jointGrad_sub, jointInner_comm]
  exact G.jointInner_self_jointGrad_eq_zero
    (isJointHermitian_iff.mpr ⟨hX'.1.sub hY'.1, hX'.2.sub hY'.2⟩)

/-- Monotonicity of `F` (`lemma:monotone`):
`⟨F(X) - F(Y), X - Y⟩ ≥ 0` for all componentwise Hermitian `X, Y`. -/
theorem QuantumZeroSumGame.jointGrad_monotone (G : QuantumZeroSumGame ιA ιB Ω)
    {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : IsJointHermitian X) (hY : IsJointHermitian Y) :
    0 ≤ jointInner (G.jointGrad X - G.jointGrad Y) (X - Y) := by
  rw [G.jointInner_jointGrad_sub_eq_zero hX hY]

/-- Anti-monotonicity of `F`: `⟨F(X) - F(Y), X - Y⟩ ≤ 0` for all componentwise Hermitian `X, Y`. -/
theorem QuantumZeroSumGame.jointGrad_antimonotone (G : QuantumZeroSumGame ιA ιB Ω)
    {X Y : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hX : IsJointHermitian X) (hY : IsJointHermitian Y) :
    jointInner (G.jointGrad X - G.jointGrad Y) (X - Y) ≤ 0 := by
  rw [G.jointInner_jointGrad_sub_eq_zero hX hY]

end GameBasics

/-! ### Section 3: Strong and Weak Variational Inequality Solutions -/

private lemma single_diag_mem_spectraplex (k : Fin 2) :
    Matrix.single k k (1 : ℂ) ∈ spectraplex (Fin 2) := by
  rw [mem_spectraplex_iff, Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    · simp only [dotProduct, Matrix.mulVec, Matrix.single_apply]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp only [and_self, ↓reduceIte, one_mul, Pi.star_apply, Complex.star_def,
            Complex.conj_mul']
          exact_mod_cast sq_nonneg ‖v k‖
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro i _ hik
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
        simp [Ne.symm hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
  · simp [Matrix.trace, Matrix.diag, Matrix.single_apply]

/-- Counterexample refuting the literal sign convention of Lemma `thm:strong_weak`:
on `jointSpectraplex (Fin 2) (Fin 2)`, there exists a monotone operator `F` (satisfying
`⟨F(X) - F(Y), X - Y⟩ ≥ 0`) and a strong maximization-VI solution `Ψ*`
(`∀ Ψ ∈ C, ⟨Ψ - Ψ*, F(Ψ*)⟩ ≤ 0`) that fails the weak maximization-VI inequality
(`∃ Ψ ∈ C, ⟨Ψ* - Ψ, F(Ψ)⟩ < 0`). -/
theorem not_strong_implies_weak_of_monotone_maxVI :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →
        Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)
      (ΨStar : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ),
      (∀ X Y, 0 ≤ jointInner (F X - F Y) (X - Y)) ∧
      ΨStar ∈ jointSpectraplex (Fin 2) (Fin 2) ∧
      (∀ Ψ ∈ jointSpectraplex (Fin 2) (Fin 2), jointInner (Ψ - ΨStar) (F ΨStar) ≤ 0) ∧
      ∃ Ψ ∈ jointSpectraplex (Fin 2) (Fin 2), jointInner (ΨStar - Ψ) (F Ψ) < 0 := by
  let E0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let E1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let F : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →
      Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
    fun X ↦ (X.1 - (1 / 2 : ℂ) • E0, 0)
  let ΨStar : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ := (E0, E0)
  have hE0 : E0.IsDensityMatrix := mem_spectraplex_iff.mp (single_diag_mem_spectraplex 0)
  have hE1 : E1.IsDensityMatrix := mem_spectraplex_iff.mp (single_diag_mem_spectraplex 1)
  have hΨStar_mem : ΨStar ∈ jointSpectraplex (Fin 2) (Fin 2) :=
    mem_jointSpectraplex_iff.mpr ⟨hE0, hE0⟩
  have hΨ1_mem : (E1, E0) ∈ jointSpectraplex (Fin 2) (Fin 2) :=
    mem_jointSpectraplex_iff.mpr ⟨hE1, hE0⟩
  refine ⟨F, ΨStar, ?_, hΨStar_mem, ?_, (E1, E0), hΨ1_mem, ?_⟩
  · intro X Y
    have hsub : F X - F Y = (X.1 - Y.1, 0) := by
      ext i j <;> simp [F]
    rw [hsub, jointInner_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Matrix.conjTranspose_zero, zero_mul, Matrix.trace_zero,
      Complex.zero_re, add_zero]
    change 0 ≤ RCLike.re ((X.1 - Y.1)ᴴ * (X.1 - Y.1)).trace
    rw [← Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
    exact sq_nonneg _
  · intro Ψ hΨ
    have hFstar : F ΨStar = ((1 / 2 : ℂ) • E0, 0) := by
      ext i j
      · simp only [F, ΨStar, E0, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
          smul_eq_mul]
        by_cases h : 0 = i ∧ 0 = j
        · rcases h with ⟨rfl, rfl⟩; norm_num
        · simp [h]
      · simp [F]
    rw [hFstar, jointInner_def]
    simp only [Prod.fst_sub, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, add_zero]
    have hdm : Ψ.1.IsDensityMatrix := (mem_jointSpectraplex_iff.mp hΨ).1
    have htr_prod : ((Ψ.1 - E0)ᴴ * ((1 / 2 : ℂ) • E0)).trace =
        (1 / 2 : ℂ) * (star (Ψ.1 0 0) - 1) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.sub_apply, Matrix.smul_apply, E0, Matrix.single_apply, Fin.sum_univ_two,
        smul_eq_mul]
      simp [mul_comm]
    rw [htr_prod]
    have h11 : 0 ≤ (Ψ.1 1 1).re := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdm.posSemidef).2 (Pi.single 1 1)
      have hre := (Complex.le_def.mp h).1
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply, Fin.sum_univ_two] using hre
    have htrace : (Ψ.1 0 0).re + (Ψ.1 1 1).re = 1 := by
      have h := congr_arg Complex.re hdm.trace
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
    have hre_val : Complex.re ((1 / 2 : ℂ) * (star (Ψ.1 0 0) - 1)) =
        (1 / 2 : ℝ) * ((Ψ.1 0 0).re - 1) := by
      simp [Complex.mul_re]
    rw [hre_val]
    linarith
  · rw [jointInner_def]
    simp only [F, ΨStar, Prod.fst_sub, Prod.snd_sub, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, add_zero]
    have htr : ((E0 - E1)ᴴ * (E1 - (1 / 2 : ℂ) • E0)).trace = -(3 / 2 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.sub_apply, Matrix.smul_apply, E0, E1, Matrix.single_apply, Fin.sum_univ_two,
        smul_eq_mul]
      norm_num
    rw [htr]
    norm_num

/-- Repaired strong-to-weak VI implication for anti-monotone operators in maximization-VI
convention: if `⟨F(X) - F(Y), X - Y⟩ ≤ 0`, then every strong max-VI solution is a weak max-VI
solution. -/
theorem isWeakVI_of_isStrongVI_of_antimonotone
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {F : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    {ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hanti : ∀ X ∈ jointSpectraplex ιA ιB, ∀ Y ∈ jointSpectraplex ιA ιB,
      jointInner (F X - F Y) (X - Y) ≤ 0)
    (hmem : ΨStar ∈ jointSpectraplex ιA ιB)
    (hstrong : ∀ Ψ ∈ jointSpectraplex ιA ιB, jointInner (Ψ - ΨStar) (F ΨStar) ≤ 0) :
    ∀ Ψ ∈ jointSpectraplex ιA ιB, 0 ≤ jointInner (ΨStar - Ψ) (F Ψ) := by
  intro Ψ hΨ
  have h1 := hanti Ψ hΨ ΨStar hmem
  have h2 := hstrong Ψ hΨ
  rw [jointInner_comm, jointInner_sub_right] at h1
  have hneg : jointInner (ΨStar - Ψ) (F Ψ) = -jointInner (Ψ - ΨStar) (F Ψ) := by
    rw [← neg_sub Ψ ΨStar, jointInner_neg_left]
  linarith

/-- Repaired strong-to-weak VI implication for monotone operators in minimization-VI convention:
if `⟨F(X) - F(Y), X - Y⟩ ≥ 0`, then every strong min-VI solution (`⟨Ψ - Ψ*, F(Ψ*)⟩ ≥ 0`) is a
weak min-VI solution (`⟨Ψ* - Ψ, F(Ψ)⟩ ≤ 0`). -/
theorem isWeakMinVI_of_isStrongMinVI_of_monotone
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {F : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    {ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hmono : ∀ X ∈ jointSpectraplex ιA ιB, ∀ Y ∈ jointSpectraplex ιA ιB,
      0 ≤ jointInner (F X - F Y) (X - Y))
    (hmem : ΨStar ∈ jointSpectraplex ιA ιB)
    (hstrong : ∀ Ψ ∈ jointSpectraplex ιA ιB, 0 ≤ jointInner (Ψ - ΨStar) (F ΨStar)) :
    ∀ Ψ ∈ jointSpectraplex ιA ιB, jointInner (ΨStar - Ψ) (F Ψ) ≤ 0 := by
  intro Ψ hΨ
  have h1 := hmono Ψ hΨ ΨStar hmem
  have h2 := hstrong Ψ hΨ
  rw [jointInner_comm, jointInner_sub_right] at h1
  have hneg : jointInner (ΨStar - Ψ) (F Ψ) = -jointInner (Ψ - ΨStar) (F Ψ) := by
    rw [← neg_sub Ψ ΨStar, jointInner_neg_left]
  linarith

/-- For a quantum zero-sum game, every strong VI solution is a weak VI solution
(using skew-symmetry of `G.jointGrad`). -/
theorem QuantumZeroSumGame.isWeakVI_of_isStrongVI
    {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype Ω]
    (G : QuantumZeroSumGame ιA ιB Ω) {ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (h : G.IsStrongVI ΨStar) : G.IsWeakVI ΨStar := by
  rw [QuantumZeroSumGame.isStrongVI_def] at h
  rw [QuantumZeroSumGame.isWeakVI_def]
  refine ⟨h.1, isWeakVI_of_isStrongVI_of_antimonotone (fun X hX Y hY ↦ ?_) h.1 h.2⟩
  exact G.jointGrad_antimonotone
    (isJointHermitian_of_mem_jointSpectraplex hX)
    (isJointHermitian_of_mem_jointSpectraplex hY)

private lemma continuous_jointInner_right {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (Z : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ) :
    Continuous (fun W : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ ↦ jointInner Z W) := by
  let L : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun W ↦ jointInner Z W
      map_add' := fun W₁ W₂ ↦ jointInner_add_right Z W₁ W₂
      map_smul' := fun r W ↦ by
        simp [jointInner_smul_right, smul_eq_mul] }
  exact L.continuous_of_finiteDimensional

/-- Lemma `thm:weak_strong`: for any continuous operator `F` on `jointSpectraplex`, every weak
maximization-VI solution is a strong maximization-VI solution. -/
theorem isStrongVI_of_isWeakVI_of_continuous
    {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {F : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hF : Continuous F) {ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (hmem : ΨStar ∈ jointSpectraplex ιA ιB)
    (hweak : ∀ Ψ ∈ jointSpectraplex ιA ιB, 0 ≤ jointInner (ΨStar - Ψ) (F Ψ)) :
    ∀ Ψ ∈ jointSpectraplex ιA ιB, jointInner (Ψ - ΨStar) (F ΨStar) ≤ 0 := by
  intro Ψ hΨ
  let γ : ℝ → Matrix ιA ιA ℂ × Matrix ιB ιB ℂ := fun t ↦ (1 - t) • ΨStar + t • Ψ
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_zero : γ 0 = ΨStar := by simp [γ]
  have hγ_mem : ∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t ∈ jointSpectraplex ιA ιB := fun t ht ↦
    convex_jointSpectraplex ιA ιB hmem hΨ (by linarith [ht.2]) ht.1.le (by ring)
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, jointInner (Ψ - ΨStar) (F (γ t)) ≤ 0 := by
    intro t ht
    have hwt := hweak (γ t) (hγ_mem t ht)
    have hdiff : ΨStar - γ t = (-t) • (Ψ - ΨStar) := by
      ext i j <;> simp only [γ, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul] <;> push_cast <;> ring
    rw [hdiff, jointInner_smul_left] at hwt
    nlinarith [ht.1]
  have htend : Tendsto (fun t ↦ jointInner (Ψ - ΨStar) (F (γ t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (jointInner (Ψ - ΨStar) (F ΨStar))) := by
    have hcont : Continuous (fun t ↦ jointInner (Ψ - ΨStar) (F (γ t))) :=
      (continuous_jointInner_right (Ψ - ΨStar)).comp (hF.comp hγ_cont)
    simpa [hγ_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), jointInner (Ψ - ΨStar) (F (γ t)) ≤ 0 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hle t ht
  exact le_of_tendsto htend hev

/-- Continuity of the joint payoff gradient operator `G.jointGrad`. -/
theorem QuantumZeroSumGame.continuous_jointGrad
    {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype Ω]
    (G : QuantumZeroSumGame ιA ιB Ω) : Continuous G.jointGrad := by
  let L : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ →ₗ[ℝ] Matrix ιA ιA ℂ × Matrix ιB ιB ℂ :=
    { toFun := G.jointGrad
      map_add' := G.jointGrad_add
      map_smul' := G.jointGrad_smul_real }
  exact L.continuous_of_finiteDimensional

/-- For a quantum zero-sum game, every weak VI solution is a strong VI solution. -/
theorem QuantumZeroSumGame.isStrongVI_of_isWeakVI
    {ιA ιB Ω : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype Ω]
    (G : QuantumZeroSumGame ιA ιB Ω) {ΨStar : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ}
    (h : G.IsWeakVI ΨStar) : G.IsStrongVI ΨStar := by
  rw [QuantumZeroSumGame.isWeakVI_def] at h
  rw [QuantumZeroSumGame.isStrongVI_def]
  exact ⟨h.1, isStrongVI_of_isWeakVI_of_continuous G.continuous_jointGrad h.1 h.2⟩

/-- **Counterexample to the reversed-sign VI error display (`convergence.tex:31-40`)**:
there exists a 1-qubit quantum zero-sum game `G` and an exact Nash equilibrium `Ψ*`
(`G.IsNashEquilibrium Ψ*` with `G.viError Ψ* = 0`) for which the reversed-sign supremum
`sup_{Z ∈ C} ⟨F(Z), Ψ* - Z⟩` is strictly positive (`≥ 2 > 0`). -/
theorem exists_nash_reversed_viError_pos :
    ∃ (G : QuantumZeroSumGame (QubitIdx 1) (QubitIdx 1) (Fin 2))
      (ΨStar : Matrix (QubitIdx 1) (QubitIdx 1) ℂ × Matrix (QubitIdx 1) (QubitIdx 1) ℂ),
      G.IsNashEquilibrium ΨStar ∧ G.viError ΨStar = 0 ∧
      0 < sSup ((fun Z ↦ jointInner (G.jointGrad Z) (ΨStar - Z)) ''
        jointSpectraplex (QubitIdx 1) (QubitIdx 1)) := by
  let G : QuantumZeroSumGame (QubitIdx 1) (QubitIdx 1) (Fin 2) :=
    { povm := fun
        | 0 => Matrix.diagonal (fun p ↦ if p.1 0 = 0 then (1 : ℂ) else 0)
        | 1 => Matrix.diagonal (fun p ↦ if p.1 0 ≠ 0 then (1 : ℂ) else 0)
      povm_posSemidef := fun ω ↦ by
        fin_cases ω <;> refine Matrix.PosSemidef.diagonal fun p ↦ ?_ <;> split_ifs <;> norm_num
      povm_sum_eq_one := by
        rw [Fin.sum_univ_two]
        ext p q
        simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hpq : p = q
        · subst hpq; by_cases hbit : p.1 0 = 0 <;> simp [hbit]
        · simp [hpq]
      utility := fun
        | 0 => 1
        | 1 => -1
      utility_mem_Icc := fun ω ↦ by fin_cases ω <;> norm_num }
  let q0 : QubitIdx 1 := fun _ ↦ 0
  let q1 : QubitIdx 1 := fun _ ↦ 1
  let E0 : Matrix (QubitIdx 1) (QubitIdx 1) ℂ := Matrix.single q0 q0 1
  let E1 : Matrix (QubitIdx 1) (QubitIdx 1) ℂ := Matrix.single q1 q1 1
  have hE0_diag : E0 = Matrix.diagonal (fun i : QubitIdx 1 ↦ if i = q0 then (1 : ℂ) else 0) := by
    ext i j; simp only [E0, Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [eq_comm]
    · simp only [hij, ↓reduceIte, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hij rfl).elim
  have hE1_diag : E1 = Matrix.diagonal (fun i : QubitIdx 1 ↦ if i = q1 then (1 : ℂ) else 0) := by
    ext i j; simp only [E1, Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [eq_comm]
    · simp only [hij, ↓reduceIte, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hij rfl).elim
  have hE0 : E0 ∈ spectraplex (QubitIdx 1) := by
    rw [mem_spectraplex_iff, Matrix.isDensityMatrix_iff, hE0_diag]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num, ?_⟩
    simp [Matrix.trace_diagonal]
  have hE1 : E1 ∈ spectraplex (QubitIdx 1) := by
    rw [mem_spectraplex_iff, Matrix.isDensityMatrix_iff, hE1_diag]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num, ?_⟩
    simp [Matrix.trace_diagonal]
  have hE0_payoff : ∀ β ∈ spectraplex (QubitIdx 1), G.expectedPayoff E0 β = 1 := by
    intro β hβ
    have hβ_dm : β.IsDensityMatrix := mem_spectraplex_iff.mp hβ
    have hU : G.payoffObservable =
        Matrix.diagonal (fun p : QubitIdx 1 × QubitIdx 1 ↦ if p.1 0 = 0 then (1 : ℂ) else -1) := by
      rw [QuantumZeroSumGame.payoffObservable_def, Fin.sum_univ_two]
      ext p q
      simp only [G, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; by_cases hbit : p.1 0 = 0 <;> simp [hbit]
      · simp [hpq]
    rw [QuantumZeroSumGame.expectedPayoff_def, G.payoffObservable_isHermitian.eq, hU]
    have htr : (Matrix.diagonal (fun p : QubitIdx 1 × QubitIdx 1 ↦
        if p.1 0 = 0 then (1 : ℂ) else -1) * (E0 ⊗ₖ β)).trace = β.trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.kroneckerMap_apply, E0, Matrix.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single q0]
      · simp [q0]
      · intro i _ hi
        have hneq : q0 ≠ i := hi.symm
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ q0) h
    rw [htr, hβ_dm.trace, Complex.one_re]
  have hE1_payoff : G.expectedPayoff E1 E0 = -1 := by
    have hE0_dm : E0.IsDensityMatrix := mem_spectraplex_iff.mp hE0
    have hU : G.payoffObservable =
        Matrix.diagonal (fun p : QubitIdx 1 × QubitIdx 1 ↦ if p.1 0 = 0 then (1 : ℂ) else -1) := by
      rw [QuantumZeroSumGame.payoffObservable_def, Fin.sum_univ_two]
      ext p q
      simp only [G, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; by_cases hbit : p.1 0 = 0 <;> simp [hbit]
      · simp [hpq]
    rw [QuantumZeroSumGame.expectedPayoff_def, G.payoffObservable_isHermitian.eq, hU]
    have htr : (Matrix.diagonal (fun p : QubitIdx 1 × QubitIdx 1 ↦
        if p.1 0 = 0 then (1 : ℂ) else -1) * (E1 ⊗ₖ E0)).trace = -E0.trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.kroneckerMap_apply, E1, Matrix.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single q1]
      · simp [q1]
      · intro i _ hi
        have hneq : q1 ≠ i := hi.symm
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ q1) h
    rw [htr, hE0_dm.trace, Complex.neg_re, Complex.one_re]
  let ΨStar : Matrix (QubitIdx 1) (QubitIdx 1) ℂ × Matrix (QubitIdx 1) (QubitIdx 1) ℂ := (E0, E0)
  have hΨStar_mem : ΨStar ∈ jointSpectraplex (QubitIdx 1) (QubitIdx 1) :=
    mem_jointSpectraplex_iff.mpr ⟨mem_spectraplex_iff.mp hE0, mem_spectraplex_iff.mp hE0⟩
  have hZ_mem : (E1, E0) ∈ jointSpectraplex (QubitIdx 1) (QubitIdx 1) :=
    mem_jointSpectraplex_iff.mpr ⟨mem_spectraplex_iff.mp hE1, mem_spectraplex_iff.mp hE0⟩
  have hne : G.IsNashEquilibrium ΨStar := by
    rw [QuantumZeroSumGame.isNashEquilibrium_def]
    refine ⟨hΨStar_mem, fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · rw [hE0_payoff E0 hE0]; exact (G.expectedPayoff_mem_Icc hα hE0).2
    · rw [hE0_payoff E0 hE0, hE0_payoff β hβ]
  have hvi : G.viError ΨStar = 0 :=
    (G.viError_eq_zero_iff_isNashEquilibrium hΨStar_mem).mpr hne
  refine ⟨G, ΨStar, hne, hvi, ?_⟩
  have hcont : ContinuousOn (fun Z : Matrix (QubitIdx 1) (QubitIdx 1) ℂ ×
      Matrix (QubitIdx 1) (QubitIdx 1) ℂ ↦ jointInner (G.jointGrad Z) (ΨStar - Z))
      (jointSpectraplex (QubitIdx 1) (QubitIdx 1)) := by
    have hlin : Continuous fun Z ↦ jointInner ΨStar (G.jointGrad Z) :=
      (continuous_jointInner_right ΨStar).comp G.continuous_jointGrad
    refine hlin.continuousOn.congr fun Z hZ ↦ ?_
    rw [jointInner_sub_right, jointInner_comm (G.jointGrad Z) ΨStar,
      jointInner_comm (G.jointGrad Z) Z,
      G.jointInner_self_jointGrad_eq_zero (isJointHermitian_of_mem_jointSpectraplex hZ), sub_zero]
  have hbdd : BddAbove ((fun Z ↦ jointInner (G.jointGrad Z) (ΨStar - Z)) ''
      jointSpectraplex (QubitIdx 1) (QubitIdx 1)) :=
    ((isCompact_jointSpectraplex (QubitIdx 1) (QubitIdx 1)).image_of_continuousOn hcont).bddAbove
  have hval : jointInner (G.jointGrad (E1, E0)) (ΨStar - (E1, E0)) = 2 := by
    rw [jointInner_comm, ← neg_sub (E1, E0) ΨStar, jointInner_neg_left,
      G.jointInner_sub_jointGrad_eq_expectedPayoff_sub
        (isJointHermitian_of_mem_jointSpectraplex hZ_mem)
        (isJointHermitian_of_mem_jointSpectraplex hΨStar_mem),
      hE0_payoff E0 hE0, hE1_payoff]
    norm_num
  have hle : (2 : ℝ) ≤ sSup ((fun Z ↦ jointInner (G.jointGrad Z) (ΨStar - Z)) ''
      jointSpectraplex (QubitIdx 1) (QubitIdx 1)) :=
    hval ▸ le_csSup hbdd ⟨(E1, E0), hZ_mem, rfl⟩
  linarith

end Papers.arxiv_2311_10859

end
