module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2301_12925.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Lieb's Concavity Theorem and Matrix Functional Calculus Order (`arXiv:2301.12925`)

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Gibbs variational principle** (`klein_ineq_relativeEntropyReal`, `gibbs_variational_le`,
   `gibbs_variational_eq_self`): deduced directly from Klein's inequality on
   `Cslib.Quantum.relativeEntropyReal`.
2. **Lieb's concavity theorem** (`lieb_concavity_sum`, `lieb_concavity_integral`):
   for any Hermitian `H : Matrix n n ℂ`, the map `A ↦ Re(Tr(exp (H + log A)))` is concave on the
   cone of positive definite matrices, deduced from the joint convexity of Umegaki quantum
   relative entropy (`Cslib.Quantum.relativeEntropy_sum_smul_le`) and lifted to Bochner
   integrals via `ConcaveOn.le_map_integral`.
3. **Operator monotonicity of matrix logarithm** (`cfc_log_le_cfc_log`, `cfc_log_one_add_le`):
   proved via Löwner–Heinz for square roots (`cfc_sqrt_le_cfc_sqrt`) and the limit
   `2^k (A^(1/2^k) - 1) → log A`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory ProbabilityTheory NormedSpace Cslib.Quantum
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators ENNReal

section MatrixCFC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real continuous functional calculus applied to a Hermitian matrix is Hermitian. -/
theorem isHermitian_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Matrix.IsHermitian, Unitary.conjStarAlgAut_apply]
  simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 1; congr 1; congr 1; ext i
  simp [Function.comp_def]

/-- `cfc` of a sum on a Hermitian matrix splits additively. -/
theorem cfc_add_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A + cfc g A = cfc (fun x ↦ f x + g x) A := by
  rw [hA.cfc_eq f, hA.cfc_eq g, hA.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Matrix.IsHermitian.cfc, ← map_add, diagonal_add]
  congr 2; ext i; simp [Function.comp_def]

/-- `cfc` of a difference on a Hermitian matrix splits subtractively. -/
theorem cfc_sub_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A - cfc g A = cfc (fun x ↦ f x - g x) A := by
  rw [hA.cfc_eq f, hA.cfc_eq g, hA.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Matrix.IsHermitian.cfc, ← map_sub, diagonal_sub]
  congr 2; ext i; simp [Function.comp_def]

/-- `cfc` of a real scalar multiple on a Hermitian matrix pulls out the scalar. -/
theorem cfc_smul_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    c • cfc f A = cfc (fun x ↦ c * f x) A := by
  rw [hA.cfc_eq f, hA.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  rw [← smul_mul_assoc, ← mul_smul_comm]
  congr 2; ext i j
  by_cases hij : i = j <;> simp [hij, Function.comp_def, Complex.real_smul]

/-- `cfc` of a product on a Hermitian matrix multiplies pointwise. -/
theorem cfc_mul_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x ↦ f x * g x) A := by
  rw [hA.cfc_eq f, hA.cfc_eq g, hA.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2; ext i; simp [Function.comp_def]

/-- `cfc` of a constant function on a Hermitian matrix is a scalar multiple of `1`. -/
theorem cfc_const_eq_smul_one {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    cfc (fun _ ↦ c) A = (c : ℂ) • (1 : Matrix n n ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : diagonal ((RCLike.ofReal (K := ℂ)) ∘ (fun _ ↦ c) ∘ hA.eigenvalues) =
      (c : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2]

/-- `cfc` of the identity function recovers a Hermitian matrix. -/
theorem cfc_id_eq_self {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (id : ℝ → ℝ) A = A := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc]
  exact hA.spectral_theorem.symm

/-- Pointwise inequality on eigenvalues implies Loewner inequality on `cfc`. -/
theorem cfc_le_cfc_of_eigenvalues_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i)) :
    cfc f A ≤ cfc g A := by
  rw [Matrix.le_iff, cfc_sub_eq_cfc hA g f, hA.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ (hA.eigenvectorUnitary : Matrix n n ℂ)
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hfg i))

/-- Positive values on eigenvalues yield a positive definite `cfc`. -/
theorem cfc_posDef_of_pos {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (cfc f A).PosDef := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hdiag : (diagonal ((RCLike.ofReal (K := ℂ)) ∘ f ∘ hA.eigenvalues)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    exact Complex.zero_lt_real.mpr (hf i)
  have hinj : Function.Injective (fun v : n → ℂ ↦ v ᵥ* (hA.eigenvectorUnitary : Matrix n n ℂ)) := by
    intro x y hxy
    have := congrArg (· ᵥ* (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ) hxy
    simp only [Matrix.vecMul_vecMul] at this
    rw [← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2,
      Matrix.vecMul_one, Matrix.vecMul_one] at this
    exact this
  exact hdiag.mul_mul_conjTranspose_same hinj

/-- Composition law `cfc f (cfc g A) = cfc (f ∘ g) A` for Hermitian matrices. -/
theorem cfc_comp_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f (cfc g A) = cfc (fun x ↦ f (g x)) A := by
  have hg : ContinuousOn g (spectrum ℝ A) :=
    (Matrix.finite_real_spectrum (A := A)).continuousOn _
  have hf : ContinuousOn f (g '' spectrum ℝ A) :=
    ((Matrix.finite_real_spectrum (A := A)).image g).continuousOn _
  exact (cfc_comp f g A hA.isSelfAdjoint hf hg).symm

/-- Matrix exponential equals `cfc Real.exp` on Hermitian matrices. -/
theorem matrix_exp_eq_cfc_exp {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    exp A = cfc Real.exp A := by
  have hpd : (cfc Real.exp A).PosDef := cfc_posDef_of_pos hA fun _ ↦ Real.exp_pos _
  have hlog : cfc Real.log (cfc Real.exp A) = A := by
    rw [cfc_comp_eq_cfc hA]
    have heq : (fun x ↦ Real.log (Real.exp x)) = (id : ℝ → ℝ) := funext Real.log_exp
    rw [heq, cfc_id_eq_self hA]
  conv_rhs => rw [← hpd.exp_cfc_log, hlog]

/-- Quadratic form of `cfc f A` in the eigenbasis of `A`. -/
theorem re_star_dotProduct_cfc_mulVec {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ (cfc f A *ᵥ v)).re =
      ∑ i : n, ‖((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2 *
        f (hA.eigenvalues i) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let w : n → ℂ := Uᴴ *ᵥ v
  have h1 : star v ⬝ᵥ ((U * diagonal ((RCLike.ofReal (K := ℂ)) ∘ f ∘ hA.eigenvalues) * Uᴴ) *ᵥ v) =
      star w ⬝ᵥ (diagonal ((RCLike.ofReal (K := ℂ)) ∘ f ∘ hA.eigenvalues) *ᵥ w) := by
    have hstar : star w = star v ᵥ* U := by
      simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc U, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← hstar]
  rw [h1, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.star_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
  rw [mul_comm (f (hA.eigenvalues i) : ℂ), ← mul_assoc, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Trace of `exp H` equals the sum of exponentials of the eigenvalues of `H`. -/
theorem re_trace_exp_eq_sum_eigenvalues {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (exp H).trace.re = ∑ i : n, Real.exp (hH.eigenvalues i) := by
  rw [matrix_exp_eq_cfc_exp hH, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]

omit [DecidableEq n] in
private theorem re_star_dotProduct_self (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ k : n, ‖v k‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

omit [DecidableEq n] in
private theorem im_star_dotProduct_self (v : n → ℂ) :
    (star v ⬝ᵥ v).im = 0 := by
  simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

/-- `Re(Tr(exp A)) ≤ Re(Tr(exp B))` whenever `A ≤ B` for Hermitian `A, B`. -/
theorem re_trace_exp_mono {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    (exp A).trace.re ≤ (exp B).trace.re := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let W : Matrix n n ℂ := Uᴴ * V
  let w : n → n → ℝ := fun i j ↦ Complex.normSq (W i j)
  have hrow : ∀ i, ∑ j, w i j = 1 := fun i ↦ sum_eigenbasis_overlap_row hA hB i
  have hcol : ∀ j, ∑ i, w i j = 1 := fun j ↦ by
    have h := sum_eigenbasis_overlap_row hB hA j
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : Vᴴ * U = Wᴴ := by simp [W, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hm, conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  have hdiag : ∀ i, hA.eigenvalues i ≤ ∑ j, w i j * hB.eigenvalues j := fun i ↦ by
    let v : n → ℂ := (hA.eigenvectorBasis i).ofLp
    have hnn := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg v
    simp only [RCLike.re_to_complex] at hnn
    have hvA : (star v ⬝ᵥ (A *ᵥ v)).re = hA.eigenvalues i := by
      have hv1 : star v ⬝ᵥ v = 1 := by
        have horth := hA.eigenvectorBasis.orthonormal.1 i
        have hnorm : (star v ⬝ᵥ v).re = ‖hA.eigenvectorBasis i‖ ^ 2 := by
          rw [re_star_dotProduct_self, EuclideanSpace.norm_sq_eq]
        apply Complex.ext
        · rw [hnorm, horth, one_pow, Complex.one_re]
        · rw [im_star_dotProduct_self, Complex.one_im]
      rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, hv1, Complex.real_smul, mul_one,
        Complex.ofReal_re]
    have hvB : (star v ⬝ᵥ (B *ᵥ v)).re = ∑ j, w i j * hB.eigenvalues j := by
      have hB_id : B = cfc (id : ℝ → ℝ) B := (cfc_id_eq_self hB).symm
      conv_lhs => rw [hB_id]
      rw [re_star_dotProduct_cfc_mulVec hB id v]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord : (Vᴴ *ᵥ v) j = star (W i j) := by
        have hm : Vᴴ * U = Wᴴ := by simp [W, conjTranspose_mul, conjTranspose_conjTranspose]
        have hvU : v = fun k ↦ U k i := by
          ext k
          exact (hA.eigenvectorUnitary_apply k i).symm
        have hmul : (Vᴴ *ᵥ v) j = (Vᴴ * U) j i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hvU]
        rw [hmul, hm, conjTranspose_apply]
      rw [hcoord, Complex.star_def, Complex.norm_conj, ← Complex.normSq_eq_norm_sq, id_eq]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hvA, hvB] at hnn
    linarith
  rw [re_trace_exp_eq_sum_eigenvalues hA, re_trace_exp_eq_sum_eigenvalues hB]
  calc ∑ i : n, Real.exp (hA.eigenvalues i)
      ≤ ∑ i : n, Real.exp (∑ j : n, w i j * hB.eigenvalues j) :=
        Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (hdiag i)
    _ ≤ ∑ i : n, ∑ j : n, w i j * Real.exp (hB.eigenvalues j) :=
        Finset.sum_le_sum fun i _ ↦ by
          have hconv := convexOn_exp.map_sum_le (t := univ) (w := fun j ↦ w i j)
            (p := fun j ↦ hB.eigenvalues j) (fun j _ ↦ Complex.normSq_nonneg _) (hrow i)
            (fun j _ ↦ Set.mem_univ _)
          simpa only [smul_eq_mul] using hconv
    _ = ∑ j : n, (∑ i : n, w i j) * Real.exp (hB.eigenvalues j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul univ (fun i ↦ w i j) _).symm
    _ = ∑ j : n, Real.exp (hB.eigenvalues j) := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hcol j, one_mul]

end MatrixCFC

section Lieb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Klein's inequality on `Cslib.Quantum.relativeEntropyReal` for positive definite matrices:
`Re(Tr ρ) - Re(Tr σ) ≤ D(ρ ‖ σ)`. -/
theorem klein_ineq_relativeEntropyReal {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    ρ.trace.re - σ.trace.re ≤ relativeEntropyReal ρ σ := by
  let hA := hρ.isHermitian
  let hB := hσ.isHermitian
  let a := hA.eigenvalues
  let b := hB.eigenvalues
  let W : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hB.eigenvectorUnitary
  let w : n → n → ℝ := fun i j ↦ Complex.normSq (W i j)
  have hrow : ∀ i, ∑ j, w i j = 1 := fun i ↦ sum_eigenbasis_overlap_row hA hB i
  have hcol : ∀ j, ∑ i, w i j = 1 := fun j ↦ by
    have h := sum_eigenbasis_overlap_row hB hA j
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : ((hB.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix n n ℂ)) = Wᴴ := by
      simp [W, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hm, conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  have htrρ : ρ.trace.re = ∑ i, ∑ j, a i * w i j := by
    rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, hrow i, mul_one, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  have htrσ : σ.trace.re = ∑ i, ∑ j, b j * w i j := by
    rw [hB.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, hcol j, mul_one, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  rw [htrρ, htrσ, relativeEntropyReal_eq_sum_eigenbasis hA hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  have ha : 0 < a i := hρ.eigenvalues_pos i
  have hb : 0 < b j := hσ.eigenvalues_pos j
  have hlog : Real.log (b j / a i) ≤ b j / a i - 1 := by
    have h1 := Real.add_one_le_exp (Real.log (b j / a i))
    rw [Real.exp_log (div_pos hb ha)] at h1
    linarith
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at hmul
  linarith

omit [DecidableEq n] in
private theorem supportLE_of_posDef {σ : Matrix n n ℂ} (hσ : σ.PosDef) (ρ : Matrix n n ℂ) :
    SupportLE ρ σ := fun x hx ↦ by
  have hx0 : x = 0 := by
    by_contra hne
    have hpos := hσ.re_dotProduct_pos hne
    rw [hx, dotProduct_zero, RCLike.re_to_complex, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  simp [hx0]

/-- **Gibbs variational inequality**: for Hermitian `H` and positive definite `A, ρ`,
`Re(Tr(ρ H)) + Re(Tr ρ) - D(ρ ‖ A) ≤ Re(Tr(exp (H + log A)))`. -/
theorem gibbs_variational_le {H A ρ : Matrix n n ℂ}
    (hH : H.IsHermitian) (hA : A.PosDef) (hρ : ρ.PosDef) :
    (ρ * H).trace.re + ρ.trace.re - relativeEntropyReal ρ A ≤
      (exp (H + cfc Real.log A)).trace.re := by
  have hlogA : (cfc Real.log A).IsHermitian := isHermitian_cfc hA.isHermitian Real.log
  have hX : (H + cfc Real.log A).IsHermitian := hH.add hlogA
  have hσ : (exp (H + cfc Real.log A)).PosDef := hX.posDef_exp
  have hklein := klein_ineq_relativeEntropyReal hρ hσ
  have hrel : relativeEntropyReal ρ (exp (H + cfc Real.log A)) =
      relativeEntropyReal ρ A - (ρ * H).trace.re := by
    unfold relativeEntropyReal
    rw [hX.cfc_log_exp]
    have heq : ρ * (cfc Real.log ρ - (H + cfc Real.log A)) =
        ρ * (cfc Real.log ρ - cfc Real.log A) - ρ * H := by
      rw [sub_add_eq_sub_sub, mul_sub, mul_sub, mul_sub]; abel
    rw [heq, trace_sub, Complex.sub_re]
  rw [hrel] at hklein
  linarith

/-- Equality in the Gibbs variational principle at `ρ = exp (H + log A)`. -/
theorem gibbs_variational_eq_self {H A : Matrix n n ℂ}
    (hH : H.IsHermitian) (hA : A.PosDef) :
    let ρ := exp (H + cfc Real.log A)
    (ρ * H).trace.re + ρ.trace.re - relativeEntropyReal ρ A = ρ.trace.re := by
  intro ρ
  have hlogA : (cfc Real.log A).IsHermitian := isHermitian_cfc hA.isHermitian Real.log
  have hX : (H + cfc Real.log A).IsHermitian := hH.add hlogA
  have hrel : relativeEntropyReal ρ A = (ρ * H).trace.re := by
    unfold relativeEntropyReal
    rw [show cfc Real.log ρ = H + cfc Real.log A from hX.cfc_log_exp, add_sub_cancel_right]
  rw [hrel]
  ring

omit [Fintype n] [DecidableEq n] in
private theorem posDef_sum_smul [Finite n] {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (A : κ → Matrix n n ℂ) (hA : ∀ k, (A k).PosDef) :
    (∑ k, w k • A k).PosDef := by
  let _ := Fintype.ofFinite n
  have hHerm : (∑ k, w k • A k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, star_trivial, (hA k).isHermitian.eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  have hne : ∃ k, 0 < w k := by
    by_contra hall
    push Not at hall
    have hz : ∑ k, w k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hw k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hne
  have hsum_eq : star x ⬝ᵥ ((∑ k, w k • A k) *ᵥ x) =
      ∑ k, (w k : ℂ) * (star x ⬝ᵥ (A k *ᵥ x)) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  rw [hsum_eq, Complex.pos_iff]
  refine ⟨?_, ?_⟩
  · rw [Complex.re_sum]
    have hterm_nn : ∀ k ∈ (univ : Finset κ),
        0 ≤ ((w k : ℂ) * (star x ⬝ᵥ (A k *ᵥ x))).re := fun k _ ↦ by
      rw [Complex.re_ofReal_mul]
      have hp := (hA k).re_dotProduct_pos hx
      simp only [RCLike.re_to_complex] at hp
      exact mul_nonneg (hw k) hp.le
    have hterm_pos : 0 < ((w k₀ : ℂ) * (star x ⬝ᵥ (A k₀ *ᵥ x))).re := by
      rw [Complex.re_ofReal_mul]
      have hp := (hA k₀).re_dotProduct_pos hx
      simp only [RCLike.re_to_complex] at hp
      exact mul_pos hk₀ hp
    calc (0 : ℝ) < ((w k₀ : ℂ) * (star x ⬝ᵥ (A k₀ *ᵥ x))).re := hterm_pos
      _ ≤ ∑ k ∈ univ, ((w k : ℂ) * (star x ⬝ᵥ (A k *ᵥ x))).re :=
        Finset.single_le_sum hterm_nn (Finset.mem_univ k₀)
  · rw [Complex.im_sum]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have him := (hA k).isHermitian.im_star_dotProduct_mulVec_self x
    simp only [RCLike.im_to_complex] at him
    rw [Complex.im_ofReal_mul, him, mul_zero]

/-- **Lieb's concavity theorem** (finite convex-combination form): for any Hermitian `H` and
positive definite matrices `A k` with nonnegative weights `w k` summing to `1`,
`∑ k, w k * Re(Tr(exp (H + log (A k)))) ≤ Re(Tr(exp (H + log (∑ k, w k • A k))))`. -/
theorem lieb_concavity_sum {κ : Type*} [Fintype κ] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (A : κ → Matrix n n ℂ) (hA : ∀ k, (A k).PosDef) :
    ∑ k, w k * (exp (H + cfc Real.log (A k))).trace.re ≤
      (exp (H + cfc Real.log (∑ k, w k • A k))).trace.re := by
  let ρ : κ → Matrix n n ℂ := fun k ↦ exp (H + cfc Real.log (A k))
  have hρ : ∀ k, (ρ k).PosDef := fun k ↦
    (hH.add (isHermitian_cfc (hA k).isHermitian Real.log)).posDef_exp
  have hAbar : (∑ k, w k • A k).PosDef := posDef_sum_smul w hw hw1 A hA
  have hρbar : (∑ k, w k • ρ k).PosDef := posDef_sum_smul w hw hw1 ρ hρ
  have hconv := relativeEntropy_sum_smul_le w hw ρ A
    (fun k ↦ (hρ k).posSemidef) (fun k ↦ (hA k).posSemidef)
  have hfin_bar : relativeEntropy (∑ k, w k • ρ k) (∑ k, w k • A k) =
      (relativeEntropyReal (∑ k, w k • ρ k) (∑ k, w k • A k) : WithTop ℝ) :=
    relativeEntropy_of_supportLE (supportLE_of_posDef hAbar _)
  have hfin_k : ∀ k, relativeEntropy (ρ k) (A k) = (relativeEntropyReal (ρ k) (A k) : WithTop ℝ) :=
    fun k ↦ relativeEntropy_of_supportLE (supportLE_of_posDef (hA k) _)
  rw [hfin_bar] at hconv
  have hrhs_eq : (∑ k : κ, (w k : WithTop ℝ) * relativeEntropy (ρ k) (A k)) =
      ((∑ k : κ, w k * relativeEntropyReal (ρ k) (A k) : ℝ) : WithTop ℝ) := by
    simp_rw [hfin_k, ← WithTop.coe_mul]
    exact (WithTop.coe_sum univ (fun k ↦ w k * relativeEntropyReal (ρ k) (A k))).symm
  rw [hrhs_eq] at hconv
  have hD_le : relativeEntropyReal (∑ k, w k • ρ k) (∑ k, w k • A k) ≤
      ∑ k, w k * relativeEntropyReal (ρ k) (A k) := WithTop.coe_le_coe.mp hconv
  have hgibbs := gibbs_variational_le hH hAbar hρbar
  have htr_sum : (∑ k, w k • ρ k).trace.re = ∑ k, w k * (ρ k).trace.re := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have htrH_sum : ((∑ k, w k • ρ k) * H).trace.re = ∑ k, w k * ((ρ k) * H).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have hself : ∀ k, (ρ k).trace.re =
      ((ρ k) * H).trace.re + (ρ k).trace.re - relativeEntropyReal (ρ k) (A k) := fun k ↦
    (gibbs_variational_eq_self hH (hA k)).symm
  calc ∑ k, w k * (ρ k).trace.re
      = ∑ k, w k * (((ρ k) * H).trace.re + (ρ k).trace.re - relativeEntropyReal (ρ k) (A k)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← hself k]
    _ = (∑ k, w k * ((ρ k) * H).trace.re) + (∑ k, w k * (ρ k).trace.re) -
          (∑ k, w k * relativeEntropyReal (ρ k) (A k)) := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ ≤ ((∑ k, w k • ρ k) * H).trace.re + (∑ k, w k • ρ k).trace.re -
          relativeEntropyReal (∑ k, w k • ρ k) (∑ k, w k • A k) := by
        rw [htrH_sum, htr_sum]; linarith
    _ ≤ (exp (H + cfc Real.log (∑ k, w k • A k))).trace.re := hgibbs

end Lieb

section PosInterval

/-- The closed convex Loewner interval `{A : Matrix n n ℂ | c₁ • 1 ≤ A ∧ A ≤ c₂ • 1}`. -/
def posInterval (n : Type*) [DecidableEq n] (c₁ c₂ : ℝ) : Set (Matrix n n ℂ) :=
  {A : Matrix n n ℂ | (c₁ : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ (c₂ : ℂ) • (1 : Matrix n n ℂ)}

variable {n : Type*} [DecidableEq n]

/-- Membership characterization for `posInterval`. -/
theorem mem_posInterval_iff {c₁ c₂ : ℝ} {A : Matrix n n ℂ} :
    A ∈ posInterval n c₁ c₂ ↔
      (c₁ : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ (c₂ : ℂ) • (1 : Matrix n n ℂ) := by
  rfl

/-- Every matrix in `posInterval n c₁ c₂` with `0 < c₁` is positive definite. -/
theorem posDef_of_mem_posInterval {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {A : Matrix n n ℂ}
    (hA : A ∈ posInterval n c₁ c₂) : A.PosDef := by
  have hlo : (A - (c₁ : ℂ) • 1).PosSemidef := Matrix.le_iff.mp hA.1
  have h1 : ((c₁ : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
    have heq : (c₁ : ℂ) • (1 : Matrix n n ℂ) = diagonal (fun _ ↦ (c₁ : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [heq, Matrix.posDef_diagonal_iff]
    intro _; exact Complex.zero_lt_real.mpr hc₁
  have hsum : A = (c₁ : ℂ) • 1 + (A - (c₁ : ℂ) • 1) := by abel
  rw [hsum]
  exact h1.add_posSemidef hlo

/-- `posInterval n c₁ c₂` is convex. -/
theorem convex_posInterval (c₁ c₂ : ℝ) : Convex ℝ (posInterval n c₁ c₂) := by
  intro A hA B hB a b ha hb hab
  have hloA : (A - (c₁ : ℂ) • 1).PosSemidef := Matrix.le_iff.mp hA.1
  have hloB : (B - (c₁ : ℂ) • 1).PosSemidef := Matrix.le_iff.mp hB.1
  have hhiA : ((c₂ : ℂ) • 1 - A).PosSemidef := Matrix.le_iff.mp hA.2
  have hhiB : ((c₂ : ℂ) • 1 - B).PosSemidef := Matrix.le_iff.mp hB.2
  have hcomb : ∀ (c : ℝ), (c : ℂ) • (1 : Matrix n n ℂ) =
      a • ((c : ℂ) • 1) + b • ((c : ℂ) • 1) := fun c ↦ by
    rw [← add_smul, hab, one_smul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    have hdiff : (a • A + b • B) - (c₁ : ℂ) • 1 =
        a • (A - (c₁ : ℂ) • 1) + b • (B - (c₁ : ℂ) • 1) := by
      conv_lhs => rw [hcomb c₁]
      simp only [smul_sub]; abel
    rw [hdiff]
    exact (hloA.smul ha).add (hloB.smul hb)
  · rw [Matrix.le_iff]
    have hdiff : (c₂ : ℂ) • 1 - (a • A + b • B) =
        a • ((c₂ : ℂ) • 1 - A) + b • ((c₂ : ℂ) • 1 - B) := by
      conv_lhs => rw [hcomb c₂]
      simp only [smul_sub]; abel
    rw [hdiff]
    exact (hhiA.smul ha).add (hhiB.smul hb)

omit [DecidableEq n] in
private theorem isClosed_posSemidef [Finite n] :
    IsClosed {M : Matrix n n ℂ | M.PosSemidef} := by
  let _ := Fintype.ofFinite n
  have heq : {M : Matrix n n ℂ | M.PosSemidef} =
      {M : Matrix n n ℂ | M.IsHermitian} ∩
      ⋂ (x : n → ℂ), {M : Matrix n n ℂ | 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hM
      refine ⟨hM.isHermitian, fun x ↦ ?_⟩
      simpa only [RCLike.re_to_complex] using hM.re_dotProduct_nonneg x
    · rintro ⟨hH, hnn⟩
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ ?_⟩
      rw [Complex.nonneg_iff]
      exact ⟨hnn x, (hH.im_star_dotProduct_mulVec_self x).symm⟩
  rw [heq]
  have hcont_conj : Continuous (fun M : Matrix n n ℂ ↦ Mᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
  refine IsClosed.inter (isClosed_eq hcont_conj continuous_id) (isClosed_iInter fun x ↦ ?_)
  have hcont : Continuous (fun M : Matrix n n ℂ ↦ (star x ⬝ᵥ (M *ᵥ x)).re) := by
    refine Complex.continuous_re.comp ?_
    have hdot : (fun M : Matrix n n ℂ ↦ star x ⬝ᵥ (M *ᵥ x)) =
        fun M ↦ ∑ i, star x i * ∑ j, M i j * x j := funext fun M ↦ by
      simp [dotProduct, Matrix.mulVec]
    rw [hdot]
    fun_prop
  exact isClosed_le continuous_const hcont

/-- `posInterval n c₁ c₂` is closed in `Matrix n n ℂ`. -/
theorem isClosed_posInterval [Finite n] (c₁ c₂ : ℝ) : IsClosed (posInterval n c₁ c₂) := by
  have heq : posInterval n c₁ c₂ =
      (fun A : Matrix n n ℂ ↦ A - (c₁ : ℂ) • 1) ⁻¹' {M | M.PosSemidef} ∩
      (fun A : Matrix n n ℂ ↦ (c₂ : ℂ) • 1 - A) ⁻¹' {M | M.PosSemidef} := by
    ext A
    simp [posInterval, Matrix.le_iff]
  rw [heq]
  exact (isClosed_posSemidef.preimage (continuous_id.sub continuous_const)).inter
    (isClosed_posSemidef.preimage (continuous_const.sub continuous_id))

end PosInterval

section Lieb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lieb's concavity theorem** (Bochner-integral form on a probability space):
for any Hermitian `H` and random matrix `A : Ω → Matrix n n ℂ` taking values in a uniform
positive definite Loewner interval `[c₁ I, c₂ I]` with `0 < c₁`,
`∫ ω, Re(Tr(exp (H + log (A ω)))) ∂μ ≤ Re(Tr(exp (H + log (∫ ω, A ω ∂μ))))`. -/
theorem lieb_concavity_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    {A : Ω → Matrix n n ℂ} (hA_int : Integrable A μ)
    (hA_mem : ∀ᵐ ω ∂μ, A ω ∈ posInterval n c₁ c₂) :
    (∫ ω, (exp (H + cfc Real.log (A ω))).trace.re ∂μ) ≤
      (exp (H + cfc Real.log (∫ ω, A ω ∂μ))).trace.re := by
  let g : Matrix n n ℂ → ℝ := fun M ↦ (exp (H + cfc Real.log M)).trace.re
  have hconc : ConcaveOn ℝ (posInterval n c₁ c₂) g := by
    refine ⟨convex_posInterval c₁ c₂, fun X hX Y hY a b ha hb hab ↦ ?_⟩
    have h2 := lieb_concavity_sum hH (κ := Fin 2)
      (fun i ↦ if i = 0 then a else b)
      (fun i ↦ by fin_cases i <;> assumption)
      (by simp [Fin.sum_univ_two, hab])
      (fun i ↦ if i = 0 then X else Y)
      (fun i ↦ by fin_cases i <;> exact posDef_of_mem_posInterval hc₁ ‹_›)
    simp only [Fin.sum_univ_two, Fin.isValue, ite_true, Fin.one_eq_zero_iff] at h2
    exact h2
  have hcont : ContinuousOn g (posInterval n c₁ c₂) := by
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
    have hlog : ContinuousOn (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ)
        (posInterval n c₁ c₂) :=
      (Matrix.contDiffOn_cfc_log (k := 0)).continuousOn.mono
        (fun M hM ↦ posDef_of_mem_posInterval hc₁ hM)
    have hadd : ContinuousOn (fun M ↦ H + cfc Real.log M) (posInterval n c₁ c₂) :=
      continuousOn_const.add hlog
    have hexp : ContinuousOn (fun M ↦ exp (H + cfc Real.log M)) (posInterval n c₁ c₂) :=
      (NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).comp_continuousOn hadd
    have htr : Continuous (fun M : Matrix n n ℂ ↦ M.trace.re) := by
      refine Complex.continuous_re.comp ?_
      change Continuous (fun M : Matrix n n ℂ ↦ ∑ i, M i i)
      fun_prop
    exact htr.comp_continuousOn hexp
  have hg_int : Integrable (g ∘ A) μ := by
    have hbd : ∀ᵐ ω ∂μ, ‖g (A ω)‖ ≤
        (Fintype.card n : ℝ) * Real.exp (‖H‖ + max |Real.log c₁| |Real.log c₂|) := by
      filter_upwards [hA_mem] with ω hω
      have hAω : (A ω).PosDef := posDef_of_mem_posInterval hc₁ hω
      have hlog_herm : (cfc Real.log (A ω)).IsHermitian :=
        isHermitian_cfc hAω.isHermitian Real.log
      have hX_herm : (H + cfc Real.log (A ω)).IsHermitian := hH.add hlog_herm
      have hlog_op : ‖cfc Real.log (A ω)‖ ≤ max |Real.log c₁| |Real.log c₂| := by
        refine isHermitian_opNorm_le_of_abs_eigenvalues_le hlog_herm (by positivity) fun i ↦ ?_
        let e : ℝ := hlog_herm.eigenvalues i
        have hspec : e ∈ spectrum ℝ (cfc Real.log (A ω)) :=
          hlog_herm.eigenvalues_mem_spectrum_real i
        rw [hAω.isHermitian.cfc_eq Real.log, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
          Unitary.spectrum_star_right_conjugate] at hspec
        have hspecC : (e : ℂ) ∈ spectrum ℂ
            (diagonal ((RCLike.ofReal (K := ℂ)) ∘ Real.log ∘ hAω.isHermitian.eigenvalues)) :=
          spectrum.of_algebraMap_mem ℂ hspec
        rw [spectrum_diagonal] at hspecC
        obtain ⟨j, hj⟩ := hspecC
        simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] at hj
        have hj_eq : e = Real.log (hAω.isHermitian.eigenvalues j) :=
          Complex.ofReal_injective hj.symm
        change |e| ≤ _
        rw [hj_eq]
        have hv1 : ∀ k : n,
            (star (hAω.isHermitian.eigenvectorBasis k).ofLp ⬝ᵥ
              (hAω.isHermitian.eigenvectorBasis k).ofLp).re = 1 := fun k ↦ by
          have horth := hAω.isHermitian.eigenvectorBasis.orthonormal.1 k
          have hnorm : (star (hAω.isHermitian.eigenvectorBasis k).ofLp ⬝ᵥ
              (hAω.isHermitian.eigenvectorBasis k).ofLp).re =
              ‖hAω.isHermitian.eigenvectorBasis k‖ ^ 2 := by
            rw [re_star_dotProduct_self, EuclideanSpace.norm_sq_eq]
          rw [hnorm, horth, one_pow]
        have hlam_lo : c₁ ≤ hAω.isHermitian.eigenvalues j := by
          let v : n → ℂ := (hAω.isHermitian.eigenvectorBasis j).ofLp
          have hnn := (Matrix.le_iff.mp hω.1).re_dotProduct_nonneg v
          simp only [RCLike.re_to_complex] at hnn
          rw [Matrix.sub_mulVec, dotProduct_sub, hAω.isHermitian.mulVec_eigenvectorBasis j,
            Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul,
            Complex.real_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
            Complex.re_ofReal_mul, hv1 j, mul_one, mul_one] at hnn
          linarith
        have hlam_hi : hAω.isHermitian.eigenvalues j ≤ c₂ := by
          let v : n → ℂ := (hAω.isHermitian.eigenvectorBasis j).ofLp
          have hnn := (Matrix.le_iff.mp hω.2).re_dotProduct_nonneg v
          simp only [RCLike.re_to_complex] at hnn
          rw [Matrix.sub_mulVec, dotProduct_sub, hAω.isHermitian.mulVec_eigenvectorBasis j,
            Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul,
            Complex.real_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
            Complex.re_ofReal_mul, hv1 j, mul_one, mul_one] at hnn
          linarith
        have hlog_lo : Real.log c₁ ≤ Real.log (hAω.isHermitian.eigenvalues j) :=
          Real.log_le_log hc₁ hlam_lo
        have hlog_hi : Real.log (hAω.isHermitian.eigenvalues j) ≤ Real.log c₂ :=
          Real.log_le_log (hAω.eigenvalues_pos j) hlam_hi
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) hlog_lo),
          le_trans hlog_hi (le_trans (le_abs_self _) (le_max_right _ _))⟩
      have hg_nn : 0 ≤ g (A ω) := by
        simp only [g, re_trace_exp_eq_sum_eigenvalues hX_herm]
        exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hg_nn]
      simp only [g, re_trace_exp_eq_sum_eigenvalues hX_herm]
      calc ∑ i : n, Real.exp (hX_herm.eigenvalues i)
          ≤ ∑ _i : n, Real.exp (‖H‖ + max |Real.log c₁| |Real.log c₂|) := by
            refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
            calc hX_herm.eigenvalues i
                ≤ |hX_herm.eigenvalues i| := le_abs_self _
              _ ≤ ‖H + cfc Real.log (A ω)‖ := isHermitian_abs_eigenvalues_le_opNorm hX_herm i
              _ ≤ ‖H‖ + ‖cfc Real.log (A ω)‖ := norm_add_le _ _
              _ ≤ ‖H‖ + max |Real.log c₁| |Real.log c₂| := by linarith
        _ = (Fintype.card n : ℝ) * Real.exp (‖H‖ + max |Real.log c₁| |Real.log c₂|) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hmeas_g : AEStronglyMeasurable (g ∘ A) μ := by
      have hmeas_on : Measurable (Set.indicator (posInterval n c₁ c₂) g) := by
        refine measurable_of_isOpen fun U hU ↦ ?_
        have hopen : IsOpen ((posInterval n c₁ c₂).domRestrict g ⁻¹' U) :=
          hU.preimage hcont.domRestrict
        rw [isOpen_induced_iff] at hopen
        obtain ⟨V, hV, hVU⟩ := hopen
        have hcap : ∀ x, x ∈ posInterval n c₁ c₂ ∧ g x ∈ U ↔ x ∈ posInterval n c₁ c₂ ∧ x ∈ V := by
          intro x; constructor
          · intro ⟨hx, hxU⟩
            have h1 : (⟨x, hx⟩ : posInterval n c₁ c₂) ∈
                (posInterval n c₁ c₂).domRestrict g ⁻¹' U := hxU
            rw [← hVU] at h1; exact ⟨hx, h1⟩
          · intro ⟨hx, hxV⟩
            have h1 : (⟨x, hx⟩ : posInterval n c₁ c₂) ∈ Subtype.val ⁻¹' V := hxV
            rw [hVU] at h1; exact ⟨hx, h1⟩
        have hS : MeasurableSet (posInterval n c₁ c₂) := (isClosed_posInterval c₁ c₂).measurableSet
        by_cases h0 : (0 : ℝ) ∈ U
        · have hpre : Set.indicator (posInterval n c₁ c₂) g ⁻¹' U =
              (posInterval n c₁ c₂ ∩ V) ∪ (posInterval n c₁ c₂)ᶜ := by
            ext x; by_cases hx : x ∈ posInterval n c₁ c₂
            · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_union,
                Set.mem_inter_iff, Set.mem_compl_iff]
              exact ⟨fun h ↦ Or.inl ((hcap x).mp ⟨hx, h⟩),
                fun h ↦ h.elim (fun h1 ↦ ((hcap x).mpr h1).2) (fun hn ↦ (hn hx).elim)⟩
            · simp [hx, h0]
          rw [hpre]
          exact (hS.inter hV.measurableSet).union hS.compl
        · have hpre : Set.indicator (posInterval n c₁ c₂) g ⁻¹' U =
              posInterval n c₁ c₂ ∩ V := by
            ext x; by_cases hx : x ∈ posInterval n c₁ c₂
            · simp only [Set.mem_preimage, Set.indicator_of_mem hx, Set.mem_inter_iff]
              exact ⟨fun h ↦ (hcap x).mp ⟨hx, h⟩, fun h ↦ ((hcap x).mpr h).2⟩
            · simp [hx, h0]
          rw [hpre]
          exact hS.inter hV.measurableSet
      have hcomp : AEMeasurable (fun ω ↦ Set.indicator (posInterval n c₁ c₂) g (A ω)) μ :=
        hmeas_on.comp_aemeasurable hA_int.aemeasurable
      refine hcomp.aestronglyMeasurable.congr ?_
      filter_upwards [hA_mem] with ω hω
      simp [Set.indicator_of_mem hω]
    exact Integrable.of_bound hmeas_g _ hbd
  exact hconc.le_map_integral hcont (isClosed_posInterval c₁ c₂) hA_mem hA_int hg_int

/-- Bochner integral of an a.e. positive semidefinite matrix random variable is PSD. -/
theorem integral_posSemidef {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Matrix n n ℂ} (hFi : Integrable F μ)
    (hF : ∀ᵐ ω ∂μ, (F ω).PosSemidef) : (∫ ω, F ω ∂μ).PosSemidef := by
  have hHerm : (∫ ω, F ω ∂μ).IsHermitian := by
    let conjCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.conjTranspose
          map_add' := Matrix.conjTranspose_add
          map_smul' := fun r M ↦ by simp [Matrix.conjTranspose_smul] }
    rw [Matrix.IsHermitian]
    change conjCLM (∫ ω, F ω ∂μ) = ∫ ω, F ω ∂μ
    rw [← conjCLM.integral_comp_comm hFi]
    refine integral_congr_ae (hF.mono fun ω hω ↦ hω.isHermitian.eq)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v ↦ ?_⟩
  let qCLM : Matrix n n ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (star v ⬝ᵥ (M *ᵥ v)).re
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hHerm.im_star_dotProduct_mulVec_self v).symm⟩
  change 0 ≤ qCLM (∫ ω, F ω ∂μ)
  rw [← qCLM.integral_comp_comm hFi]
  exact integral_nonneg_of_ae (hF.mono fun ω hω ↦ by
    change 0 ≤ (star v ⬝ᵥ (F ω *ᵥ v)).re
    simpa only [RCLike.re_to_complex] using hω.re_dotProduct_nonneg v)

/-- Monotonicity of Bochner integral in the Loewner order. -/
theorem integral_matrix_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : Ω → Matrix n n ℂ} (hFi : Integrable F μ) (hGi : Integrable G μ)
    (hFG : ∀ᵐ ω ∂μ, F ω ≤ G ω) : (∫ ω, F ω ∂μ) ≤ ∫ ω, G ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hGi hFi]
  exact integral_posSemidef (hGi.sub hFi) (hFG.mono fun ω hω ↦ Matrix.le_iff.mp hω)

end Lieb

section OperatorMonotoneLog

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Löwner–Heinz for `r = 1/2`**: `0 ≺ A ≤ B → √A ≤ √B`. -/
theorem cfc_sqrt_le_cfc_sqrt {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    cfc Real.sqrt A ≤ cfc Real.sqrt B := by
  let S : Matrix n n ℂ := cfc Real.sqrt A
  let Bi : Matrix n n ℂ := cfc (fun x ↦ (Real.sqrt x)⁻¹) B
  let Bq : Matrix n n ℂ := cfc (fun x ↦ Real.sqrt (Real.sqrt x)) B
  let Bqi : Matrix n n ℂ := cfc (fun x ↦ (Real.sqrt (Real.sqrt x))⁻¹) B
  have hS_herm : S.IsHermitian := isHermitian_cfc hA.isHermitian _
  have hBi_herm : Bi.IsHermitian := isHermitian_cfc hB.isHermitian _
  have hBq_herm : Bq.IsHermitian := isHermitian_cfc hB.isHermitian _
  have hBqi_herm : Bqi.IsHermitian := isHermitian_cfc hB.isHermitian _
  have hSS : S * S = A := by
    change cfc Real.sqrt A * cfc Real.sqrt A = A
    rw [cfc_mul_eq_cfc hA.isHermitian]
    conv_rhs => rw [← cfc_id_eq_self hA.isHermitian]
    rw [hA.isHermitian.cfc_eq, hA.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
      Matrix.IsHermitian.cfc]
    congr 2; ext i
    simp [Function.comp_def, Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
  have hBqi_Bq : Bqi * Bq = 1 := by
    change cfc _ B * cfc _ B = 1
    rw [cfc_mul_eq_cfc hB.isHermitian, hB.isHermitian.cfc_eq, Matrix.IsHermitian.cfc]
    have hd : diagonal ((RCLike.ofReal (K := ℂ)) ∘ (fun x ↦ (Real.sqrt (Real.sqrt x))⁻¹ *
        Real.sqrt (Real.sqrt x)) ∘ hB.isHermitian.eigenvalues) = 1 := by
      rw [← diagonal_one]; congr 1; ext i
      have hpos : 0 < Real.sqrt (Real.sqrt (hB.isHermitian.eigenvalues i)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hB.eigenvalues_pos i))
      simp [Function.comp_def, inv_mul_cancel₀ hpos.ne']
    rw [hd, map_one]
  have hBq_Bqi : Bq * Bqi = 1 := by
    change cfc _ B * cfc _ B = 1
    rw [cfc_mul_eq_cfc hB.isHermitian, hB.isHermitian.cfc_eq, Matrix.IsHermitian.cfc]
    have hd : diagonal ((RCLike.ofReal (K := ℂ)) ∘ (fun x ↦ Real.sqrt (Real.sqrt x) *
        (Real.sqrt (Real.sqrt x))⁻¹) ∘ hB.isHermitian.eigenvalues) = 1 := by
      rw [← diagonal_one]; congr 1; ext i
      have hpos : 0 < Real.sqrt (Real.sqrt (hB.isHermitian.eigenvalues i)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hB.eigenvalues_pos i))
      simp [Function.comp_def, mul_inv_cancel₀ hpos.ne']
    rw [hd, map_one]
  have hBq_sq : Bq * Bq = cfc Real.sqrt B := by
    change cfc _ B * cfc _ B = cfc Real.sqrt B
    rw [cfc_mul_eq_cfc hB.isHermitian, hB.isHermitian.cfc_eq, hB.isHermitian.cfc_eq,
      Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
    congr 2; ext i
    simp [Function.comp_def, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hBqi_sq : Bqi * Bqi = Bi := by
    change cfc _ B * cfc _ B = cfc _ B
    rw [cfc_mul_eq_cfc hB.isHermitian, hB.isHermitian.cfc_eq, hB.isHermitian.cfc_eq,
      Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
    congr 2; ext i
    simp only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hBi_B_Bi : Bi * B * Bi = 1 := by
    conv_lhs => rw [← cfc_id_eq_self hB.isHermitian]
    change cfc _ B * cfc (id : ℝ → ℝ) B * cfc _ B = 1
    rw [cfc_mul_eq_cfc hB.isHermitian, cfc_mul_eq_cfc hB.isHermitian,
      hB.isHermitian.cfc_eq, Matrix.IsHermitian.cfc]
    have hd : diagonal ((RCLike.ofReal (K := ℂ)) ∘ (fun x ↦ (Real.sqrt x)⁻¹ * id x *
        (Real.sqrt x)⁻¹) ∘ hB.isHermitian.eigenvalues) = 1 := by
      rw [← diagonal_one]; congr 1; ext i
      have hpos : 0 < hB.isHermitian.eigenvalues i := hB.eigenvalues_pos i
      have hsq : Real.sqrt (hB.isHermitian.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [Function.comp_def, id_eq, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_eq_one]
      field_simp [hsq]
      exact (Real.sq_sqrt hpos.le).symm
    rw [hd, map_one]
  let T : Matrix n n ℂ := S * Bi
  have hTT_le : ∀ w : n → ℂ, (star (T *ᵥ w) ⬝ᵥ (T *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := fun w ↦ by
    have hT : Tᴴ * T = Bi * A * Bi := by
      simp only [T, Matrix.conjTranspose_mul, hBi_herm.eq, hS_herm.eq]
      rw [Matrix.mul_assoc Bi S (S * Bi), ← Matrix.mul_assoc S S Bi, hSS, Matrix.mul_assoc]
    have h1 : star (T *ᵥ w) ⬝ᵥ (T *ᵥ w) = star w ⬝ᵥ ((Bi * A * Bi) *ᵥ w) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hT,
        ← Matrix.dotProduct_mulVec]
    have hdiff : star w ⬝ᵥ w - star w ⬝ᵥ ((Bi * A * Bi) *ᵥ w) =
        star (Bi *ᵥ w) ⬝ᵥ ((B - A) *ᵥ (Bi *ᵥ w)) := by
      have h2 : star w ⬝ᵥ w = star w ⬝ᵥ ((Bi * B * Bi) *ᵥ w) := by
        rw [hBi_B_Bi, Matrix.one_mulVec]
      rw [h2, ← dotProduct_sub, ← Matrix.sub_mulVec, ← Matrix.sub_mul, ← Matrix.mul_sub,
        Matrix.mul_assoc Bi (B - A) Bi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec, hBi_herm.eq]
    have hnn := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg (Bi *ᵥ w)
    simp only [RCLike.re_to_complex] at hnn
    rw [h1]
    rw [← hdiff, Complex.sub_re] at hnn
    linarith
  let M : Matrix n n ℂ := Bqi * S * Bqi
  have hM_herm : M.IsHermitian := by
    simp only [M, Matrix.IsHermitian, Matrix.conjTranspose_mul, hBqi_herm.eq, hS_herm.eq,
      Matrix.mul_assoc]
  have hM_le_one : (1 - M).PosSemidef := by
    have heig : ∀ j, hM_herm.eigenvalues j ≤ 1 := fun j ↦ by
      let v : n → ℂ := (hM_herm.eigenvectorBasis j).ofLp
      let w : n → ℂ := Bq *ᵥ v
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hv0 : v = 0 := by
          have := congrArg (Bqi *ᵥ ·) hw0
          rw [Matrix.mulVec_mulVec, hBqi_Bq, Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact this
        have hv1 : ‖hM_herm.eigenvectorBasis j‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 j
        have hv0' : hM_herm.eigenvectorBasis j = 0 := by ext i; exact congrFun hv0 i
        rw [hv0', norm_zero] at hv1
        norm_num at hv1
      have hTw : T *ᵥ w = ((hM_herm.eigenvalues j : ℝ) : ℂ) • w := by
        have hstep1 : T *ᵥ w = S *ᵥ (Bqi *ᵥ v) := by
          simp only [T, w, Matrix.mulVec_mulVec]
          rw [Matrix.mul_assoc S Bi Bq, ← hBqi_sq, Matrix.mul_assoc Bqi Bqi Bq, hBqi_Bq,
            Matrix.mul_one]
        have hstep2 : Bq *ᵥ (M *ᵥ v) = S *ᵥ (Bqi *ᵥ v) := by
          simp only [M, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBq_Bqi, Matrix.one_mul]
        rw [hstep1, ← hstep2, hM_herm.mulVec_eigenvectorBasis j, Matrix.mulVec_smul]
        ext i; change (hM_herm.eigenvalues j : ℂ) * (Bq *ᵥ v) i =
          (hM_herm.eigenvalues j : ℂ) * w i; rfl
      have hle := hTT_le w
      rw [hTw] at hle
      have hstar_smul : star (((hM_herm.eigenvalues j : ℝ) : ℂ) • w) =
          ((hM_herm.eigenvalues j : ℝ) : ℂ) • star w := by
        ext i; simp
      rw [hstar_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hle
      have hwnorm_pos : 0 < (star w ⬝ᵥ w).re := by
        rw [re_star_dotProduct_self]
        have hex : ∃ i, w i ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        calc (0 : ℝ) < ‖w i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
          _ ≤ ∑ i, ‖w i‖ ^ 2 :=
            Finset.single_le_sum (f := fun i ↦ ‖w i‖ ^ 2)
              (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hsq_le : (hM_herm.eigenvalues j) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hle_cfc : M ≤ 1 := by
      have h1 : (1 : Matrix n n ℂ) = cfc (fun _ ↦ (1 : ℝ)) M := by
        rw [cfc_const_eq_smul_one hM_herm, Complex.ofReal_one, one_smul]
      rw [← cfc_id_eq_self hM_herm, h1]
      exact cfc_le_cfc_of_eigenvalues_le hM_herm heig
    exact Matrix.le_iff.mp hle_cfc
  rw [Matrix.le_iff]
  have hconj : cfc Real.sqrt B - S = Bq * (1 - M) * Bqᴴ := by
    rw [hBq_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hBq_sq]
    congr 1
    simp only [M]
    calc S = 1 * S * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Bq * Bqi) * S * (Bqi * Bq) := by rw [hBq_Bqi, hBqi_Bq]
      _ = Bq * (Bqi * S * Bqi) * Bq := by simp only [Matrix.mul_assoc]
  rw [hconj]
  exact hM_le_one.mul_mul_conjTranspose_same Bq

private noncomputable def iterSqrt : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.sqrt (iterSqrt k x)

private theorem iterSqrt_eq_rpow (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    iterSqrt k x = x ^ (((2 : ℝ)⁻¹) ^ k) := by
  induction k with
  | zero => simp [iterSqrt]
  | succ k ih =>
    simp only [iterSqrt, ih, Real.sqrt_eq_rpow, ← Real.rpow_mul hx, pow_succ, one_div, mul_comm]

private theorem tendsto_pow_two_mul_iterSqrt_sub_one {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * (iterSqrt k x - 1)) Filter.atTop
      (nhds (Real.log x)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Real.log x)) (Real.log x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log x) (Real.log x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.log x)
    simpa using h1.exp
  have hslope := hderiv.tendsto_slope_zero_right
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Filter.Eventually.of_forall fun k ↦ pow_pos (by norm_num) k⟩
  have hcomp := hslope.comp hpow
  refine hcomp.congr fun k ↦ ?_
  simp only [Function.comp_apply, zero_add, zero_mul, Real.exp_zero, smul_eq_mul, inv_pow, inv_inv,
    iterSqrt_eq_rpow k hx.le, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]

private theorem tendsto_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Operator monotonicity of matrix logarithm**: `0 ≺ A ≤ B → cfc Real.log A ≤ cfc Real.log B`. -/
theorem cfc_log_le_cfc_log {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    cfc Real.log A ≤ cfc Real.log B := by
  have hstep : ∀ k : ℕ, cfc (iterSqrt k) A ≤ cfc (iterSqrt k) B := by
    intro k
    induction k with
    | zero =>
      have hid : iterSqrt 0 = (id : ℝ → ℝ) := rfl
      rw [hid, cfc_id_eq_self hA.isHermitian, cfc_id_eq_self hB.isHermitian]
      exact hAB
    | succ k ih =>
      have hAk_pd : (cfc (iterSqrt k) A).PosDef := cfc_posDef_of_pos hA.isHermitian fun i ↦ by
        rw [iterSqrt_eq_rpow k (hA.eigenvalues_pos i).le]
        exact Real.rpow_pos_of_pos (hA.eigenvalues_pos i) _
      have hBk_pd : (cfc (iterSqrt k) B).PosDef := cfc_posDef_of_pos hB.isHermitian fun i ↦ by
        rw [iterSqrt_eq_rpow k (hB.eigenvalues_pos i).le]
        exact Real.rpow_pos_of_pos (hB.eigenvalues_pos i) _
      have hsucc : ∀ (M : Matrix n n ℂ) (hM : M.IsHermitian),
          cfc (iterSqrt (k + 1)) M = cfc Real.sqrt (cfc (iterSqrt k) M) := fun M hM ↦
        (cfc_comp_eq_cfc hM Real.sqrt (iterSqrt k)).symm
      rw [hsucc A hA.isHermitian, hsucc B hB.isHermitian]
      exact cfc_sqrt_le_cfc_sqrt hAk_pd hBk_pd ih
  have hHerm_log : (cfc Real.log B - cfc Real.log A).IsHermitian :=
    (isHermitian_cfc hB.isHermitian Real.log).sub (isHermitian_cfc hA.isHermitian Real.log)
  rw [Matrix.le_iff]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm_log, fun v ↦ ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hHerm_log.im_star_dotProduct_mulVec_self v).symm⟩
  have hlim_M : ∀ (M : Matrix n n ℂ) (hM : M.PosDef), Filter.Tendsto
      (fun k : ℕ ↦ (star v ⬝ᵥ (((2 : ℝ) ^ k • (cfc (iterSqrt k) M - 1)) *ᵥ v)).re)
      Filter.atTop (nhds (star v ⬝ᵥ (cfc Real.log M *ᵥ v)).re) := fun M hM ↦ by
    have heq : ∀ k : ℕ, (star v ⬝ᵥ (((2 : ℝ) ^ k • (cfc (iterSqrt k) M - 1)) *ᵥ v)).re =
        ∑ i : n, ‖((hM.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2 *
          ((2 : ℝ) ^ k * (iterSqrt k (hM.isHermitian.eigenvalues i) - 1)) := fun k ↦ by
      have hsub : (2 : ℝ) ^ k • (cfc (iterSqrt k) M - 1) =
          cfc (fun x ↦ (2 : ℝ) ^ k * (iterSqrt k x - 1)) M := by
        have h1 : (1 : Matrix n n ℂ) = cfc (fun _ ↦ (1 : ℝ)) M := by
          rw [cfc_const_eq_smul_one hM.isHermitian, Complex.ofReal_one, one_smul]
        rw [h1, cfc_sub_eq_cfc hM.isHermitian, cfc_smul_eq_cfc hM.isHermitian]
      rw [hsub, re_star_dotProduct_cfc_mulVec hM.isHermitian]
    simp_rw [heq]
    rw [re_star_dotProduct_cfc_mulVec hM.isHermitian Real.log v]
    exact tendsto_sum_atTop univ _ _ fun i _ ↦
      (tendsto_pow_two_mul_iterSqrt_sub_one (hM.eigenvalues_pos i)).const_mul _
  have hlim := (hlim_M B hB).sub (hlim_M A hA)
  have hnn : ∀ k : ℕ, 0 ≤ (star v ⬝ᵥ (((2 : ℝ) ^ k • (cfc (iterSqrt k) B - 1)) *ᵥ v)).re -
      (star v ⬝ᵥ (((2 : ℝ) ^ k • (cfc (iterSqrt k) A - 1)) *ᵥ v)).re := fun k ↦ by
    have hdiff : ((2 : ℝ) ^ k • (cfc (iterSqrt k) B - 1)) -
        ((2 : ℝ) ^ k • (cfc (iterSqrt k) A - 1)) =
        (2 : ℝ) ^ k • (cfc (iterSqrt k) B - cfc (iterSqrt k) A) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    have hpsd : ((2 : ℝ) ^ k • (cfc (iterSqrt k) B - cfc (iterSqrt k) A)).PosSemidef :=
      (Matrix.le_iff.mp (hstep k)).smul (by positivity)
    have hval := hpsd.re_dotProduct_nonneg v
    simp only [RCLike.re_to_complex] at hval
    rw [← hdiff, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hval
    exact hval
  have hle := ge_of_tendsto hlim (Filter.Eventually.of_forall hnn)
  simpa [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] using hle

/-- For any positive semidefinite matrix `A`, `cfc Real.log (1 + A) ≤ A`. -/
theorem cfc_log_one_add_le {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    cfc Real.log (1 + A) ≤ A := by
  have h1A : 1 + A = cfc (fun x : ℝ ↦ 1 + x) A := by
    have h1 : (1 : Matrix n n ℂ) = cfc (fun _ ↦ (1 : ℝ)) A := by
      rw [cfc_const_eq_smul_one hA.isHermitian, Complex.ofReal_one, one_smul]
    calc 1 + A = cfc (fun _ ↦ (1 : ℝ)) A + cfc (id : ℝ → ℝ) A := by
          rw [← h1, cfc_id_eq_self hA.isHermitian]
      _ = cfc (fun x : ℝ ↦ 1 + x) A := by
          rw [cfc_add_eq_cfc hA.isHermitian]; rfl
  rw [h1A, cfc_comp_eq_cfc hA.isHermitian]
  conv_rhs => rw [← cfc_id_eq_self hA.isHermitian]
  refine cfc_le_cfc_of_eigenvalues_le hA.isHermitian fun i ↦ ?_
  have hnn : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  have h1 := Real.add_one_le_exp (Real.log (1 + hA.isHermitian.eigenvalues i))
  rw [Real.exp_log (by linarith)] at h1
  simp only [id_eq]
  linarith

end OperatorMonotoneLog

end Papers.arxiv_2301_12925
