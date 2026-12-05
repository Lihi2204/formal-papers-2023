module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.L2OpNorm
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Matrix Analysis Foundations for Matrix Chernoff (`arXiv:2302.09652`)

This helper module collects the self-contained matrix analysis ingredients needed to prove
Theorem `thm:mcb` (`main.tex:571`) unconditionally under standard Lean axioms:
* Elementary KL/exponential scalar bounds (`exp_mul_le_linear_on_Icc`, `kl_upper_quad_bound`,
  `kl_lower_quad_bound`).
* Unnormalized Klein's inequality and **Lieb's Concavity Theorem** (`lieb_concavity_sum`) via
  `Cslib.Quantum.relativeEntropy_sum_smul_le`.
* Operator monotonicity of matrix logarithm (`cfc_log_mono`) and monotonicity of `Re(tr exp ·)`
  (`trace_re_exp_mono`).
-/

public section

namespace Papers.arxiv_2302_09652

open Matrix NormedSpace BigOperators
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### 1. Elementary Scalar Inequalities -/

section ScalarInequalities

private lemma sub_le_mul_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log a - a * Real.log b := by
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
    mul_le_mul_of_nonneg_left hlog ha.le
  have hsimp : a * (b / a - 1) = b - a := by field_simp [ha.ne']
  linarith

theorem exp_mul_le_linear_on_Icc {S θ x : ℝ} (hS : 0 < S) (hx0 : 0 ≤ x) (hxS : x ≤ S) :
    Real.exp (θ * x) ≤ 1 + ((Real.exp (θ * S) - 1) / S) * x := by
  set a : ℝ := 1 - x / S
  set b : ℝ := x / S
  have ha : 0 ≤ a := by
    have : x / S ≤ 1 := (div_le_one hS).mpr hxS
    linarith
  have hb : 0 ≤ b := div_nonneg hx0 hS.le
  have hab : a + b = 1 := by ring
  have hpt := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (θ * S)) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hpt
  have hcomb : b * (θ * S) = θ * x := by
    dsimp only [b]
    field_simp [hS.ne']
  rw [hcomb] at hpt
  have hrhs : a + b * Real.exp (θ * S) = 1 + ((Real.exp (θ * S) - 1) / S) * x := by
    dsimp only [a, b]
    field_simp [hS.ne']
    ring
  linarith

theorem kl_upper_quad_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 3 ≤ (1 + ε) * Real.log (1 + ε) - ε := by
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have hpow : Real.exp (2 / 3 : ℝ) ≤ 2 := by
      have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 ≤ (2 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]
        have hmul : (3 : ℕ) * (2 / 3 : ℝ) = 2 := by norm_num
        rw [hmul]
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [he2]
        nlinarith [Real.exp_pos (1 : ℝ)]
      have hpos : 0 ≤ Real.exp (2 / 3 : ℝ) := (Real.exp_pos _).le
      nlinarith [sq_nonneg (Real.exp (2 / 3 : ℝ) - 2)]
    calc (2 : ℝ) / 3 = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hpow
  have hderiv_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.log (1 + t) - 2 * t / 3 := by
    intro t ht
    have hpt := strictConcaveOn_log_Ioi.concaveOn.2
      (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))
      (by norm_num : (2 : ℝ) ∈ Set.Ioi (0 : ℝ))
      (by linarith [ht.2]) ht.1 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hpt
    have harg : (1 - t) * 1 + t * 2 = 1 + t := by ring
    rw [harg] at hpt
    nlinarith [ht.1]
  let f : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / 3
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      HasDerivAt f (Real.log (1 + t) - 2 * t / 3) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log hpos.ne').comp t h1
    have h3 : HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u))
        (1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1)) t := h1.mul h2
    have h4 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 3) ((2 : ℝ) * t ^ (2 - 1) / 3) t :=
      (hasDerivAt_pow 2 t).div_const 3
    have h5 : HasDerivAt f
        (1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1) - 1 - (2 : ℝ) * t ^ (2 - 1) / 3) t :=
      (h3.fun_sub (hasDerivAt_id t)).fun_sub h4
    refine h5.congr_deriv ?_
    field_simp [hpos.ne']
    ring
  have hmono : MonotoneOn f (Set.Icc 0 ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) ?_ ?_ ?_
    · exact fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hf_deriv t ht').deriv]
      exact hderiv_nonneg t ⟨ht'.1, ht'.2.trans hε1⟩
  have hle := hmono ⟨le_rfl, hε0⟩ ⟨hε0, le_rfl⟩ hε0
  simp only [f, add_zero, Real.log_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

theorem kl_lower_quad_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ε ^ 2 / 2 ≤ (1 - ε) * Real.log (1 - ε) + ε := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt g (-Real.log (1 - t) - t) t := by
    intro t ht
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log hpos.ne').comp t h1
    have h3 : HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u))
        ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1))) t := h1.mul h2
    have h4 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h5 : HasDerivAt g
        ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1)) + 1 -
          (2 : ℝ) * t ^ (2 - 1) / 2) t :=
      (h3.fun_add (hasDerivAt_id t)).fun_sub h4
    refine h5.congr_deriv ?_
    field_simp [hpos.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ε) ?_ ?_ ?_
    · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      have hpos : 0 < 1 - t := by linarith [ht'.2]
      have hlog : Real.log (1 - t) ≤ (1 - t) - 1 := Real.log_le_sub_one_of_pos hpos
      linarith
  have hle := hmono ⟨le_rfl, hε0⟩ ⟨hε0, le_rfl⟩ hε0
  simp only [g, sub_zero, Real.log_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

end ScalarInequalities

/-! ### 2. Complex Matrix Helpers, Klein's Inequality & Lieb's Concavity Theorem -/

section LiebConcavity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem posSemidef_sum {α β 𝕜 : Type*} [RCLike 𝕜]
    (s : Finset β) (f : β → Matrix α α 𝕜) (hf : ∀ b ∈ s, (f b).PosSemidef) :
    (∑ b ∈ s, f b).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem spectral_eq_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h

theorem cfc_eq_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ (f (hA.eigenvalues i) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hA.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  simp [Matrix.star_eq_conjTranspose, Function.comp_def]

omit [Fintype ι] in
theorem diagonal_const_eq_smul_one (c : ℂ) :
    Matrix.diagonal (fun _ : ι ↦ c) = c • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

omit [Fintype ι] in
theorem smul_diagonal_complex {𝕜 : Type*} [SMulZeroClass 𝕜 ℂ] (c : 𝕜) (d : ι → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ c • d i) := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem quad_conj_diag (U : Matrix ι ι ℂ) (d : ι → ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ (U * Matrix.diagonal d * Uᴴ) *ᵥ x =
      ∑ i, d i * (star ((Uᴴ *ᵥ x) i) * (Uᴴ *ᵥ x) i) := by
  have h1 : star x ⬝ᵥ (U * Matrix.diagonal d * Uᴴ) *ᵥ x =
      star (Uᴴ *ᵥ x) ⬝ᵥ Matrix.diagonal d *ᵥ (Uᴴ *ᵥ x) := by
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, dotProduct_mulVec]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.vecMul_vecMul]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma star_mul_self_eq_normSq (z : ℂ) :
    star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

private lemma isHermitian_cfc_real {A : Matrix ι ι ℂ} (f : ℝ → ℝ) :
    (cfc f A).IsHermitian :=
  IsSelfAdjoint.cfc

private lemma posDef_supportLE {κ : Type*} [Fintype κ] (ρ : Matrix κ κ ℂ) {σ : Matrix κ κ ℂ}
    (hσ : σ.PosDef) : Cslib.Quantum.SupportLE ρ σ := by
  intro v hv
  have hv0 : v = 0 := by
    by_contra hne
    have hpos := hσ.re_dotProduct_pos hne
    rw [hv, dotProduct_zero] at hpos
    simp at hpos
  simp [hv0]

theorem trace_re_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues i := by
  have htr : A.trace = ∑ i, (hA.eigenvalues i : ℂ) := by
    conv_lhs => rw [spectral_eq_mul hA]
    rw [Matrix.trace_mul_cycle]
    have hunit : (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    rw [hunit, Matrix.one_mul]
    simp [Matrix.trace]
  rw [htr, Complex.re_sum]
  simp

private lemma sum_eigenbasis_overlap_col {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : ι) :
    (∑ i, Complex.normSq
      (((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hB.eigenvectorUnitary : Matrix ι ι ℂ)) i j)) = 1 := by
  have hsym : ∀ i, Complex.normSq
      (((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hB.eigenvectorUnitary : Matrix ι ι ℂ)) i j) =
      Complex.normSq
        (((hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (hA.eigenvectorUnitary : Matrix ι ι ℂ)) j i) := by
    intro i
    have hconj : ((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hB.eigenvectorUnitary : Matrix ι ι ℂ)) i j =
        star (((hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (hA.eigenvectorUnitary : Matrix ι ι ℂ)) j i) := by
      have h1 : (((hB.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
          (hA.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ) i j =
          ((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
            (hB.eigenvectorUnitary : Matrix ι ι ℂ)) i j := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← h1, Matrix.conjTranspose_apply]
    rw [hconj]
    exact Complex.normSq_conj _
  simp_rw [hsym]
  exact Cslib.Quantum.sum_eigenbasis_overlap_row hB hA j

private lemma klein_inequality {X Y : Matrix ι ι ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    X.trace.re - Y.trace.re ≤ Cslib.Quantum.relativeEntropyReal X Y := by
  rw [Cslib.Quantum.relativeEntropyReal_eq_sum_eigenbasis hX.isHermitian hY.isHermitian]
  set w : ι → ι → ℝ := fun i j ↦
    Complex.normSq
      (((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hY.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) i j)
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ Complex.normSq_nonneg _
  have hrow : ∀ i, ∑ j, w i j = 1 := fun i ↦
    Cslib.Quantum.sum_eigenbasis_overlap_row hX.isHermitian hY.isHermitian i
  have hcol : ∀ j, ∑ i, w i j = 1 := fun j ↦
    sum_eigenbasis_overlap_col hX.isHermitian hY.isHermitian j
  have hpoint : ∀ i j,
      (hX.isHermitian.eigenvalues i - hY.isHermitian.eigenvalues j) * w i j ≤
        (hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i) -
          hX.isHermitian.eigenvalues i * Real.log (hY.isHermitian.eigenvalues j)) * w i j := by
    intro i j
    exact mul_le_mul_of_nonneg_right
      (sub_le_mul_log_sub (hX.eigenvalues_pos i) (hY.eigenvalues_pos j)) (hw_nn i j)
  have hsum : ∑ i, ∑ j, (hX.isHermitian.eigenvalues i - hY.isHermitian.eigenvalues j) * w i j ≤
      ∑ i, ∑ j,
        (hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i) -
          hX.isHermitian.eigenvalues i * Real.log (hY.isHermitian.eigenvalues j)) * w i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
  have hlhs : ∑ i, ∑ j, (hX.isHermitian.eigenvalues i - hY.isHermitian.eigenvalues j) * w i j =
      X.trace.re - Y.trace.re := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, mul_one]
    rw [Finset.sum_comm (f := fun i j ↦ hY.isHermitian.eigenvalues j * w i j)]
    simp_rw [← Finset.mul_sum, hcol, mul_one]
    rw [trace_re_eq_sum_eigenvalues hX.isHermitian, trace_re_eq_sum_eigenvalues hY.isHermitian]
  linarith

private lemma trace_re_exp_add_log_ge {H A X : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hX : X.PosDef) :
    X.trace.re + (X * H).trace.re - Cslib.Quantum.relativeEntropyReal X A ≤
      (exp (H + cfc Real.log A)).trace.re := by
  have hHlog : (H + cfc Real.log A).IsHermitian := hH.add (isHermitian_cfc_real _)
  have hY : (exp (H + cfc Real.log A)).PosDef := hHlog.posDef_exp
  have hklein := klein_inequality hX hY
  have hre : Cslib.Quantum.relativeEntropyReal X (exp (H + cfc Real.log A)) =
      Cslib.Quantum.relativeEntropyReal X A - (X * H).trace.re := by
    simp only [Cslib.Quantum.relativeEntropyReal, hHlog.cfc_log_exp]
    have hmat : X * (cfc Real.log X - (H + cfc Real.log A)) =
        X * (cfc Real.log X - cfc Real.log A) - X * H := by
      rw [sub_add_eq_sub_sub, mul_sub, mul_sub, mul_sub]
      abel
    rw [hmat, Matrix.trace_sub, Complex.sub_re]
  linarith

theorem posDef_sum_smul {α κ : Type*} [Fintype κ] [Finite α] (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw_pos : ∃ k, 0 < w k)
    (A : κ → Matrix α α ℂ) (hA : ∀ k, (A k).PosDef) :
    (∑ k, w k • A k).PosDef := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hH : (∑ k, w k • A k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, star_trivial, (hA k).isHermitian.eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (∑ k, w k • A k) *ᵥ x =
      ∑ k, (w k : ℂ) * (star x ⬝ᵥ (A k) *ᵥ x) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  rw [hquad]
  obtain ⟨k₀, hk₀⟩ := hw_pos
  have hpos_k : ∀ k, 0 ≤ (w k : ℂ) * (star x ⬝ᵥ (A k) *ᵥ x) := by
    intro k
    have hlt := (hA k).dotProduct_mulVec_pos hx
    exact mul_nonneg (Complex.zero_le_real.mpr (hw k)) hlt.le
  have hlt_k0 : 0 < (w k₀ : ℂ) * (star x ⬝ᵥ (A k₀) *ᵥ x) :=
    mul_pos (Complex.zero_lt_real.mpr hk₀) ((hA k₀).dotProduct_mulVec_pos hx)
  exact Finset.sum_pos' (fun k _ ↦ hpos_k k) ⟨k₀, Finset.mem_univ k₀, hlt_k0⟩

private lemma re_real_smul (r : ℝ) (z : ℂ) : (r • z).re = r * z.re :=
  Complex.reLm.map_smul r z

/-- **Lieb's Concavity Theorem** (finite nonnegative linear combination form). -/
theorem lieb_concavity_sum {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw_pos : ∃ k, 0 < w k) (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).PosDef) :
    ∑ k, w k * (exp (H + cfc Real.log (A k))).trace.re ≤
      (exp (H + cfc Real.log (∑ k, w k • A k))).trace.re := by
  let X : κ → Matrix ι ι ℂ := fun k ↦ exp (H + cfc Real.log (A k))
  have hX : ∀ k, (X k).PosDef := fun k ↦ (hH.add (isHermitian_cfc_real _)).posDef_exp
  let Xbar : Matrix ι ι ℂ := ∑ k, w k • X k
  let Abar : Matrix ι ι ℂ := ∑ k, w k • A k
  have hXbar : Xbar.PosDef := posDef_sum_smul w hw hw_pos X hX
  have hAbar : Abar.PosDef := posDef_sum_smul w hw hw_pos A hA
  have hconv := Cslib.Quantum.relativeEntropy_sum_smul_le w hw X A
    (fun k ↦ (hX k).posSemidef) (fun k ↦ (hA k).posSemidef)
  rw [Cslib.Quantum.relativeEntropy_of_supportLE (posDef_supportLE Xbar hAbar)] at hconv
  have hrhs_eq : ∑ k, (w k : WithTop ℝ) * Cslib.Quantum.relativeEntropy (X k) (A k) =
      ((∑ k, w k * Cslib.Quantum.relativeEntropyReal (X k) (A k) : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Cslib.Quantum.relativeEntropy_of_supportLE (posDef_supportLE (X k) (hA k)),
      WithTop.coe_mul]
  rw [hrhs_eq, WithTop.coe_le_coe] at hconv
  have hrel_k : ∀ k, Cslib.Quantum.relativeEntropyReal (X k) (A k) = (X k * H).trace.re := by
    intro k
    have hHk : (H + cfc Real.log (A k)).IsHermitian := hH.add (isHermitian_cfc_real _)
    simp only [Cslib.Quantum.relativeEntropyReal, X, hHk.cfc_log_exp, add_sub_cancel_right]
  have hsum_XbarH : (Xbar * H).trace.re = ∑ k, w k * (X k * H).trace.re := by
    simp only [Xbar, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, re_real_smul]
  have hsum_Xbar : Xbar.trace.re = ∑ k, w k * (X k).trace.re := by
    simp only [Xbar, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.trace_smul, re_real_smul]
  have hrel_le : Cslib.Quantum.relativeEntropyReal Xbar Abar ≤ (Xbar * H).trace.re := by
    rw [hsum_XbarH]
    simpa only [hrel_k] using hconv
  have hvar := trace_re_exp_add_log_ge (A := Abar) hH hXbar
  linarith

end LiebConcavity

/-! ### 3. Operator Monotonicity of `cfc Real.log` & `trace (exp ·)` -/

section OperatorMonotonicity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exp_eq_cfc_exp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    exp A = cfc Real.exp A := by
  have hpos : (cfc Real.exp A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_cfc_real Real.exp, fun x hx ↦ ?_⟩
    rw [cfc_eq_mul hA Real.exp, quad_conj_diag]
    set y := (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ x
    have hy : y ≠ 0 := by
      intro hzero
      have hmul := congrArg ((hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ ·) hzero
      have hunit : (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
          (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
      rw [Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hx hmul
    obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (Complex.zero_le_real.mpr (Real.exp_pos _).le) (star_mul_self_nonneg (y i))
    · have hne0 : star (y i₀) * y i₀ ≠ 0 := by
        intro h0
        rcases mul_eq_zero.mp h0 with h | h
        · exact hi₀ (star_eq_zero.mp h)
        · exact hi₀ h
      exact mul_pos (Complex.zero_lt_real.mpr (Real.exp_pos _))
        (lt_of_le_of_ne (star_mul_self_nonneg (y i₀)) hne0.symm)
  have hlog : cfc Real.log (cfc Real.exp A) = A := by
    rw [← cfc_comp' Real.log Real.exp A
      ((A.finite_real_spectrum.image _).continuousOn _)
      (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint]
    simp only [Real.log_exp]
    exact cfc_id' ℝ A
  rw [← hpos.exp_cfc_log, hlog]

private lemma norm_sq_toEuclideanCLM_eq_re_dot (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M x‖ ^ 2 = (star (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp)).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmi : (Matrix.toEuclideanCLM (𝕜 := ℂ) M x).ofLp i = (M *ᵥ x.ofLp) i := by
    have h := Matrix.toEuclideanCLM_apply_apply (𝕜 := ℂ) M x i
    simp [Matrix.mulVec, dotProduct] at h ⊢
  rw [hmi, star_mul_self_eq_normSq, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [DecidableEq ι] in
theorem norm_sq_euclidean_eq_re_dot (x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 = (star x.ofLp ⬝ᵥ x.ofLp).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul_self_eq_normSq, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma inv_le_inv_of_posDef {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let S : Matrix ι ι ℂ := CFC.sqrt A
  let T : Matrix ι ι ℂ := CFC.sqrt B
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hT_psd : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hS_sq : S * S = A :=
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
  have hT_sq : T * T = B :=
    CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef)
  have hS_unit : IsUnit S.det := hA.isUnit_det_sqrt
  have hT_unit : IsUnit T.det := hB.isUnit_det_sqrt
  have hS_inv : S⁻¹ * S = 1 ∧ S * S⁻¹ = 1 :=
    ⟨Matrix.nonsing_inv_mul _ hS_unit, Matrix.mul_nonsing_inv _ hS_unit⟩
  have hT_inv : T⁻¹ * T = 1 ∧ T * T⁻¹ = 1 :=
    ⟨Matrix.nonsing_inv_mul _ hT_unit, Matrix.mul_nonsing_inv _ hT_unit⟩
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hT_herm : T.IsHermitian := hT_psd.isHermitian
  have hTinv_herm : T⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hT_herm.eq]
  have hSinv_herm : S⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hS_herm.eq]
  have hAinv_eq : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hS_sq, Matrix.mul_inv_rev]
  have hBinv_eq : B⁻¹ = T⁻¹ * T⁻¹ := by rw [← hT_sq, Matrix.mul_inv_rev]
  let M : Matrix ι ι ℂ := S * T⁻¹
  have hM_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_toEuclideanCLM_eq_re_dot, norm_sq_euclidean_eq_re_dot]
      let y := T⁻¹ *ᵥ x.ofLp
      have h1 : star (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) = star y ⬝ᵥ A *ᵥ y := by
        have hMy : M *ᵥ x.ofLp = S *ᵥ y := by simp [M, y, Matrix.mulVec_mulVec]
        rw [hMy, Matrix.star_mulVec, hS_herm.eq, dotProduct_mulVec, Matrix.vecMul_vecMul, hS_sq,
          ← dotProduct_mulVec]
      have h2 : star x.ofLp ⬝ᵥ x.ofLp = star y ⬝ᵥ B *ᵥ y := by
        have hx : T *ᵥ y = x.ofLp := by
          simp only [y, Matrix.mulVec_mulVec, hT_inv.2, Matrix.one_mulVec]
        rw [← hx, Matrix.star_mulVec, hT_herm.eq, dotProduct_mulVec, Matrix.vecMul_vecMul, hT_sq,
          ← dotProduct_mulVec]
      rw [h1, h2]
      have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
      have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff).2 y
      rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
      have hre := (Complex.nonneg_iff.mp hnn).1
      simp only [Complex.sub_re] at hre
      linarith
    exact le_of_sq_le_sq hsq (norm_nonneg x)
  have hMconj_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ‖ ≤ 1 := by
    rw [← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint.norm_map]
    exact hM_norm
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.inv.isHermitian.sub hB.inv.isHermitian, fun v ↦ ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub]
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 (S⁻¹ *ᵥ v)
  have hnorm1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ x‖ ≤ ‖x‖ :=
    (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_of_le_one_left (norm_nonneg x) hMconj_norm)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
  have hMx : Mᴴ *ᵥ x.ofLp = T⁻¹ *ᵥ v := by
    have hMconj : Mᴴ = T⁻¹ * S := by
      simp [M, Matrix.conjTranspose_mul, hTinv_herm.eq, hS_herm.eq]
    rw [hMconj]
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_assoc, hS_inv.2, Matrix.mul_one]
  have hquad_A : star v ⬝ᵥ A⁻¹ *ᵥ v = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hAinv_eq, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    have h1 : star v ⬝ᵥ (S⁻¹ * S⁻¹) *ᵥ v = star (S⁻¹ *ᵥ v) ⬝ᵥ (S⁻¹ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.star_mulVec, hSinv_herm.eq]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq]
  have hquad_B : star v ⬝ᵥ B⁻¹ *ᵥ v =
      ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hBinv_eq, norm_sq_toEuclideanCLM_eq_re_dot, hMx]
    have h1 : star v ⬝ᵥ (T⁻¹ * T⁻¹) *ᵥ v = star (T⁻¹ *ᵥ v) ⬝ᵥ (T⁻¹ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.star_mulVec, hTinv_herm.eq]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul_self_eq_normSq, Complex.ofReal_re]
  rw [hquad_A, hquad_B, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr hsq)

private lemma resolvent_quad_eq_sum {A : Matrix ι ι ℂ} (hA : A.PosDef) (x : ι → ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    (star x ⬝ᵥ ((1 + s)⁻¹ • (1 : Matrix ι ι ℂ) -
      (A + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) *ᵥ x).re =
      ∑ i, Complex.normSq (((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ x) i) *
        ((1 + s)⁻¹ - (hA.isHermitian.eigenvalues i + s)⁻¹) := by
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hAs : A + (s : ℂ) • (1 : Matrix ι ι ℂ) =
      U * Matrix.diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i + s : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (s : ℂ) • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ ↦ (s : ℂ)) * Uᴴ := by
      rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    conv_lhs => rw [spectral_eq_mul hA.isHermitian, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    congr 2; ext i; simp [Complex.ofReal_add]
  have hinv : (A + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ =
      U * Matrix.diagonal
        (fun i ↦ (((hA.isHermitian.eigenvalues i + s : ℝ)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAs]
    calc U * Matrix.diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i + s : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal
            (fun i ↦ (((hA.isHermitian.eigenvalues i + s : ℝ)⁻¹ : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i + s : ℝ) : ℂ)) *
            (Uᴴ * U) *
            Matrix.diagonal
              (fun i ↦ (((hA.isHermitian.eigenvalues i + s : ℝ)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i + s : ℝ) : ℂ)) *
            Matrix.diagonal
              (fun i ↦ (((hA.isHermitian.eigenvalues i + s : ℝ)⁻¹ : ℝ) : ℂ))) * Uᴴ := by
            rw [hU2, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hd : (fun i ↦ ((hA.isHermitian.eigenvalues i + s : ℝ) : ℂ) *
                (((hA.isHermitian.eigenvalues i + s : ℝ)⁻¹ : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
              funext i
              rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hA.eigenvalues_pos i]),
                Complex.ofReal_one]
            rw [hd, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have hdiff : (1 + s)⁻¹ • (1 : Matrix ι ι ℂ) - (A + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ =
      U * Matrix.diagonal
        (fun i ↦ (((1 + s)⁻¹ - (hA.isHermitian.eigenvalues i + s)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
    rw [hinv]
    have h1 : (1 + s)⁻¹ • (1 : Matrix ι ι ℂ) =
        U * Matrix.diagonal (fun _ ↦ (((1 + s)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      rw [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
      ext a b; simp [Complex.real_smul]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2; ext i; simp [Complex.ofReal_sub]
  rw [hdiff, quad_conj_diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private lemma cfc_log_quad_eq_sum {A : Matrix ι ι ℂ} (hA : A.PosDef) (x : ι → ℂ) :
    (star x ⬝ᵥ (cfc Real.log A) *ᵥ x).re =
      ∑ i, Complex.normSq (((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ x) i) *
        Real.log (hA.isHermitian.eigenvalues i) := by
  rw [cfc_eq_mul hA.isHermitian Real.log, quad_conj_diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul_self_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private lemma intervalIntegrable_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum_real s f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_finset_sum_real {α β : Type*} {l : Filter β} (s : Finset α)
    (f : α → β → ℝ) (c : α → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (c i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_integral_resolvent {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, ((1 + s)⁻¹ - (t + s)⁻¹))
      Filter.atTop (nhds (Real.log t)) := by
  have heq : (fun R : ℝ ↦ Real.log ((1 + R) / (t + R)) + Real.log t) =ᶠ[Filter.atTop]
      (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, ((1 + s)⁻¹ - (t + s)⁻¹)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    let F : ℝ → ℝ := fun s ↦ Real.log (1 + s) - Real.log (t + s)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F ((1 + s)⁻¹ - (t + s)⁻¹) s := by
      intro s hs
      rw [Set.uIcc_of_le hR] at hs
      have h1 : 0 < 1 + s := by linarith [hs.1]
      have h2 : 0 < t + s := by linarith [hs.1]
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + s)⁻¹ * 1) s :=
        (Real.hasDerivAt_log h1.ne').comp s ((hasDerivAt_id s).const_add 1)
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (t + u)) ((t + s)⁻¹ * 1) s :=
        (Real.hasDerivAt_log h2.ne').comp s ((hasDerivAt_id s).const_add t)
      simpa only [mul_one] using hd1.fun_sub hd2
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s)⁻¹ - (t + s)⁻¹) (Set.uIcc 0 R) := by
      rw [Set.uIcc_of_le hR]
      refine ContinuousOn.sub ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦ by
          change (1 : ℝ) + s ≠ 0; linarith [hs.1]
      · exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦ by
          change t + s ≠ 0; linarith [hs.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [F, add_zero, Real.log_one, zero_sub, sub_neg_eq_add]
    rw [Real.log_div (by linarith : (1 + R) ≠ 0) (by linarith : (t + R) ≠ 0)]
  refine (Filter.tendsto_congr' heq).mp ?_
  have hratio : Filter.Tendsto (fun R : ℝ ↦ (1 + R) / (t + R)) Filter.atTop (nhds 1) := by
    have hrew : (fun R : ℝ ↦ (1 / R + 1) / (t / R + 1)) =ᶠ[Filter.atTop]
        (fun R : ℝ ↦ (1 + R) / (t + R)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne']
    refine (Filter.tendsto_congr' hrew).mp ?_
    have h1 : Filter.Tendsto (fun R : ℝ ↦ 1 / R + 1) Filter.atTop (nhds (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
    have h2 : Filter.Tendsto (fun R : ℝ ↦ t / R + 1) Filter.atTop (nhds (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
    have hdiv := h1.div h2 (by norm_num : (0 : ℝ) + 1 ≠ 0)
    have h11 : ((0 : ℝ) + 1) / ((0 : ℝ) + 1) = 1 := by norm_num
    rw [h11] at hdiv
    exact hdiv
  have hlog : Filter.Tendsto (fun R : ℝ ↦ Real.log ((1 + R) / (t + R))) Filter.atTop
      (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  simpa only [Real.log_one, zero_add] using hlog.add tendsto_const_nhds

private lemma resolvent_quad_tendsto_and_integrable {A : Matrix ι ι ℂ} (hA : A.PosDef) (x : ι → ℂ) :
    let fA : ℝ → ℝ := fun s ↦
      (star x ⬝ᵥ ((1 + s)⁻¹ • (1 : Matrix ι ι ℂ) -
        (A + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) *ᵥ x).re
    Filter.Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, fA s) Filter.atTop
        (nhds (star x ⬝ᵥ (cfc Real.log A) *ᵥ x).re) ∧
      ∀ R : ℝ, 0 ≤ R → IntervalIntegrable fA MeasureTheory.volume 0 R := by
  intro fA
  have hint_term : ∀ R : ℝ, 0 ≤ R → ∀ i : ι,
      IntervalIntegrable
        (fun s ↦ Complex.normSq (((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ x) i) *
          ((1 + s)⁻¹ - (hA.isHermitian.eigenvalues i + s)⁻¹)) MeasureTheory.volume 0 R := by
    intro R hR i
    refine (ContinuousOn.mul continuousOn_const ?_).intervalIntegrable
    rw [Set.uIcc_of_le hR]
    exact ((continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦ by
        change (1 : ℝ) + s ≠ 0; linarith [hs.1]).sub
      ((continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦ by
        change hA.isHermitian.eigenvalues i + s ≠ 0; linarith [hs.1, hA.eigenvalues_pos i])
  refine ⟨?_, fun R hR ↦ ?_⟩
  · rw [cfc_log_quad_eq_sum hA x]
    have hcongr : (fun R : ℝ ↦
        ∑ i, Complex.normSq (((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ x) i) *
          (∫ s in (0 : ℝ)..R, ((1 + s)⁻¹ - (hA.isHermitian.eigenvalues i + s)⁻¹))) =ᶠ[Filter.atTop]
        (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, fA s) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      have heq_on : Set.EqOn fA
          (fun s ↦ ∑ i,
            Complex.normSq (((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ x) i) *
              ((1 + s)⁻¹ - (hA.isHermitian.eigenvalues i + s)⁻¹)) (Set.uIcc 0 R) := by
        intro s hs; rw [Set.uIcc_of_le hR] at hs; exact resolvent_quad_eq_sum hA x hs.1
      rw [intervalIntegral.integral_congr heq_on,
        integral_finset_sum_real Finset.univ _ 0 R fun i _ ↦ hint_term R hR i]
      refine Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    refine (Filter.tendsto_congr' hcongr).mp ?_
    exact tendsto_finset_sum_real Finset.univ _ _ fun i _ ↦
      (tendsto_integral_resolvent (hA.eigenvalues_pos i)).const_mul _
  · have hsum_int := intervalIntegrable_finset_sum_real Finset.univ _ 0 R fun i _ ↦ hint_term R hR i
    refine hsum_int.congr_ae ?_
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
      have hs' := Set.uIoc_subset_uIcc hs
      rw [Set.uIcc_of_le hR] at hs'
      exact (resolvent_quad_eq_sum hA x hs'.1).symm

/-- **Operator monotonicity of matrix logarithm**: `0 ≺ A ≤ B ⇒ cfc Real.log A ≤ cfc Real.log B`. -/
theorem cfc_log_mono {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    cfc Real.log A ≤ cfc Real.log B := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_cfc_real Real.log).sub (isHermitian_cfc_real Real.log), fun x ↦ ?_⟩
  have hre_le : (star x ⬝ᵥ (cfc Real.log A) *ᵥ x).re ≤ (star x ⬝ᵥ (cfc Real.log B) *ᵥ x).re := by
    let fA : ℝ → ℝ := fun s ↦
      (star x ⬝ᵥ ((1 + s)⁻¹ • (1 : Matrix ι ι ℂ) -
        (A + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) *ᵥ x).re
    let fB : ℝ → ℝ := fun s ↦
      (star x ⬝ᵥ ((1 + s)⁻¹ • (1 : Matrix ι ι ℂ) -
        (B + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) *ᵥ x).re
    have hf_le : ∀ s : ℝ, 0 ≤ s → fA s ≤ fB s := by
      intro s hs
      have hAs : (A + (s : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
        hA.add_posSemidef (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hs))
      have hBs : (B + (s : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
        hB.add_posSemidef (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hs))
      have hABs : A + (s : ℂ) • (1 : Matrix ι ι ℂ) ≤ B + (s : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [Matrix.le_iff] at hAB ⊢
        simpa [add_sub_add_right_eq_sub] using hAB
      have hinv := inv_le_inv_of_posDef hAs hBs hABs
      have hpsd := Matrix.le_iff.mp hinv
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
      have hre := (Complex.nonneg_iff.mp hq).1
      simp only [fA, fB, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre ⊢
      linarith
    obtain ⟨hIA, hintA⟩ := resolvent_quad_tendsto_and_integrable hA x
    obtain ⟨hIB, hintB⟩ := resolvent_quad_tendsto_and_integrable hB x
    refine le_of_tendsto_of_tendsto hIA hIB ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact intervalIntegral.integral_mono_on hR (hintA R hR) (hintB R hR) fun s hs ↦ hf_le s hs.1
  have him : 0 = (star x ⬝ᵥ (cfc Real.log B - cfc Real.log A) *ᵥ x).im := by
    have hH : (cfc Real.log B - cfc Real.log A).IsHermitian :=
      (isHermitian_cfc_real Real.log).sub (isHermitian_cfc_real Real.log)
    have hconj : star (star x ⬝ᵥ (cfc Real.log B - cfc Real.log A) *ᵥ x) =
        star x ⬝ᵥ (cfc Real.log B - cfc Real.log A) *ᵥ x := by
      calc star (star x ⬝ᵥ (cfc Real.log B - cfc Real.log A) *ᵥ x)
          = star ((cfc Real.log B - cfc Real.log A) *ᵥ x) ⬝ᵥ x :=
            (star_dotProduct ((cfc Real.log B - cfc Real.log A) *ᵥ x) x).symm
        _ = (star x ᵥ* (cfc Real.log B - cfc Real.log A)ᴴ) ⬝ᵥ x := by
            rw [Matrix.star_mulVec]
        _ = (star x ᵥ* (cfc Real.log B - cfc Real.log A)) ⬝ᵥ x := by
            rw [hH.eq]
        _ = star x ⬝ᵥ (cfc Real.log B - cfc Real.log A) *ᵥ x :=
            (Matrix.dotProduct_mulVec (star x) _ x).symm
    have him2 := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him2
    linarith
  rw [Complex.nonneg_iff]
  refine ⟨?_, him⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  linarith

private lemma isSymmetric_toEuclideanLin_of_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (Matrix.toEuclideanLin A).IsSymmetric := by
  intro x y
  have hadj := Matrix.adjoint_toEuclideanCLM (𝕜 := ℂ) A
  have h1 := ContinuousLinearMap.adjoint_inner_right (Matrix.toEuclideanCLM (𝕜 := ℂ) A) x y
  rw [hadj, hA.eq] at h1
  simpa only [Matrix.toEuclideanCLM_apply] using h1.symm

/-- Monotonicity of `Re(tr exp ·)` on Hermitian matrices via Courant–Fischer. -/
theorem trace_re_exp_mono {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    (exp A).trace.re ≤ (exp B).trace.re := by
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  have hsymA : (Matrix.toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_of_isHermitian hA
  have hsymB : (Matrix.toEuclideanLin B).IsSymmetric := isSymmetric_toEuclideanLin_of_isHermitian hB
  have hinner : ∀ x : EuclideanSpace ℂ ι,
      RCLike.re (inner ℂ (Matrix.toEuclideanLin A x) x) ≤
        RCLike.re (inner ℂ (Matrix.toEuclideanLin B x) x) := by
    intro x
    have hpsd := Matrix.le_iff.mp hAB
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x.ofLp
    have hre := (Complex.nonneg_iff.mp hq).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
    have hquad_eq : ∀ M : Matrix ι ι ℂ,
        RCLike.re (inner ℂ (Matrix.toEuclideanLin M x) x) = (star x.ofLp ⬝ᵥ M *ᵥ x.ofLp).re := by
      intro M
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hlin : (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := by
        ext i; rw [← Matrix.toEuclideanCLM_apply]
        have h := Matrix.toEuclideanCLM_apply_apply (𝕜 := ℂ) M x i
        simp [Matrix.mulVec, dotProduct] at h ⊢
      rw [hlin]
      have hconj : star (x.ofLp ⬝ᵥ star (M *ᵥ x.ofLp)) = star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
        rw [dotProduct_comm, ← star_dotProduct]
      have hre2 := congrArg Complex.re hconj
      simp only [Complex.star_def, Complex.conj_re] at hre2
      exact hre2
    rw [hquad_eq A, hquad_eq B]
    linarith
  have heig : ∀ i : Fin (Fintype.card ι), hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := fun i ↦
    LinearMap.IsSymmetric.eigenvalue_mono hsymA hsymB hdim hinner i
  have htr : ∀ {M : Matrix ι ι ℂ} (hM : M.IsHermitian),
      (exp M).trace.re = ∑ i : Fin (Fintype.card ι), Real.exp (hM.eigenvalues₀ i) := by
    intro M hM
    rw [exp_eq_cfc_exp hM, cfc_eq_mul hM Real.exp]
    have hunit : (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hM.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
    rw [Matrix.trace_mul_cycle, hunit, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.re_sum,
      Complex.ofReal_re]
    simpa [Matrix.IsHermitian.eigenvalues] using
      Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
        (fun i ↦ Real.exp (hM.eigenvalues₀ i))
  rw [htr hA, htr hB]
  exact Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (heig i)

theorem cfc_le_cfc_of_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {f g : ℝ → ℝ} (hfg : ∀ i, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i)) :
    cfc f A ≤ cfc g A := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_cfc_real g).sub (isHermitian_cfc_real f), fun x ↦ ?_⟩
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  rw [cfc_eq_mul hA g, cfc_eq_mul hA f]
  have hmat : U * Matrix.diagonal (fun i ↦ (g (hA.eigenvalues i) : ℂ)) * Uᴴ -
      U * Matrix.diagonal (fun i ↦ (f (hA.eigenvalues i) : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i ↦ ((g (hA.eigenvalues i) - f (hA.eigenvalues i) : ℝ) : ℂ)) *
        Uᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2; ext i; simp [Complex.ofReal_sub]
  rw [hmat, quad_conj_diag]
  refine Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr (hfg i))) (star_mul_self_nonneg _)

end OperatorMonotonicity

end Papers.arxiv_2302_09652
