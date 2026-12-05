module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanbo Feng, Yuanjie Wang, Jie Li, Fan
   Yang, Jiong Lou, Tiebin Mi, Robert. C. Qiu, Zhenyu Liao, "Robust and Communication-Efficient
   Federated Domain Adaptation via Random Features", arXiv:2311.04686,
   https://arxiv.org/abs/2311.04686. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04686.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.DiscreteSubset

/-!
# Shared Analytic and Probabilistic Helpers for Counterexamples (`arXiv:2311.04686`)

This module collects the reusable analytic, combinatorial, and Gaussian measure-theoretic helpers
used by the refutations of literal Corollary 1 (`CounterexampleCoro1.lean`) and literal Theorem 1
(`CounterexampleTheo1.lean`):

* `gaussianKernelMatrix_posDef_of_exists_sep`: strict positive definiteness of
  `gaussianKernelMatrix σ X` whenever some direction separates the columns of `X`.
* Recursive Thue–Morse signs (`tmSign`, `tmCosSum`, `tmSinSum`) and exact trigonometric product
  identities (`tm_trig_prod`).
* Elementary exponential Taylor bounds, Gaussian tail bounds (`gaussianReal_tail_le`), and an
  i.i.d. Chebyshev bound under the RFF product measure (`rffMeasure_avg_chebyshev`).
* `pi_gaussianReal_zero_set_eq_zero_of_separately_analytic`: nullity of the zero set of a
  nontrivial separately real-analytic function under a finite product of standard Gaussians.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2311_04686

/-! ### 1. Strict Positive Definiteness of Separated Gaussian Kernel Matrices -/

section GaussianPosDef

private lemma iteratedDeriv_zero_fun_apply (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := funext ih
    rw [hfun, deriv_const']

private lemma iteratedDeriv_two_mul_sum_cos {n : ℕ} (v lam : Fin n → ℝ) (m : ℕ) :
    iteratedDeriv (2 * m) (fun t : ℝ ↦ ∑ j : Fin n, v j * Real.cos (lam j * t)) =
      fun t : ℝ ↦ (-1 : ℝ) ^ m * ∑ j : Fin n, v j * (lam j) ^ (2 * m) * Real.cos (lam j * t) := by
  induction m with
  | zero =>
    ext t
    simp [iteratedDeriv_zero]
  | succ m ih =>
    have hstep1 :
        deriv (fun t : ℝ ↦ (-1 : ℝ) ^ m *
          ∑ j : Fin n, v j * (lam j) ^ (2 * m) * Real.cos (lam j * t)) =
        fun t : ℝ ↦ (-1 : ℝ) ^ m *
          ∑ j : Fin n, -(v j * (lam j) ^ (2 * m + 1) * Real.sin (lam j * t)) := by
      ext t
      have hterm : ∀ j : Fin n,
          HasDerivAt (fun s : ℝ ↦ v j * (lam j) ^ (2 * m) * Real.cos (lam j * s))
            (-(v j * (lam j) ^ (2 * m + 1) * Real.sin (lam j * t))) t := fun j ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ lam j * s) (lam j) t := by
          simpa using (hasDerivAt_id t).const_mul (lam j)
        have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (lam j * s))
            (-Real.sin (lam j * t) * lam j) t := hlin.cos
        convert hcos.const_mul (v j * (lam j) ^ (2 * m)) using 1
        ring
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
      exact (hsum.const_mul ((-1 : ℝ) ^ m)).deriv
    have hstep2 :
        deriv (fun t : ℝ ↦ (-1 : ℝ) ^ m *
          ∑ j : Fin n, -(v j * (lam j) ^ (2 * m + 1) * Real.sin (lam j * t))) =
        fun t : ℝ ↦ (-1 : ℝ) ^ (m + 1) *
          ∑ j : Fin n, v j * (lam j) ^ (2 * (m + 1)) * Real.cos (lam j * t) := by
      ext t
      have hterm : ∀ j : Fin n,
          HasDerivAt (fun s : ℝ ↦ -(v j * (lam j) ^ (2 * m + 1) * Real.sin (lam j * s)))
            (-(v j * (lam j) ^ (2 * (m + 1)) * Real.cos (lam j * t))) t := fun j ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ lam j * s) (lam j) t := by
          simpa using (hasDerivAt_id t).const_mul (lam j)
        have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (lam j * s))
            (Real.cos (lam j * t) * lam j) t := hlin.sin
        convert (hsin.const_mul (v j * (lam j) ^ (2 * m + 1))).neg using 1
        ring
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
      have hd := (hsum.const_mul ((-1 : ℝ) ^ m)).deriv
      rw [hd, Finset.sum_neg_distrib, mul_neg, pow_succ]
      ring
    conv_lhs => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, hstep1, hstep2]

private lemma eq_zero_of_sum_cos_sin_eq_zero {n : ℕ} (u lam : Fin n → ℝ)
    (hlam : Function.Injective lam)
    (hcos : ∀ t : ℝ, ∑ j : Fin n, u j * Real.cos (lam j * t) = 0)
    (hsin : ∀ t : ℝ, ∑ j : Fin n, u j * Real.sin (lam j * t) = 0) : u = 0 := by
  have heven : ∀ m : ℕ, ∑ j : Fin n, u j * (lam j) ^ (2 * m) = 0 := fun m ↦ by
    have hfun : (fun t : ℝ ↦ ∑ j : Fin n, u j * Real.cos (lam j * t)) = fun _ ↦ 0 := funext hcos
    have h0 := congrFun (iteratedDeriv_two_mul_sum_cos u lam m) 0
    rw [hfun, iteratedDeriv_zero_fun_apply] at h0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    have hsign : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    exact (mul_eq_zero.mp h0.symm).resolve_left hsign
  have hderiv_sin : ∀ t : ℝ, ∑ j : Fin n, (u j * lam j) * Real.cos (lam j * t) = 0 := fun t ↦ by
    have hfun : (fun s : ℝ ↦ ∑ j : Fin n, u j * Real.sin (lam j * s)) = fun _ ↦ 0 := funext hsin
    have hterm : ∀ j : Fin n,
        HasDerivAt (fun s : ℝ ↦ u j * Real.sin (lam j * s))
          ((u j * lam j) * Real.cos (lam j * t)) t := fun j ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ lam j * s) (lam j) t := by
        simpa using (hasDerivAt_id t).const_mul (lam j)
      convert (hlin.sin.const_mul (u j)) using 1
      ring
    have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).deriv
    rw [hfun, deriv_const'] at hd
    exact hd.symm
  have hodd : ∀ m : ℕ, ∑ j : Fin n, u j * (lam j) ^ (2 * m + 1) = 0 := fun m ↦ by
    have hfun : (fun t : ℝ ↦ ∑ j : Fin n, (u j * lam j) * Real.cos (lam j * t)) = fun _ ↦ 0 :=
      funext hderiv_sin
    have h0 := congrFun (iteratedDeriv_two_mul_sum_cos (fun j ↦ u j * lam j) lam m) 0
    rw [hfun, iteratedDeriv_zero_fun_apply] at h0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    have hsign : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have h1 := (mul_eq_zero.mp h0.symm).resolve_left hsign
    convert h1 using 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hall : ∀ r : ℕ, ∑ j : Fin n, u j * (lam j) ^ r = 0 := fun r ↦ by
    rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega]; exact heven m
    · rw [hm]; exact hodd m
  have hvm : (Matrix.vandermonde lam)ᵀ *ᵥ u = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    convert hall (r : ℕ) using 1
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdet : ((Matrix.vandermonde lam)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  have hmul := congrArg (fun w ↦ (Matrix.vandermonde lam)ᵀ⁻¹ *ᵥ w) hvm
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using hmul

/-- If a direction `v ∈ ℝ^p` strictly separates all columns of `X ∈ ℝ^{p × n}` and `σ ≠ 0`,
then the Gaussian kernel matrix `gaussianKernelMatrix σ X` is strictly positive definite. -/
theorem gaussianKernelMatrix_posDef_of_exists_sep {p n : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (X : Matrix (Fin p) (Fin n) ℝ)
    (hsep : ∃ v : Fin p → ℝ, Function.Injective (fun j : Fin n ↦ ∑ d : Fin p, v d * X d j)) :
    (gaussianKernelMatrix σ X).PosDef := by
  obtain ⟨v, hv⟩ := hsep
  have hpsd := gaussianKernelMatrix_posSemidef_of_ne_zero hσ X
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨gaussianKernelMatrix_isHermitian σ X, fun u hu ↦ ?_⟩
  have hnn : 0 ≤ star u ⬝ᵥ (gaussianKernelMatrix σ X *ᵥ u) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 u
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact hlt
  · exfalso
    have _ : IsProbabilityMeasure (rffRowMeasure p σ) := isProbabilityMeasure_rffRowMeasure p σ
    let g : (Fin p → ℝ) → ℝ := fun ω ↦
      (∑ j : Fin n, u j * Real.cos (∑ d : Fin p, ω d * X d j)) ^ 2 +
        (∑ j : Fin n, u j * Real.sin (∑ d : Fin p, ω d * X d j)) ^ 2
    have hg_eq : ∀ ω : Fin p → ℝ, star u ⬝ᵥ (rffAtomMatrix ω X *ᵥ u) = g ω := fun ω ↦ by
      simp only [star_trivial, g]
      rw [rffAtomMatrix_eq_vecMulVec_add, Matrix.add_mulVec, dotProduct_add,
        Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
        op_smul_eq_mul, op_smul_eq_mul, dotProduct_comm u, dotProduct_comm u, ← sq, ← sq]
      congr 2 <;> refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hg_cont : Continuous g := by dsimp only [g]; fun_prop
    have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hg_int : Integrable g (rffRowMeasure p σ) := by
      refine Integrable.of_bound hg_cont.aestronglyMeasurable
        (2 * (∑ j : Fin n, |u j|) ^ 2) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn ω)]
      have h1 : |∑ j : Fin n, u j * Real.cos (∑ d : Fin p, ω d * X d j)| ≤ ∑ j : Fin n, |u j| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have h2 : |∑ j : Fin n, u j * Real.sin (∑ d : Fin p, ω d * X d j)| ≤ ∑ j : Fin n, |u j| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have hs1 : (∑ j : Fin n, u j * Real.cos (∑ d : Fin p, ω d * X d j)) ^ 2 ≤
          (∑ j : Fin n, |u j|) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (∑ j : Fin n,
          u j * Real.cos (∑ d : Fin p, ω d * X d j))]) h1
      have hs2 : (∑ j : Fin n, u j * Real.sin (∑ d : Fin p, ω d * X d j)) ^ 2 ≤
          (∑ j : Fin n, |u j|) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (∑ j : Fin n,
          u j * Real.sin (∑ d : Fin p, ω d * X d j))]) h2
      dsimp only [g]
      linarith
    have hint_zero : ∫ ω, g ω ∂(rffRowMeasure p σ) = 0 := by
      have hquad : star u ⬝ᵥ (gaussianKernelMatrix σ X *ᵥ u) =
          ∫ ω : Fin p → ℝ, g ω ∂(rffRowMeasure p σ) := by
        have hgsym : (fun ω : Fin p → ℝ ↦ g ω) =
            fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, u i * (rffAtomMatrix ω X i j * u j) := by
          ext ω
          rw [← hg_eq ω]
          simp [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        rw [hgsym]
        have hent : ∀ i j : Fin n,
            Integrable (fun ω : Fin p → ℝ ↦ u i * (rffAtomMatrix ω X i j * u j))
              (rffRowMeasure p σ) := fun i j ↦ by
          simp_rw [rffAtomMatrix_apply]
          refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
            (|u i| * |u j|) ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hc := Real.abs_cos_le_one (∑ d : Fin p, ω d * (X d i - X d j))
          calc
            |u i| * (|Real.cos (∑ d : Fin p, ω d * (X d i - X d j))| * |u j|)
              ≤ |u i| * (1 * |u j|) := by gcongr
            _ = |u i| * |u j| := by ring
        rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
          MeasureTheory.integrable_finsetSum _ fun j _ ↦ hent i j]
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hent i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_mul_const]
        congr 2
        simpa [gaussianKernelMatrix_apply, rffAtomMatrix_apply] using
          (integral_cos_rffRowMeasure hσ (fun d ↦ X d i - X d j)).symm
      linarith
    have hae : g =ᵐ[rffRowMeasure p σ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hint_zero
    have hg_all : ∀ ω : Fin p → ℝ, g ω = 0 := fun ω₀ ↦ by
      by_contra hne
      have hpos : 0 < g ω₀ := lt_of_le_of_ne (hg_nn ω₀) (Ne.symm hne)
      have hopen : IsOpen {ω : Fin p → ℝ | g ω₀ / 2 < g ω} :=
        isOpen_lt continuous_const hg_cont
      have hmem0 : ω₀ ∈ {ω : Fin p → ℝ | g ω₀ / 2 < g ω} := by
        simp only [Set.mem_ofPred_eq]; linarith
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen ω₀ hmem0
      let B : Set (Fin p → ℝ) := Set.univ.pi fun d ↦ Set.Ioo (ω₀ d - r) (ω₀ d + r)
      have hB_sub : B ⊆ {ω | g ω ≠ 0} := fun ω hω ↦ by
        have hdist : dist ω ω₀ < r := by
          rw [dist_pi_lt_iff hr]
          intro d
          have hd := hω d (Set.mem_univ d)
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
        have hgt : g ω₀ / 2 < g ω := hball hdist
        exact ne_of_gt (by linarith)
      have hv_ne : (((σ ^ 2)⁻¹).toNNReal : NNReal) ≠ 0 := by
        intro h0
        have h0' : (((σ ^ 2)⁻¹).toNNReal : ℝ) = 0 := by exact_mod_cast h0
        rw [Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg σ))] at h0'
        exact inv_ne_zero (pow_ne_zero 2 hσ) h0'
      have hB_pos : rffRowMeasure p σ B ≠ 0 := by
        rw [rffRowMeasure_eq_pi, Measure.pi_pi]
        refine Finset.prod_ne_zero_iff.mpr fun d _ h0 ↦ ?_
        have hvol0 : volume (Set.Ioo (ω₀ d - r) (ω₀ d + r)) = 0 :=
          ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv_ne h0
        rw [Real.volume_Ioo] at hvol0
        have h2r : (0 : ℝ) < (ω₀ d + r) - (ω₀ d - r) := by linarith
        exact (ENNReal.ofReal_pos.mpr h2r).ne' hvol0
      have hnull : rffRowMeasure p σ {ω | g ω ≠ 0} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae
      exact hB_pos (measure_mono_null hB_sub hnull)
    have hcos_all : ∀ t : ℝ, ∑ j : Fin n, u j * Real.cos ((∑ d : Fin p, v d * X d j) * t) = 0 :=
      fun t ↦ by
        have h0 := hg_all (t • v)
        dsimp only [g] at h0
        have hc0 : ∑ j : Fin n, u j * Real.cos (∑ d : Fin p, (t • v) d * X d j) = 0 := by
          nlinarith [sq_nonneg (∑ j : Fin n, u j * Real.cos (∑ d : Fin p, (t • v) d * X d j)),
            sq_nonneg (∑ j : Fin n, u j * Real.sin (∑ d : Fin p, (t • v) d * X d j))]
        convert hc0 using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ by simp [Pi.smul_apply]; ring
    have hsin_all : ∀ t : ℝ, ∑ j : Fin n, u j * Real.sin ((∑ d : Fin p, v d * X d j) * t) = 0 :=
      fun t ↦ by
        have h0 := hg_all (t • v)
        dsimp only [g] at h0
        have hs0 : ∑ j : Fin n, u j * Real.sin (∑ d : Fin p, (t • v) d * X d j) = 0 := by
          nlinarith [sq_nonneg (∑ j : Fin n, u j * Real.cos (∑ d : Fin p, (t • v) d * X d j)),
            sq_nonneg (∑ j : Fin n, u j * Real.sin (∑ d : Fin p, (t • v) d * X d j))]
        convert hs0 using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ by simp [Pi.smul_apply]; ring
    exact hu (eq_zero_of_sum_cos_sin_eq_zero u _ hv hcos_all hsin_all)

end GaussianPosDef

/-! ### 2. Thue–Morse Sign Sequence and Exact Trigonometric Product Identity -/

section ThueMorse

/-- Recursive Thue–Morse sign pattern on `Fin (2 ^ k)`. -/
def tmSign : (k : ℕ) → Fin (2 ^ k) → Bool
  | 0, _ => true
  | k + 1, j =>
    if h : (j : ℕ) < 2 ^ k then tmSign k ⟨j, h⟩
    else !(tmSign k ⟨(j : ℕ) - 2 ^ k, by omega⟩)

/-- Real `±1` sign associated with a Boolean label. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- `signVal true = 1`. -/
@[simp] theorem signVal_true : signVal true = 1 := by rfl

/-- `signVal false = -1`. -/
@[simp] theorem signVal_false : signVal false = -1 := by rfl

/-- Negating a Boolean negates `signVal`. -/
theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp [signVal]

/-- Half of the indices of `tmSign (k + 1)` are `true`. -/
theorem card_tmSign_true (k : ℕ) :
    (Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ tmSign (k + 1) j = true).card = 2 ^ k := by
  let S_T := Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ tmSign (k + 1) j = true
  let S_F := Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ tmSign (k + 1) j = false
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hbij : S_T.card = S_F.card := by
    refine Finset.card_bij
      (fun j _ ↦ if h : (j : ℕ) < 2 ^ k then ⟨(j : ℕ) + 2 ^ k, by omega⟩
        else ⟨(j : ℕ) - 2 ^ k, by omega⟩)
      ?_ ?_ ?_
    · intro j hj
      simp only [S_T, S_F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases h : (j : ℕ) < 2 ^ k
      · have hnot : ¬((j : ℕ) + 2 ^ k < 2 ^ k) := by omega
        simp only [tmSign, h, ↓reduceDIte] at hj
        simp only [h, ↓reduceDIte, tmSign, hnot, Nat.add_sub_cancel, hj, Bool.not_true]
      · have hlt : (j : ℕ) - 2 ^ k < 2 ^ k := by omega
        simp only [tmSign, h, ↓reduceDIte, Bool.not_eq_true'] at hj
        simp only [h, ↓reduceDIte, tmSign, hlt, hj]
    · intro j₁ _ j₂ _ heq
      by_cases h1 : (j₁ : ℕ) < 2 ^ k <;> by_cases h2 : (j₂ : ℕ) < 2 ^ k
      · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq; exact Fin.ext (by omega)
      · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq; omega
      · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq; omega
      · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq; exact Fin.ext (by omega)
    · intro j hj
      simp only [S_F, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨if h : (j : ℕ) < 2 ^ k then ⟨(j : ℕ) + 2 ^ k, by omega⟩
        else ⟨(j : ℕ) - 2 ^ k, by omega⟩, ?_, ?_⟩
      · simp only [S_T, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : (j : ℕ) < 2 ^ k
        · have hnot : ¬((j : ℕ) + 2 ^ k < 2 ^ k) := by omega
          simp only [tmSign, h, ↓reduceDIte] at hj
          simp only [h, ↓reduceDIte, tmSign, hnot, Nat.add_sub_cancel, hj, Bool.not_false]
        · have hlt : (j : ℕ) - 2 ^ k < 2 ^ k := by omega
          simp only [tmSign, h, ↓reduceDIte, Bool.not_eq_false'] at hj
          simp only [h, ↓reduceDIte, tmSign, hlt, hj]
      · by_cases h : (j : ℕ) < 2 ^ k
        · have hnot : ¬((j : ℕ) + 2 ^ k < 2 ^ k) := by omega
          simp only [h, hnot, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
        · have hlt : (j : ℕ) - 2 ^ k < 2 ^ k := by omega
          simp only [h, hlt, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
  have hsum : S_T.card + S_F.card = 2 ^ (k + 1) := by
    have hunion : S_T ∪ S_F = Finset.univ := by
      ext j
      simp only [S_T, S_F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases tmSign (k + 1) j <;> simp
    have hdisj : Disjoint S_T S_F := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [S_T, S_F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change S_T.card = 2 ^ k
  omega

/-- Centered Thue–Morse cosine sum of order `k`. -/
def tmCosSum (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ k), signVal (tmSign k j) * Real.cos ((2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * t)

/-- Centered Thue–Morse sine sum of order `k`. -/
def tmSinSum (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ k), signVal (tmSign k j) * Real.sin ((2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * t)

/-- Expansion of `tmCosSum` as a finite cosine sum. -/
theorem tmCosSum_eq_sum (k : ℕ) (t : ℝ) :
    tmCosSum k t =
      ∑ j : Fin (2 ^ k), signVal (tmSign k j) * Real.cos ((2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * t) := by
  rfl

/-- Expansion of `tmSinSum` as a finite sine sum. -/
theorem tmSinSum_eq_sum (k : ℕ) (t : ℝ) :
    tmSinSum k t =
      ∑ j : Fin (2 ^ k), signVal (tmSign k j) * Real.sin ((2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * t) := by
  rfl

/-- `tmSinSum k` is continuous. -/
@[fun_prop] theorem continuous_tmSinSum (k : ℕ) : Continuous (tmSinSum k) := by
  unfold tmSinSum; fun_prop

private lemma sum_fin_two_pow_succ (k : ℕ) (f : Fin (2 ^ (k + 1)) → ℝ) :
    ∑ j : Fin (2 ^ (k + 1)), f j =
      ∑ i : Fin (2 ^ k), (f ⟨i, by omega⟩ + f ⟨(i : ℕ) + 2 ^ k, by omega⟩) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [Finset.sum_add_distrib]
  let S1 := Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ (j : ℕ) < 2 ^ k
  let S2 := Finset.univ.filter fun j : Fin (2 ^ (k + 1)) ↦ ¬((j : ℕ) < 2 ^ k)
  have hsplit : ∑ j : Fin (2 ^ (k + 1)), f j = (∑ j ∈ S1, f j) + ∑ j ∈ S2, f j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ (k + 1)) ↦ (j : ℕ) < 2 ^ k)
      f).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa [Fin.ext_iff] using heq)
    · intro i _; exact ⟨⟨(i : ℕ), by omega⟩, by simp [S1], Fin.ext rfl⟩
    · intro j _; rfl
  · refine Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ) - 2 ^ k, by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      simp only [Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨(i : ℕ) + 2 ^ k, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j hj
      have h1 := (Finset.mem_filter.mp hj).2
      congr 1; exact Fin.ext (by dsimp only; omega)

private lemma tmCosSum_succ (k : ℕ) (t : ℝ) :
    tmCosSum (k + 1) t = (2 * Real.sin ((2 ^ k : ℝ) * t)) * tmSinSum k t := by
  unfold tmCosSum tmSinSum
  rw [sum_fin_two_pow_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : (i : ℕ) < 2 ^ k := i.isLt
  have hge : ¬((i : ℕ) + 2 ^ k < 2 ^ k) := by omega
  simp only [tmSign, hlt, hge, ↓reduceDIte, Nat.add_sub_cancel, signVal_not, neg_mul]
  have ha1 : (2 * ((i : ℕ) : ℝ) + 1 - (2 ^ (k + 1) : ℝ)) * t =
      (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) * t - (2 ^ k : ℝ) * t := by ring
  have ha2 : (2 * (((i : ℕ) + 2 ^ k : ℕ) : ℝ) + 1 - (2 ^ (k + 1) : ℝ)) * t =
      (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) * t + (2 ^ k : ℝ) * t := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [ha1, ha2, Real.cos_sub, Real.cos_add]
  ring

private lemma tmSinSum_succ (k : ℕ) (t : ℝ) :
    tmSinSum (k + 1) t = -(2 * Real.sin ((2 ^ k : ℝ) * t)) * tmCosSum k t := by
  unfold tmCosSum tmSinSum
  rw [sum_fin_two_pow_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : (i : ℕ) < 2 ^ k := i.isLt
  have hge : ¬((i : ℕ) + 2 ^ k < 2 ^ k) := by omega
  simp only [tmSign, hlt, hge, ↓reduceDIte, Nat.add_sub_cancel, signVal_not, neg_mul]
  have ha1 : (2 * ((i : ℕ) : ℝ) + 1 - (2 ^ (k + 1) : ℝ)) * t =
      (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) * t - (2 ^ k : ℝ) * t := by ring
  have ha2 : (2 * (((i : ℕ) + 2 ^ k : ℕ) : ℝ) + 1 - (2 ^ (k + 1) : ℝ)) * t =
      (2 * (i : ℝ) + 1 - (2 ^ k : ℝ)) * t + (2 ^ k : ℝ) * t := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [ha1, ha2, Real.sin_sub, Real.sin_add]
  ring

/-- Exact product formula for centered Thue–Morse cosine and sine sums. -/
theorem tm_trig_prod (k : ℕ) (t : ℝ) :
    (Even k → tmSinSum k t = 0 ∧
      |tmCosSum k t| = (2 : ℝ) ^ k * ∏ r : Fin k, |Real.sin ((2 : ℝ) ^ (r : ℕ) * t)|) ∧
    (Odd k → tmCosSum k t = 0 ∧
      |tmSinSum k t| = (2 : ℝ) ^ k * ∏ r : Fin k, |Real.sin ((2 : ℝ) ^ (r : ℕ) * t)|) := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun h ↦ absurd h (by simp)⟩
    · simp [tmSinSum]
    · simp [tmCosSum, tmSign, signVal]
  | succ k ih =>
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hodd_k : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      obtain ⟨hcos0, hsin_abs⟩ := ih.2 hodd_k
      refine ⟨by rw [tmSinSum_succ, hcos0, mul_zero], ?_⟩
      rw [tmCosSum_succ, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hsin_abs,
        Fin.prod_univ_castSucc, pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
    · have hev_k : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      obtain ⟨hsin0, hcos_abs⟩ := ih.1 hev_k
      refine ⟨by rw [tmCosSum_succ, hsin0, mul_zero], ?_⟩
      rw [tmSinSum_succ, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        hcos_abs, Fin.prod_univ_castSucc, pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

/-- Centered sine sum over `2^k` symmetric lattice points vanishes identically. -/
theorem sum_sin_centered_eq_zero (k : ℕ) (t : ℝ) :
    ∑ j : Fin (2 ^ k), Real.sin ((2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * t) = 0 := by
  have hrev :
      ∑ j : Fin (2 ^ k), Real.sin ((2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * t) =
      ∑ j : Fin (2 ^ k), -Real.sin ((2 * (j : ℝ) + 1 - (2 ^ k : ℝ)) * t) := by
    refine Finset.sum_bij (fun j _ ↦ ⟨2 ^ k - 1 - (j : ℕ), by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ _ j₂ _ heq
      simp only [Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨2 ^ k - 1 - (j : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro j _
      rw [← Real.sin_neg]
      congr 1
      have hcast : ((2 ^ k - 1 - (j : ℕ) : ℕ) : ℝ) = (2 ^ k : ℝ) - 1 - (j : ℝ) := by
        have hle1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hle2 : (j : ℕ) ≤ 2 ^ k - 1 := by omega
        rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
        push_cast; rfl
      dsimp only
      rw [hcast]
      ring
  rw [Finset.sum_neg_distrib] at hrev
  linarith

end ThueMorse

/-! ### 3. Elementary Analytic, Gaussian Tail, and Moment Bounds -/

section AnalyticAndGaussian

/-- Lower bound `1 - x ≤ exp(-x)`. -/
private lemma exp_neg_ge_one_sub (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

/-- Quadratic upper bound `exp(-x) ≤ 1 - x + x^2 / 2` for `x ≥ 0`. -/
theorem exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp only [g]; fun_prop)
      (by dsimp only [g]; fun_prop) fun t ht ↦ ?_
    have hd : HasDerivAt g (-1 + t + Real.exp (-t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := ha.fun_add hb
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert h1.fun_sub h2 using 1; ring
    rw [hd.deriv]
    linarith [exp_neg_ge_one_sub t]
  have h0 : g 0 ≤ g x := hmono Set.self_mem_Ici hx hx
  dsimp only [g] at h0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Cubic lower bound `1 - x + x^2 / 2 - x^3 / 6 ≤ exp(-x)` for `x ≥ 0`. -/
theorem exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp only [g]; fun_prop)
      (by dsimp only [g]; fun_prop) fun t ht ↦ ?_
    have hd : HasDerivAt g (1 - t + t ^ 2 / 2 - Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
          (-1 + t - t ^ 2 / 2) t := (ha.fun_add hb).fun_sub hc
      convert h1.fun_sub h2 using 1; ring
    rw [hd.deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
    linarith [exp_neg_le_quad ht0]
  have h0 : g 0 ≤ g x := hmono Set.self_mem_Ici hx hx
  dsimp only [g] at h0
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h0
  linarith

/-- Elementary upper bound `(2k - 1)!! ≤ (2k)^k`. -/
theorem doubleFactorial_two_mul_sub_one_le (k : ℕ) :
    ((2 * k - 1).doubleFactorial : ℝ) ≤ (2 * (k : ℝ)) ^ k := by
  induction k with
  | zero => simp [Nat.doubleFactorial]
  | succ k ih =>
    cases k with
    | zero => norm_num [Nat.doubleFactorial]
    | succ m =>
      have hrec : (2 * (m + 1 + 1) - 1).doubleFactorial =
          (2 * m + 3) * (2 * (m + 1) - 1).doubleFactorial := by
        have h1 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by omega
        have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [h1, h2, Nat.doubleFactorial_add_two]
      rw [hrec, Nat.cast_mul]
      have hstep : (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ (2 * ((m + 1 + 1 : ℕ) : ℝ)) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) (m + 1)
      have hfac : ((2 * m + 3 : ℕ) : ℝ) ≤ 2 * ((m + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc
        ((2 * m + 3 : ℕ) : ℝ) * ((2 * (m + 1) - 1).doubleFactorial : ℝ)
            ≤ (2 * ((m + 1 + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ)) ^ (m + 1) :=
              mul_le_mul hfac ih (by positivity) (by positivity)
        _ ≤ (2 * ((m + 1 + 1 : ℕ) : ℝ)) * (2 * ((m + 1 + 1 : ℕ) : ℝ)) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (2 * ((m + 1 + 1 : ℕ) : ℝ)) ^ (m + 1 + 1) := by rw [← pow_succ']

/-- Standard Gaussian two-sided tail bound `P(|X| ≥ R) ≤ exp(-R^2 / 2)` for `R ≥ 1`. -/
theorem gaussianReal_tail_le {R : ℝ} (hR : 1 ≤ R) :
    gaussianReal 0 1 {x : ℝ | R ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-R ^ 2 / 2)) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have hset : {x : ℝ | R ≤ |x|} = Set.Iic (-R) ∪ Set.Ici R := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs, le_neg]
    tauto
  have hdisj : Disjoint (Set.Iic (-R)) (Set.Ici R) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]
  have hsym : gaussianReal 0 1 (Set.Iic (-R)) = gaussianReal 0 1 (Set.Ici R) := by
    have hneg : (gaussianReal 0 1 : Measure ℝ) = (gaussianReal 0 1).map (fun x ↦ -x) := by
      simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)).symm
    conv_lhs => rw [hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  rw [hset, measure_union hdisj measurableSet_Ici, hsym, ← two_mul,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_all : Integrable (gaussianPDFReal 0 1) volume :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have h1 : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hsq).congr (fun t ↦ by dsimp only [Function.comp]; ring)
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
    convert h1.exp.neg using 1; ring
  have hint_dom : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) (Set.Ioi R) volume :=
    integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun x _ ↦ hderiv x)
      (fun x hx ↦ by
        have hx0 : 0 ≤ x := by linarith [Set.mem_Ioi.mp hx]
        positivity) htend
  have hIoi : ∫ x in Set.Ioi R, x * Real.exp (-x ^ 2 / 2) = Real.exp (-R ^ 2 / 2) := by
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (Continuous.continuousWithinAt (by fun_prop)) (fun x _ ↦ hderiv x) hint_dom htend
    linarith
  rw [← hIoi, ← integral_const_mul]
  refine setIntegral_mono_on (hint_all.integrableOn.const_mul 2) hint_dom measurableSet_Ioi
    fun x hx ↦ ?_
  have hx1 : 1 ≤ x := le_trans hR (le_of_lt hx)
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have hinv : 2 * (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hpi
  have hexp_nn : 0 ≤ Real.exp (-x ^ 2 / 2) := (Real.exp_pos _).le
  calc
    2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (2 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-x ^ 2 / 2) := by ring
    _ ≤ 1 * Real.exp (-x ^ 2 / 2) := mul_le_mul_of_nonneg_right hinv hexp_nn
    _ ≤ x * Real.exp (-x ^ 2 / 2) := mul_le_mul_of_nonneg_right hx1 hexp_nn

/-- Average of `N` i.i.d. bounded continuous functions of the first coordinate under `rffMeasure`
obeys Chebyshev's inequality with numerator `E[g^2] / (N * c^2)`. -/
theorem rffMeasure_avg_chebyshev {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ)
    (hg_cont : Continuous g) (B : ℝ) (hg_bdd : ∀ x, |g x| ≤ B)
    {c : ℝ} (hc : 0 < c) :
    let μ := Measure.pi fun _ : Fin N ↦ rffRowMeasure 2 1
    let mg := ∫ x : ℝ, g x ∂(gaussianReal 0 1)
    μ.real {ω | c ≤ |(N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg|} ≤
      (∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1)) / ((N : ℝ) * c ^ 2) := by
  dsimp only
  let μRow := rffRowMeasure 2 1
  let μ := Measure.pi fun _ : Fin N ↦ μRow
  have _ : IsProbabilityMeasure μRow := isProbabilityMeasure_rffRowMeasure 2 1
  have _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let mg := ∫ x : ℝ, g x ∂(gaussianReal 0 1)
  have hrow_eq : μRow = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
    dsimp only [μRow]
    rw [rffRowMeasure_eq_pi]
    simp
  have hmp0 : ∀ r : Fin N,
      MeasurePreserving (fun ω : Fin N → Fin 2 → ℝ ↦ ω r 0) μ (gaussianReal 0 1) := fun r ↦ by
    have h1 : MeasurePreserving (fun ω : Fin N → Fin 2 → ℝ ↦ ω r) μ μRow :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μRow) r
    have h2 : MeasurePreserving (fun row : Fin 2 → ℝ ↦ row 0) μRow (gaussianReal 0 1) := by
      rw [hrow_eq]
      exact MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
    exact h2.comp h1
  let Z : Fin N → (Fin N → Fin 2 → ℝ) → ℝ := fun r ω ↦ g (ω r 0) - mg
  have hZ_cont : ∀ r, Continuous (Z r) := fun r ↦ by dsimp only [Z]; fun_prop
  have hZ_bdd : ∀ r ω, |Z r ω| ≤ B + |mg| := fun r ω ↦ by
    dsimp only [Z]
    exact le_trans (abs_sub _ _) (add_le_add (hg_bdd _) le_rfl)
  have hZ_mean : ∀ r, ∫ ω, Z r ω ∂μ = 0 := fun r ↦ by
    have h1 : ∫ ω, g (ω r 0) ∂μ = mg := by
      dsimp only [mg]
      rw [← (hmp0 r).map_eq, integral_map (hmp0 r).measurable.aemeasurable
        hg_cont.aestronglyMeasurable]
    have h2 : Integrable (fun ω : Fin N → Fin 2 → ℝ ↦ g (ω r 0)) μ :=
      Integrable.of_bound
        (by fun_prop : Continuous fun ω : Fin N → Fin 2 → ℝ ↦ g (ω r 0)).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
    simp only [Z, integral_sub h2 (integrable_const mg), integral_const, probReal_univ,
      one_smul, h1, sub_self]
  have hZ_indep : ProbabilityTheory.iIndepFun Z μ := by
    have h := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N ↦ μRow)
      (X := fun _ (row : Fin 2 → ℝ) ↦ g (row 0) - mg)
      (fun _ ↦ ((hg_cont.comp (continuous_apply 0)).sub continuous_const).measurable.aemeasurable)
    exact h
  have hprod_int : ∀ r r' : Fin N, Integrable (fun ω ↦ Z r ω * Z r' ω) μ := fun r r' ↦
    Integrable.of_bound ((hZ_cont r).mul (hZ_cont r')).aestronglyMeasurable ((B + |mg|) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hZ_bdd r ω) (hZ_bdd r' ω) (abs_nonneg _)
          (add_nonneg (le_trans (abs_nonneg _) (hg_bdd 0)) (abs_nonneg _)))
  have havg_sq :
      ∫ ω, ((N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg) ^ 2 ∂μ =
        (N : ℝ)⁻¹ * ∫ x : ℝ, (g x - mg) ^ 2 ∂(gaussianReal 0 1) := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hrew : ∀ ω, ((N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg) ^ 2 =
        (N : ℝ)⁻¹ ^ 2 * ∑ r : Fin N, ∑ r' : Fin N, Z r ω * Z r' ω := fun ω ↦ by
      have h1 : (N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg = (N : ℝ)⁻¹ * ∑ r : Fin N, Z r ω := by
        simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        field_simp [hN0]
      rw [h1, mul_pow, sq (∑ r : Fin N, Z r ω), Finset.sum_mul_sum]
    simp_rw [hrew, integral_const_mul]
    rw [MeasureTheory.integral_finsetSum _ fun r _ ↦
      MeasureTheory.integrable_finsetSum _ fun r' _ ↦ hprod_int r r']
    have hdiag : ∀ r : Fin N,
        ∑ r' : Fin N, ∫ ω, Z r ω * Z r' ω ∂μ = ∫ x : ℝ, (g x - mg) ^ 2 ∂(gaussianReal 0 1) :=
      fun r ↦ by
        rw [Finset.sum_eq_single r]
        · have hsq : (fun ω ↦ Z r ω * Z r ω) = fun ω ↦ (g (ω r 0) - mg) ^ 2 := by
            ext ω; dsimp only [Z]; ring
          rw [hsq]
          rw [← (hmp0 r).map_eq]
          exact (integral_map (hmp0 r).measurable.aemeasurable
            (f := fun x : ℝ ↦ (g x - mg) ^ 2)
            (by fun_prop : Continuous fun x : ℝ ↦ (g x - mg) ^ 2).aestronglyMeasurable).symm
        · intro r' _ hne
          have hind := hZ_indep.indepFun hne.symm
          have hmul := hind.integral_mul_eq_mul_integral
            (hZ_cont r).aestronglyMeasurable (hZ_cont r').aestronglyMeasurable
          simpa [Pi.mul_apply, hZ_mean r, hZ_mean r'] using hmul
        · intro h; exact absurd (Finset.mem_univ r) h
    have hsum_eq :
        ∑ r : Fin N, ∫ ω, (∑ r' : Fin N, Z r ω * Z r' ω) ∂μ =
          (N : ℝ) * ∫ x : ℝ, (g x - mg) ^ 2 ∂(gaussianReal 0 1) := by
      calc
        ∑ r : Fin N, ∫ ω, (∑ r' : Fin N, Z r ω * Z r' ω) ∂μ
            = ∑ r : Fin N, ∑ r' : Fin N, ∫ ω, Z r ω * Z r' ω ∂μ :=
              Finset.sum_congr rfl fun r _ ↦
                MeasureTheory.integral_finsetSum _ fun r' _ ↦ hprod_int r r'
        _ = ∑ _r : Fin N, ∫ x : ℝ, (g x - mg) ^ 2 ∂(gaussianReal 0 1) :=
              Finset.sum_congr rfl fun r _ ↦ hdiag r
        _ = (N : ℝ) * ∫ x : ℝ, (g x - mg) ^ 2 ∂(gaussianReal 0 1) := by simp
    rw [hsum_eq]
    field_simp [hN0]
  have hvar_le :
      ∫ x : ℝ, (g x - mg) ^ 2 ∂(gaussianReal 0 1) ≤ ∫ x : ℝ, (g x) ^ 2 ∂(gaussianReal 0 1) := by
    have hg_int : Integrable g (gaussianReal 0 1) :=
      Integrable.of_bound hg_cont.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
    have hgsq_int : Integrable (fun x ↦ (g x) ^ 2) (gaussianReal 0 1) :=
      Integrable.of_bound (hg_cont.pow 2).aestronglyMeasurable (B ^ 2)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (g x), hg_bdd x]) (hg_bdd x))
    have hexp : ∀ x, (g x - mg) ^ 2 = (g x) ^ 2 - 2 * mg * g x + mg ^ 2 := fun x ↦ by ring
    simp_rw [hexp]
    have hi1 : Integrable (fun x : ℝ ↦ (g x) ^ 2 - 2 * mg * g x) (gaussianReal 0 1) :=
      hgsq_int.sub (hg_int.const_mul (2 * mg))
    rw [integral_add hi1 (integrable_const _),
      integral_sub hgsq_int (hg_int.const_mul (2 * mg)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change ∫ x, (g x) ^ 2 ∂gaussianReal 0 1 - 2 * mg * mg + mg ^ 2 ≤ _
    nlinarith [sq_nonneg mg]
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω ↦ ((N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg) ^ 2)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (by
      have hcont : Continuous (fun ω : Fin N → Fin 2 → ℝ ↦
          ((N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg) ^ 2) := by fun_prop
      refine Integrable.of_bound hcont.aestronglyMeasurable ((B + |mg|) ^ 2) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |(N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg| ≤ B + |mg| := by
        have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hsum_le : |∑ r : Fin N, g (ω r 0)| ≤ (N : ℝ) * B := by
          calc
            |∑ r : Fin N, g (ω r 0)| ≤ ∑ r : Fin N, |g (ω r 0)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r : Fin N, B := Finset.sum_le_sum fun r _ ↦ hg_bdd _
            _ = (N : ℝ) * B := by simp
        have hinv_le : |(N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0))| ≤ B := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hN0)]
          calc
            (N : ℝ)⁻¹ * |∑ r : Fin N, g (ω r 0)| ≤ (N : ℝ)⁻¹ * ((N : ℝ) * B) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN0.le)
            _ = B := by field_simp [hN0.ne']
        exact le_trans (abs_sub _ _) (add_le_add hinv_le le_rfl)
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg)]) h1)
    (c ^ 2)
  have hset_eq : {ω : Fin N → Fin 2 → ℝ | c ≤ |(N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg|} =
      {ω : Fin N → Fin 2 → ℝ | c ^ 2 ≤ ((N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs ((N : ℝ)⁻¹ * (∑ r : Fin N, g (ω r 0)) - mg)]
    exact ⟨fun h ↦ sq_le_sq' (by linarith) h,
      fun h ↦ le_of_sq_le_sq h (abs_nonneg _)⟩
  rw [← hset_eq, havg_sq] at hmarkov
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ (mul_pos hNpos hc2)]
  have hmul := mul_le_mul_of_nonneg_left hmarkov hNpos.le
  have h2 : (N : ℝ) * ((N : ℝ)⁻¹ * ∫ x, (g x - mg) ^ 2 ∂gaussianReal 0 1) =
      ∫ x, (g x - mg) ^ 2 ∂gaussianReal 0 1 := by field_simp [hNpos.ne']
  linarith

end AnalyticAndGaussian

/-! ### 4. Zero-Set Nullity for Separately Real-Analytic Functions -/

section AnalyticNullSet

/-- The zero set of a nontrivial real-analytic function on `ℝ` has
`gaussianReal 0 1`-measure `0`. -/
theorem gaussianReal_zero_set_eq_zero_of_analytic {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) {x₀ : ℝ} (hx₀ : f x₀ ≠ 0) :
    gaussianReal 0 1 {x : ℝ | f x = 0} = 0 := by
  have hcod : ∀ᶠ x in Filter.codiscreteWithin (Set.univ : Set ℝ), f x ≠ 0 := by
    rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with heq | hne
    · exact absurd (heq (Set.mem_univ x₀)) hx₀
    · exact hne
  have hfin : ∀ n : ℕ, (Set.Icc (-(n : ℝ)) (n : ℝ) ∩ {x : ℝ | f x = 0}).Finite := fun n ↦ by
    have hK : IsCompact (Set.Icc (-(n : ℝ)) (n : ℝ)) := isCompact_Icc
    have hmem : {x : ℝ | f x ≠ 0} ∈ Filter.codiscreteWithin (Set.Icc (-(n : ℝ)) (n : ℝ)) :=
      Filter.codiscreteWithin_mono (Set.subset_univ _) hcod
    rw [hK.codiscreteWithin_eq, Filter.mem_inf_principal] at hmem
    have hcompl : {x : ℝ | x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) → x ∈ {x : ℝ | f x ≠ 0}}ᶜ =
        Set.Icc (-(n : ℝ)) (n : ℝ) ∩ {x : ℝ | f x = 0} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp, not_not, Set.mem_inter_iff]
    rw [Filter.mem_cofinite] at hmem
    rwa [hcompl] at hmem
  have hcov : {x : ℝ | f x = 0} = ⋃ n : ℕ, (Set.Icc (-(n : ℝ)) (n : ℝ) ∩ {x : ℝ | f x = 0}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun hx ↦ ⟨Nat.ceil |x|, ⟨?_, ?_⟩, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    · linarith [neg_abs_le x, Nat.le_ceil |x|]
    · linarith [le_abs_self x, Nat.le_ceil |x|]
  have hcnt : {x : ℝ | f x = 0}.Countable := by
    rw [hcov]
    exact Set.countable_iUnion fun n ↦ (hfin n).countable
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
    (hcnt.measure_zero volume)

/-- The zero set of a nontrivial continuous function on `Fin M → ℝ` that is real-analytic in each
coordinate separately has product standard-Gaussian measure `0`. -/
theorem pi_gaussianReal_zero_set_eq_zero_of_separately_analytic :
    ∀ {M : ℕ} {f : (Fin M → ℝ) → ℝ}, Continuous f →
      (∀ (i : Fin M) (x : Fin M → ℝ),
        AnalyticOnNhd ℝ (fun t : ℝ ↦ f (Function.update x i t)) Set.univ) →
      (∃ x₀, f x₀ ≠ 0) →
      (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) {x : Fin M → ℝ | f x = 0} = 0
  | 0, f, _, _, ⟨x₀, hx₀⟩ => by
    have hempty : {x : Fin 0 → ℝ | f x = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have : x = x₀ := Subsingleton.elim x x₀
      rwa [this]
    rw [hempty, measure_empty]
  | M + 1, f, hf_cont, hf_ana, ⟨x₀, hx₀⟩ => by
    let μ1 : Measure ℝ := gaussianReal 0 1
    let μM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (M + 1) ↦ gaussianReal 0 1)
        (μ1.prod μM) :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (M + 1) ↦ gaussianReal 0 1) 0
    have hmeasZ : MeasurableSet {x : Fin (M + 1) → ℝ | f x = 0} :=
      isClosed_eq hf_cont continuous_const |>.measurableSet
    have hpre : {x : Fin (M + 1) → ℝ | f x = 0} = e ⁻¹' (e.symm ⁻¹' {x | f x = 0}) := by
      ext x; simp
    rw [hpre, hmp.measure_preimage (e.symm.measurable hmeasZ).nullMeasurableSet,
      Measure.prod_apply_symm (e.symm.measurable hmeasZ)]
    let g : (Fin M → ℝ) → ℝ := fun y ↦ f (e.symm (x₀ 0, y))
    have he_symm_cont : Continuous (fun p : ℝ × (Fin M → ℝ) ↦ e.symm p) := by
      rw [continuous_pi_iff]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [e] using continuous_fst
      · intro j
        have hfun : (fun p : ℝ × (Fin M → ℝ) ↦ e.symm p j.succ) = fun p ↦ p.2 j := by
          ext p; simp [e]
        rw [hfun]
        exact (continuous_apply j).comp continuous_snd
    have hg_cont : Continuous g :=
      hf_cont.comp (he_symm_cont.comp (continuous_const.prodMk continuous_id))
    have hg_ana : ∀ (j : Fin M) (y : Fin M → ℝ),
        AnalyticOnNhd ℝ (fun t : ℝ ↦ g (Function.update y j t)) Set.univ := fun j y ↦ by
      have heq : (fun t : ℝ ↦ g (Function.update y j t)) =
          fun t : ℝ ↦ f (Function.update (e.symm (x₀ 0, y)) j.succ t) := by
        ext t
        dsimp only [g]
        congr 1
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [e, Function.update, (Fin.succ_ne_zero j).symm]
        · intro k
          by_cases hk : k = j
          · subst hk; simp [e, Function.update]
          · simp [e, Function.update, hk, Fin.succ_inj]
      rw [heq]
      exact hf_ana j.succ (e.symm (x₀ 0, y))
    have hg_ne : ∃ y₀ : Fin M → ℝ, g y₀ ≠ 0 := by
      refine ⟨Fin.tail x₀, ?_⟩
      have heq : e.symm (x₀ 0, Fin.tail x₀) = x₀ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [e]
        · intro j; simp [e, Fin.tail]
      dsimp only [g]
      rwa [heq]
    have hnull_g : μM {y : Fin M → ℝ | g y = 0} = 0 :=
      pi_gaussianReal_zero_set_eq_zero_of_separately_analytic hg_cont hg_ana hg_ne
    have hae : (fun y : Fin M → ℝ ↦
        μ1 ((fun t : ℝ ↦ (t, y)) ⁻¹' (e.symm ⁻¹' {x | f x = 0}))) =ᵐ[μM] 0 := by
      have hne_ae : ∀ᵐ y ∂μM, g y ≠ 0 := by
        rw [ae_iff]
        simpa using hnull_g
      filter_upwards [hne_ae] with y hy
      have hsec : (fun t : ℝ ↦ (t, y)) ⁻¹' (e.symm ⁻¹' {x | f x = 0}) =
          {t : ℝ | f (e.symm (t, y)) = 0} := rfl
      rw [hsec]
      have hana_t : AnalyticOnNhd ℝ (fun t : ℝ ↦ f (e.symm (t, y))) Set.univ := by
        have heq : (fun t : ℝ ↦ f (e.symm (t, y))) =
            fun t : ℝ ↦ f (Function.update (e.symm (x₀ 0, y)) 0 t) := by
          ext t
          congr 1
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [e, Function.update]
          · intro j; simp [e, Function.update]
        rw [heq]
        exact hf_ana 0 (e.symm (x₀ 0, y))
      exact gaussianReal_zero_set_eq_zero_of_analytic hana_t hy
    rw [lintegral_congr_ae hae]
    simp

end AnalyticNullSet

end Papers.arxiv_2311_04686
