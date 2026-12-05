module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poula Tadros, "Fields and strings on non
   commutative q-deformed spaces", arXiv:2301.03108 (v1), https://arxiv.org/abs/2301.03108.
   Original paper copyright (c) 2023 Poula Tadros, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2301_03108.Defs
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Analytic Moyal and $q$-Deformed Star Products and BCH Convergence

This module formalizes the Fourier-analytic Moyal star product, finite exponential superpositions
and their associativity, the analytic $q$-deformed star product and its classical $q \to 1$ limit,
the Fourier exponent sign discrepancies for both analytic star products, and the Lie-type
Baker-Campbell-Hausdorff Bernoulli series convergence-versus-divergence dichotomy from Poula
Tadros, *Fields and strings on non commutative q-deformed spaces* (`arXiv:2301.03108v1`),
verified under standard Lean axioms.

## Main declarations

* **Analytic Moyal star product**: `planeWave_eq_exp`, `planeWave_add`, `norm_planeWave`,
  `hasDerivAt_coordSliceC_planeWave`, `iterCoordDerivC_planeWave`, `moyalAnalyticTerm_planeWave`,
  `hasSum_moyalAnalyticTerm_planeWave`, `moyalAnalyticProduct_planeWave`,
  `moyalAnalyticProduct_sign_counterexample`, `expSuperposition`,
  `iterCoordDerivC_expSuperposition`, `moyalAnalyticTerm_expSuperposition`,
  `hasSum_moyalAnalyticTerm_expSuperposition`, `moyalAnalyticProduct_expSuperposition`,
  `moyalAnalyticProduct_expSuperposition_assoc`.
* **Analytic $q$-deformed star product**: `qAnalyticTerm_planeWave`,
  `hasSum_qAnalyticTerm_planeWave`, `qAnalyticProduct_planeWave`, `qAnalyticProduct_zero`,
  `tendsto_qAnalyticProduct_planeWave`, `tendsto_qTensor_inv_flipRMatrix`,
  `tendsto_qAnalyticProduct_flipRMatrix`, `qAnalyticProduct_sign_counterexample`.
* **Lie-type BCH exponential convergence versus divergence**: `bernoulliBCHSeries_hasSum`,
  `two_le_norm_bernoulliBCHTerm_two_mul`, `bernoulliBCHSeries_not_summable`,
  `bernoulliBCHSeries_summable_iff`, `ad_pow_eq_pow_smul_of_lie_eq_smul`,
  `lieAdBCHSeries_hasSum_of_lie_eq_smul`, `lieAdBCHSeries_summable_iff_of_lie_eq_smul`,
  `sl2Triple_lieAdBCHSeries_summable_iff`, `sl2_lieAdBCHSeries_summable_iff`,
  `sl2_lieAdBCHSeries_not_summable`, `heisenberg_ad_pow_add_two_eq_zero`,
  `heisenberg_lieAdBCHSeries_summable`, `lieCoord_ad_pow_eq_lieCoord`.

## Source correspondence

* Section 3.1 (`Moyal product on canonically non commutative spaces`): `planeWave_add`,
  `iterCoordDerivC_planeWave`, `moyalAnalyticTerm_planeWave`, `moyalAnalyticProduct_planeWave`,
  `moyalAnalyticProduct_expSuperposition`, `moyalAnalyticProduct_expSuperposition_assoc`,
  `moyalAnalyticProduct_sign_counterexample`.
* Section 3.2 (`Product of functions on q-deformed space`, analytic star product):
  `qAnalyticTerm_planeWave`, `qAnalyticProduct_planeWave`, `qAnalyticProduct_zero`,
  `tendsto_qAnalyticProduct_planeWave`, `tendsto_qAnalyticProduct_flipRMatrix`,
  `qAnalyticProduct_sign_counterexample`.
* Section 3.2 (`Product of functions on q-deformed space`, Lie-type BCH divergence):
  `bernoulliBCHSeries_hasSum`, `bernoulliBCHSeries_not_summable`,
  `bernoulliBCHSeries_summable_iff`, `ad_pow_eq_pow_smul_of_lie_eq_smul`,
  `lieAdBCHSeries_hasSum_of_lie_eq_smul`, `lieAdBCHSeries_summable_iff_of_lie_eq_smul`,
  `sl2Triple_lieAdBCHSeries_summable_iff`, `sl2_lieAdBCHSeries_summable_iff`,
  `sl2_lieAdBCHSeries_not_summable`, `heisenberg_ad_pow_add_two_eq_zero`,
  `heisenberg_lieAdBCHSeries_summable`, `lieCoord_ad_pow_eq_lieCoord`.

## Formalization notes

* Analytic Moyal Fourier exponent sign (`moyalAnalyticProduct_sign_counterexample`): evaluating
  the bidifferential series `moyalAnalyticProduct` on `planeWave k` and `planeWave k'` yields
  `exp (-(I / 2) * ∑ μ ν, θ μ ν * k μ * k' ν) * planeWave (k + k') x`, whereas the Fourier
  representation displayed in the source omits the minus sign from `i * i = -1`.
* Analytic $q$-star Fourier exponent sign (`qAnalyticProduct_sign_counterexample`): evaluating
  `qAnalyticProduct` on `planeWave k` and `planeWave k'` yields
  `exp (-(1 / 2) * ∑ μ ν m l, x m * x l * Q μ ν m l * k μ * k' ν) * planeWave (k + k') x`,
  whereas the Fourier representation displayed in the source carries `+1/2` in the exponent.
-/

public section

namespace Papers.arxiv_2301_03108

open scoped BigOperators Topology

section AnalyticMoyal

/-- Express `planeWave k x` as `Complex.exp (Complex.I * ((∑ μ, k μ * x μ : ℝ) : ℂ))`. -/
theorem planeWave_eq_exp {D : ℕ} (k x : Fin D → ℝ) :
    planeWave k x = Complex.exp (Complex.I * ((∑ μ : Fin D, k μ * x μ : ℝ) : ℂ)) := by
  rw [planeWave_def]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]

/-- Multiplicative law for Fourier plane waves:
`planeWave k x * planeWave k' x = planeWave (k + k') x`. -/
@[simp, grind =]
theorem planeWave_add {D : ℕ} (k k' x : Fin D → ℝ) :
    planeWave k x * planeWave k' x = planeWave (k + k') x := by
  rw [planeWave_def, planeWave_def, planeWave_def, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add]

/-- Every Fourier plane wave has unit complex norm. -/
@[simp]
theorem norm_planeWave {D : ℕ} (k x : Fin D → ℝ) : ‖planeWave k x‖ = 1 := by
  rw [planeWave_eq_exp, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every Fourier plane wave is nonzero everywhere. -/
theorem planeWave_ne_zero {D : ℕ} (k x : Fin D → ℝ) : planeWave k x ≠ 0 := by
  rw [planeWave_def]
  exact Complex.exp_ne_zero _

/-- One-dimensional coordinate slice derivative of `planeWave k` along coordinate `μ`. -/
theorem hasDerivAt_coordSliceC_planeWave {D : ℕ} (k x : Fin D → ℝ) (μ : Fin D) (t : ℝ) :
    HasDerivAt (coordSliceC (planeWave k) x μ)
      (Complex.I * (k μ : ℂ) * coordSliceC (planeWave k) x μ t) t := by
  let rest : ℂ :=
    Complex.I * ∑ ν ∈ Finset.univ.erase μ, (k ν : ℂ) * (x ν : ℂ)
  have heq : coordSliceC (planeWave k) x μ =
      fun s : ℝ ↦ Complex.exp (Complex.I * (k μ : ℂ) * (s : ℂ) + rest) := by
    ext s
    rw [coordSliceC_apply, planeWave_def]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun ν : Fin D ↦ (k ν : ℂ) * ((Function.update x μ s ν : ℝ) : ℂ)) (Finset.mem_univ μ)]
    rw [Function.update_self]
    have hsum : ∑ ν ∈ Finset.univ.erase μ,
          (k ν : ℂ) * ((Function.update x μ s ν : ℝ) : ℂ) =
        ∑ ν ∈ Finset.univ.erase μ, (k ν : ℂ) * (x ν : ℂ) := by
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
    rw [hsum, mul_add, mul_assoc]
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (k μ : ℂ) * (s : ℂ) + rest)
      (Complex.I * (k μ : ℂ)) t := by
    have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    simpa only [mul_one] using (hid.const_mul (Complex.I * (k μ : ℂ))).add_const rest
  simpa only [mul_comm (Complex.exp _) _] using hlin.cexp

/-- First partial coordinate derivative of `planeWave k` at `x` along coordinate `μ`. -/
theorem deriv_coordSliceC_planeWave {D : ℕ} (k x : Fin D → ℝ) (μ : Fin D) :
    deriv (coordSliceC (planeWave k) x μ) (x μ) =
      Complex.I * (k μ : ℂ) * planeWave k x := by
  have hd := (hasDerivAt_coordSliceC_planeWave k x μ (x μ)).deriv
  rwa [coordSliceC_apply, Function.update_eq_self] at hd

/-- Iterated partial coordinate derivative of `planeWave k` along index tuple `idx`. -/
@[simp]
theorem iterCoordDerivC_planeWave {D : ℕ} (p : ℕ) (idx : Fin p → Fin D)
    (k x : Fin D → ℝ) :
    iterCoordDerivC p idx (planeWave k) x =
      (∏ r : Fin p, Complex.I * (k (idx r) : ℂ)) * planeWave k x := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [iterCoordDerivC_succ]
    let tail : Fin p → Fin D := fun r ↦ idx r.succ
    let coeff : ℂ := ∏ r : Fin p, Complex.I * (k (tail r) : ℂ)
    have hslice : coordSliceC (iterCoordDerivC p tail (planeWave k)) x (idx 0) =
        fun t : ℝ ↦ coeff * coordSliceC (planeWave k) x (idx 0) t := by
      ext t
      rw [coordSliceC_apply, coordSliceC_apply, ih]
    rw [hslice]
    have hd : HasDerivAt (fun t : ℝ ↦ coeff * coordSliceC (planeWave k) x (idx 0) t)
        (coeff * (Complex.I * (k (idx 0) : ℂ) * coordSliceC (planeWave k) x (idx 0) (x (idx 0))))
        (x (idx 0)) :=
      (hasDerivAt_coordSliceC_planeWave k x (idx 0) (x (idx 0))).const_mul coeff
    rw [hd.deriv, coordSliceC_apply, Function.update_eq_self, Fin.prod_univ_succ]
    change coeff * (Complex.I * (k (idx 0) : ℂ) * planeWave k x) =
      (Complex.I * (k (idx 0) : ℂ) * coeff) * planeWave k x
    ring

private lemma sum_fin_prod_eq_pow {D : ℕ} (n : ℕ) (f : Fin D → Fin D → ℂ) :
    (∑ idx : Fin n → Fin D, ∑ jdx : Fin n → Fin D, ∏ r : Fin n, f (idx r) (jdx r)) =
      (∑ μ : Fin D, ∑ ν : Fin D, f μ ν) ^ n := by
  have h1 : (∑ μ : Fin D, ∑ ν : Fin D, f μ ν) ^ n =
      ∑ p : Fin n → Fin D × Fin D, ∏ r : Fin n, f (p r).1 (p r).2 := by
    rw [← Fintype.sum_prod_type', Fintype.sum_pow]
  rw [h1]
  have heq :
      (∑ p : Fin n → Fin D × Fin D, ∏ r : Fin n, f (p r).1 (p r).2) =
        ∑ q : (Fin n → Fin D) × (Fin n → Fin D), ∏ r : Fin n, f (q.1 r) (q.2 r) :=
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin D) (fun _ ↦ Fin D))
      _ _ fun _ ↦ rfl
  rw [heq, Fintype.sum_prod_type]

/-- Explicit closed form for the `n`-th analytic Moyal term on two Fourier plane waves. -/
theorem moyalAnalyticTerm_planeWave {D : ℕ} (θ : Fin D → Fin D → ℝ)
    (k k' x : Fin D → ℝ) (n : ℕ) :
    moyalAnalyticTerm θ (planeWave k) (planeWave k') x n =
      (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
        (θ μ ν : ℂ) * (k μ : ℂ) * (k' ν : ℂ)) ^ n / (Nat.factorial n : ℂ) *
        planeWave (k + k') x := by
  rw [moyalAnalyticTerm_def]
  have hterm : ∀ idx jdx : Fin n → Fin D,
      (∏ r : Fin n, (θ (idx r) (jdx r) : ℂ)) *
          iterCoordDerivC n idx (planeWave k) x *
          iterCoordDerivC n jdx (planeWave k') x =
        ((-1 : ℂ) ^ n *
          ∏ r : Fin n, (θ (idx r) (jdx r) : ℂ) * (k (idx r) : ℂ) * (k' (jdx r) : ℂ)) *
          planeWave (k + k') x := fun idx jdx ↦ by
    rw [iterCoordDerivC_planeWave, iterCoordDerivC_planeWave]
    have hprod :
        (∏ r : Fin n, (θ (idx r) (jdx r) : ℂ)) *
            (∏ r : Fin n, Complex.I * (k (idx r) : ℂ)) *
            (∏ r : Fin n, Complex.I * (k' (jdx r) : ℂ)) =
          (-1 : ℂ) ^ n *
            ∏ r : Fin n, (θ (idx r) (jdx r) : ℂ) * (k (idx r) : ℂ) * (k' (jdx r) : ℂ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        show (-1 : ℂ) ^ n = ∏ _r : Fin n, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [show (θ (idx r) (jdx r) : ℂ) * (Complex.I * (k (idx r) : ℂ)) *
            (Complex.I * (k' (jdx r) : ℂ)) =
          (Complex.I * Complex.I) *
            ((θ (idx r) (jdx r) : ℂ) * (k (idx r) : ℂ) * (k' (jdx r) : ℂ)) by ring,
        Complex.I_mul_I]
    calc _ = ((∏ r : Fin n, (θ (idx r) (jdx r) : ℂ)) *
            (∏ r : Fin n, Complex.I * (k (idx r) : ℂ)) *
            (∏ r : Fin n, Complex.I * (k' (jdx r) : ℂ))) *
            (planeWave k x * planeWave k' x) := by ring
      _ = _ := by rw [hprod, planeWave_add]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_fin_prod_eq_pow n (fun μ ν ↦ (θ μ ν : ℂ) * (k μ : ℂ) * (k' ν : ℂ)),
    ← mul_assoc, div_mul_eq_mul_div, ← mul_assoc, mul_pow, ← mul_pow,
    show (Complex.I / 2) * (-1 : ℂ) = -(Complex.I / 2) by ring]

/-- The analytic Moyal star-product series on two plane waves sums to the closed-form
exponential phase factor times `planeWave (k + k') x`. -/
theorem hasSum_moyalAnalyticTerm_planeWave {D : ℕ} (θ : Fin D → Fin D → ℝ)
    (k k' x : Fin D → ℝ) :
    HasSum (moyalAnalyticTerm θ (planeWave k) (planeWave k') x)
      (Complex.exp (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
        (θ μ ν : ℂ) * (k μ : ℂ) * (k' ν : ℂ)) * planeWave (k + k') x) := by
  have hexp : HasSum
      (fun n : ℕ ↦ (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
        (θ μ ν : ℂ) * (k μ : ℂ) * (k' ν : ℂ)) ^ n / (Nat.factorial n : ℂ) *
        planeWave (k + k') x)
      (Complex.exp (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
        (θ μ ν : ℂ) * (k μ : ℂ) * (k' ν : ℂ)) * planeWave (k + k') x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).mul_right (planeWave (k + k') x)
  exact hexp.congr_fun fun n ↦ moyalAnalyticTerm_planeWave θ k k' x n

/-- Summability of the analytic Moyal star-product series on two Fourier plane waves. -/
theorem summable_moyalAnalyticTerm_planeWave {D : ℕ} (θ : Fin D → Fin D → ℝ)
    (k k' x : Fin D → ℝ) :
    Summable (moyalAnalyticTerm θ (planeWave k) (planeWave k') x) :=
  (hasSum_moyalAnalyticTerm_planeWave θ k k' x).summable

/-- Exact evaluation of `moyalAnalyticProduct` on two Fourier plane waves. -/
theorem moyalAnalyticProduct_planeWave {D : ℕ} (θ : Fin D → Fin D → ℝ)
    (k k' x : Fin D → ℝ) :
    moyalAnalyticProduct θ (planeWave k) (planeWave k') x =
      Complex.exp (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
        (θ μ ν : ℂ) * (k μ : ℂ) * (k' ν : ℂ)) * planeWave (k + k') x := by
  rw [moyalAnalyticProduct_def]
  exact (hasSum_moyalAnalyticTerm_planeWave θ k k' x).tsum_eq

/-- At `θ = 0`, `moyalAnalyticProduct` on plane waves recovers pointwise multiplication. -/
@[simp]
theorem moyalAnalyticProduct_zero_planeWave {D : ℕ} (k k' x : Fin D → ℝ) :
    moyalAnalyticProduct (0 : Fin D → Fin D → ℝ) (planeWave k) (planeWave k') x =
      planeWave k x * planeWave k' x := by
  rw [moyalAnalyticProduct_planeWave]
  simp [planeWave_add]

/-- Sign counterexample for the analytic Moyal product on plane waves: for the standard 2D
symplectic form `θ = ![![0, 1], ![-1, 0]]` and coordinate wavevectors `k = ![1, 0]`,
`k' = ![0, 1]`, evaluating `moyalAnalyticProduct` at `x = 0` yields `exp (-(I / 2))`, which
is strictly distinct from the positive-exponent value `exp (I / 2)` displayed in `main.tex`. -/
theorem moyalAnalyticProduct_sign_counterexample :
    let θ : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![-1, 0]]
    let k : Fin 2 → ℝ := ![1, 0]
    let k' : Fin 2 → ℝ := ![0, 1]
    moyalAnalyticProduct θ (planeWave k) (planeWave k') 0 = Complex.exp (-(Complex.I / 2)) ∧
      moyalAnalyticProduct θ (planeWave k) (planeWave k') 0 ≠ Complex.exp (Complex.I / 2) := by
  intro θ k k'
  have heq : moyalAnalyticProduct θ (planeWave k) (planeWave k') 0 =
      Complex.exp (-(Complex.I / 2)) := by
    rw [moyalAnalyticProduct_planeWave]
    have hsum : (∑ μ : Fin 2, ∑ ν : Fin 2, (θ μ ν : ℂ) * (k μ : ℂ) * (k' ν : ℂ)) = 1 := by
      simp [θ, k, k', Fin.sum_univ_two]
    rw [hsum, mul_one, planeWave_zero_right, mul_one]
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hcontra
  have him := congrArg Complex.im hcontra
  have h1 : (Complex.exp (-(Complex.I / 2))).im = -Real.sin (1 / 2) := by
    rw [show -(Complex.I / 2) = (((-1 / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.sin_neg]
  have h2 : (Complex.exp (Complex.I / 2)).im = Real.sin (1 / 2) := by
    rw [show (Complex.I / 2) = (((1 / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  rw [h1, h2] at him
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  linarith

/-- Finite linear superposition of Fourier plane waves $\sum_{a \in s} c_a e^{i k_a \cdot x}$. -/
noncomputable def expSuperposition {D : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (k : ι → Fin D → ℝ) (x : Fin D → ℝ) : ℂ :=
  ∑ a ∈ s, c a * planeWave (k a) x

/-- Definitional expansion of `expSuperposition`. -/
theorem expSuperposition_def {D : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (k : ι → Fin D → ℝ) :
    expSuperposition s c k = fun x ↦ ∑ a ∈ s, c a * planeWave (k a) x := by
  rfl

/-- Pointwise evaluation of `expSuperposition`. -/
@[simp, grind =]
theorem expSuperposition_apply {D : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (k : ι → Fin D → ℝ) (x : Fin D → ℝ) :
    expSuperposition s c k x = ∑ a ∈ s, c a * planeWave (k a) x := by
  rfl

/-- Iterated partial coordinate derivative of a finite plane-wave superposition. -/
theorem iterCoordDerivC_expSuperposition {D : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (k : ι → Fin D → ℝ) (p : ℕ) (idx : Fin p → Fin D) (x : Fin D → ℝ) :
    iterCoordDerivC p idx (expSuperposition s c k) x =
      ∑ a ∈ s, c a * (∏ r : Fin p, Complex.I * (k a (idx r) : ℂ)) * planeWave (k a) x := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [iterCoordDerivC_succ]
    let tail : Fin p → Fin D := fun r ↦ idx r.succ
    have hslice : coordSliceC (iterCoordDerivC p tail (expSuperposition s c k)) x (idx 0) =
        fun t : ℝ ↦ ∑ a ∈ s,
          (c a * ∏ r : Fin p, Complex.I * (k a (tail r) : ℂ)) *
            coordSliceC (planeWave (k a)) x (idx 0) t := by
      ext t
      rw [coordSliceC_apply, ih]
      simp only [coordSliceC_apply]
    rw [hslice]
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ a ∈ s,
          (c a * ∏ r : Fin p, Complex.I * (k a (tail r) : ℂ)) *
            coordSliceC (planeWave (k a)) x (idx 0) t)
        (∑ a ∈ s,
          (c a * ∏ r : Fin p, Complex.I * (k a (tail r) : ℂ)) *
            (Complex.I * (k a (idx 0) : ℂ) * coordSliceC (planeWave (k a)) x (idx 0) (x (idx 0))))
        (x (idx 0)) := by
      refine HasDerivAt.fun_sum fun a _ ↦ ?_
      exact (hasDerivAt_coordSliceC_planeWave (k a) x (idx 0) (x (idx 0))).const_mul _
    rw [hsum.deriv]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coordSliceC_apply, Function.update_eq_self, Fin.prod_univ_succ]
    change (c a * ∏ r : Fin p, Complex.I * (k a (tail r) : ℂ)) *
        (Complex.I * (k a (idx 0) : ℂ) * planeWave (k a) x) =
      c a * (Complex.I * (k a (idx 0) : ℂ) * ∏ r : Fin p, Complex.I * (k a (tail r) : ℂ)) *
        planeWave (k a) x
    ring

/-- Bilinear expansion of the `n`-th analytic Moyal term on finite exponential superpositions. -/
theorem moyalAnalyticTerm_expSuperposition {D : ℕ} {ι₁ ι₂ : Type*}
    (θ : Fin D → Fin D → ℝ) (s₁ : Finset ι₁) (c₁ : ι₁ → ℂ) (k₁ : ι₁ → Fin D → ℝ)
    (s₂ : Finset ι₂) (c₂ : ι₂ → ℂ) (k₂ : ι₂ → Fin D → ℝ) (x : Fin D → ℝ) (n : ℕ) :
    moyalAnalyticTerm θ (expSuperposition s₁ c₁ k₁) (expSuperposition s₂ c₂ k₂) x n =
      ∑ a ∈ s₁, ∑ b ∈ s₂,
        (c₁ a * c₂ b) * moyalAnalyticTerm θ (planeWave (k₁ a)) (planeWave (k₂ b)) x n := by
  rw [moyalAnalyticTerm_def]
  have hinner : ∀ idx jdx : Fin n → Fin D,
      (∏ r : Fin n, (θ (idx r) (jdx r) : ℂ)) *
          iterCoordDerivC n idx (expSuperposition s₁ c₁ k₁) x *
          iterCoordDerivC n jdx (expSuperposition s₂ c₂ k₂) x =
        ∑ a ∈ s₁, ∑ b ∈ s₂, (c₁ a * c₂ b) *
          ((∏ r : Fin n, (θ (idx r) (jdx r) : ℂ)) *
            iterCoordDerivC n idx (planeWave (k₁ a)) x *
            iterCoordDerivC n jdx (planeWave (k₂ b)) x) := fun idx jdx ↦ by
    rw [iterCoordDerivC_expSuperposition, iterCoordDerivC_expSuperposition]
    simp_rw [iterCoordDerivC_planeWave]
    rw [Finset.mul_sum (s := s₁), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hswap : ∀ F : (Fin n → Fin D) → (Fin n → Fin D) → ι₁ → ι₂ → ℂ,
      (∑ idx : Fin n → Fin D, ∑ jdx : Fin n → Fin D, ∑ a ∈ s₁, ∑ b ∈ s₂, F idx jdx a b) =
        ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ idx : Fin n → Fin D, ∑ jdx : Fin n → Fin D, F idx jdx a b := by
    intro F
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  simp_rw [hinner]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [moyalAnalyticTerm_def]
  have hpull : ∀ f : (Fin n → Fin D) → (Fin n → Fin D) → ℂ,
      (∑ idx : Fin n → Fin D, ∑ jdx : Fin n → Fin D, (c₁ a * c₂ b) * f idx jdx) =
        (c₁ a * c₂ b) * ∑ idx : Fin n → Fin D, ∑ jdx : Fin n → Fin D, f idx jdx :=
    fun f ↦ by simp_rw [← Finset.mul_sum]
  rw [hpull]
  ring

/-- Convergence of the analytic Moyal star-product series on two finite exponential
superpositions. -/
theorem hasSum_moyalAnalyticTerm_expSuperposition {D : ℕ} {ι₁ ι₂ : Type*}
    (θ : Fin D → Fin D → ℝ) (s₁ : Finset ι₁) (c₁ : ι₁ → ℂ) (k₁ : ι₁ → Fin D → ℝ)
    (s₂ : Finset ι₂) (c₂ : ι₂ → ℂ) (k₂ : ι₂ → Fin D → ℝ) (x : Fin D → ℝ) :
    HasSum (moyalAnalyticTerm θ (expSuperposition s₁ c₁ k₁) (expSuperposition s₂ c₂ k₂) x)
      (∑ a ∈ s₁, ∑ b ∈ s₂, (c₁ a * c₂ b) *
        (Complex.exp (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
          (θ μ ν : ℂ) * (k₁ a μ : ℂ) * (k₂ b ν : ℂ)) *
          planeWave (k₁ a + k₂ b) x)) := by
  have hsum : HasSum
      (fun n : ℕ ↦ ∑ a ∈ s₁, ∑ b ∈ s₂, (c₁ a * c₂ b) *
        moyalAnalyticTerm θ (planeWave (k₁ a)) (planeWave (k₂ b)) x n)
      (∑ a ∈ s₁, ∑ b ∈ s₂, (c₁ a * c₂ b) *
        (Complex.exp (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
          (θ μ ν : ℂ) * (k₁ a μ : ℂ) * (k₂ b ν : ℂ)) *
          planeWave (k₁ a + k₂ b) x)) := by
    refine hasSum_sum fun a _ ↦ hasSum_sum fun b _ ↦ ?_
    exact (hasSum_moyalAnalyticTerm_planeWave θ (k₁ a) (k₂ b) x).mul_left (c₁ a * c₂ b)
  exact hsum.congr_fun fun n ↦
    moyalAnalyticTerm_expSuperposition θ s₁ c₁ k₁ s₂ c₂ k₂ x n

/-- Bilinear double-sum formula for `moyalAnalyticProduct` on finite exponential
superpositions. -/
theorem moyalAnalyticProduct_expSuperposition {D : ℕ} {ι₁ ι₂ : Type*}
    (θ : Fin D → Fin D → ℝ) (s₁ : Finset ι₁) (c₁ : ι₁ → ℂ) (k₁ : ι₁ → Fin D → ℝ)
    (s₂ : Finset ι₂) (c₂ : ι₂ → ℂ) (k₂ : ι₂ → Fin D → ℝ) (x : Fin D → ℝ) :
    moyalAnalyticProduct θ (expSuperposition s₁ c₁ k₁) (expSuperposition s₂ c₂ k₂) x =
      ∑ a ∈ s₁, ∑ b ∈ s₂, (c₁ a * c₂ b) *
        moyalAnalyticProduct θ (planeWave (k₁ a)) (planeWave (k₂ b)) x := by
  rw [moyalAnalyticProduct_def,
    (hasSum_moyalAnalyticTerm_expSuperposition θ s₁ c₁ k₁ s₂ c₂ k₂ x).tsum_eq]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [moyalAnalyticProduct_planeWave]

/-- Closed representation of `moyalAnalyticProduct` of two finite exponential superpositions as
another finite exponential superposition over `s₁ ×ˢ s₂`. -/
theorem moyalAnalyticProduct_expSuperposition_eq {D : ℕ} {ι₁ ι₂ : Type*}
    (θ : Fin D → Fin D → ℝ) (s₁ : Finset ι₁) (c₁ : ι₁ → ℂ) (k₁ : ι₁ → Fin D → ℝ)
    (s₂ : Finset ι₂) (c₂ : ι₂ → ℂ) (k₂ : ι₂ → Fin D → ℝ) :
    moyalAnalyticProduct θ (expSuperposition s₁ c₁ k₁) (expSuperposition s₂ c₂ k₂) =
      expSuperposition (s₁ ×ˢ s₂)
        (fun p ↦ c₁ p.1 * c₂ p.2 *
          Complex.exp (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
            (θ μ ν : ℂ) * (k₁ p.1 μ : ℂ) * (k₂ p.2 ν : ℂ)))
        (fun p ↦ k₁ p.1 + k₂ p.2) := by
  funext x
  rw [moyalAnalyticProduct_expSuperposition, expSuperposition_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [moyalAnalyticProduct_planeWave]
  ring

private lemma moyalPhase_add_left {D : ℕ} (θ : Fin D → Fin D → ℝ)
    (u₁ u₂ v : Fin D → ℝ) :
    (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
        (θ μ ν : ℂ) * ((u₁ + u₂) μ : ℂ) * (v ν : ℂ)) =
      (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
          (θ μ ν : ℂ) * (u₁ μ : ℂ) * (v ν : ℂ)) +
        (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
          (θ μ ν : ℂ) * (u₂ μ : ℂ) * (v ν : ℂ)) := by
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add, add_mul, Finset.sum_add_distrib]

private lemma moyalPhase_add_right {D : ℕ} (θ : Fin D → Fin D → ℝ)
    (u v₁ v₂ : Fin D → ℝ) :
    (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
        (θ μ ν : ℂ) * (u μ : ℂ) * ((v₁ + v₂) ν : ℂ)) =
      (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
          (θ μ ν : ℂ) * (u μ : ℂ) * (v₁ ν : ℂ)) +
        (-(Complex.I / 2) * ∑ μ : Fin D, ∑ ν : Fin D,
          (θ μ ν : ℂ) * (u μ : ℂ) * (v₂ ν : ℂ)) := by
  simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

/-- Associativity of the analytic Moyal star product on finite exponential superpositions of
plane waves. -/
theorem moyalAnalyticProduct_expSuperposition_assoc {D : ℕ} {ι₁ ι₂ ι₃ : Type*}
    (θ : Fin D → Fin D → ℝ)
    (s₁ : Finset ι₁) (c₁ : ι₁ → ℂ) (k₁ : ι₁ → Fin D → ℝ)
    (s₂ : Finset ι₂) (c₂ : ι₂ → ℂ) (k₂ : ι₂ → Fin D → ℝ)
    (s₃ : Finset ι₃) (c₃ : ι₃ → ℂ) (k₃ : ι₃ → Fin D → ℝ) (x : Fin D → ℝ) :
    moyalAnalyticProduct θ
        (moyalAnalyticProduct θ (expSuperposition s₁ c₁ k₁) (expSuperposition s₂ c₂ k₂))
        (expSuperposition s₃ c₃ k₃) x =
      moyalAnalyticProduct θ
        (expSuperposition s₁ c₁ k₁)
        (moyalAnalyticProduct θ (expSuperposition s₂ c₂ k₂) (expSuperposition s₃ c₃ k₃)) x := by
  rw [moyalAnalyticProduct_expSuperposition_eq θ s₁ c₁ k₁ s₂ c₂ k₂,
    moyalAnalyticProduct_expSuperposition_eq θ s₂ c₂ k₂ s₃ c₃ k₃,
    moyalAnalyticProduct_expSuperposition, moyalAnalyticProduct_expSuperposition,
    Finset.sum_product]
  conv_rhs =>
    arg 2; ext a
    rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  rw [moyalAnalyticProduct_planeWave, moyalAnalyticProduct_planeWave,
    moyalPhase_add_left, moyalPhase_add_right, Complex.exp_add, Complex.exp_add, add_assoc]
  ring

end AnalyticMoyal

section AnalyticQStar

/-- Explicit closed form for the `p`-th analytic $q$-deformed star-product term on two Fourier
plane waves. -/
theorem qAnalyticTerm_planeWave {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → ℂ)
    (k k' x : Fin D → ℝ) (p : ℕ) :
    qAnalyticTerm Q (planeWave k) (planeWave k') x p =
      (-(1 / 2 : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * Q μ ν m l * (k μ : ℂ) * (k' ν : ℂ)) ^ p /
        (Nat.factorial p : ℂ) * planeWave (k + k') x := by
  rw [qAnalyticTerm_def]
  have hterm : ∀ idx jdx : Fin p → Fin D,
      (∏ r : Fin p, ∑ m : Fin D, ∑ l : Fin D,
          (x m : ℂ) * (x l : ℂ) * Q (idx r) (jdx r) m l) *
          iterCoordDerivC p idx (planeWave k) x *
          iterCoordDerivC p jdx (planeWave k') x =
        ((-1 : ℂ) ^ p * ∏ r : Fin p,
          (∑ m : Fin D, ∑ l : Fin D, (x m : ℂ) * (x l : ℂ) * Q (idx r) (jdx r) m l) *
            (k (idx r) : ℂ) * (k' (jdx r) : ℂ)) * planeWave (k + k') x := fun idx jdx ↦ by
    rw [iterCoordDerivC_planeWave, iterCoordDerivC_planeWave]
    have hprod :
        (∏ r : Fin p, ∑ m : Fin D, ∑ l : Fin D,
            (x m : ℂ) * (x l : ℂ) * Q (idx r) (jdx r) m l) *
            (∏ r : Fin p, Complex.I * (k (idx r) : ℂ)) *
            (∏ r : Fin p, Complex.I * (k' (jdx r) : ℂ)) =
          (-1 : ℂ) ^ p * ∏ r : Fin p,
            (∑ m : Fin D, ∑ l : Fin D, (x m : ℂ) * (x l : ℂ) * Q (idx r) (jdx r) m l) *
              (k (idx r) : ℂ) * (k' (jdx r) : ℂ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        show (-1 : ℂ) ^ p = ∏ _r : Fin p, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [show (∑ m : Fin D, ∑ l : Fin D, (x m : ℂ) * (x l : ℂ) * Q (idx r) (jdx r) m l) *
            (Complex.I * (k (idx r) : ℂ)) * (Complex.I * (k' (jdx r) : ℂ)) =
          (Complex.I * Complex.I) *
            ((∑ m : Fin D, ∑ l : Fin D, (x m : ℂ) * (x l : ℂ) * Q (idx r) (jdx r) m l) *
              (k (idx r) : ℂ) * (k' (jdx r) : ℂ)) by ring,
        Complex.I_mul_I]
    calc _ = ((∏ r : Fin p, ∑ m : Fin D, ∑ l : Fin D,
              (x m : ℂ) * (x l : ℂ) * Q (idx r) (jdx r) m l) *
            (∏ r : Fin p, Complex.I * (k (idx r) : ℂ)) *
            (∏ r : Fin p, Complex.I * (k' (jdx r) : ℂ))) *
            (planeWave k x * planeWave k' x) := by ring
      _ = _ := by rw [hprod, planeWave_add]
  have hfactor : ∀ (F : (Fin p → Fin D) → (Fin p → Fin D) → ℂ) (a b : ℂ),
      (∑ idx : Fin p → Fin D, ∑ jdx : Fin p → Fin D, (a * F idx jdx) * b) =
        (a * ∑ idx : Fin p → Fin D, ∑ jdx : Fin p → Fin D, F idx jdx) * b :=
    fun F a b ↦ by simp only [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hterm]
  rw [hfactor _ ((-1 : ℂ) ^ p) (planeWave (k + k') x), sum_fin_prod_eq_pow p
    (fun μ ν ↦ (∑ m : Fin D, ∑ l : Fin D, (x m : ℂ) * (x l : ℂ) * Q μ ν m l) *
      (k μ : ℂ) * (k' ν : ℂ))]
  have hsum_eq : (∑ μ : Fin D, ∑ ν : Fin D,
      (∑ m : Fin D, ∑ l : Fin D, (x m : ℂ) * (x l : ℂ) * Q μ ν m l) *
        (k μ : ℂ) * (k' ν : ℂ)) =
      ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * Q μ ν m l * (k μ : ℂ) * (k' ν : ℂ) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.sum_mul]
  rw [hsum_eq, ← mul_assoc, div_mul_eq_mul_div, ← mul_assoc, mul_pow, ← mul_pow,
    show (1 / 2 : ℂ) * (-1 : ℂ) = -(1 / 2 : ℂ) by ring]

/-- Convergence of the analytic $q$-deformed star-product series on two Fourier plane waves. -/
theorem hasSum_qAnalyticTerm_planeWave {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → ℂ)
    (k k' x : Fin D → ℝ) :
    HasSum (qAnalyticTerm Q (planeWave k) (planeWave k') x)
      (Complex.exp (-(1 / 2 : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * Q μ ν m l * (k μ : ℂ) * (k' ν : ℂ)) * planeWave (k + k') x) := by
  have hexp : HasSum
      (fun p : ℕ ↦ (-(1 / 2 : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * Q μ ν m l * (k μ : ℂ) * (k' ν : ℂ)) ^ p /
        (Nat.factorial p : ℂ) * planeWave (k + k') x)
      (Complex.exp (-(1 / 2 : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * Q μ ν m l * (k μ : ℂ) * (k' ν : ℂ)) *
        planeWave (k + k') x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).mul_right (planeWave (k + k') x)
  exact hexp.congr_fun fun p ↦ qAnalyticTerm_planeWave Q k k' x p

/-- Summability of the analytic $q$-deformed star-product series on two Fourier plane waves. -/
theorem summable_qAnalyticTerm_planeWave {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → ℂ)
    (k k' x : Fin D → ℝ) :
    Summable (qAnalyticTerm Q (planeWave k) (planeWave k') x) :=
  (hasSum_qAnalyticTerm_planeWave Q k k' x).summable

/-- Closed-form evaluation of `qAnalyticProduct` on two Fourier plane waves. -/
theorem qAnalyticProduct_planeWave {D : ℕ} (Q : Fin D → Fin D → Fin D → Fin D → ℂ)
    (k k' x : Fin D → ℝ) :
    qAnalyticProduct Q (planeWave k) (planeWave k') x =
      Complex.exp (-(1 / 2 : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * Q μ ν m l * (k μ : ℂ) * (k' ν : ℂ)) * planeWave (k + k') x := by
  rw [qAnalyticProduct_def]
  exact (hasSum_qAnalyticTerm_planeWave Q k k' x).tsum_eq

/-- At `Q = 0`, `qAnalyticProduct` on plane waves recovers pointwise multiplication. -/
@[simp]
theorem qAnalyticProduct_zero {D : ℕ} (k k' x : Fin D → ℝ) :
    qAnalyticProduct (0 : Fin D → Fin D → Fin D → Fin D → ℂ) (planeWave k) (planeWave k') x =
      planeWave k x * planeWave k' x := by
  rw [qAnalyticProduct_planeWave]
  simp [planeWave_add]

/-- Classical limit `q → 1` of the analytic $q$-deformed star product on plane waves for any
tensor family `Q` converging to `0` as `q → 1`. -/
theorem tendsto_qAnalyticProduct_planeWave {D : ℕ}
    (Q : ℝ → Fin D → Fin D → Fin D → Fin D → ℂ)
    (hQ : Filter.Tendsto Q (nhds (1 : ℝ)) (nhds 0)) (k k' x : Fin D → ℝ) :
    Filter.Tendsto (fun q ↦ qAnalyticProduct (Q q) (planeWave k) (planeWave k') x)
      (nhds (1 : ℝ)) (nhds (planeWave k x * planeWave k' x)) := by
  have hQ_entry : ∀ μ ν m l : Fin D,
      Filter.Tendsto (fun q ↦ Q q μ ν m l) (nhds (1 : ℝ)) (nhds 0) := by
    intro μ ν m l
    exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
      ((tendsto_pi_nhds.mp hQ) μ)) ν)) m)) l
  have hsum : Filter.Tendsto
      (fun q ↦ -(1 / 2 : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * Q q μ ν m l * (k μ : ℂ) * (k' ν : ℂ))
      (nhds (1 : ℝ)) (nhds 0) := by
    have h0 : (0 : ℂ) = -(1 / 2 : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * (0 : ℂ) * (k μ : ℂ) * (k' ν : ℂ) := by simp
    rw [h0]
    refine Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun μ _ ↦
      tendsto_finsetSum _ fun ν _ ↦ tendsto_finsetSum _ fun m _ ↦
        tendsto_finsetSum _ fun l _ ↦ ?_)
    exact (((tendsto_const_nhds.mul (hQ_entry μ ν m l)).mul_const _).mul_const _)
  have hexp : Filter.Tendsto
      (fun q ↦ Complex.exp (-(1 / 2 : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D, ∑ m : Fin D, ∑ l : Fin D,
        (x m : ℂ) * (x l : ℂ) * Q q μ ν m l * (k μ : ℂ) * (k' ν : ℂ)) * planeWave (k + k') x)
      (nhds (1 : ℝ)) (nhds (planeWave k x * planeWave k' x)) := by
    have hlim : Complex.exp 0 * planeWave (k + k') x = planeWave k x * planeWave k' x := by
      simp [planeWave_add]
    rw [← hlim]
    exact (Complex.continuous_exp.continuousAt.tendsto.comp hsum).mul_const _
  refine hexp.congr fun q ↦ (qAnalyticProduct_planeWave (Q q) k k' x).symm

/-- Convergence `qTensor (q : ℂ)⁻¹ flipRMatrix → 0` as `q → 1`. -/
theorem tendsto_qTensor_inv_flipRMatrix (D : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ qTensor ((q : ℂ)⁻¹) (flipRMatrix (K := ℂ) (n := D)))
      (nhds (1 : ℝ)) (nhds 0) := by
  refine tendsto_pi_nhds.mpr fun μ ↦ tendsto_pi_nhds.mpr fun ν ↦
    tendsto_pi_nhds.mpr fun σ ↦ tendsto_pi_nhds.mpr fun τ ↦ ?_
  simp only [qTensor_def, Pi.zero_apply]
  have hinv : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ)⁻¹) (nhds (1 : ℝ)) (nhds (1 : ℂ)) := by
    have h1 : ((1 : ℝ) : ℂ)⁻¹ = 1 := by simp
    rw [← h1]
    exact (Complex.continuous_ofReal.continuousAt.tendsto).inv₀ (by norm_num)
  simpa using (hinv.mul_const (flipRMatrix (K := ℂ) μ ν σ τ)).sub_const
    (flipRMatrix (K := ℂ) μ ν σ τ)

/-- Classical limit `q → 1` of the analytic $q$-deformed star product on plane waves for the
flip $R$-matrix commutator tensor `qTensor (q : ℂ)⁻¹ flipRMatrix`. -/
theorem tendsto_qAnalyticProduct_flipRMatrix {D : ℕ} (k k' x : Fin D → ℝ) :
    Filter.Tendsto
      (fun q : ℝ ↦ qAnalyticProduct (qTensor ((q : ℂ)⁻¹) (flipRMatrix (K := ℂ) (n := D)))
        (planeWave k) (planeWave k') x)
      (nhds (1 : ℝ)) (nhds (planeWave k x * planeWave k' x)) :=
  tendsto_qAnalyticProduct_planeWave _ (tendsto_qTensor_inv_flipRMatrix D) k k' x

/-- Sign counterexample for the analytic $q$-deformed star product on plane waves: for the
rank-one commutator tensor `Q μ ν m l := if μ = 0 ∧ ν = 1 ∧ m = 0 ∧ l = 0 then 1 else 0`,
wavevectors `k = ![1, 0]`, `k' = ![0, 1]`, and point `x = ![1, 0]`, `qAnalyticProduct`
evaluates to `exp (-(1 / 2)) * planeWave (k + k') x`, which is strictly distinct from the
positive-sign Fourier factor `exp (1 / 2) * planeWave (k + k') x` printed in `main.tex`. -/
theorem qAnalyticProduct_sign_counterexample :
    let Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
      fun μ ν m l ↦ if μ = 0 ∧ ν = 1 ∧ m = 0 ∧ l = 0 then 1 else 0
    let k : Fin 2 → ℝ := ![1, 0]
    let k' : Fin 2 → ℝ := ![0, 1]
    let x : Fin 2 → ℝ := ![1, 0]
    qAnalyticProduct Q (planeWave k) (planeWave k') x =
        Complex.exp (-(1 / 2 : ℂ)) * planeWave (k + k') x ∧
      qAnalyticProduct Q (planeWave k) (planeWave k') x ≠
        Complex.exp (1 / 2 : ℂ) * planeWave (k + k') x := by
  intro Q k k' x
  have heq : qAnalyticProduct Q (planeWave k) (planeWave k') x =
      Complex.exp (-(1 / 2 : ℂ)) * planeWave (k + k') x := by
    rw [qAnalyticProduct_planeWave]
    have hsum : (∑ μ : Fin 2, ∑ ν : Fin 2, ∑ m : Fin 2, ∑ l : Fin 2,
        (x m : ℂ) * (x l : ℂ) * Q μ ν m l * (k μ : ℂ) * (k' ν : ℂ)) = 1 := by
      simp [Q, k, k', x, Fin.sum_univ_two]
    rw [hsum, mul_one]
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hcontra
  have hfac := mul_right_cancel₀ (planeWave_ne_zero (k + k') x) hcontra
  have hre := congrArg Complex.re hfac
  have h1 : (Complex.exp (-(1 / 2 : ℂ))).re = Real.exp (-(1 / 2)) := by
    rw [show -(1 / 2 : ℂ) = (((-(1 / 2) : ℝ) : ℂ)) by push_cast; rfl, Complex.exp_ofReal_re]
  have h2 : (Complex.exp (1 / 2 : ℂ)).re = Real.exp (1 / 2) := by
    rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl, Complex.exp_ofReal_re]
  rw [h1, h2] at hre
  have hlt : Real.exp (-(1 / 2)) < Real.exp (1 / 2) :=
    Real.exp_strictMono (by norm_num)
  linarith

end AnalyticQStar

section LieBCHSeries

/-- Inside the open disk `‖z‖ < 2 * π`, the Bernoulli exponential generating series
$\sum_{k=0}^\infty B_k \frac{z^k}{k!}$ converges to `Bernoulli.bernoulliGenKernel 0 z`. -/
theorem bernoulliBCHSeries_hasSum {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ (bernoulli k : ℂ) * z ^ k / (k.factorial : ℂ))
      (Bernoulli.bernoulliGenKernel 0 z) := by
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz
  refine h.congr_fun fun k ↦ ?_
  have ha : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli k) = (bernoulli k : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.bernoulli_eval_zero, eq_ratCast]
  rw [ha]

/-- Uniform lower bound `2 ≤ ‖B_{2m} z^{2m} / (2m)!‖` for all `m ≥ 1` whenever `2π ≤ ‖z‖`. -/
theorem two_le_norm_bernoulliBCHTerm_two_mul {z : ℂ} (hz : 2 * Real.pi ≤ ‖z‖)
    {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ ‖(bernoulli (2 * m) : ℂ) * z ^ (2 * m) / ((2 * m).factorial : ℂ)‖ := by
  have hm0 : m ≠ 0 := by omega
  have hzeta := hasSum_zeta_nat hm0
  have h1_le : (1 : ℝ) ≤
      (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
    have hnonneg : ∀ j : ℕ, j ≠ 1 → 0 ≤ (1 / (j : ℝ) ^ (2 * m)) := fun j _ ↦ by positivity
    have hle := le_hasSum hzeta 1 hnonneg
    simpa only [Nat.cast_one, one_pow, div_one] using hle
  have habs : (1 : ℝ) ≤
      |(1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * m) *
        ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ))| := by
    have hpow2 : (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ (2 * m) / 2 := by
      rw [eq_div_iff (two_ne_zero' ℝ)]
      calc (2 : ℝ) ^ (2 * m - 1) * 2 = (2 : ℝ) ^ (2 * m - 1) * (2 : ℝ) ^ 1 := by rw [pow_one]
        _ = (2 : ℝ) ^ (2 * m - 1 + 1) := (pow_add (2 : ℝ) (2 * m - 1) 1).symm
        _ = (2 : ℝ) ^ (2 * m) := by rw [Nat.sub_add_cancel (by omega)]
    have hid : (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) =
        (-1 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * m) *
          ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ))) := by
      rw [hpow2, mul_pow]
      ring
    have habs1 : (1 : ℝ) ≤
        |(-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)| :=
      h1_le.trans (le_abs_self _)
    rw [hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs1
    exact habs1
  have habs_eq : |(1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * m) *
        ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ))| =
      (1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * m) *
        |(bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (by positivity)]
  rw [habs_eq] at habs
  have hpi_le : (2 : ℝ) ≤ (2 * Real.pi) ^ (2 * m) *
      |(bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)| := by linarith
  have hnorm_eq : ‖(bernoulli (2 * m) : ℂ) * z ^ (2 * m) / ((2 * m).factorial : ℂ)‖ =
      ‖z‖ ^ (2 * m) * |(bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)| := by
    have hcast : (bernoulli (2 * m) : ℂ) / ((2 * m).factorial : ℂ) =
        (((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [mul_div_right_comm, hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      mul_comm]
  rw [hnorm_eq]
  have hpow_le : (2 * Real.pi) ^ (2 * m) ≤ ‖z‖ ^ (2 * m) :=
    pow_le_pow_left₀ (by positivity) hz (2 * m)
  exact hpi_le.trans (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _))

/-- Outside the disk `‖z‖ < 2 * π` (i.e. for `2 * π ≤ ‖z‖`), the Bernoulli BCH generating series
diverges (fails to be `Summable`). -/
theorem bernoulliBCHSeries_not_summable {z : ℂ} (hz : 2 * Real.pi ≤ ‖z‖) :
    ¬ Summable (fun k : ℕ ↦ (bernoulli k : ℂ) * z ^ k / (k.factorial : ℂ)) := by
  intro hsum
  have htend : Filter.Tendsto (fun k : ℕ ↦ (bernoulli k : ℂ) * z ^ k / (k.factorial : ℂ))
      Filter.atTop (nhds 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hsum.tendsto_cofinite_zero
  have hsub : Filter.Tendsto
      (fun m : ℕ ↦ ‖(bernoulli (2 * m) : ℂ) * z ^ (2 * m) / ((2 * m).factorial : ℂ)‖)
      Filter.atTop (nhds 0) := by
    have h2m : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have hnorm := (htend.comp h2m).norm
    simpa only [Function.comp_apply, norm_zero] using hnorm
  rw [Metric.tendsto_atTop] at hsub
  obtain ⟨N, hN⟩ := hsub 1 one_pos
  have hle := two_le_norm_bernoulliBCHTerm_two_mul hz (m := max N 1) (le_max_right N 1)
  have hlt := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith

/-- Sharp convergence-versus-divergence dichotomy for the Bernoulli BCH generating series:
$\sum_{k=0}^\infty B_k \frac{z^k}{k!}$ is summable if and only if $\|z\| < 2\pi$. -/
theorem bernoulliBCHSeries_summable_iff {z : ℂ} :
    Summable (fun k : ℕ ↦ (bernoulli k : ℂ) * z ^ k / (k.factorial : ℂ)) ↔
      ‖z‖ < 2 * Real.pi := by
  refine ⟨fun h ↦ ?_, fun hz ↦ (bernoulliBCHSeries_hasSum hz).summable⟩
  by_contra hnot
  exact bernoulliBCHSeries_not_summable (not_lt.mp hnot) h

/-- Repeated adjoint action on a root/weight vector: if $\mathrm{ad}_X(Y) = c \cdot Y$, then
$\mathrm{ad}_X^k(Y) = c^k \cdot Y$. -/
theorem ad_pow_eq_pow_smul_of_lie_eq_smul {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {X Y : L} {c : R} (hXY : ⁅X, Y⁆ = c • Y) (k : ℕ) :
    ((LieAlgebra.ad R L X ^ k) Y) = c ^ k • Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LieAlgebra.ad_apply, hXY, smul_smul,
      ← pow_succ]

/-- Inside the open disk `‖z‖ < 2 * π`, the Lie-algebraic Bernoulli BCH series along an
eigenvector `Y` with `[X, Y] = z • Y` converges to `Bernoulli.bernoulliGenKernel 0 z • Y`. -/
theorem lieAdBCHSeries_hasSum_of_lie_eq_smul {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [TopologicalSpace L] [ContinuousSMul ℂ L] {X Y : L} {z : ℂ}
    (hXY : ⁅X, Y⁆ = z • Y) (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ ((bernoulli k : ℂ) / (k.factorial : ℂ)) •
      ((LieAlgebra.ad ℂ L X ^ k) Y)) (Bernoulli.bernoulliGenKernel 0 z • Y) := by
  have h := (bernoulliBCHSeries_hasSum hz).smul_const Y
  refine h.congr_fun fun k ↦ ?_
  rw [ad_pow_eq_pow_smul_of_lie_eq_smul hXY k, smul_smul, mul_div_right_comm]

/-- Sharp convergence-versus-divergence dichotomy for the Lie-algebraic Bernoulli BCH series along
any eigenvector `Y` with `[X, Y] = z • Y` separated by a continuous linear functional `φ`:
summability holds iff `‖z‖ < 2 * π`. -/
theorem lieAdBCHSeries_summable_iff_of_lie_eq_smul {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [TopologicalSpace L] [ContinuousSMul ℂ L] {X Y : L} {z : ℂ}
    (hXY : ⁅X, Y⁆ = z • Y) (φ : L →L[ℂ] ℂ) (hφY : φ Y ≠ 0) :
    Summable (fun k : ℕ ↦ ((bernoulli k : ℂ) / (k.factorial : ℂ)) •
      ((LieAlgebra.ad ℂ L X ^ k) Y)) ↔ ‖z‖ < 2 * Real.pi := by
  have hcongr : (fun k : ℕ ↦ ((bernoulli k : ℂ) / (k.factorial : ℂ)) •
      ((LieAlgebra.ad ℂ L X ^ k) Y)) =
      (fun k : ℕ ↦ ((bernoulli k : ℂ) * z ^ k / (k.factorial : ℂ)) • Y) := by
    ext k
    rw [ad_pow_eq_pow_smul_of_lie_eq_smul hXY k, smul_smul, mul_div_right_comm]
  rw [hcongr]
  refine ⟨fun hs ↦ ?_, fun hz ↦ ((bernoulliBCHSeries_hasSum hz).smul_const Y).summable⟩
  have hsφ : Summable (fun k : ℕ ↦
      φ (((bernoulli k : ℂ) * z ^ k / (k.factorial : ℂ)) • Y)) :=
    hs.map φ.toAddMonoidHom φ.continuous
  have hsC : Summable (fun k : ℕ ↦ (bernoulli k : ℂ) * z ^ k / (k.factorial : ℂ)) := by
    have hmul := hsφ.mul_right (φ Y)⁻¹
    refine hmul.congr fun k ↦ ?_
    simp [map_smul, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hφY]
  exact bernoulliBCHSeries_summable_iff.mp hsC

/-- For any $\mathfrak{sl}_2$-triple $(h, e, f)$ in a topological complex Lie algebra with a
continuous linear functional separating $e$, the Bernoulli BCH series along $e$ generated by
$(z/2) h$ converges iff $\|z\| < 2\pi$. -/
theorem sl2Triple_lieAdBCHSeries_summable_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [TopologicalSpace L] [ContinuousSMul ℂ L] {h e f : L}
    (t : IsSl2Triple h e f) (φ : L →L[ℂ] ℂ) (hφe : φ e ≠ 0) (z : ℂ) :
    Summable (fun k : ℕ ↦ ((bernoulli k : ℂ) / (k.factorial : ℂ)) •
      ((LieAlgebra.ad ℂ L ((z / 2) • h) ^ k) e)) ↔ ‖z‖ < 2 * Real.pi := by
  have hze : ⁅(z / 2) • h, e⁆ = z • e := by
    rw [smul_lie, t.lie_h_e_smul (R := ℂ), smul_smul, div_mul_cancel₀ z (two_ne_zero' ℂ)]
  exact lieAdBCHSeries_summable_iff_of_lie_eq_smul hze φ hφe

/-- Sharp convergence-versus-divergence dichotomy on the canonical complex Lie algebra
$\mathfrak{sl}_2(\mathbb{C}) = \mathrm{LieAlgebra.SpecialLinear.sl}\ (\mathrm{Fin}\ 2)\ \mathbb{C}$:
for $h = E_{00} - E_{11}$ and $e = E_{01}$, the Bernoulli BCH series along $e$ generated by
$(z / 2) h$ is summable iff $\|z\| < 2\pi$. -/
theorem sl2_lieAdBCHSeries_summable_iff (z : ℂ) :
    Summable (fun k : ℕ ↦ ((bernoulli k : ℂ) / (k.factorial : ℂ)) •
      ((LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        ((z / 2) • LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)) ^ k)
        (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)))) ↔
      ‖z‖ < 2 * Real.pi := by
  let h : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
    LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)
  let e : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
    LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)
  let f : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
    LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)
  have ht : IsSl2Triple h e f :=
    TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  let φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →L[ℂ] ℂ :=
    { toFun := fun A ↦ (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by
        have h1 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) :=
          (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))
        exact h1.comp continuous_subtype_val }
  have hφe : φ e ≠ 0 := by
    change Matrix.single (0 : Fin 2) 1 (1 : ℂ) 0 1 ≠ 0
    simp
  exact sl2Triple_lieAdBCHSeries_summable_iff ht φ hφe z

/-- Explicit non-nilpotent divergence witness on $\mathfrak{sl}_2(\mathbb{C})$: for
$X = \pi (E_{00} - E_{11})$ and $Y = E_{01}$, $[X, Y] = 2\pi Y$ and the Lie-algebraic Bernoulli
BCH series diverges. -/
theorem sl2_lieAdBCHSeries_not_summable :
    ¬ Summable (fun k : ℕ ↦ ((bernoulli k : ℂ) / (k.factorial : ℂ)) •
      ((LieAlgebra.ad ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        ((Real.pi : ℂ) • LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)) ^ k)
        (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)))) := by
  have hpi : (((2 * Real.pi : ℂ)) / 2) •
        LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) =
      (Real.pi : ℂ) • LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) := by
    congr 1
    ring
  rw [← hpi, sl2_lieAdBCHSeries_summable_iff (2 * Real.pi : ℂ), not_lt]
  have hnorm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    have hcast : (2 * Real.pi : ℂ) = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact hnorm.ge

/-- In the 2-step nilpotent Heisenberg Lie algebra `TauCeti.heisenberg R`, every iterated adjoint
operator $\mathrm{ad}_X^{k+2}$ vanishes identically. -/
theorem heisenberg_ad_pow_add_two_eq_zero {R : Type*} [CommRing R]
    (X Y : TauCeti.heisenberg R) (k : ℕ) :
    ((LieAlgebra.ad R (TauCeti.heisenberg R) X ^ (k + 2)) Y) = 0 := by
  have h2 : ((LieAlgebra.ad R (TauCeti.heisenberg R) X ^ 2) Y) = 0 := by
    rw [sq, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      TauCeti.lie_lie_heisenberg_eq_zero']
  rw [pow_add, mul_apply_eq_comp, h2, map_zero]

/-- In the complex Heisenberg Lie algebra `TauCeti.heisenberg ℂ`, the Bernoulli BCH series
truncates after $k \le 1$ and is therefore unconditionally summable for all $X, Y$. -/
theorem heisenberg_lieAdBCHSeries_summable (X Y : TauCeti.heisenberg ℂ) :
    Summable (fun k : ℕ ↦ ((bernoulli k : ℂ) / (k.factorial : ℂ)) •
      ((LieAlgebra.ad ℂ (TauCeti.heisenberg ℂ) X ^ k) Y)) := by
  refine summable_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ ?_
  have hk2 : 2 ≤ k := by
    rw [Finset.mem_range, not_lt] at hk
    exact hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk2
  rw [add_comm 2 m, heisenberg_ad_pow_add_two_eq_zero, smul_zero]

/-- Compatibility of iterated associative commutators of `lieCoord` generators in
`UniversalEnvelopingAlgebra R L` with iterated Lie-algebra adjoint brackets `ad^k`. -/
theorem lieCoord_ad_pow_eq_lieCoord {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D : ℕ} (b : Fin D → L) (μ ν : Fin D) (k : ℕ) :
    (fun x : UniversalEnvelopingAlgebra R L ↦
        lieCoord (R := R) b μ * x - x * lieCoord b μ)^[k] (lieCoord (R := R) b ν) =
      UniversalEnvelopingAlgebra.ι R ((LieAlgebra.ad R L (b μ) ^ k) (b ν)) := by
  induction k with
  | zero => simp [lieCoord_def]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
      lieCoord_def]
    exact TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
      (AlgHom.id R (UniversalEnvelopingAlgebra R L)) (b μ) ((LieAlgebra.ad R L (b μ) ^ k) (b ν))

end LieBCHSeries

end Papers.arxiv_2301_03108

end
