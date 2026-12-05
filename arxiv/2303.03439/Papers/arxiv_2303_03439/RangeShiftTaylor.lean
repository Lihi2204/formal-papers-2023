module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka, "Synthetic
   aperture imaging of dispersive targets", arXiv:2303.03439 (v1),
   https://arxiv.org/abs/2303.03439v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2303_03439.Defs

/-!
# Range-Shift Kernel Decomposition and Quadratic Taylor Approximation

Formalization of Subsection 4.1 (Equations (15)–(21)) of Kim and Tsogka (`arXiv:2303.03439v1`):
evenness and uniform upper bound of the Dirichlet-type kernel `Ψ_r^M(Y)`, geometric exponential sum
identity, finite summation by parts, representation of `A(Y)` and even/odd decomposition of
`|A(Y)|^2`, second-order Taylor expansion of `|A(Y)|^2` about `Y = 0`, and optimality of the
critical-point range-shift estimator `Ŷ = -3(M - 1) α₁ / α₂`.

## Main declarations

- `Papers.arxiv_2303_03439.dirichletRangeKernel_neg`,
  `Papers.arxiv_2303_03439.dirichletRangeKernel_zero`,
  `Papers.arxiv_2303_03439.abs_dirichletRangeKernel_le`,
  `Papers.arxiv_2303_03439.geometric_exp_sum_eq_dirichlet`:
  geometric exponential sum and properties of `Ψ_r^M(Y)`.
- `Papers.arxiv_2303_03439.sum_mul_eq_sum_reflectivityDiff`,
  `Papers.arxiv_2303_03439.fin_sum_by_parts`,
  `Papers.arxiv_2303_03439.rescaledRangeKernel_eq_sum_dirichlet`,
  `Papers.arxiv_2303_03439.normSq_rescaledRangeKernel_eq`:
  summation by parts and even/odd decomposition of `|A(Y)|^2`.
- `Papers.arxiv_2303_03439.normSq_rescaledRangeKernel_taylor_isBigO`,
  `Papers.arxiv_2303_03439.rangeShiftEstimate_is_critical_point`,
  `Papers.arxiv_2303_03439.rangeShiftEstimate_is_global_max`:
  second-order Taylor expansion of `|A(Y)|^2` and critical-point estimator `Ŷ`.

## Source correspondence

- `KimTsogka-2023-arXiv.tex` Subsection 4.1, Equations (15)–(21)
  (lines 506–568).

## Formalization Notes

- Equation (17) in the source prints a minus sign instead of a plus sign before the `Δu` sum in
  the summation-by-parts identity; `fin_sum_by_parts` states the exact identity with `+ ∑ r`.
- Equations (18)–(21) in the source write `Δϱ_m = ϱ_{m+1} - ϱ_m` with `ϱ_0 ≡ 0` while keeping
  index `m` instead of backward difference `Δϱ_m = ϱ_m - ϱ_{m-1}`, omit the conjugate on
  `Δϱ_m` in `α₁`, and print a non-symmetric quartic polynomial in `α₂`;
  `rescaledRangeKernel_eq_sum_dirichlet`, `normSq_rescaledRangeKernel_eq`, and
  `normSq_rescaledRangeKernel_taylor_isBigO` use the exact expressions from `Defs.lean`.
-/

public section

namespace Papers.arxiv_2303_03439

open Complex Real Filter Asymptotics

/-! ### Dirichlet-type summation-by-parts kernel `Ψ_r^M(Y)` (Equations (15)–(16)) -/

/-- The Dirichlet-type kernel `Ψ_r^M(Y)` is an even function of `Y`. -/
theorem dirichletRangeKernel_neg (M r : ℕ) (Y : ℝ) :
    dirichletRangeKernel M r (-Y) = dirichletRangeKernel M r Y := by
  simp only [dirichletRangeKernel_def, neg_div, Real.sin_neg, Real.cos_neg, neg_eq_zero, mul_neg]
  by_cases h : Real.sin (Y / ((M : ℝ) - 1)) = 0
  · simp [h]
  · simp [h, div_neg]

/-- At `Y = 0`, `Ψ_r^M(0) = M - r`. -/
@[simp]
theorem dirichletRangeKernel_zero (M r : ℕ) :
    dirichletRangeKernel M r 0 = (M : ℝ) - (r : ℝ) := by
  simp [dirichletRangeKernel_def]

private lemma exp_I_mul_ofReal_eq (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma filter_fin_le_eq {M : ℕ} (m : Fin M) :
    Finset.univ.filter (fun j : Fin M ↦ m ≤ j) =
      Finset.univ.filter (fun j : Fin M ↦ (m : ℕ) ≤ (j : ℕ)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.le_iff_val_le_val

private lemma sum_fin_ge_eq_range {α : Type*} [AddCommMonoid α] {M : ℕ} (r : ℕ) (hr : r ≤ M)
    (f : Fin M → α) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ r ≤ (m : ℕ)), f m) =
      ∑ j : Fin (M - r), f ⟨r + j.1, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun (j : Fin (M - r)) _ ↦ (⟨r + j.1, by omega⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Nat.le_add_right r j.1⟩
  · intro j₁ _ j₂ _ h; have h' := congrArg Fin.val h; dsimp at h'; ext; omega
  · intro m hm; rw [Finset.mem_filter] at hm
    refine ⟨⟨(m : ℕ) - r, by omega⟩, Finset.mem_univ _, ?_⟩; ext; dsimp; omega
  · intro _ _; rfl

private lemma sum_fin_ge_eq_range' {α : Type*} [AddCommMonoid α] {M : ℕ} (r : ℕ) (hr : r ≤ M)
    (f : Fin M → α) (g : ℕ → α) (hg : ∀ j (hj : j < M - r), f ⟨r + j, by omega⟩ = g j) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ r ≤ (m : ℕ)), f m) =
      ∑ j ∈ Finset.range (M - r), g j := by
  symm
  refine Finset.sum_bij (fun j hj ↦ (⟨r + j, by rw [Finset.mem_range] at hj; omega⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Nat.le_add_right r j⟩
  · intro j₁ _ j₂ _ h; have h' := congrArg Fin.val h; dsimp at h'; omega
  · intro m hm; rw [Finset.mem_filter] at hm
    refine ⟨(m : ℕ) - r, Finset.mem_range.mpr (by omega), ?_⟩; ext; dsimp; omega
  · intro j hj
    exact (hg j (Finset.mem_range.mp hj)).symm

private lemma shifted_geom_sum_eq (K : ℕ) (δ : ℝ) :
    ∑ j ∈ Finset.range K, Complex.exp (Complex.I * ((-((K : ℝ) - 1) + 2 * (j : ℝ)) * δ)) =
      if Real.sin δ = 0 then (((K : ℝ) * Real.cos δ ^ (K - 1) : ℝ) : ℂ)
      else ((Real.sin ((K : ℝ) * δ) / Real.sin δ : ℝ) : ℂ) := by
  cases K with
  | zero => simp
  | succ k =>
    by_cases hsin : Real.sin δ = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsin))]
      have hexp2 : Complex.exp (Complex.I * (2 * (δ : ℂ))) = 1 := by
        have h2 : (2 * (δ : ℂ)) = ((2 * δ : ℝ) : ℂ) := by push_cast; ring
        have hcs : Real.cos δ ^ 2 = 1 := by
          have := Real.cos_sq_add_sin_sq δ
          rw [hsin] at this
          nlinarith
        rw [h2, exp_I_mul_ofReal_eq, Real.cos_two_mul, Real.sin_two_mul, hsin, hcs]
        norm_num
      have hexp_neg : Complex.exp (Complex.I * (-((k : ℂ)) * δ)) = ((Real.cos δ : ℂ)) ^ k := by
        have h1 : Complex.exp (Complex.I * (-((k : ℂ)) * δ)) =
            (Complex.exp (Complex.I * ((-δ : ℝ) : ℂ))) ^ k := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [h1, exp_I_mul_ofReal_eq]; simp [hsin]
      have hterm :
          ∀ j ∈ Finset.range (k + 1),
            Complex.exp (Complex.I * ((-(((k + 1 : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) * δ)) =
              ((Real.cos δ : ℂ)) ^ k := by
        intro j _
        have hsplit :
            Complex.exp (Complex.I * ((-(((k + 1 : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) * δ)) =
              Complex.exp (Complex.I * (-((k : ℂ)) * δ)) *
                (Complex.exp (Complex.I * (2 * (δ : ℂ)))) ^ j := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hsplit, hexp_neg, hexp2, one_pow, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsin h))]
      set w : ℂ := Complex.exp (Complex.I * (2 * (δ : ℂ)))
      have hgeom : (∑ j ∈ Finset.range (k + 1), w ^ j) * (w - 1) = w ^ (k + 1) - 1 :=
        geom_sum_mul w (k + 1)
      have hsum_rewrite :
          ∑ j ∈ Finset.range (k + 1),
              Complex.exp (Complex.I * ((-(((k + 1 : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) * δ)) =
            Complex.exp (Complex.I * (-((k : ℂ)) * δ)) * ∑ j ∈ Finset.range (k + 1), w ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have hId1 :
          Complex.exp (Complex.I * (-((k : ℂ)) * δ)) * (w - 1) =
            Complex.exp (Complex.I * (δ : ℂ)) *
              Complex.exp (Complex.I * (-((k : ℂ)) * δ)) *
              (2 * Complex.I * (Real.sin δ : ℂ)) := by
        have h2sin : (2 * Complex.I * (Real.sin δ : ℂ)) =
            Complex.exp (Complex.I * (δ : ℂ)) - Complex.exp (Complex.I * ((-δ : ℝ) : ℂ)) := by
          rw [exp_I_mul_ofReal_eq, exp_I_mul_ofReal_eq, Real.cos_neg, Real.sin_neg]; push_cast; ring
        have h1 : Complex.exp (Complex.I * (-((k : ℂ)) * δ)) * w =
            Complex.exp (Complex.I * (δ : ℂ)) * Complex.exp (Complex.I * (-((k : ℂ)) * δ)) *
              Complex.exp (Complex.I * (δ : ℂ)) := by
          dsimp [w]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        have h2 : Complex.exp (Complex.I * (-((k : ℂ)) * δ)) * 1 =
            Complex.exp (Complex.I * (δ : ℂ)) * Complex.exp (Complex.I * (-((k : ℂ)) * δ)) *
              Complex.exp (Complex.I * ((-δ : ℝ) : ℂ)) := by
          rw [mul_one, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [h2sin, mul_sub, mul_sub, h1, h2]
      have hId2 :
          Complex.exp (Complex.I * (-(((k + 1 : ℕ) : ℂ)) * δ)) * (w ^ (k + 1) - 1) =
            2 * Complex.I * (Real.sin (((k + 1 : ℕ) : ℝ) * δ) : ℂ) := by
        have h2sinK : (2 * Complex.I * (Real.sin (((k + 1 : ℕ) : ℝ) * δ) : ℂ)) =
            Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℝ) * δ : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((-(((k + 1 : ℕ) : ℝ) * δ) : ℝ) : ℂ)) := by
          rw [exp_I_mul_ofReal_eq, exp_I_mul_ofReal_eq, Real.cos_neg, Real.sin_neg]; push_cast; ring
        rw [h2sinK]; dsimp [w]
        rw [mul_sub, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_one]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      have hexp_step :
          Complex.exp (Complex.I * (δ : ℂ)) *
              Complex.exp (Complex.I * (-(((k + 1 : ℕ) : ℂ)) * δ)) =
            Complex.exp (Complex.I * (-((k : ℂ)) * δ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hprod :
          Complex.exp (Complex.I * (δ : ℂ)) *
              ((∑ j ∈ Finset.range (k + 1),
                  Complex.exp (Complex.I * ((-(((k + 1 : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) * δ))) *
                (2 * Complex.I * (Real.sin δ : ℂ))) =
            Complex.exp (Complex.I * (δ : ℂ)) *
              (2 * Complex.I * (Real.sin (((k + 1 : ℕ) : ℝ) * δ) : ℂ)) := by
        calc
          Complex.exp (Complex.I * (δ : ℂ)) *
              ((∑ j ∈ Finset.range (k + 1),
                  Complex.exp (Complex.I * ((-(((k + 1 : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) * δ))) *
                (2 * Complex.I * (Real.sin δ : ℂ)))
            = (∑ j ∈ Finset.range (k + 1), w ^ j) *
                (Complex.exp (Complex.I * (δ : ℂ)) *
                  Complex.exp (Complex.I * (-((k : ℂ)) * δ)) *
                  (2 * Complex.I * (Real.sin δ : ℂ))) := by
              rw [hsum_rewrite]; ring
          _ = (∑ j ∈ Finset.range (k + 1), w ^ j) *
                (Complex.exp (Complex.I * (-((k : ℂ)) * δ)) * (w - 1)) := by
              rw [← hId1]
          _ = ((∑ j ∈ Finset.range (k + 1), w ^ j) * (w - 1)) *
                Complex.exp (Complex.I * (-((k : ℂ)) * δ)) := by ring
          _ = (w ^ (k + 1) - 1) * Complex.exp (Complex.I * (-((k : ℂ)) * δ)) := by
              rw [hgeom]
          _ = Complex.exp (Complex.I * (δ : ℂ)) *
                (Complex.exp (Complex.I * (-(((k + 1 : ℕ) : ℂ)) * δ)) * (w ^ (k + 1) - 1)) := by
              rw [← hexp_step]; ring
          _ = Complex.exp (Complex.I * (δ : ℂ)) *
                (2 * Complex.I * (Real.sin (((k + 1 : ℕ) : ℝ) * δ) : ℂ)) := by rw [hId2]
      have hprod' := mul_left_cancel₀ (Complex.exp_ne_zero _) hprod
      rw [Complex.ofReal_div]
      refine (eq_div_iff (Complex.ofReal_ne_zero.mpr hsin)).mpr ?_
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
      calc
        (2 * Complex.I) *
            ((∑ j ∈ Finset.range (k + 1),
                Complex.exp (Complex.I * ((-(((k + 1 : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) * δ))) *
              (Real.sin δ : ℂ))
          = (∑ j ∈ Finset.range (k + 1),
                Complex.exp (Complex.I * ((-(((k + 1 : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) * δ))) *
              (2 * Complex.I * (Real.sin δ : ℂ)) := by ring
        _ = 2 * Complex.I * (Real.sin (((k + 1 : ℕ) : ℝ) * δ) : ℂ) := hprod'

private lemma tail_exp_sum_eq (M r : ℕ) (hM : 2 ≤ M) (hr : r ≤ M) (Y : ℝ) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ r ≤ (m : ℕ)),
        Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y))) =
      Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1))) *
        if Real.sin (Y / ((M : ℝ) - 1)) = 0 then
          ((((M : ℝ) - (r : ℝ)) * Real.cos (Y / ((M : ℝ) - 1)) ^ (M - r - 1) : ℝ) : ℂ)
        else
          ((Real.sin (((M : ℝ) - (r : ℝ)) * Y / ((M : ℝ) - 1)) /
            Real.sin (Y / ((M : ℝ) - 1)) : ℝ) : ℂ) := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
  rw [sum_fin_ge_eq_range' r hr _
    (fun j ↦ Complex.exp (Complex.I * ((-1 + 2 * ((r + j : ℕ) : ℝ) / ((M : ℝ) - 1)) * Y)))
    (fun j _ ↦ by simp)]
  have hfactor :
      (∑ j ∈ Finset.range (M - r),
          Complex.exp (Complex.I * ((-1 + 2 * ((r + j : ℕ) : ℝ) / ((M : ℝ) - 1)) * Y))) =
        Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1))) *
          ∑ j ∈ Finset.range (M - r),
            Complex.exp (Complex.I * ((-(((M - r : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) *
              (Y / ((M : ℝ) - 1)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_add]; congr 1
    have hreal :
        (-1 + 2 * ((r + j : ℕ) : ℝ) / ((M : ℝ) - 1)) * Y =
          (r : ℝ) * Y / ((M : ℝ) - 1) +
            (-(((M - r : ℕ) : ℝ) - 1) + 2 * (j : ℝ)) * (Y / ((M : ℝ) - 1)) := by
      rw [Nat.cast_sub hr, Nat.cast_add]; field_simp [hM1]; ring
    rw [← mul_add]
    congr 1
    exact_mod_cast hreal
  rw [hfactor]
  have hdiv : ((Y : ℂ) / (((M : ℝ) : ℂ) - 1)) = ((Y / ((M : ℝ) - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  rw [hdiv]
  rw [shifted_geom_sum_eq (M - r) (Y / ((M : ℝ) - 1)), Nat.cast_sub hr]
  congr 1
  by_cases hsin : Real.sin (Y / ((M : ℝ) - 1)) = 0
  · simp [hsin]
  · simp only [hsin, ↓reduceIte, mul_div_assoc]

/-- Geometric exponential sum identity (Equation (15) of Kim and Tsogka):
`∑_{m=r}^{M-1} exp(i (-1 + 2 m / (M - 1)) Y) = exp(i r Y / (M - 1)) Ψ_r^M(Y)`. -/
theorem geometric_exp_sum_eq_dirichlet {M r : ℕ} (hM : 2 ≤ M) (hr : r ≤ M) (Y : ℝ) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ r ≤ (m : ℕ)),
        Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y))) =
      Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1))) *
        (dirichletRangeKernel M r Y : ℂ) := by
  rw [tail_exp_sum_eq M r hM hr Y, dirichletRangeKernel_def]
  congr 1
  by_cases hsin : Real.sin (Y / ((M : ℝ) - 1)) = 0
  · simp [hsin]
  · simp [hsin]

/-- Uniform upper bound `|Ψ_r^M(Y)| ≤ M - r` (attained at `Y = 0`). -/
theorem abs_dirichletRangeKernel_le {M r : ℕ} (hr : r ≤ M) (Y : ℝ) :
    |dirichletRangeKernel M r Y| ≤ (M : ℝ) - (r : ℝ) := by
  by_cases hM : M < 2
  · interval_cases M
    · interval_cases r; simp [dirichletRangeKernel_def]
    · interval_cases r <;> simp [dirichletRangeKernel_def]
  · push Not at hM
    have hsum := geometric_exp_sum_eq_dirichlet hM hr Y
    have hexp1 : ‖Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1)))‖ = 1 := by
      have h : ((r : ℝ) * Y / ((M : ℝ) - 1) : ℂ) =
          (((r : ℝ) * Y / ((M : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [h]; exact Complex.norm_exp_I_mul_ofReal _
    have hnorm :
        ‖Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1))) *
            (dirichletRangeKernel M r Y : ℂ)‖ = |dirichletRangeKernel M r Y| := by
      rw [norm_mul, hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, ← hsum]
    calc
      ‖∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ r ≤ (m : ℕ)),
          Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y))‖
        ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ r ≤ (m : ℕ)),
            ‖Complex.exp (Complex.I * ((-1 + 2 * (m : ℝ) / ((M : ℝ) - 1)) * Y))‖ :=
          norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range (M - r), (1 : ℝ) := by
        rw [sum_fin_ge_eq_range' r hr _ (fun _ ↦ (1 : ℝ)) (fun j _ ↦ by
          have h : ((-1 + 2 * ((r + j : ℕ) : ℝ) / ((M : ℝ) - 1)) * Y : ℂ) =
              (((-1 + 2 * ((r + j : ℕ) : ℝ) / ((M : ℝ) - 1)) * Y : ℝ) : ℂ) := by
            push_cast; rfl
          rw [h]; exact Complex.norm_exp_I_mul_ofReal _)]
      _ = (M : ℝ) - (r : ℝ) := by simp [Nat.cast_sub hr]

/-! ### Summation by parts and `|A(Y)|^2` decomposition (Equations (17)–(19)) -/

private lemma sum_reflectivityDiff_le {M : ℕ} (u : Fin M → ℂ) (m : Fin M) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ r ≤ m), reflectivityDiff u r) = u m := by
  obtain ⟨k, hk⟩ := m
  induction k with
  | zero =>
    have hfilt : Finset.univ.filter (fun r : Fin M ↦ r ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      rw [Fin.le_iff_val_le_val]; dsimp; omega
    rw [hfilt, Finset.sum_singleton, reflectivityDiff_zero u hk]
  | succ k ih =>
    have hk' : k < M := by omega
    have hfilt :
        Finset.univ.filter (fun r : Fin M ↦ r ≤ ⟨k + 1, hk⟩) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun r : Fin M ↦ r ≤ ⟨k, hk'⟩)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; dsimp; omega
    have hnotmem :
        (⟨k + 1, hk⟩ : Fin M) ∉ Finset.univ.filter (fun r : Fin M ↦ r ≤ ⟨k, hk'⟩) := by
      rw [Finset.mem_filter, Fin.le_iff_val_le_val]; dsimp; omega
    rw [hfilt, Finset.sum_insert hnotmem, ih hk', reflectivityDiff_succ u k hk]; ring

/-- Abel summation by parts expressed via the backward difference `reflectivityDiff` (`Δu_r`). -/
theorem sum_mul_eq_sum_reflectivityDiff {M : ℕ} (u v : Fin M → ℂ) :
    ∑ m : Fin M, u m * v m =
      ∑ r : Fin M, reflectivityDiff u r *
        ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ r ≤ m), v m := by
  have h1 :
      ∑ m : Fin M, u m * v m =
        ∑ m : Fin M,
          ∑ r : Fin M, if r ≤ m then reflectivityDiff u r * v m else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sum_reflectivityDiff_le u m, Finset.sum_mul, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]

/-- Finite summation by parts identity (Equation (17) of Kim and Tsogka, with the corrected
plus sign on the `Δu` sum):
`∑_{m=0}^{M-1} u_m v_m = u_0 ∑_{m=0}^{M-1} v_m +
  ∑_{r=0}^{M-2} (u_{r+1} - u_r) ∑_{m=r+1}^{M-1} v_m`. -/
theorem fin_sum_by_parts {M : ℕ} (hM : 0 < M) (u v : Fin M → ℂ) :
    ∑ m : Fin M, u m * v m =
      u ⟨0, hM⟩ * (∑ m : Fin M, v m) +
        ∑ r : Fin M,
          if h : (r : ℕ) + 1 < M then
            (u ⟨(r : ℕ) + 1, h⟩ - u r) *
              ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ (r : ℕ) + 1 ≤ (m : ℕ)), v m
          else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [sum_mul_eq_sum_reflectivityDiff, Fin.sum_univ_succ]
  have hzero : (0 : Fin (k + 1)) = ⟨0, hM⟩ := rfl
  rw [hzero, reflectivityDiff_zero u hM]
  have hfilt0 :
      Finset.univ.filter (fun m : Fin (k + 1) ↦ (⟨0, hM⟩ : Fin (k + 1)) ≤ m) = Finset.univ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _
  rw [hfilt0, add_left_cancel_iff, Fin.sum_univ_castSucc]
  have hlast : ¬((Fin.last k : Fin (k + 1)) : ℕ) + 1 < Nat.succ k := by simp
  rw [dite_eq_right hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hilt : ((i.castSucc : Fin (k + 1)) : ℕ) + 1 < Nat.succ k := by simp [i.isLt]
  rw [dite_eq_left hilt]
  have hsucc : (⟨((i.castSucc : Fin (k + 1)) : ℕ) + 1, hilt⟩ : Fin (k + 1)) = i.succ := by
    ext; simp
  have hdiff : reflectivityDiff u i.succ = u i.succ - u i.castSucc := by
    rw [← hsucc]; exact reflectivityDiff_succ u i.1 (Nat.succ_lt_succ i.isLt)
  rw [hsucc, hdiff, filter_fin_le_eq i.succ]
  simp

/-- Summation-by-parts representation of `A(Y)` in terms of the Dirichlet-type kernels `Ψ_m^M(Y)`
(Equation (18) of Kim and Tsogka, using backward differences `reflectivityDiff`). -/
theorem rescaledRangeKernel_eq_sum_dirichlet {M : ℕ} (hM : 2 ≤ M) (ϱ : Fin M → ℂ) (Y : ℝ) :
    rescaledRangeKernel ϱ Y =
      ∑ m : Fin M,
        reflectivityDiff ϱ m *
          Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1))) *
          (dirichletRangeKernel M (m : ℕ) Y : ℂ) := by
  rw [rescaledRangeKernel_def, sum_mul_eq_sum_reflectivityDiff]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [filter_fin_le_eq r, geometric_exp_sum_eq_dirichlet hM (le_of_lt r.isLt) Y, mul_assoc]

private lemma sum_fin_pairs {M : ℕ} (f : Fin M → Fin M → ℝ) :
    ∑ m : Fin M, ∑ r : Fin M, f m r =
      (∑ m : Fin M, f m m) +
        ∑ m : Fin M, ∑ r : Fin M, if m < r then f m r + f r m else 0 := by
  have htrich :
      ∀ m r : Fin M,
        f m r =
          (if m = r then f m r else 0) +
            ((if m < r then f m r else 0) + (if r < m then f m r else 0)) := by
    intro m r
    rcases lt_trichotomy m r with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ne_of_lt hlt h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_gt hlt h))]
      ring
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ne_of_gt hgt h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_gt hgt h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt))]
      ring
  have hsplit :
      (∑ m : Fin M, ∑ r : Fin M, f m r) =
        ∑ m : Fin M, ∑ r : Fin M,
          ((if m = r then f m r else 0) +
            ((if m < r then f m r else 0) + (if r < m then f m r else 0))) :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ htrich m r
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  have hdiag :
      (∑ m : Fin M, ∑ r : Fin M, if m = r then f m r else 0) = ∑ m : Fin M, f m m :=
    Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_ite_eq Finset.univ m]; simp
  have hlower :
      (∑ m : Fin M, ∑ r : Fin M, if r < m then f m r else 0) =
        ∑ m : Fin M, ∑ r : Fin M, if m < r then f r m else 0 := Finset.sum_comm
  rw [hdiag, hlower, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hmr : m < r
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmr)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmr)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmr))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmr h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hmr h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hmr h)), add_zero]

private lemma normSq_sum_eq_diag_add_offDiag {M : ℕ} (z : Fin M → ℂ) :
    Complex.normSq (∑ m : Fin M, z m) =
      (∑ m : Fin M, Complex.normSq (z m)) +
        2 * ∑ m : Fin M, ∑ r : Fin M, if m < r then (starRingEnd ℂ (z m) * z r).re else 0 := by
  have hnormSq :
      Complex.normSq (∑ m : Fin M, z m) =
        ∑ m : Fin M, ∑ r : Fin M, (starRingEnd ℂ (z m) * z r).re := by
    have hmul :
        ((Complex.normSq (∑ m : Fin M, z m) : ℝ) : ℂ) =
          (∑ m : Fin M, z m) * starRingEnd ℂ (∑ r : Fin M, z r) := by rw [Complex.mul_conj]
    have hre := congrArg Complex.re hmul
    simp only [Complex.ofReal_re, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_comm]
  rw [hnormSq, sum_fin_pairs]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_comm, Complex.mul_conj]; simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hmr : m < r
    · simp only [hmr, ↓reduceIte]
      have hconj : starRingEnd ℂ (starRingEnd ℂ (z r) * z m) = starRingEnd ℂ (z m) * z r := by
        simp [mul_comm]
      have hre := congrArg Complex.re hconj
      simp only [Complex.conj_re] at hre
      rw [hre]; ring
    · simp [hmr]

/-- Modulus-squared decomposition of `|A(Y)|^2` (, Equation (19) of Kim
and Tsogka), splitting `|A(Y)|^2` into two even sums and an odd sine sum in `Y`. -/
theorem normSq_rescaledRangeKernel_eq {M : ℕ} (hM : 2 ≤ M) (ϱ : Fin M → ℂ) (Y : ℝ) :
    Complex.normSq (rescaledRangeKernel ϱ Y) =
      (∑ m : Fin M, Complex.normSq (reflectivityDiff ϱ m) *
        (dirichletRangeKernel M (m : ℕ) Y) ^ 2) +
      2 * (∑ m : Fin M, ∑ r : Fin M,
        if m < r then
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
            Real.cos (((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * Y) *
            dirichletRangeKernel M (m : ℕ) Y * dirichletRangeKernel M (r : ℕ) Y
        else 0) -
      2 * (∑ m : Fin M, ∑ r : Fin M,
        if m < r then
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im *
            Real.sin (((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * Y) *
            dirichletRangeKernel M (m : ℕ) Y * dirichletRangeKernel M (r : ℕ) Y
        else 0) := by
  rw [rescaledRangeKernel_eq_sum_dirichlet hM ϱ Y, normSq_sum_eq_diag_add_offDiag]
  have hdiag :
      (∑ m : Fin M,
          Complex.normSq
            (reflectivityDiff ϱ m *
              Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1))) *
              (dirichletRangeKernel M (m : ℕ) Y : ℂ))) =
        ∑ m : Fin M, Complex.normSq (reflectivityDiff ϱ m) *
          (dirichletRangeKernel M (m : ℕ) Y) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp1 : ‖Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1)))‖ = 1 := by
      have h : ((m : ℝ) * Y / ((M : ℝ) - 1) : ℂ) =
          (((m : ℝ) * Y / ((M : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [h]; exact Complex.norm_exp_I_mul_ofReal _
    rw [Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_eq_norm_sq (Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1)))),
      hexp1, one_pow, mul_one, Complex.normSq_ofReal]; ring
  have hoff :
      (∑ m : Fin M, ∑ r : Fin M,
          if m < r then
            (starRingEnd ℂ
                (reflectivityDiff ϱ m *
                  Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1))) *
                  (dirichletRangeKernel M (m : ℕ) Y : ℂ)) *
              (reflectivityDiff ϱ r *
                Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1))) *
                (dirichletRangeKernel M (r : ℕ) Y : ℂ))).re
          else 0) =
        (∑ m : Fin M, ∑ r : Fin M,
          if m < r then
            (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
              Real.cos (((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * Y) *
              dirichletRangeKernel M (m : ℕ) Y * dirichletRangeKernel M (r : ℕ) Y
          else 0) -
        (∑ m : Fin M, ∑ r : Fin M,
          if m < r then
            (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im *
              Real.sin (((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * Y) *
              dirichletRangeKernel M (m : ℕ) Y * dirichletRangeKernel M (r : ℕ) Y
          else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hmr : m < r
    · simp only [hmr, ↓reduceIte]
      set w : ℂ := starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r
      set α : ℝ := ((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * Y
      set ψm : ℝ := dirichletRangeKernel M (m : ℕ) Y
      set ψr : ℝ := dirichletRangeKernel M (r : ℕ) Y
      have hconj_exp :
          starRingEnd ℂ (Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1)))) =
            Complex.exp (Complex.I * (-((m : ℝ) * Y / ((M : ℝ) - 1)))) := by
        rw [← Complex.exp_conj]; simp
      have hprod :
          starRingEnd ℂ
              (reflectivityDiff ϱ m *
                Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1))) * (ψm : ℂ)) *
            (reflectivityDiff ϱ r *
              Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1))) * (ψr : ℂ)) =
            w * Complex.exp (Complex.I * (α : ℂ)) * ((ψm * ψr : ℝ) : ℂ) := by
        simp only [map_mul, Complex.conj_ofReal, hconj_exp]
        have hexp :
            Complex.exp (Complex.I * (-((m : ℝ) * Y / ((M : ℝ) - 1)))) *
                Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1))) =
              Complex.exp (Complex.I * (α : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; dsimp [α]; push_cast; ring
        calc
          starRingEnd ℂ (reflectivityDiff ϱ m) *
                Complex.exp (Complex.I * (-((m : ℝ) * Y / ((M : ℝ) - 1)))) * (ψm : ℂ) *
              (reflectivityDiff ϱ r *
                Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1))) * (ψr : ℂ))
            = (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r) *
                (Complex.exp (Complex.I * (-((m : ℝ) * Y / ((M : ℝ) - 1)))) *
                  Complex.exp (Complex.I * ((r : ℝ) * Y / ((M : ℝ) - 1)))) *
                ((ψm : ℂ) * (ψr : ℂ)) := by ring
          _ = w * Complex.exp (Complex.I * (α : ℂ)) * ((ψm * ψr : ℝ) : ℂ) := by
              rw [hexp, ← Complex.ofReal_mul]
      rw [hprod, exp_I_mul_ofReal_eq]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        add_zero, sub_zero]
      ring
    · simp [hmr]
  rw [hdiag, hoff]; ring

/-- The first two sums in `normSq_rescaledRangeKernel_eq` (Equation (19)) are even functions of
`Y`, while the third sum is an odd function of `Y` (`KimTsogka-2023-arXiv.tex` lines 544–546). -/
theorem normSq_rescaledRangeKernel_even_odd_parts {M : ℕ} (ϱ : Fin M → ℂ) (Y : ℝ) :
    (∑ m : Fin M, Complex.normSq (reflectivityDiff ϱ m) *
        (dirichletRangeKernel M (m : ℕ) (-Y)) ^ 2 =
      ∑ m : Fin M, Complex.normSq (reflectivityDiff ϱ m) *
        (dirichletRangeKernel M (m : ℕ) Y) ^ 2) ∧
    (∑ m : Fin M, ∑ r : Fin M,
        (if m < r then
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
            Real.cos (((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * (-Y)) *
            dirichletRangeKernel M (m : ℕ) (-Y) * dirichletRangeKernel M (r : ℕ) (-Y)
        else 0) =
      ∑ m : Fin M, ∑ r : Fin M,
        if m < r then
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
            Real.cos (((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * Y) *
            dirichletRangeKernel M (m : ℕ) Y * dirichletRangeKernel M (r : ℕ) Y
        else 0) ∧
    (∑ m : Fin M, ∑ r : Fin M,
        (if m < r then
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im *
            Real.sin (((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * (-Y)) *
            dirichletRangeKernel M (m : ℕ) (-Y) * dirichletRangeKernel M (r : ℕ) (-Y)
        else 0) =
      -(∑ m : Fin M, ∑ r : Fin M,
        if m < r then
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im *
            Real.sin (((r : ℝ) - (m : ℝ)) / ((M : ℝ) - 1) * Y) *
            dirichletRangeKernel M (m : ℕ) Y * dirichletRangeKernel M (r : ℕ) Y
        else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dirichletRangeKernel_neg]
  · simp [dirichletRangeKernel_neg, mul_neg, Real.cos_neg]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hmr : m < r <;> simp [hmr, dirichletRangeKernel_neg, mul_neg, Real.sin_neg]

/-! ### Second-order Taylor expansion of `|A(Y)|^2` and critical point `Ŷ` (Equations (20)–(21)) -/

private lemma isBigO_cube_of_hasDerivAt_three {f f' f'' : ℝ → ℝ} {f'''₀ : ℝ}
    (hf : ∀ᶠ x in nhds 0, HasDerivAt f (f' x) x)
    (hf' : ∀ᶠ x in nhds 0, HasDerivAt f' (f'' x) x)
    (hf'' : HasDerivAt f'' f'''₀ 0) :
    (fun x ↦ f x - (f 0 + f' 0 * x + f'' 0 / 2 * x ^ 2)) =O[nhds 0] (fun x ↦ x ^ 3) := by
  have h2 := hf''.isBigO_sub
  rw [Asymptotics.isBigO_iff] at h2 ⊢
  obtain ⟨C, hC⟩ := h2
  have hev := (hf.and (hf'.and hC))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hball⟩ := hev
  refine ⟨max C 0, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδpos, fun x hx ↦ ?_⟩
  have hC' : 0 ≤ max C 0 := le_max_right C 0
  have huIcc_sub : ∀ t ∈ Set.uIcc (0 : ℝ) x, dist t 0 < δ := by
    intro t ht; rw [Real.dist_eq, sub_zero] at hx ⊢; rw [Set.mem_uIcc] at ht
    rcases ht with ⟨ht0, htx⟩ | ⟨htx, ht0⟩
    · rw [abs_of_nonneg ht0]; exact lt_of_le_of_lt (htx.trans (le_abs_self x)) hx
    · rw [abs_of_nonpos ht0]; have := (abs_of_nonpos (htx.trans ht0)).symm; linarith
  have habs_le : ∀ t ∈ Set.uIcc (0 : ℝ) x, |t| ≤ |x| := by
    intro t ht; rw [Set.mem_uIcc] at ht
    rcases ht with ⟨ht0, htx⟩ | ⟨htx, ht0⟩
    · rw [abs_of_nonneg ht0]; exact htx.trans (le_abs_self x)
    · rw [abs_of_nonpos ht0, abs_of_nonpos (htx.trans ht0)]; linarith
  set g₁ : ℝ → ℝ := fun t ↦ f' t - (f' 0 + f'' 0 * t)
  set g₁' : ℝ → ℝ := fun t ↦ f'' t - f'' 0
  have hg₁_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivWithinAt g₁ (g₁' t) (Set.uIcc 0 x) t := by
    intro t ht; obtain ⟨_, hft', _⟩ := hball (huIcc_sub t ht)
    have hlin : HasDerivAt (fun s : ℝ ↦ f' 0 + f'' 0 * s) (f'' 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (f'' 0)).const_add (f' 0)
    exact (hft'.sub hlin).hasDerivWithinAt
  have hg₁_bound : ∀ t ∈ Set.uIcc (0 : ℝ) x, ‖g₁' t‖ ≤ max C 0 * |x| := by
    intro t ht; obtain ⟨_, _, hCt⟩ := hball (huIcc_sub t ht)
    rw [sub_zero, Real.norm_eq_abs] at hCt; rw [Real.norm_eq_abs]
    exact hCt.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg t)).trans
      (mul_le_mul_of_nonneg_left (habs_le t ht) hC'))
  set g₀ : ℝ → ℝ := fun t ↦ f t - (f 0 + f' 0 * t + f'' 0 / 2 * t ^ 2)
  have hg₀_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivWithinAt g₀ (g₁ t) (Set.uIcc 0 x) t := by
    intro t ht; obtain ⟨hft, _, _⟩ := hball (huIcc_sub t ht)
    have h1 : HasDerivAt (fun s : ℝ ↦ f 0 + f' 0 * s) (f' 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (f' 0)).const_add (f 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ f'' 0 / 2 * s ^ 2) (f'' 0 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (f'' 0 / 2)) using 1; ring
    exact (hft.sub (h1.add h2)).hasDerivWithinAt
  have hg₀_bound : ∀ t ∈ Set.uIcc (0 : ℝ) x, ‖g₁ t‖ ≤ max C 0 * |x| ^ 2 := by
    intro t ht
    have hgt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₁_deriv hg₁_bound
      (convex_uIcc 0 x) Set.left_mem_uIcc ht
    simp only [g₁, sub_zero, mul_zero, add_zero, sub_self, Real.norm_eq_abs] at hgt
    have := habs_le t ht
    exact hgt.trans (by calc max C 0 * |x| * |t| ≤ max C 0 * |x| * |x| := by gcongr
      _ = max C 0 * |x| ^ 2 := by ring)
  have hg₀_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg₀_deriv hg₀_bound
    (convex_uIcc 0 x) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [g₀, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_self, sub_zero, Real.norm_eq_abs, abs_pow] at hg₀_mvt ⊢
  exact hg₀_mvt.trans (by ring_nf; exact le_rfl)

private noncomputable def freqGridFactor (M : ℕ) (m : Fin M) : ℝ :=
  -1 + 2 * (m : ℝ) / ((M : ℝ) - 1)

private noncomputable def rescaledRangeKernelDeriv {M : ℕ} (ϱ : Fin M → ℂ) (k : ℕ) (Y : ℝ) : ℂ :=
  ∑ m : Fin M,
    ϱ m * (Complex.I * (freqGridFactor M m : ℂ)) ^ k *
      Complex.exp (Complex.I * ((freqGridFactor M m * Y : ℝ) : ℂ))

private lemma hasDerivAt_rescaledRangeKernelDeriv {M : ℕ} (ϱ : Fin M → ℂ) (k : ℕ) (Y : ℝ) :
    HasDerivAt (rescaledRangeKernelDeriv ϱ k) (rescaledRangeKernelDeriv ϱ (k + 1) Y) Y := by
  unfold rescaledRangeKernelDeriv
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ ((freqGridFactor M m * t : ℝ) : ℂ))
      (freqGridFactor M m : ℂ) Y := by
    simpa using (((hasDerivAt_id Y).const_mul (freqGridFactor M m)).ofReal_comp)
  have hexp : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((freqGridFactor M m * t : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((freqGridFactor M m * Y : ℝ) : ℂ)) *
        (Complex.I * (freqGridFactor M m : ℂ))) Y := by
    simpa using (hlin.const_mul Complex.I).cexp
  convert hexp.const_mul (ϱ m * (Complex.I * (freqGridFactor M m : ℂ)) ^ k) using 1
  rw [pow_succ]; ring

private lemma hasDerivAt_normSq_complex {g g' : ℝ → ℂ} {Y : ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) :
    HasDerivAt (fun t : ℝ ↦ Complex.normSq (g t))
      (2 * ((g Y).re * (g' Y).re + (g Y).im * (g' Y).im)) Y := by
  have hre : HasDerivAt (fun t : ℝ ↦ (g t).re) (g' Y).re Y :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt Y (hg Y)
  have him : HasDerivAt (fun t : ℝ ↦ (g t).im) (g' Y).im Y :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt Y (hg Y)
  have hsq : (fun t : ℝ ↦ Complex.normSq (g t)) = fun t : ℝ ↦ (g t).re ^ 2 + (g t).im ^ 2 := by
    ext t; simp [Complex.normSq_apply, sq]
  rw [hsq]; convert (hre.pow 2).add (him.pow 2) using 1; ring

private lemma hasDerivAt_re_prod {g₁ g₁' g₂ g₂' : ℝ → ℂ} {Y : ℝ}
    (hg₁ : HasDerivAt g₁ (g₁' Y) Y) (hg₂ : HasDerivAt g₂ (g₂' Y) Y) :
    HasDerivAt (fun t : ℝ ↦ (g₁ t).re * (g₂ t).re + (g₁ t).im * (g₂ t).im)
      (((g₁' Y).re * (g₂ Y).re + (g₁ Y).re * (g₂' Y).re) +
        ((g₁' Y).im * (g₂ Y).im + (g₁ Y).im * (g₂' Y).im)) Y :=
  ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt Y hg₁).mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt Y hg₂)).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt Y hg₁).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt Y hg₂))

private lemma sum_centered_arith_zero (d : ℕ) :
    ∑ k ∈ Finset.range d, (-((d : ℝ) - 1) + 2 * (k : ℝ)) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h1 : (∑ k ∈ Finset.range d, (-(((d + 1 : ℕ) : ℝ) - 1) + 2 * (k : ℝ))) =
        ∑ k ∈ Finset.range d, ((-((d : ℝ) - 1) + 2 * (k : ℝ)) - 1) :=
      Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ih]
    push_cast; ring

private lemma sum_centered_arith_sq (d : ℕ) :
    ∑ k ∈ Finset.range d, (-((d : ℝ) - 1) + 2 * (k : ℝ)) ^ 2 =
      ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) / 3 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h1 :
        (∑ k ∈ Finset.range d, (-(((d + 1 : ℕ) : ℝ) - 1) + 2 * (k : ℝ)) ^ 2) =
          ∑ k ∈ Finset.range d,
            ((-((d : ℝ) - 1) + 2 * (k : ℝ)) ^ 2 - 2 * (-((d : ℝ) - 1) + 2 * (k : ℝ)) + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ih, sum_centered_arith_zero]
    push_cast; ring

private lemma tail_freqGridFactor_sum {M : ℕ} (hM : 2 ≤ M) (m : Fin M) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ m ≤ j), freqGridFactor M j) =
      ((m : ℝ) / ((M : ℝ) - 1)) * ((M : ℝ) - (m : ℝ)) := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
  have hm_lt := m.isLt
  have hm_le : (m : ℕ) ≤ M := le_of_lt hm_lt
  rw [filter_fin_le_eq m, sum_fin_ge_eq_range' (m : ℕ) hm_le _
    (fun k ↦ ((m : ℝ) / ((M : ℝ) - 1)) +
      (-(((M - (m : ℕ) : ℕ) : ℝ) - 1) + 2 * (k : ℝ)) / ((M : ℝ) - 1))
    (fun k _ ↦ by
      dsimp [freqGridFactor]; rw [Nat.cast_sub hm_le]; push_cast; field_simp [hM1]; ring)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, sum_centered_arith_zero, zero_div, add_zero, Nat.cast_sub hm_le]
  ring

private lemma tail_freqGridFactor_sq_sum {M : ℕ} (hM : 2 ≤ M) (m : Fin M) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ m ≤ j), (freqGridFactor M j) ^ 2) =
      ((m : ℝ) / ((M : ℝ) - 1)) ^ 2 * ((M : ℝ) - (m : ℝ)) +
        (((M : ℝ) - (m : ℝ)) * (((M : ℝ) - (m : ℝ)) ^ 2 - 1)) / (3 * ((M : ℝ) - 1) ^ 2) := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
  have hm_lt := m.isLt
  have hm_le : (m : ℕ) ≤ M := le_of_lt hm_lt
  set d : ℕ := M - (m : ℕ)
  set a : ℝ := (m : ℝ) / ((M : ℝ) - 1)
  have hd_cast : (d : ℝ) = (M : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
  rw [filter_fin_le_eq m, sum_fin_ge_eq_range' (m : ℕ) hm_le _
    (fun k ↦ a ^ 2 + 2 * a * ((-((d : ℝ) - 1) + 2 * (k : ℝ)) / ((M : ℝ) - 1)) +
      ((-((d : ℝ) - 1) + 2 * (k : ℝ)) ^ 2) / ((M : ℝ) - 1) ^ 2)
    (fun k _ ↦ by
      dsimp [freqGridFactor, a]; rw [hd_cast]; push_cast; field_simp [hM1]; ring)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  simp_rw [mul_div_assoc', ← Finset.sum_div, ← Finset.mul_sum]
  rw [sum_centered_arith_zero, mul_zero, zero_div, add_zero, sum_centered_arith_sq, hd_cast]
  field_simp [hM1]

private lemma deriv0_values {M : ℕ} (hM : 2 ≤ M) (ϱ : Fin M → ℂ) :
    rescaledRangeKernelDeriv ϱ 0 0 =
        (∑ m : Fin M, reflectivityDiff ϱ m * (((M : ℝ) - (m : ℝ) : ℝ) : ℂ)) ∧
      rescaledRangeKernelDeriv ϱ 1 0 =
        (∑ m : Fin M, reflectivityDiff ϱ m *
          (Complex.I * ((((m : ℝ) / ((M : ℝ) - 1)) * ((M : ℝ) - (m : ℝ)) : ℝ) : ℂ))) ∧
      rescaledRangeKernelDeriv ϱ 2 0 =
        (∑ m : Fin M, reflectivityDiff ϱ m *
          (-((((m : ℝ) / ((M : ℝ) - 1)) ^ 2 * ((M : ℝ) - (m : ℝ)) +
            (((M : ℝ) - (m : ℝ)) * (((M : ℝ) - (m : ℝ)) ^ 2 - 1)) /
              (3 * ((M : ℝ) - 1) ^ 2) : ℝ) : ℂ))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : rescaledRangeKernelDeriv ϱ 0 0 = ∑ m : Fin M, ϱ m * 1 := by
      simp [rescaledRangeKernelDeriv]
    rw [h0, sum_mul_eq_sum_reflectivityDiff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; rw [filter_fin_le_eq m, sum_fin_ge_eq_range (m : ℕ) (le_of_lt m.isLt)]
    simp [Nat.cast_sub (le_of_lt m.isLt)]
  · have h1 : rescaledRangeKernelDeriv ϱ 1 0 =
        ∑ m : Fin M, ϱ m * (Complex.I * (freqGridFactor M m : ℂ)) := by
      simp [rescaledRangeKernelDeriv]
    rw [h1, sum_mul_eq_sum_reflectivityDiff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum, tail_freqGridFactor_sum hM m]
  · have h2 : rescaledRangeKernelDeriv ϱ 2 0 =
        ∑ m : Fin M, ϱ m * (-(((freqGridFactor M m) ^ 2 : ℝ) : ℂ)) := by
      simp only [rescaledRangeKernelDeriv, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hI2 : (Complex.I * (freqGridFactor M m : ℂ)) ^ 2 =
          -(((freqGridFactor M m) ^ 2 : ℝ) : ℂ) := by
        calc
          (Complex.I * (freqGridFactor M m : ℂ)) ^ 2
            = (Complex.I * Complex.I) * ((freqGridFactor M m : ℂ) * (freqGridFactor M m : ℂ)) := by
              ring
          _ = -(((freqGridFactor M m) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
      rw [hI2]
    rw [h2, sum_mul_eq_sum_reflectivityDiff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hneg_sum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ m ≤ j),
            -(((freqGridFactor M j) ^ 2 : ℝ) : ℂ)) =
          -((∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ m ≤ j),
            (freqGridFactor M j) ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_neg_distrib, Complex.ofReal_sum]
    rw [hneg_sum, tail_freqGridFactor_sq_sum hM m]

private lemma first_deriv_zero_eq {M : ℕ} (hM : 2 ≤ M) (ϱ : Fin M → ℂ) :
    2 * ((rescaledRangeKernelDeriv ϱ 0 0).re * (rescaledRangeKernelDeriv ϱ 1 0).re +
        (rescaledRangeKernelDeriv ϱ 0 0).im * (rescaledRangeKernelDeriv ϱ 1 0).im) =
      -2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) := by
  obtain ⟨h0, h1, _⟩ := deriv0_values hM ϱ
  set d : Fin M → ℝ := fun m ↦ (M : ℝ) - (m : ℝ)
  set a : Fin M → ℝ := fun m ↦ (m : ℝ) / ((M : ℝ) - 1)
  have hre :
      (rescaledRangeKernelDeriv ϱ 0 0).re * (rescaledRangeKernelDeriv ϱ 1 0).re +
          (rescaledRangeKernelDeriv ϱ 0 0).im * (rescaledRangeKernelDeriv ϱ 1 0).im =
        (starRingEnd ℂ (rescaledRangeKernelDeriv ϱ 0 0) * rescaledRangeKernelDeriv ϱ 1 0).re := by
    simp [Complex.mul_re]
  rw [hre, h0, h1]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  have hterm :
      ∀ m r : Fin M,
        (starRingEnd ℂ (reflectivityDiff ϱ m * (d m : ℂ)) *
            (reflectivityDiff ϱ r * (Complex.I * ((a r * d r : ℝ) : ℂ)))).re =
          -(starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im *
            (d m * d r * a r) := by
    intro m r
    have hprod :
        starRingEnd ℂ (reflectivityDiff ϱ m * (d m : ℂ)) *
            (reflectivityDiff ϱ r * (Complex.I * ((a r * d r : ℝ) : ℂ))) =
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r) *
            Complex.I * ((d m * d r * a r : ℝ) : ℂ) := by
      simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [hprod]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hrewrite :
      (∑ x : Fin M, ∑ i : Fin M,
          2 * ((starRingEnd ℂ (reflectivityDiff ϱ i * (d i : ℂ)) *
            (reflectivityDiff ϱ x * (Complex.I * ((a x * d x : ℝ) : ℂ)))).re)) =
        2 * ∑ m : Fin M, ∑ r : Fin M,
          -(starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im *
            (d m * d r * a r) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact congrArg (2 * ·) (hterm m r)
  rw [hrewrite, sum_fin_pairs]
  have hdiag :
      (∑ m : Fin M,
          -(starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ m).im *
            (d m * d m * a m)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      have hm_im : (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ m).im = 0 := by
        rw [mul_comm, Complex.mul_conj]; simp
      simp [hm_im]
  rw [hdiag, zero_add, rangeShiftAlpha1_def]
  have hM1 : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
  have hneg2 : (-2 : ℝ) = 2 * (-1 : ℝ) := by norm_num
  rw [hneg2, mul_assoc, mul_div_assoc]; congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hmr : m < r
  · simp only [hmr, ↓reduceIte]
    have hconj : starRingEnd ℂ (starRingEnd ℂ (reflectivityDiff ϱ r) * reflectivityDiff ϱ m) =
        starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r := by simp [mul_comm]
    have him := congrArg Complex.im hconj; simp only [Complex.conj_im] at him
    have him' : (starRingEnd ℂ (reflectivityDiff ϱ r) * reflectivityDiff ϱ m).im =
        -(starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).im := by linarith
    rw [him']; dsimp [a, d]; field_simp [hM1]; ring
  · simp [hmr]

private lemma second_deriv_zero_eq {M : ℕ} (hM : 2 ≤ M) (ϱ : Fin M → ℂ) :
    ((rescaledRangeKernelDeriv ϱ 1 0).re * (rescaledRangeKernelDeriv ϱ 1 0).re +
        (rescaledRangeKernelDeriv ϱ 0 0).re * (rescaledRangeKernelDeriv ϱ 2 0).re) +
      ((rescaledRangeKernelDeriv ϱ 1 0).im * (rescaledRangeKernelDeriv ϱ 1 0).im +
        (rescaledRangeKernelDeriv ϱ 0 0).im * (rescaledRangeKernelDeriv ϱ 2 0).im) =
      -rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := deriv0_values hM ϱ
  set d : Fin M → ℝ := fun m ↦ (M : ℝ) - (m : ℝ)
  set a : Fin M → ℝ := fun m ↦ (m : ℝ) / ((M : ℝ) - 1)
  set b : Fin M → ℝ := fun m ↦
    a m ^ 2 * d m + (d m * (d m ^ 2 - 1)) / (3 * ((M : ℝ) - 1) ^ 2)
  have hre :
      ((rescaledRangeKernelDeriv ϱ 1 0).re * (rescaledRangeKernelDeriv ϱ 1 0).re +
          (rescaledRangeKernelDeriv ϱ 0 0).re * (rescaledRangeKernelDeriv ϱ 2 0).re) +
        ((rescaledRangeKernelDeriv ϱ 1 0).im * (rescaledRangeKernelDeriv ϱ 1 0).im +
          (rescaledRangeKernelDeriv ϱ 0 0).im * (rescaledRangeKernelDeriv ϱ 2 0).im) =
      (starRingEnd ℂ (rescaledRangeKernelDeriv ϱ 1 0) * rescaledRangeKernelDeriv ϱ 1 0 +
        starRingEnd ℂ (rescaledRangeKernelDeriv ϱ 0 0) * rescaledRangeKernelDeriv ϱ 2 0).re := by
    simp [Complex.mul_re]; ring
  rw [hre, h0, h1, h2]
  simp only [Complex.add_re, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  have hterm1 :
      ∀ m r : Fin M,
        (starRingEnd ℂ (reflectivityDiff ϱ m * (Complex.I * ((a m * d m : ℝ) : ℂ))) *
            (reflectivityDiff ϱ r * (Complex.I * ((a r * d r : ℝ) : ℂ)))).re =
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
            (a m * a r * d m * d r) := by
    intro m r
    have hprod :
        starRingEnd ℂ (reflectivityDiff ϱ m * (Complex.I * ((a m * d m : ℝ) : ℂ))) *
            (reflectivityDiff ϱ r * (Complex.I * ((a r * d r : ℝ) : ℂ))) =
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r) *
            ((a m * a r * d m * d r : ℝ) : ℂ) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      calc
        starRingEnd ℂ (reflectivityDiff ϱ m) * (-Complex.I * ((a m * d m : ℝ) : ℂ)) *
              (reflectivityDiff ϱ r * (Complex.I * ((a r * d r : ℝ) : ℂ)))
          = (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r) *
              (-(Complex.I * Complex.I)) * (((a m * d m : ℝ) : ℂ) * ((a r * d r : ℝ) : ℂ)) := by
            ring
        _ = (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r) *
              ((a m * a r * d m * d r : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
    rw [hprod]; simp
  have hterm2 :
      ∀ m r : Fin M,
        (starRingEnd ℂ (reflectivityDiff ϱ m * (d m : ℂ)) *
            (reflectivityDiff ϱ r * (-(b r : ℂ)))).re =
          -(starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re * (d m * b r) := by
    intro m r
    have hprod :
        starRingEnd ℂ (reflectivityDiff ϱ m * (d m : ℂ)) *
            (reflectivityDiff ϱ r * (-(b r : ℂ))) =
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r) *
            ((-(d m * b r) : ℝ) : ℂ) := by
      simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [hprod]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  set F : Fin M → Fin M → ℝ := fun m r ↦
    (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
      (a m * a r * d m * d r - d m * b r)
  have hcomb :
      (∑ x : Fin M, ∑ i : Fin M,
          (starRingEnd ℂ (reflectivityDiff ϱ i * (Complex.I * ((a i * d i : ℝ) : ℂ))) *
            (reflectivityDiff ϱ x * (Complex.I * ((a x * d x : ℝ) : ℂ)))).re) +
        (∑ x : Fin M, ∑ i : Fin M,
          (starRingEnd ℂ (reflectivityDiff ϱ i * (d i : ℂ)) *
            (reflectivityDiff ϱ x * (-(b x : ℂ)))).re) =
        ∑ m : Fin M, ∑ r : Fin M, F m r := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x i ↦
        (starRingEnd ℂ (reflectivityDiff ϱ i * (Complex.I * ((a i * d i : ℝ) : ℂ))) *
          (reflectivityDiff ϱ x * (Complex.I * ((a x * d x : ℝ) : ℂ)))).re),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun x i ↦
          (starRingEnd ℂ (reflectivityDiff ϱ i * (d i : ℂ)) *
            (reflectivityDiff ϱ x * (-(b x : ℂ)))).re),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hterm1 m r, hterm2 m r]; dsimp [F]; ring
  rw [hcomb, sum_fin_pairs]
  have hdiag :
      (∑ m : Fin M, F m m) =
        ∑ m : Fin M,
          -(Complex.normSq (reflectivityDiff ϱ m) * (d m ^ 4 - d m ^ 2)) /
            (3 * ((M : ℝ) - 1) ^ 2) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [F, b]
    have hnormSq : (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ m).re =
        Complex.normSq (reflectivityDiff ϱ m) := by rw [mul_comm, Complex.mul_conj]; simp
    rw [hnormSq]; ring
  rw [hdiag, rangeShiftAlpha2_def]
  have hM1 : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
  rw [neg_add, add_div]; congr 1
  · rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  · rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hmr : m < r
    · simp only [hmr, ↓reduceIte, F]
      have hconj : starRingEnd ℂ (starRingEnd ℂ (reflectivityDiff ϱ r) * reflectivityDiff ϱ m) =
          starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r := by simp [mul_comm]
      have hre_symm := congrArg Complex.re hconj; simp only [Complex.conj_re] at hre_symm
      rw [hre_symm]; dsimp [b, a, d]
      have hpoly :
          (((m : ℝ) / ((M : ℝ) - 1) * ((r : ℝ) / ((M : ℝ) - 1)) * ((M : ℝ) - (m : ℝ)) *
              ((M : ℝ) - (r : ℝ)) -
            ((M : ℝ) - (m : ℝ)) * (((r : ℝ) / ((M : ℝ) - 1)) ^ 2 * ((M : ℝ) - (r : ℝ)) +
              ((M : ℝ) - (r : ℝ)) * (((M : ℝ) - (r : ℝ)) ^ 2 - 1) / (3 * ((M : ℝ) - 1) ^ 2))) +
          ((r : ℝ) / ((M : ℝ) - 1) * ((m : ℝ) / ((M : ℝ) - 1)) * ((M : ℝ) - (r : ℝ)) *
              ((M : ℝ) - (m : ℝ)) -
            ((M : ℝ) - (r : ℝ)) * (((m : ℝ) / ((M : ℝ) - 1)) ^ 2 * ((M : ℝ) - (m : ℝ)) +
              ((M : ℝ) - (m : ℝ)) * (((M : ℝ) - (m : ℝ)) ^ 2 - 1) / (3 * ((M : ℝ) - 1) ^ 2)))) =
          -(((M : ℝ) - (m : ℝ)) * ((M : ℝ) - (r : ℝ)) *
            (3 * ((r : ℝ) - (m : ℝ)) ^ 2 + ((M : ℝ) - (m : ℝ)) ^ 2 +
              ((M : ℝ) - (r : ℝ)) ^ 2 - 2)) / (3 * ((M : ℝ) - 1) ^ 2) := by
        field_simp [hM1]
        have hM_eq : ((M : ℝ) - 1) ^ 2 = ((M : ℝ) - (m : ℝ) + (m : ℝ) - 1) ^ 2 := by ring
        ring
      have hmul_c :
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
              ((((m : ℝ) / ((M : ℝ) - 1) * ((r : ℝ) / ((M : ℝ) - 1)) * ((M : ℝ) - (m : ℝ)) *
                  ((M : ℝ) - (r : ℝ)) -
                ((M : ℝ) - (m : ℝ)) * (((r : ℝ) / ((M : ℝ) - 1)) ^ 2 * ((M : ℝ) - (r : ℝ)) +
                  ((M : ℝ) - (r : ℝ)) * (((M : ℝ) - (r : ℝ)) ^ 2 - 1) /
                    (3 * ((M : ℝ) - 1) ^ 2))) +
              ((r : ℝ) / ((M : ℝ) - 1) * ((m : ℝ) / ((M : ℝ) - 1)) * ((M : ℝ) - (r : ℝ)) *
                  ((M : ℝ) - (m : ℝ)) -
                ((M : ℝ) - (r : ℝ)) * (((m : ℝ) / ((M : ℝ) - 1)) ^ 2 * ((M : ℝ) - (m : ℝ)) +
                  ((M : ℝ) - (m : ℝ)) * (((M : ℝ) - (m : ℝ)) ^ 2 - 1) /
                    (3 * ((M : ℝ) - 1) ^ 2))))) =
            -((starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
                (((M : ℝ) - (m : ℝ)) * ((M : ℝ) - (r : ℝ)) *
                  (3 * ((r : ℝ) - (m : ℝ)) ^ 2 + ((M : ℝ) - (m : ℝ)) ^ 2 +
                    ((M : ℝ) - (r : ℝ)) ^ 2 - 2))) / (3 * ((M : ℝ) - 1) ^ 2) := by
        rw [hpoly]; ring
      linear_combination hmul_c
    · simp [hmr]

/-- Second-order Taylor expansion of `|A(Y)|^2` about `Y = 0` with `O(Y^3)` remainder
(Equations (20)–(21) of Kim and Tsogka):
`|A(Y)|^2 = |A(0)|^2 - (2 α₁ / (M - 1)) Y - (α₂ / (3 (M - 1)^2)) Y^2 + O(Y^3)`. -/
theorem normSq_rescaledRangeKernel_taylor_isBigO {M : ℕ} (hM : 2 ≤ M) (ϱ : Fin M → ℂ) :
    (fun Y ↦
        Complex.normSq (rescaledRangeKernel ϱ Y) -
          (Complex.normSq (rescaledRangeKernel ϱ 0) -
            2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) * Y -
            rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) * Y ^ 2)) =O[nhds 0]
      (fun Y ↦ Y ^ 3) := by
  set f : ℝ → ℝ := fun Y ↦ Complex.normSq (rescaledRangeKernelDeriv ϱ 0 Y)
  set f' : ℝ → ℝ := fun Y ↦
    2 * ((rescaledRangeKernelDeriv ϱ 0 Y).re * (rescaledRangeKernelDeriv ϱ 1 Y).re +
      (rescaledRangeKernelDeriv ϱ 0 Y).im * (rescaledRangeKernelDeriv ϱ 1 Y).im)
  set f'' : ℝ → ℝ := fun Y ↦
    2 * (((rescaledRangeKernelDeriv ϱ 1 Y).re * (rescaledRangeKernelDeriv ϱ 1 Y).re +
        (rescaledRangeKernelDeriv ϱ 0 Y).re * (rescaledRangeKernelDeriv ϱ 2 Y).re) +
      ((rescaledRangeKernelDeriv ϱ 1 Y).im * (rescaledRangeKernelDeriv ϱ 1 Y).im +
        (rescaledRangeKernelDeriv ϱ 0 Y).im * (rescaledRangeKernelDeriv ϱ 2 Y).im))
  have hf : ∀ᶠ Y in nhds (0 : ℝ), HasDerivAt f (f' Y) Y :=
    Filter.Eventually.of_forall fun _ ↦
      hasDerivAt_normSq_complex (hasDerivAt_rescaledRangeKernelDeriv ϱ 0)
  have hf' : ∀ᶠ Y in nhds (0 : ℝ), HasDerivAt f' (f'' Y) Y :=
    Filter.Eventually.of_forall fun Y ↦
      (hasDerivAt_re_prod (hasDerivAt_rescaledRangeKernelDeriv ϱ 0 Y)
        (hasDerivAt_rescaledRangeKernelDeriv ϱ 1 Y)).const_mul 2
  have hf''_aux := ((hasDerivAt_re_prod (hasDerivAt_rescaledRangeKernelDeriv ϱ 1 0)
        (hasDerivAt_rescaledRangeKernelDeriv ϱ 1 0)).add
      (hasDerivAt_re_prod (hasDerivAt_rescaledRangeKernelDeriv ϱ 0 0)
        (hasDerivAt_rescaledRangeKernelDeriv ϱ 2 0))).const_mul 2
  have hf'' : HasDerivAt f''
      (2 * ((((rescaledRangeKernelDeriv ϱ 2 0).re * (rescaledRangeKernelDeriv ϱ 1 0).re +
          (rescaledRangeKernelDeriv ϱ 1 0).re * (rescaledRangeKernelDeriv ϱ 2 0).re) +
        ((rescaledRangeKernelDeriv ϱ 1 0).re * (rescaledRangeKernelDeriv ϱ 2 0).re +
          (rescaledRangeKernelDeriv ϱ 0 0).re * (rescaledRangeKernelDeriv ϱ 3 0).re)) +
      (((rescaledRangeKernelDeriv ϱ 2 0).im * (rescaledRangeKernelDeriv ϱ 1 0).im +
          (rescaledRangeKernelDeriv ϱ 1 0).im * (rescaledRangeKernelDeriv ϱ 2 0).im) +
        ((rescaledRangeKernelDeriv ϱ 1 0).im * (rescaledRangeKernelDeriv ϱ 2 0).im +
          (rescaledRangeKernelDeriv ϱ 0 0).im * (rescaledRangeKernelDeriv ϱ 3 0).im)))) 0 := by
    convert hf''_aux using 1
    · ext y; dsimp [f'']; ring
    · norm_num; ring
  have hmain := isBigO_cube_of_hasDerivAt_three hf hf' hf''
  have hf_eq : f = fun Y ↦ Complex.normSq (rescaledRangeKernel ϱ Y) := by
    ext Y; simp [f, rescaledRangeKernelDeriv, rescaledRangeKernel_def, freqGridFactor]
  have hf'0 : f' 0 = -2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) := first_deriv_zero_eq hM ϱ
  have hf''0 : f'' 0 / 2 = -rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) := by
    dsimp [f'']; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact second_deriv_zero_eq hM ϱ
  convert hmain using 2 with Y; rw [hf_eq, hf'0, hf''0]; ring

/-- The range-shift estimator `Ŷ = -3 (M - 1) α₁ / α₂` is the
unique critical point of the quadratic Taylor approximation of `|A(Y)|^2` when `2 ≤ M` and
`α₂ ≠ 0`. -/
theorem rangeShiftEstimate_is_critical_point {M : ℕ} (hM : 2 ≤ M) (ϱ : Fin M → ℂ)
    (hα₂ : rangeShiftAlpha2 ϱ ≠ 0) :
    HasDerivAt
      (fun Y : ℝ ↦
        Complex.normSq (rescaledRangeKernel ϱ 0) -
          2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) * Y -
          rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) * Y ^ 2)
      0 (rangeShiftEstimate ϱ) := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
  have h1 :
      HasDerivAt (fun Y : ℝ ↦
          Complex.normSq (rescaledRangeKernel ϱ 0) - 2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) * Y)
        (-2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1)) (rangeShiftEstimate ϱ) := by
    simpa [sub_eq_add_neg, neg_div] using
      ((hasDerivAt_id (rangeShiftEstimate ϱ)).const_mul
        (-2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1))).const_add
        (Complex.normSq (rescaledRangeKernel ϱ 0))
  have h2 :
      HasDerivAt (fun Y : ℝ ↦ rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) * Y ^ 2)
        (2 * (rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2)) * rangeShiftEstimate ϱ)
        (rangeShiftEstimate ϱ) := by
    convert ((hasDerivAt_pow 2 (rangeShiftEstimate ϱ)).const_mul
      (rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2))) using 1; ring
  convert h1.sub h2 using 1
  rw [rangeShiftEstimate_def]; field_simp [hM1, hα₂]; ring

/-- When `2 ≤ M` and `α₂ > 0`, the quadratic Taylor approximation of `|A(Y)|^2` is strictly
concave and attains its global maximum at `Ŷ = -3 (M - 1) α₁ / α₂`. -/
theorem rangeShiftEstimate_is_global_max {M : ℕ} (hM : 2 ≤ M) (ϱ : Fin M → ℂ)
    (hα₂ : 0 < rangeShiftAlpha2 ϱ) (Y : ℝ) :
    Complex.normSq (rescaledRangeKernel ϱ 0) -
        2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) * Y -
        rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) * Y ^ 2 ≤
      Complex.normSq (rescaledRangeKernel ϱ 0) -
        2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) * rangeShiftEstimate ϱ -
        rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) * rangeShiftEstimate ϱ ^ 2 := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
  have hdiff :
      (Complex.normSq (rescaledRangeKernel ϱ 0) -
          2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) * rangeShiftEstimate ϱ -
          rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) * rangeShiftEstimate ϱ ^ 2) -
        (Complex.normSq (rescaledRangeKernel ϱ 0) -
          2 * rangeShiftAlpha1 ϱ / ((M : ℝ) - 1) * Y -
          rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2) * Y ^ 2) =
        (rangeShiftAlpha2 ϱ / (3 * ((M : ℝ) - 1) ^ 2)) * (Y - rangeShiftEstimate ϱ) ^ 2 := by
    rw [rangeShiftEstimate_def]; field_simp [hM1, hα₂.ne']; ring
  exact sub_nonneg.mp (hdiff ▸ by positivity)

end Papers.arxiv_2303_03439

end
