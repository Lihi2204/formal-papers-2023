module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2312_10831.SimplexDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.ComputeDegree

/-!
# Degree-7 Hermite Spline Interpolation Operator

Formalization of the one-dimensional and multivariate degree-7 Hermite polynomial spline
interpolation operator $A$ for the prelimit generator comparison approach to the steady-state
Dirichlet approximation of the Wright–Fisher model (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`), proved entirely under standard Lean axioms.

## Main declarations

- **Spline basis and weights** (`\label{eq:pplus}`, `\label{eq:alphas_interpolate}`,
  `\label{eq:weights_sum_one}`, `\label{eq:weights}`, `\label{cor:boundweights}`):
  `interpBasisPoly`, `interpWeight`, `natDegree_interpBasisPoly_le`, `sum_interpBasisPoly_mul_eq`,
  `interpWeight_self_grid`, `interpWeight_succ_grid`, `sum_interpWeight`, `interpWeight_add_grid`,
  `iteratedDeriv_interpWeight`, `abs_interpWeight_le`.
- **One-dimensional and multivariate interpolator** (`\label{eq:Ad1}`, `\label{eq:af2}`,
  `\label{thm:interpolant_def}`, `\label{eq:interpolates2}`):
  `interp1D`, `interpOp`, `interpOp_succ`, `interpOp_gridPoint`,
  `interpOp_eq_self_of_mem_scaledGrid`, `hasCompactSupport_interpOp_of_bounded_grid`,
  `hasCompactSupport_interpOp_of_support_subset_finite`.
- **Regularity** (`\label{thm:interpolant_def}`): `cellPoly1D`, `contDiff_three_interpOp`,
  `contDiff_three_interp1D`, `ae_contDiffAt_top_interpOp`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Section 2.2
  (`\label{eq:Ad1}`); Appendix A (`\label{thm:interpolant_def}`, `\label{cor:boundweights}`,
  `\label{eq:pplus}`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2312_10831

/-! ### 1D degree-7 Hermite spline basis and weights -/

/-- The five degree-7 basis polynomials $\alpha_i(t)$ ($i \in \{0,1,2,3,4\}$) defining the
local cell representation of the Hermite spline interpolator on $[0,1]$. -/
def interpBasisPoly : Fin 5 → Polynomial ℝ
  | ⟨0, _⟩ => Polynomial.C 1 + Polynomial.C (-11 / 6) * Polynomial.X + Polynomial.X ^ 2 +
      Polynomial.C (-1 / 6) * Polynomial.X ^ 3 + Polynomial.C (-23 / 3) * Polynomial.X ^ 4 +
      Polynomial.C (41 / 2) * Polynomial.X ^ 5 + Polynomial.C (-55 / 3) * Polynomial.X ^ 6 +
      Polynomial.C (11 / 2) * Polynomial.X ^ 7
  | ⟨1, _⟩ => Polynomial.C 3 * Polynomial.X + Polynomial.C (-5 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2) * Polynomial.X ^ 3 + Polynomial.C (92 / 3) * Polynomial.X ^ 4 +
      Polynomial.C (-82) * Polynomial.X ^ 5 + Polynomial.C (220 / 3) * Polynomial.X ^ 6 +
      Polynomial.C (-22) * Polynomial.X ^ 7
  | ⟨2, _⟩ => Polynomial.C (-3 / 2) * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C (-1 / 2) * Polynomial.X ^ 3 + Polynomial.C (-46) * Polynomial.X ^ 4 +
      Polynomial.C 123 * Polynomial.X ^ 5 + Polynomial.C (-110) * Polynomial.X ^ 6 +
      Polynomial.C 33 * Polynomial.X ^ 7
  | ⟨3, _⟩ => Polynomial.C (1 / 3) * Polynomial.X + Polynomial.C (-1 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 6) * Polynomial.X ^ 3 + Polynomial.C (92 / 3) * Polynomial.X ^ 4 +
      Polynomial.C (-82) * Polynomial.X ^ 5 + Polynomial.C (220 / 3) * Polynomial.X ^ 6 +
      Polynomial.C (-22) * Polynomial.X ^ 7
  | ⟨4, _⟩ => Polynomial.C (-23 / 3) * Polynomial.X ^ 4 + Polynomial.C (41 / 2) * Polynomial.X ^ 5 +
      Polynomial.C (-55 / 3) * Polynomial.X ^ 6 + Polynomial.C (11 / 2) * Polynomial.X ^ 7

/-- Explicit evaluation formulas for the five Hermite spline basis polynomials. -/
theorem eval_interpBasisPoly (i : Fin 5) (t : ℝ) :
    (interpBasisPoly i).eval t = match i.1 with
      | 0 => 1 - 11 / 6 * t + t ^ 2 - 1 / 6 * t ^ 3 - 23 / 3 * t ^ 4 + 41 / 2 * t ^ 5 -
          55 / 3 * t ^ 6 + 11 / 2 * t ^ 7
      | 1 => 3 * t - 5 / 2 * t ^ 2 + 1 / 2 * t ^ 3 + 92 / 3 * t ^ 4 - 82 * t ^ 5 +
          220 / 3 * t ^ 6 - 22 * t ^ 7
      | 2 => -(3 / 2) * t + 2 * t ^ 2 - 1 / 2 * t ^ 3 - 46 * t ^ 4 + 123 * t ^ 5 -
          110 * t ^ 6 + 33 * t ^ 7
      | 3 => 1 / 3 * t - 1 / 2 * t ^ 2 + 1 / 6 * t ^ 3 + 92 / 3 * t ^ 4 - 82 * t ^ 5 +
          220 / 3 * t ^ 6 - 22 * t ^ 7
      | _ => -(23 / 3) * t ^ 4 + 41 / 2 * t ^ 5 - 55 / 3 * t ^ 6 + 11 / 2 * t ^ 7 := by
  fin_cases i <;>
    simp only [interpBasisPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow] <;> ring

/-- Each Hermite spline basis polynomial has degree at most $7$. -/
theorem natDegree_interpBasisPoly_le (i : Fin 5) : (interpBasisPoly i).natDegree ≤ 7 := by
  fin_cases i <;> dsimp [interpBasisPoly] <;> compute_degree!

/-- At $t = 0$, the basis polynomials satisfy $\alpha_i(0) = \delta_{i, 0}$. -/
@[simp, grind =]
theorem eval_interpBasisPoly_at_zero (i : Fin 5) :
    (interpBasisPoly i).eval 0 = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [eval_interpBasisPoly]

/-- At $t = 1$, the basis polynomials satisfy $\alpha_i(1) = \delta_{i, 1}$. -/
@[simp, grind =]
theorem eval_interpBasisPoly_at_one (i : Fin 5) :
    (interpBasisPoly i).eval 1 = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [eval_interpBasisPoly] <;> norm_num

/-- Partition of unity for the five Hermite spline basis polynomials. -/
@[simp]
theorem sum_interpBasisPoly_eval (t : ℝ) : ∑ i : Fin 5, (interpBasisPoly i).eval t = 1 := by
  rw [Fin.sum_univ_five]
  simp only [eval_interpBasisPoly, show (0 : Fin 5).1 = 0 from rfl,
    show (1 : Fin 5).1 = 1 from rfl, show (2 : Fin 5).1 = 2 from rfl,
    show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
  ring

/-- Exact local cell representation of the spline combination in terms of the forward differences
of orders $1$ through $4$. -/
theorem sum_interpBasisPoly_mul_eq (v : Fin 5 → ℝ) (t : ℝ) :
    let d1 := v 1 - v 0
    let d2 := v 2 - 2 * v 1 + v 0
    let d3 := v 3 - 3 * v 2 + 3 * v 1 - v 0
    let d4 := v 4 - 4 * v 3 + 6 * v 2 - 4 * v 1 + v 0
    ∑ i : Fin 5, (interpBasisPoly i).eval t * v i =
      v 0 + t * (d1 - (1 / 2 : ℝ) * d2 + (1 / 3 : ℝ) * d3) +
      (t ^ 2 / 2) * (d2 - d3) + (t ^ 3 / 6) * d3 +
      (-(23 / 3 : ℝ) * t ^ 4 + (41 / 2 : ℝ) * t ^ 5 -
        (55 / 3 : ℝ) * t ^ 6 + (11 / 2 : ℝ) * t ^ 7) * d4 := by
  dsimp only
  rw [Fin.sum_univ_five]
  simp only [eval_interpBasisPoly, show (0 : Fin 5).1 = 0 from rfl,
    show (1 : Fin 5).1 = 1 from rfl, show (2 : Fin 5).1 = 2 from rfl,
    show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl]
  ring

/-- The one-dimensional spline weight $\alpha^k_{k+i}(x) = \alpha_i((x - \delta k)/\delta)$
attached to cell $k \in \mathbb{Z}$ and stencil offset $i \in \{0,1,2,3,4\}$. -/
def interpWeight (δ : ℝ) (k : ℤ) (i : Fin 5) (x : ℝ) : ℝ :=
  (interpBasisPoly i).eval ((x - δ * (k : ℝ)) / δ)

/-- Definitional expansion of `interpWeight`. -/
theorem interpWeight_def (δ : ℝ) (k : ℤ) (i : Fin 5) (x : ℝ) :
    interpWeight δ k i x = (interpBasisPoly i).eval ((x - δ * (k : ℝ)) / δ) := by rfl

/-- At the left endpoint $\delta k$ of cell $k$, the $0$-th weight equals $1$. -/
@[simp, grind =]
theorem interpWeight_self_grid (δ : ℝ) (k : ℤ) : interpWeight δ k 0 (δ * (k : ℝ)) = 1 := by
  simp [interpWeight]

/-- At the left endpoint $\delta k$ of cell $k$, every weight with offset $i \neq 0$ vanishes. -/
theorem interpWeight_succ_grid (δ : ℝ) (k : ℤ) {i : Fin 5} (hi : i ≠ 0) :
    interpWeight δ k i (δ * (k : ℝ)) = 0 := by simp [interpWeight, hi]

/-- At the right endpoint $\delta(k + 1)$ of cell $k$ (for $\delta \neq 0$), the weights satisfy
$\alpha^k_{k+i}(\delta(k+1)) = \delta_{i, 1}$. -/
theorem interpWeight_grid_add_one {δ : ℝ} (hδ : δ ≠ 0) (k : ℤ) (i : Fin 5) :
    interpWeight δ k i (δ * ((k : ℝ) + 1)) = if i = 1 then 1 else 0 := by
  have harg : (δ * ((k : ℝ) + 1) - δ * (k : ℝ)) / δ = 1 := by field_simp [hδ]; ring
  rw [interpWeight_def, harg, eval_interpBasisPoly_at_one]

/-- The five spline weights attached to any cell $k$ sum to $1$ everywhere on $\mathbb{R}$. -/
@[simp]
theorem sum_interpWeight (δ : ℝ) (k : ℤ) (x : ℝ) : ∑ i : Fin 5, interpWeight δ k i x = 1 := by
  simp [interpWeight]

/-- Lattice translation invariance $\alpha^{k+j}_{k+j+i}(x + \delta j) = \alpha^k_{k+i}(x)$. -/
theorem interpWeight_add_grid (δ : ℝ) (k j : ℤ) (i : Fin 5) (x : ℝ) :
    interpWeight δ (k + j) i (x + δ * (j : ℝ)) = interpWeight δ k i x := by
  simp only [interpWeight, Int.cast_add]; congr 2; ring

/-- Each spline weight $\alpha^k_{k+i}$ is smooth of arbitrary order. -/
theorem contDiff_interpWeight (δ : ℝ) (k : ℤ) (i : Fin 5) (n : WithTop ℕ∞) :
    ContDiff ℝ n (interpWeight δ k i) := by
  have heq : interpWeight δ k i = fun x ↦ (interpBasisPoly i).aeval ((x - δ * (k : ℝ)) / δ) := by
    ext x; simp [interpWeight]
  rw [heq]
  exact (Polynomial.contDiff_aeval (interpBasisPoly i) n).comp
    ((contDiff_id.sub contDiff_const).div_const δ)

/-- Chain-rule formula for the $m$-th derivative of a spline weight $\alpha^k_{k+i}$. -/
theorem iteratedDeriv_interpWeight (δ : ℝ) (k : ℤ) (i : Fin 5) (m : ℕ) (x : ℝ) :
    (deriv^[m] (interpWeight δ k i)) x =
      δ⁻¹ ^ m * (Polynomial.derivative^[m] (interpBasisPoly i)).eval ((x - δ * (k : ℝ)) / δ) := by
  have haff : ∀ (p : Polynomial ℝ) (n : ℕ) (y : ℝ),
      (deriv^[n] (fun z ↦ p.eval ((z - δ * (k : ℝ)) / δ))) y =
        δ⁻¹ ^ n * (Polynomial.derivative^[n] p).eval ((y - δ * (k : ℝ)) / δ) := fun p n ↦ by
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', show deriv^[n] _ = _ from funext ih]
      have hd1 : HasDerivAt (fun z : ℝ ↦ (z - δ * (k : ℝ)) / δ) δ⁻¹ y := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const (δ * (k : ℝ))).mul_const δ⁻¹
      have hd : HasDerivAt
          (fun z ↦ δ⁻¹ ^ n * (Polynomial.derivative^[n] p).eval ((z - δ * (k : ℝ)) / δ))
          (δ⁻¹ ^ n *
            ((Polynomial.derivative (Polynomial.derivative^[n] p)).eval ((y - δ * (k : ℝ)) / δ) *
              δ⁻¹)) y :=
        (((Polynomial.derivative^[n] p).hasDerivAt _).comp y hd1).const_mul (δ⁻¹ ^ n)
      rw [hd.deriv, Function.iterate_succ_apply', pow_succ]; ring
  exact haff (interpBasisPoly i) m x

/-- Every finite family of real polynomials is uniformly bounded on the unit interval $[0, 1]$. -/
theorem exists_poly_family_bound_Icc {ι : Type*} [Finite ι] (P : ι → Polynomial ℝ) :
    ∃ C > 0, ∀ i (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → |(P i).eval t| ≤ C := by
  have : Fintype ι := Fintype.ofFinite ι
  have h1 : ∀ i, ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |(P i).eval t| ≤ C := fun i ↦ by
    have hcont : Continuous (fun t : ℝ ↦ (P i).eval t) := by
      have heq : (fun t : ℝ ↦ (P i).eval t) = fun t : ℝ ↦ (P i).aeval t :=
        funext fun t ↦ by simp
      rw [heq]; exact (Polynomial.contDiff_aeval (P i) 0).continuous
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, fun t ht ↦ by simpa [Real.norm_eq_abs] using hC t ht⟩
  choose f hf using h1
  refine ⟨(∑ i : ι, max (f i) 0) + 1, by positivity, fun i t ht ↦ ?_⟩
  linarith [hf i t ht, le_max_left (f i) 0,
    Finset.single_le_sum (fun j _ ↦ le_max_right (f j) 0) (Finset.mem_univ i)]

/-- Uniform bound on the active spline weights $|\alpha^{k(x)}_{k(x)+i}(x)| \le C$ independent of
$\delta > 0$, $x \in \mathbb{R}$, and $i \in \{0,1,2,3,4\}$. -/
theorem abs_interpWeight_le :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (x : ℝ) (i : Fin 5), |interpWeight δ ⌊x / δ⌋ i x| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_poly_family_bound_Icc interpBasisPoly
  refine ⟨C, hC, fun {δ} hδ x i ↦ hbound i _ ⟨?_, ?_⟩⟩
  · exact div_nonneg (sub_nonneg.mpr (by rw [mul_comm, ← le_div_iff₀ hδ]; exact Int.floor_le _))
      hδ.le
  · have hlt : x < δ * ((⌊x / δ⌋ : ℝ) + 1) := by
      rw [mul_comm, ← div_lt_iff₀ hδ]; exact Int.lt_floor_add_one _
    exact (div_le_one hδ).mpr (by linarith)

/-! ### 1D and multivariate Hermite spline interpolators -/

/-- The one-dimensional degree-7 Hermite spline interpolator
$A g(x) = \sum_{i=0}^4 \alpha^{k(x)}_{k(x)+i}(x)\, g(\delta(k(x)+i))$ where
$k(x) = \lfloor x / \delta \rfloor$. -/
def interp1D (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 5, interpWeight δ ⌊x / δ⌋ i x * g (δ * ((⌊x / δ⌋ + (i : ℤ)) : ℝ))

/-- Definitional expansion of `interp1D`. -/
theorem interp1D_def (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    interp1D δ g x =
      ∑ i : Fin 5, interpWeight δ ⌊x / δ⌋ i x * g (δ * ((⌊x / δ⌋ + (i : ℤ)) : ℝ)) := by rfl

/-- The one-dimensional spline maps the zero function to $0$. -/
@[simp, grind =]
theorem interp1D_zero (δ : ℝ) (x : ℝ) : interp1D δ (fun _ ↦ (0 : ℝ)) x = 0 := by simp [interp1D]

/-- The one-dimensional spline preserves constant functions. -/
@[simp]
theorem interp1D_const (δ c x : ℝ) : interp1D δ (fun _ ↦ c) x = c := by
  simp [interp1D, ← Finset.sum_mul]

/-- Additivity of the one-dimensional spline operator. -/
theorem interp1D_fun_add (δ : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    interp1D δ (fun y ↦ g₁ y + g₂ y) x = interp1D δ g₁ x + interp1D δ g₂ x := by
  simp only [interp1D, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of the one-dimensional spline operator. -/
theorem interp1D_const_mul (δ c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    interp1D δ (fun y ↦ c * g y) x = c * interp1D δ g x := by
  simp only [interp1D, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The one-dimensional spline interpolates $g$ at every grid point $\delta k$. -/
theorem interp1D_gridPoint {δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℝ) (k : ℤ) :
    interp1D δ g (δ * (k : ℝ)) = g (δ * (k : ℝ)) := by
  have hfl : ⌊δ * (k : ℝ) / δ⌋ = k := by rw [mul_div_cancel_left₀ _ hδ.ne', Int.floor_intCast]
  rw [interp1D_def, hfl, Finset.sum_eq_single (0 : Fin 5)]
  · simp
  · intro i _ hi; rw [interpWeight_succ_grid δ k hi, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- The multivariate degree-7 Hermite spline interpolation operator
$Af(\bm{x}) = \sum_{\bm{i} \in \{0,\dots,4\}^d}
  \bigl(\prod_{j=1}^d \alpha^{k_j(\bm{x})}_{k_j(\bm{x})+i_j}(x_j)\bigr)
  f(\delta(\bm{k}(\bm{x}) + \bm{i}))$. -/
def interpOp {d : ℕ} (δ : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ idx : Fin d → Fin 5,
    (∏ j : Fin d, interpWeight δ (gridFloor δ x j) (idx j) (x j)) *
      f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))

/-- Definitional expansion of `interpOp`. -/
theorem interpOp_def {d : ℕ} (δ : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    interpOp δ f x =
      ∑ idx : Fin d → Fin 5,
        (∏ j : Fin d, interpWeight δ (gridFloor δ x j) (idx j) (x j)) *
          f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ))) := by rfl

/-- The multivariate spline maps the zero function to $0$. -/
@[simp, grind =]
theorem interpOp_zero {d : ℕ} (δ : ℝ) (x : Fin d → ℝ) :
    interpOp δ (fun _ : Fin d → ℝ ↦ (0 : ℝ)) x = 0 := by simp [interpOp]

/-- The multivariate spline preserves constant functions. -/
@[simp]
theorem interpOp_const {d : ℕ} (δ c : ℝ) (x : Fin d → ℝ) :
    interpOp δ (fun _ : Fin d → ℝ ↦ c) x = c := by
  have hprod :
      (∑ idx : Fin d → Fin 5, ∏ j : Fin d, interpWeight δ (gridFloor δ x j) (idx j) (x j)) =
      ∏ j : Fin d, ∑ i : Fin 5, interpWeight δ (gridFloor δ x j) i (x j) :=
    (Fintype.prod_sum fun j i ↦ interpWeight δ (gridFloor δ x j) i (x j)).symm
  rw [interpOp_def, ← Finset.sum_mul, hprod]
  simp

/-- Pointwise additivity of `interpOp`. -/
theorem interpOp_fun_add {d : ℕ} (δ : ℝ) (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    interpOp δ (fun y ↦ f y + g y) x = interpOp δ f x + interpOp δ g x := by
  simp only [interpOp, mul_add, Finset.sum_add_distrib]

/-- Additivity of `interpOp` on function addition. -/
theorem interpOp_add {d : ℕ} (δ : ℝ) (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    interpOp δ (f + g) x = interpOp δ f x + interpOp δ g x := interpOp_fun_add δ f g x

/-- Scalar homogeneity of `interpOp`. -/
theorem interpOp_const_mul {d : ℕ} (δ c : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    interpOp δ (fun y ↦ c * f y) x = c * interpOp δ f x := by
  simp only [interpOp, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise subtractivity of `interpOp`. -/
theorem interpOp_fun_sub {d : ℕ} (δ : ℝ) (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    interpOp δ (fun y ↦ f y - g y) x = interpOp δ f x - interpOp δ g x := by
  simp only [interpOp, mul_sub, Finset.sum_sub_distrib]

/-- Subtractivity of `interpOp` on function subtraction. -/
theorem interpOp_sub {d : ℕ} (δ : ℝ) (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    interpOp δ (f - g) x = interpOp δ f x - interpOp δ g x := interpOp_fun_sub δ f g x

/-- Recursive coordinate-peeling identity expressing the $(d+1)$-dimensional spline as the
one-dimensional spline along coordinate $0$ applied to the $d$-dimensional spline in the tail
coordinates. -/
theorem interpOp_succ {d : ℕ} (δ : ℝ) (f : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) :
    interpOp δ f x =
      interp1D δ
        (fun u ↦ interpOp δ (fun y : Fin d → ℝ ↦ f (Fin.cons u y)) (Fin.tail x)) (x 0) := by
  rw [interpOp_def, interp1D_def]; symm
  simp_rw [interpOp_def, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 1) ↦ Fin 5) _ _ fun p ↦ ?_
  rw [Fin.prod_univ_succ, mul_assoc]; congr 1
  · simp [gridFloor_apply]
  · congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.tail, gridFloor_apply]
    · congr 1; ext l
      refine Fin.cases ?_ (fun j ↦ ?_) l <;> simp [Fin.tail, gridPoint_apply, gridFloor_apply]

/-- The multivariate spline interpolates $f$ at every lattice point $\delta \bm{k}$. -/
theorem interpOp_gridPoint {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) :
    interpOp δ f (gridPoint δ k) = f (gridPoint δ k) := by
  rw [interpOp_def, gridFloor_gridPoint hδ, Finset.sum_eq_single (0 : Fin d → Fin 5)]
  · simp [gridPoint_apply, show (fun _ : Fin d ↦ (0 : ℤ)) = 0 from rfl]
  · intro idx _ hne
    have ⟨j, hj⟩ : ∃ j, idx j ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [gridPoint_apply]; exact interpWeight_succ_grid δ (k j) hj), zero_mul]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- The multivariate spline agrees with $f$ at every point of the scaled lattice
$\delta \mathbb{Z}^d$. -/
theorem interpOp_eq_self_of_mem_scaledGrid {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {u : Fin d → ℝ} (hu : u ∈ scaledGrid d δ) : interpOp δ f u = f u := by
  obtain ⟨k, rfl⟩ := mem_scaledGrid_iff.mp hu; exact interpOp_gridPoint hδ f k

/-- If $f$ vanishes on all lattice points outside a finite set of integer indices, then its
spline interpolant $Af$ has compact support. -/
theorem hasCompactSupport_interpOp_of_bounded_grid {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin d → ℝ) → ℝ} (hfin : ({k : Fin d → ℤ | f (gridPoint δ k) ≠ 0}).Finite) :
    HasCompactSupport (interpOp δ f) := by
  let S : Finset (Fin d → ℤ) := hfin.toFinset
  let M : ℕ := S.sup fun k ↦ Finset.univ.sup fun j : Fin d ↦ (k j).natAbs
  let R : ℝ := δ * ((M + 6 : ℕ) : ℝ)
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset hK (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
  intro x hx; by_contra hxK
  have ⟨j, hj⟩ : ∃ j : Fin d, R < |x j| := by
    by_contra hall; push Not at hall; exact hxK fun l _ ↦ abs_le.mp (hall l)
  apply hx
  rw [interpOp_def]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hnotin : gridFloor δ x + (fun l ↦ (idx l : ℤ)) ∉ S := fun hmem ↦ by
    have hle_nat : (gridFloor δ x j + (idx j : ℤ)).natAbs ≤ M :=
      (Finset.le_sup (f := fun l : Fin d ↦ ((gridFloor δ x + fun l ↦ (idx l : ℤ)) l).natAbs)
        (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun l ↦ (k l).natAbs) hmem)
    have habs : |(gridFloor δ x j + (idx j : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have hcast : ((gridFloor δ x j + (idx j : ℤ) : ℤ) : ℝ) =
          (gridFloor δ x j : ℝ) + ((idx j : ℤ) : ℝ) := by push_cast; rfl
      rw [← hcast, ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hle_nat
    have hfl1 := mul_gridFloor_le hδ x j
    have hfl2 := lt_mul_gridFloor_add_one hδ x j
    have hidx_le : (idx j : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ (idx j).2
    have hidx_ge : (0 : ℝ) ≤ (idx j : ℝ) := Nat.cast_nonneg _
    have h1 : |x j - δ * ((gridFloor δ x j + (idx j : ℤ)) : ℝ)| ≤ 5 * δ := by
      rw [abs_le]; push_cast; constructor <;> nlinarith
    have h2 : |δ * ((gridFloor δ x j + (idx j : ℤ)) : ℝ)| ≤ δ * (M : ℝ) := by
      rw [abs_mul, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left habs hδ.le
    have h3 := abs_add_le (x j - δ * ((gridFloor δ x j + (idx j : ℤ)) : ℝ))
      (δ * ((gridFloor δ x j + (idx j : ℤ)) : ℝ))
    rw [sub_add_cancel] at h3; dsimp [R] at hj; push_cast at hj; nlinarith
  have hf0 : f (gridPoint δ (gridFloor δ x + fun l ↦ (idx l : ℤ))) = 0 := by
    by_contra hne; exact hnotin (hfin.mem_toFinset.mpr hne)
  rw [hf0, mul_zero]

/-- If $f$ vanishes outside a finite set $S \subset \mathbb{R}^d$, then $Af$ has compact
support for every $\delta > 0$. -/
theorem hasCompactSupport_interpOp_of_support_subset_finite {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : (Fin d → ℝ) → ℝ} {S : Set (Fin d → ℝ)} (hS : S.Finite)
    (hvan : ∀ u, u ∉ S → f u = 0) : HasCompactSupport (interpOp δ f) := by
  refine hasCompactSupport_interpOp_of_bounded_grid hδ ?_
  have hinj : Function.Injective (gridPoint (d := d) δ) := fun k₁ k₂ h ↦ by
    ext j; have hj := congrFun h j; simp only [gridPoint_apply] at hj
    exact_mod_cast mul_left_cancel₀ hδ.ne' hj
  exact (hS.preimage hinj.injOn).subset fun k hk ↦ by by_contra h; exact hk (hvan _ h)

/-! ### $C^3$ regularity and almost-everywhere smoothness -/

/-- The degree-7 local polynomial piece of `interp1D` attached to cell $k \in \mathbb{Z}$. -/
def cellPoly1D (δ : ℝ) (g : ℝ → ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  ∑ i : Fin 5, interpWeight δ k i x * g (δ * ((k + (i : ℤ)) : ℝ))

/-- Definitional expansion of `cellPoly1D`. -/
theorem cellPoly1D_def (δ : ℝ) (g : ℝ → ℝ) (k : ℤ) (x : ℝ) :
    cellPoly1D δ g k x = ∑ i : Fin 5, interpWeight δ k i x * g (δ * ((k + (i : ℤ)) : ℝ)) := by
  rfl

/-- Each local cell polynomial piece `cellPoly1D δ g k` is smooth of arbitrary order. -/
theorem contDiff_cellPoly1D (δ : ℝ) (g : ℝ → ℝ) (k : ℤ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cellPoly1D δ g k) :=
  ContDiff.sum fun i _ ↦ (contDiff_interpWeight δ k i n).mul contDiff_const

private lemma floor_div_eq_of_mem_Ico {δ : ℝ} (hδ : 0 < δ) {k : ℤ} {x : ℝ}
    (hx1 : δ * (k : ℝ) ≤ x) (hx2 : x < δ * ((k : ℝ) + 1)) : ⌊x / δ⌋ = k :=
  Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr (by linarith), (div_lt_iff₀ hδ).mpr (by linarith)⟩

private def leftJumpPoly : Polynomial ℝ :=
  Polynomial.C (37 / 3) + Polynomial.C 26 * Polynomial.X +
  Polynomial.C (121 / 6) * Polynomial.X ^ 2 + Polynomial.C (11 / 2) * Polynomial.X ^ 3

private def rightJumpPoly : Polynomial ℝ :=
  Polynomial.C (-23 / 3) + Polynomial.C (41 / 2) * Polynomial.X +
  Polynomial.C (-55 / 3) * Polynomial.X ^ 2 + Polynomial.C (11 / 2) * Polynomial.X ^ 3

private def negPartPowFour (s : ℝ) : ℝ := if s < 0 then s ^ 4 else 0

private lemma contDiff_three_negPartPowFour : ContDiff ℝ 3 negPartPowFour := by
  have hstep : ∀ (c : ℝ) (m : ℕ) (x : ℝ),
      HasDerivAt (fun s : ℝ ↦ if s < 0 then c * s ^ (m + 2) else 0)
        (if x < 0 then c * ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) else 0) x := fun c m x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simpa [hx, mul_assoc] using
        ((hasDerivAt_pow (m + 2) x).const_mul c).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds hx) fun s hs ↦ ite_eq_left_iff.mpr fun h ↦
            absurd hs h)
    · simp only [lt_irrefl, ↓reduceIte]; rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add, lt_irrefl, ↓reduceIte]
      have hbound : ∀ t : ℝ, ‖t⁻¹ • ((if t < 0 then c * t ^ (m + 2) else 0) - 0)‖ ≤
          |c| * |t| ^ (m + 1) := fun t ↦ by
        by_cases ht : t < 0
        · simp only [ht, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
            abs_pow]
          have htne : |t| ≠ 0 := abs_ne_zero.mpr (ne_of_lt ht)
          rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ]; field_simp [htne]; exact le_rfl
        · simp only [ht, ↓reduceIte, sub_zero, smul_eq_mul, mul_zero, norm_zero]; positivity
      have hc : Continuous (fun t : ℝ ↦ |c| * |t| ^ (m + 1)) := by fun_prop
      have htend : Filter.Tendsto (fun t : ℝ ↦ |c| * |t| ^ (m + 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
        by
          simpa [zero_pow (Nat.succ_ne_zero m)] using
            (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm (f := fun t : ℝ ↦ t⁻¹ • ((if t < 0 then c * t ^ (m + 2) else 0) - 0))
        hbound htend
    · simpa [not_lt.mpr hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun s hs ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.le))
  have hd0 : ∀ x : ℝ, HasDerivAt negPartPowFour (if x < 0 then 4 * x ^ 3 else 0) x := fun x ↦ by
    change HasDerivAt (fun s : ℝ ↦ if s < 0 then s ^ 4 else 0) _ x
    simpa using hstep 1 2 x
  have hd1 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ if s < 0 then 4 * s ^ 3 else 0)
      (if x < 0 then 12 * x ^ 2 else 0) x := fun x ↦ by
    convert hstep 4 1 x using 1; split_ifs <;> ring
  have hd2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ if s < 0 then 12 * s ^ 2 else 0)
      (if x < 0 then 24 * x else 0) x := fun x ↦ by
    convert hstep 12 0 x using 1; split_ifs <;> ring
  have hcont3 : Continuous (fun s : ℝ ↦ if s < 0 then 24 * s else 0) := by
    have heq : (fun s : ℝ ↦ if s < 0 then 24 * s else 0) = fun s ↦ 24 * min s 0 := by
      ext s; by_cases hs : s < 0 <;> simp [hs, le_of_lt, not_lt.mp]
    rw [heq]; exact continuous_const.mul (continuous_id.min continuous_const)
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd0 x).differentiableAt, by simp, ?_⟩
  rw [show deriv negPartPowFour = _ from funext fun x ↦ (hd0 x).deriv,
    show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun x : ℝ ↦ if x < 0 then 4 * x ^ 3 else 0) = _ from funext fun x ↦ (hd1 x).deriv,
    show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd2 x).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun x : ℝ ↦ if x < 0 then 12 * x ^ 2 else 0) = _ from
    funext fun x ↦ (hd2 x).deriv]
  exact contDiff_zero.mpr hcont3

private lemma interp1D_eq_cell_plus_jump {δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℝ) (k : ℤ) {x : ℝ}
    (hx1 : δ * ((k : ℝ) - 1) ≤ x) (hx2 : x < δ * ((k : ℝ) + 1)) :
    let s := (x - δ * (k : ℝ)) / δ
    let d4 (m : ℤ) := g (δ * ((m + 4 : ℤ) : ℝ)) - 4 * g (δ * ((m + 3 : ℤ) : ℝ)) +
      6 * g (δ * ((m + 2 : ℤ) : ℝ)) - 4 * g (δ * ((m + 1 : ℤ) : ℝ)) + g (δ * (m : ℝ))
    interp1D δ g x = cellPoly1D δ g k x +
      negPartPowFour s * (leftJumpPoly.eval s * d4 (k - 1) - rightJumpPoly.eval s * d4 k) := by
  dsimp only
  by_cases hx : x < δ * (k : ℝ)
  · have hfl : ⌊x / δ⌋ = k - 1 := floor_div_eq_of_mem_Ico hδ (by push_cast; linarith)
      (by push_cast; linarith)
    have hs : (x - δ * (k : ℝ)) / δ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hx) hδ
    have hs1 : (x - δ * ((k - 1 : ℤ) : ℝ)) / δ = (x - δ * (k : ℝ)) / δ + 1 := by
      push_cast; field_simp [hδ.ne']; ring
    rw [interp1D_def, hfl, negPartPowFour, ite_eq_left_iff.mpr fun h ↦ absurd hs h,
      cellPoly1D_def, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [interpWeight, hs1, eval_interpBasisPoly, leftJumpPoly, rightJumpPoly,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, show (0 : Fin 5).1 = 0 from rfl, show (1 : Fin 5).1 = 1 from rfl,
      show (2 : Fin 5).1 = 2 from rfl, show (3 : Fin 5).1 = 3 from rfl,
      show (4 : Fin 5).1 = 4 from rfl]
    push_cast
    have hr0 : (k : ℝ) + 0 = (k : ℝ) := by ring
    have hl0 : (k : ℝ) - 1 + 0 = (k : ℝ) - 1 := by ring
    have hl1 : (k : ℝ) - 1 + 1 = (k : ℝ) := by ring
    have hl2 : (k : ℝ) - 1 + 2 = (k : ℝ) + 1 := by ring
    have hl3 : (k : ℝ) - 1 + 3 = (k : ℝ) + 2 := by ring
    have hl4 : (k : ℝ) - 1 + 4 = (k : ℝ) + 3 := by ring
    rw [hr0, hl0, hl1, hl2, hl3, hl4]
    ring
  · have hfl : ⌊x / δ⌋ = k := floor_div_eq_of_mem_Ico hδ (not_lt.mp hx) hx2
    have hs : ¬ ((x - δ * (k : ℝ)) / δ < 0) :=
      not_lt.mpr (div_nonneg (sub_nonneg.mpr (not_lt.mp hx)) hδ.le)
    rw [interp1D_def, hfl, negPartPowFour, ite_eq_right_iff.mpr fun h ↦ absurd h hs, zero_mul,
      add_zero, cellPoly1D_def]

/-- The multivariate spline interpolant $Af$ is $C^3$ on $\mathbb{R}^d$ for every $\delta > 0$. -/
theorem contDiff_three_interpOp {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (f : (Fin d → ℝ) → ℝ) :
    ContDiff ℝ 3 (interpOp δ f) := by
  induction d with
  | zero =>
    have heq : interpOp δ f = fun _ ↦ f (gridPoint δ 0) := by
      ext x; rw [interpOp_def]
      have huniv : (Finset.univ : Finset (Fin 0 → Fin 5)) = {0} := by ext g; simp [funext_iff]
      rw [huniv, Finset.sum_singleton]
      simp
    rw [heq]; exact contDiff_const
  | succ d ih =>
    rw [contDiff_iff_contDiffAt]; intro x
    let k0 : ℤ := gridFloor δ x 0
    have hlo : δ * ((k0 : ℝ) - 1) < x 0 := by linarith [mul_gridFloor_le hδ x 0]
    have hhi : x 0 < δ * ((k0 : ℝ) + 1) := lt_mul_gridFloor_add_one hδ x 0
    let G : ℤ → (Fin (d + 1) → ℝ) → ℝ := fun m y ↦
      interpOp δ (fun z ↦ f (Fin.cons (δ * (m : ℝ)) z)) (Fin.tail y)
    have hG : ∀ m : ℤ, ContDiff ℝ 3 (G m) := fun m ↦
      (ih _).comp (contDiff_pi.mpr fun j ↦ by
        simpa [Fin.tail] using contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) j.succ)
    let D4 : ℤ → (Fin (d + 1) → ℝ) → ℝ := fun m y ↦
      G (m + 4) y - 4 * G (m + 3) y + 6 * G (m + 2) y - 4 * G (m + 1) y + G m y
    have hD4 : ∀ m : ℤ, ContDiff ℝ 3 (D4 m) := fun m ↦
      ((((hG (m + 4)).sub (contDiff_const.mul (hG (m + 3)))).add
        (contDiff_const.mul (hG (m + 2)))).sub (contDiff_const.mul (hG (m + 1)))).add (hG m)
    let F : (Fin (d + 1) → ℝ) → ℝ := fun y ↦
      (∑ i : Fin 5, interpWeight δ k0 i (y 0) * G (k0 + (i : ℤ)) y) +
      negPartPowFour ((y 0 - δ * (k0 : ℝ)) / δ) *
        (leftJumpPoly.eval ((y 0 - δ * (k0 : ℝ)) / δ) * D4 (k0 - 1) y -
         rightJumpPoly.eval ((y 0 - δ * (k0 : ℝ)) / δ) * D4 k0 y)
    have hU : IsOpen {y : Fin (d + 1) → ℝ | δ * ((k0 : ℝ) - 1) < y 0 ∧ y 0 < δ * ((k0 : ℝ) + 1)} :=
      (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Iio.preimage (continuous_apply 0))
    have hEq : interpOp δ f =ᶠ[nhds x] F :=
      Filter.eventually_of_mem (hU.mem_nhds ⟨hlo, hhi⟩) fun y hy ↦ by
        rw [interpOp_succ]
        have hstep := interp1D_eq_cell_plus_jump hδ
          (fun u ↦ interpOp δ (fun z ↦ f (Fin.cons u z)) (Fin.tail y)) k0 hy.1.le hy.2
        simpa [cellPoly1D_def, F, G, D4, Int.cast_add] using hstep
    have hc0 : ContDiff ℝ 3 (fun y : Fin (d + 1) → ℝ ↦ y 0) :=
      contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) 0
    have haff : ContDiff ℝ 3 (fun y : Fin (d + 1) → ℝ ↦ (y 0 - δ * (k0 : ℝ)) / δ) :=
      (hc0.sub contDiff_const).div_const δ
    have hL : ContDiff ℝ 3 (fun y : Fin (d + 1) → ℝ ↦
        leftJumpPoly.eval ((y 0 - δ * (k0 : ℝ)) / δ)) := by
      have heq : (fun y : Fin (d + 1) → ℝ ↦ leftJumpPoly.eval ((y 0 - δ * (k0 : ℝ)) / δ)) =
          fun y ↦ leftJumpPoly.aeval ((y 0 - δ * (k0 : ℝ)) / δ) :=
        funext fun y ↦ by simp
      rw [heq]; exact (Polynomial.contDiff_aeval leftJumpPoly 3).comp haff
    have hR : ContDiff ℝ 3 (fun y : Fin (d + 1) → ℝ ↦
        rightJumpPoly.eval ((y 0 - δ * (k0 : ℝ)) / δ)) := by
      have heq : (fun y : Fin (d + 1) → ℝ ↦ rightJumpPoly.eval ((y 0 - δ * (k0 : ℝ)) / δ)) =
          fun y ↦ rightJumpPoly.aeval ((y 0 - δ * (k0 : ℝ)) / δ) :=
        funext fun y ↦ by simp
      rw [heq]; exact (Polynomial.contDiff_aeval rightJumpPoly 3).comp haff
    have hF : ContDiff ℝ 3 F :=
      (ContDiff.sum fun i _ ↦ ((contDiff_interpWeight δ k0 i 3).comp hc0).mul (hG _)).add
        ((contDiff_three_negPartPowFour.comp haff).mul
          ((hL.mul (hD4 (k0 - 1))).sub (hR.mul (hD4 k0))))
    exact hF.contDiffAt.congr_of_eventuallyEq hEq

/-- Identification of the one-dimensional spline `interp1D` with the $d = 1$ case of `interpOp`. -/
theorem interp1D_eq_interpOp_one (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    interp1D δ g x = interpOp δ (fun y : Fin 1 → ℝ ↦ g (y 0)) (fun _ ↦ x) := by
  rw [interpOp_succ, interp1D_def, interp1D_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  rw [interpOp_def]
  have huniv : (Finset.univ : Finset (Fin 0 → Fin 5)) = {0} := by ext h; simp [funext_iff]
  rw [huniv, Finset.sum_singleton]; simp

/-- The one-dimensional degree-7 Hermite spline interpolator produces a $C^3$ function on
$\mathbb{R}$ for every step size $\delta > 0$. -/
theorem contDiff_three_interp1D {δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℝ) :
    ContDiff ℝ 3 (interp1D δ g) := by
  rw [show interp1D δ g = fun x ↦ interpOp δ (fun y : Fin 1 → ℝ ↦ g (y 0)) (fun _ ↦ x) from
    funext (interp1D_eq_interpOp_one δ g)]
  exact (contDiff_three_interpOp hδ _).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)

/-- The multivariate spline interpolant $Af$ is smooth (real-analytic, $C^\omega$) at almost
every point of $\mathbb{R}^d$ with respect to Lebesgue measure. -/
theorem ae_contDiffAt_top_interpOp {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (f : (Fin d → ℝ) → ℝ) :
    ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ContDiffAt ℝ ⊤ (interpOp δ f) x := by
  have hbad : volume (⋃ j : Fin d, ⋃ k : ℤ, {x : Fin d → ℝ | x j = δ * (k : ℝ)}) = 0 := by
    refine measure_iUnion_null fun j ↦ measure_iUnion_null fun k ↦ ?_
    have heq : {x : Fin d → ℝ | x j = δ * (k : ℝ)} =
        Set.pi Set.univ (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) j {δ * (k : ℝ)}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Function.update_apply]
      exact ⟨fun hx l ↦ by split_ifs with h <;> [exact h ▸ hx; trivial], fun h ↦ by simpa using h j⟩
    rw [heq, MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  filter_upwards [compl_mem_ae_iff.mpr hbad] with x hx
  let k := gridFloor δ x
  have hstrict : ∀ j : Fin d, δ * (k j : ℝ) < x j ∧ x j < δ * ((k j : ℝ) + 1) := fun j ↦
    ⟨lt_of_le_of_ne (mul_gridFloor_le hδ x j) fun heq ↦
      hx (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k j, heq.symm⟩⟩),
     lt_mul_gridFloor_add_one hδ x j⟩
  let U := ⋂ j : Fin d, {y : Fin d → ℝ | δ * (k j : ℝ) < y j ∧ y j < δ * ((k j : ℝ) + 1)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j ↦
    (isOpen_Ioi.preimage (continuous_apply j)).inter (isOpen_Iio.preimage (continuous_apply j))
  let F : (Fin d → ℝ) → ℝ := fun y ↦ ∑ idx : Fin d → Fin 5,
    (∏ j : Fin d, interpWeight δ (k j) (idx j) (y j)) * f (gridPoint δ (k + fun j ↦ (idx j : ℤ)))
  have hEq : interpOp δ f =ᶠ[nhds x] F :=
    Filter.eventually_of_mem (hU.mem_nhds (Set.mem_iInter.mpr hstrict)) fun y hy ↦ by
      have hfl : gridFloor δ y = k := by
        ext j; have hj := Set.mem_iInter.mp hy j
        rw [gridFloor_apply]; exact floor_div_eq_of_mem_Ico hδ hj.1.le hj.2
      rw [interpOp_def, hfl]
  have hF : ContDiff ℝ ⊤ F := ContDiff.sum fun idx _ ↦
    (contDiff_prod fun j _ ↦
      (contDiff_interpWeight δ (k j) (idx j) ⊤).comp
        (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)).mul contDiff_const
  exact hF.contDiffAt.congr_of_eventuallyEq hEq

end Papers.arxiv_2312_10831
