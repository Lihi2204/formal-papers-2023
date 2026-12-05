module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DifferenceEquation.LatticeDifferential.BesselLaplace
public import PaperLib.Combinatorics.WeightedGraph.Cayley
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Papers.arxiv_2305_00202.Defs

/-!
# Cayley Graph $X_m$, Twisted Eigenfunctions, and Twisted Heat Kernel

Formalizes Section 2 (`main.tex`, lines 434–589) of
Jorgenson–Karlsson–Smajlović (`arXiv:2305.00202`): the nearest-neighbor weighted Cayley graph $X_m$
on $\mathbb{Z}/m\mathbb{Z}$ and its covering by $\mathbb{Z}$, the $\chi_\beta$-twisted Laplacian
eigenfunctions and eigenvalues, the $\chi_\beta$-twisted heat kernel `twistedHeatKernel` via the
method of images, its equivariance, discrete heat equation, initial condition, reduced form, and
finite spectral expansion `twistedHeatKernel_eq_spectral`.

## Main declarations

* **Cayley graph $X_m$ and covering**: `cycleGen`, `cycleGen_def`, `cycleGen_apply`,
  `cycleGenWeight`, `cycleGenWeight_def`, `cycleGenWeight_apply`, `intCycleWeight`,
  `intCycleWeight_def`, `intCycleWeight_apply`, `circleGen`, `circleGen_def`, `circleGen_apply`,
  `circleWeight`, `circleWeight_def`, `circleWeight_apply`, `isSymmWeight_intCycleWeight`,
  `isRegularWeight_intCycleWeight`, `isSymmWeight_circleWeight`, `isRegularWeight_circleWeight`,
  `isCoveringWith_int_circle`, `circleWeight_two_eq_one`, `latticeHeatKernel_eq_besselI`,
  `hasDerivAt_latticeHeatKernel_half`.
* **Twisted eigenfunctions and eigenvalues**: `circleEigenfun`, `circleEigenfun_def`,
  `circleLaplacianEigenval`, `circleLaplacianEigenval_def`, `circleLaplacianEigenval_nonneg`,
  `circleLaplacianEigenval_eq_cos`, `circleLaplacianEigenval_sub_one`,
  `circleLaplacianEigenval_cast`, `circleLaplacianEigenval_zero_pos`,
  `circleLaplacianEigenval_pos_of_not_int`, `sum_circleEigenfun_mul_star`,
  `circleEigenfun_laplacian_eq`, `normLaplacian_stdAddChar_eigenvalue`.
* **Twisted heat kernel and spectral expansion**: `twistedHeatKernel`, `twistedHeatKernel_def`,
  `twistedHeatKernel_eq_besselI`, `summable_abs_besselI_add_mul`,
  `tsum_abs_besselI_add_mul_le_exp`, `summable_twistedHeatKernel`, `norm_twistedHeatKernel_le_one`,
  `twistedHeatKernel_zero_time`, `twistedHeatKernel_zero_time_self`,
  `twistedHeatKernel_zero_time_of_mem_Ico`, `not_twistedHeatKernel_realValued`,
  `not_twistedHeatKernel_zmod_periodic`, `twistedHeatKernel_add_mul_left`,
  `twistedHeatKernel_add_mul_right`, `hasDerivAt_twistedHeatKernel`,
  `continuous_twistedHeatKernel`, `tendsto_twistedHeatKernel_zero_right`,
  `tendsto_twistedHeatKernel_zero_right_of_mem_Ico`, `twistedHeatKernel_eq_reduced`,
  `spectralHeatSum`, `spectralHeatSum_def`, `spectralHeatSum_eq`,
  `not_twistedHeatKernel_eq_sum_range_succ`, `twistedHeatKernel_eq_spectral`.

## Source correspondence

Corresponds to `main.tex` Section 2.

## Formalization Notes

* **Erratum #5** (`line 512`): `not_twistedHeatKernel_realValued` and
  `not_twistedHeatKernel_zmod_periodic` refute real-valuedness and
  $\mathbb{Z}/m\mathbb{Z}$-periodicity at $m = 3$, $\beta = 1/3$; the kernel is $\mathbb{C}$-valued
  and $\chi_\beta$-equivariant (`twistedHeatKernel_add_mul_left`,
  `twistedHeatKernel_add_mul_right`).
* **Erratum #6** (`line 578`):
  `not_twistedHeatKernel_eq_sum_range_succ` refutes the literal upper summation limit $j = m$
  (`Finset.range (m + 1)`) at $m = 2$, $\beta = 0$; `twistedHeatKernel_eq_spectral` proves the
  repaired expansion over $0 \le j \le m - 1$ (`Finset.range m`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped Topology

/-! ### Private algebraic and analytic helpers -/

private lemma complex_two_mul_cos (z : ℂ) :
    2 * Complex.cos z = Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

private lemma norm_cexp_two_pi_I_mul_real (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_cexp_neg_two_pi_I_mul_int (β : ℝ) (k : ℤ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ))‖ = 1 := by
  simpa [mul_assoc, neg_mul] using norm_cexp_two_pi_I_mul_real (-β * k)

private lemma not_dvd_of_abs_lt {m : ℕ} {d : ℤ} (h1 : -(m : ℤ) < d) (h2 : d < m) (hd : d ≠ 0) :
    ¬ (m : ℤ) ∣ d := by
  rintro ⟨k, rfl⟩; rcases lt_trichotomy k 0 with hk | rfl | hk
  · have : (m : ℤ) * k ≤ -(m : ℤ) := by nlinarith
    linarith
  · exact hd (mul_zero _)
  · have : (m : ℤ) ≤ (m : ℤ) * k := by nlinarith
    linarith

private lemma zmod_val_eq_remMod {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    ((z : ZMod m).val : ℤ) = remMod m z := by
  have : NeZero m := ⟨by omega⟩; rw [remMod_def, ZMod.val_intCast]
  exact (Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))).symm

private lemma sqrt_inv_mul_self_cast {m : ℕ} :
    (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * (((Real.sqrt m)⁻¹ : ℝ) : ℂ) = (m : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m),
    Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma star_cexp_two_pi_I_real (x : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

/-! ### Section 1: Cayley Graph $X_m$, Coverings, and Eigenfunctions -/

section CayleyGraph

/-- Standard nearest-neighbor generator map `{1, -1}` on `ℤ`. -/
def cycleGen : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else -1

/-- Definitional unfolding of `Papers.arxiv_2305_00202.cycleGen`. -/
theorem cycleGen_def : cycleGen = fun i : Fin 2 ↦ if i = 0 then 1 else -1 := rfl

@[simp, grind =] theorem cycleGen_apply (i : Fin 2) : cycleGen i = if i = 0 then 1 else -1 := rfl

/-- Uniform probability weights `(1 / 2, 1 / 2)` on the two generators of the cycle graph. -/
def cycleGenWeight : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional unfolding of `Papers.arxiv_2305_00202.cycleGenWeight`. -/
theorem cycleGenWeight_def : cycleGenWeight = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := rfl

@[simp, grind =] theorem cycleGenWeight_apply (i : Fin 2) : cycleGenWeight i = 1 / 2 := rfl

/-- Nearest-neighbor weighted Cayley graph weight on `ℤ` with step weights `1 / 2`. -/
def intCycleWeight : ℤ → ℤ → ℝ := WeightedGraph.cayleyWeight cycleGen cycleGenWeight

/-- Definitional unfolding of `Papers.arxiv_2305_00202.intCycleWeight`. -/
theorem intCycleWeight_def :
    intCycleWeight = WeightedGraph.cayleyWeight cycleGen cycleGenWeight := rfl

/-- Pointwise evaluation of `Papers.arxiv_2305_00202.intCycleWeight`. -/
theorem intCycleWeight_apply (x y : ℤ) :
    intCycleWeight x y = WeightedGraph.cayleyWeight cycleGen cycleGenWeight x y := rfl

/-- Nearest-neighbor generator map `{1, -1}` on `ZMod m`. -/
def circleGen (m : ℕ) : Fin 2 → ZMod m := Int.castAddHom (ZMod m) ∘ cycleGen

/-- Definitional unfolding of `Papers.arxiv_2305_00202.circleGen`. -/
theorem circleGen_def (m : ℕ) : circleGen m = Int.castAddHom (ZMod m) ∘ cycleGen := rfl

@[simp, grind =]
theorem circleGen_apply (m : ℕ) (i : Fin 2) : circleGen m i = (cycleGen i : ZMod m) := rfl

/-- Weighted Cayley graph weight on `X_m = ZMod m` (preserving multiedges at `m = 2`). -/
def circleWeight (m : ℕ) : ZMod m → ZMod m → ℝ :=
  WeightedGraph.cayleyWeight (circleGen m) cycleGenWeight

/-- Definitional unfolding of `Papers.arxiv_2305_00202.circleWeight`. -/
theorem circleWeight_def (m : ℕ) :
    circleWeight m = WeightedGraph.cayleyWeight (circleGen m) cycleGenWeight := rfl

/-- Pointwise evaluation of `Papers.arxiv_2305_00202.circleWeight`. -/
theorem circleWeight_apply (m : ℕ) (x y : ZMod m) :
    circleWeight m x y = WeightedGraph.cayleyWeight (circleGen m) cycleGenWeight x y := rfl

private lemma cycleGenWeight_nonneg (i : Fin 2) : 0 ≤ cycleGenWeight i := by
  rw [cycleGenWeight_apply]; norm_num

private lemma cycleGen_swap_inv (i : Fin 2) : cycleGen (Equiv.swap 0 1 i) = -cycleGen i ∧
    cycleGenWeight (Equiv.swap 0 1 i) = cycleGenWeight i := by fin_cases i <;> simp

private lemma circleGen_swap_inv (m : ℕ) (i : Fin 2) :
    circleGen m (Equiv.swap 0 1 i) = -circleGen m i ∧
      cycleGenWeight (Equiv.swap 0 1 i) = cycleGenWeight i :=
  ⟨by rw [circleGen_apply, circleGen_apply, (cycleGen_swap_inv i).1, Int.cast_neg],
    (cycleGen_swap_inv i).2⟩

/-- `intCycleWeight` is symmetric and locally summable on `ℤ`. -/
theorem isSymmWeight_intCycleWeight : WeightedGraph.IsSymmWeight intCycleWeight :=
  WeightedGraph.isSymmWeight_cayleyWeight_of_perm cycleGenWeight_nonneg (Equiv.swap 0 1)
    cycleGen_swap_inv

/-- `intCycleWeight` is `1`-regular on `ℤ`. -/
theorem isRegularWeight_intCycleWeight : WeightedGraph.IsRegularWeight intCycleWeight 1 := by
  have h := WeightedGraph.isRegularWeight_cayleyWeight_of_perm cycleGenWeight_nonneg
    (Equiv.swap 0 1) cycleGen_swap_inv
  rwa [show (∑ i : Fin 2, cycleGenWeight i) = 1 by norm_num [Fin.sum_univ_two]] at h

/-- `circleWeight m` is symmetric and locally summable on `ZMod m`. -/
theorem isSymmWeight_circleWeight (m : ℕ) : WeightedGraph.IsSymmWeight (circleWeight m) :=
  WeightedGraph.isSymmWeight_cayleyWeight_of_perm cycleGenWeight_nonneg (Equiv.swap 0 1)
    (circleGen_swap_inv m)

/-- `circleWeight m` is `1`-regular on `ZMod m`. -/
theorem isRegularWeight_circleWeight (m : ℕ) :
    WeightedGraph.IsRegularWeight (circleWeight m) 1 := by
  have h := WeightedGraph.isRegularWeight_cayleyWeight_of_perm cycleGenWeight_nonneg
    (Equiv.swap 0 1) (circleGen_swap_inv m)
  rwa [show (∑ i : Fin 2, cycleGenWeight i) = 1 by norm_num [Fin.sum_univ_two]] at h

/-- `Int.castAddHom (ZMod m)` is a Chung–Yau covering `ℤ → ZMod m` with scaling `1`. -/
theorem isCoveringWith_int_circle (m : ℕ) : WeightedGraph.IsCoveringWith intCycleWeight
    (circleWeight m) (Int.castAddHom (ZMod m)) (fun _ ↦ 1) :=
  WeightedGraph.isCoveringWith_cayleyWeight_addMonoidHom cycleGen cycleGenWeight
    (Int.castAddHom (ZMod m)) ZMod.intCast_surjective

/-- At `m = 2`, the collapsed multiedge weight between `0` and `1` in `circleWeight 2` is `1`. -/
theorem circleWeight_two_eq_one : circleWeight 2 0 1 = 1 := by
  simpa only [circleWeight_def, circleGen_def, cycleGen_def, cycleGenWeight_def] using
    WeightedGraph.isCoveringWith_cayleyWeight_int_zmod2.2.2.1

/-- Relation between `Lattice.heatKernel (1 / 2) (x - y) t` and `Real.besselI` (`line 499`). -/
theorem latticeHeatKernel_eq_besselI (x y : ℤ) (t : ℝ) :
    Lattice.heatKernel (1 / 2) (x - y) t = Real.exp (-t) * Real.besselI ((x - y : ℤ) : ℝ) t := by
  rw [Lattice.heatKernel_def]; congr 2 <;> ring

/-- Discrete heat equation for `Lattice.heatKernel (1 / 2) (x - y) t` on `ℤ`. -/
theorem hasDerivAt_latticeHeatKernel_half (x y : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ Lattice.heatKernel (1 / 2) (x - y) s)
      (-(Lattice.heatKernel (1 / 2) (x - y) t -
        (1 / 2 : ℝ) * (Lattice.heatKernel (1 / 2) (x - 1 - y) t +
          Lattice.heatKernel (1 / 2) (x + 1 - y) t))) t := by
  refine (Lattice.hasDerivAt_heatKernel (1 / 2) (x - y) t).congr_deriv ?_
  rw [show x - 1 - y = x - y - 1 by ring, show x + 1 - y = x - y + 1 by ring]; ring

/-- Normalized `χ_β`-twisted eigenfunction `ψ_j(x) = m^{-1/2} exp (2π i (j + β) x / m)` on `ℤ`.
-/
def circleEigenfun (m : ℕ) (β : ℝ) (j : ℕ) (x : ℤ) : ℂ :=
  (((Real.sqrt m)⁻¹ : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) * (x : ℂ) / (m : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.circleEigenfun`. -/
theorem circleEigenfun_def (m : ℕ) (β : ℝ) (j : ℕ) (x : ℤ) :
    circleEigenfun m β j x = (((Real.sqrt m)⁻¹ : ℝ) : ℂ) * Complex.exp
      (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) * (x : ℂ) / (m : ℂ)) := rfl

/-- `χ_β`-twisted Laplacian eigenvalue `λ_j = 2 sin^2 (π (j + β) / m)`. -/
def circleLaplacianEigenval (m : ℕ) (β : ℝ) (j : ℕ) : ℝ :=
  2 * Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2305_00202.circleLaplacianEigenval`. -/
theorem circleLaplacianEigenval_def (m : ℕ) (β : ℝ) (j : ℕ) :
    circleLaplacianEigenval m β j = 2 * Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2 := rfl

/-- Nonnegativity of `circleLaplacianEigenval m β j`. -/
theorem circleLaplacianEigenval_nonneg (m : ℕ) (β : ℝ) (j : ℕ) :
    0 ≤ circleLaplacianEigenval m β j := by rw [circleLaplacianEigenval_def]; positivity

/-- Cosine identity `circleLaplacianEigenval m β j = 1 - cos (2π (j + β) / m)`. -/
theorem circleLaplacianEigenval_eq_cos (m : ℕ) (β : ℝ) (j : ℕ) :
    circleLaplacianEigenval m β j = 1 - Real.cos (2 * Real.pi * ((j : ℝ) + β) / m) := by
  rw [circleLaplacianEigenval_def,
    show 2 * Real.pi * ((j : ℝ) + β) / m = 2 * (Real.pi * ((j : ℝ) + β) / m) by ring,
    Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * ((j : ℝ) + β) / m)]

/-- Shifted cosine identity `circleLaplacianEigenval m β j - 1 = -cos (2π (j + β) / m)`. -/
theorem circleLaplacianEigenval_sub_one (m : ℕ) (β : ℝ) (j : ℕ) :
    circleLaplacianEigenval m β j - 1 = -Real.cos (2 * Real.pi * ((j : ℝ) + β) / m) := by
  rw [circleLaplacianEigenval_eq_cos]; ring

/-- Complex exponential form of `circleLaplacianEigenval` (`eq: lambda j`). -/
theorem circleLaplacianEigenval_cast (m : ℕ) (β : ℝ) (j : ℕ) :
    (circleLaplacianEigenval m β j : ℂ) = 1 - (1 / 2 : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) / (m : ℂ)) +
        Complex.exp (-2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) / (m : ℂ))) := by
  rw [circleLaplacianEigenval_eq_cos, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos]
  have hcos := complex_two_mul_cos (2 * (Real.pi : ℂ) * (((j : ℝ) + β : ℝ) : ℂ) / (m : ℂ))
  push_cast at hcos ⊢
  rw [show 2 * (Real.pi : ℂ) * ((j : ℂ) + (β : ℂ)) / (m : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * ((j : ℂ) + (β : ℂ)) / (m : ℂ) by ring,
    show -(2 * (Real.pi : ℂ) * ((j : ℂ) + (β : ℂ)) / (m : ℂ)) * Complex.I =
      -2 * Real.pi * Complex.I * ((j : ℂ) + (β : ℂ)) / (m : ℂ) by ring] at hcos
  linear_combination -hcos / 2

/-- Strict positivity of untwisted nonzero-mode eigenvalues `0 < circleLaplacianEigenval m 0 j` for
`0 < j < m`. -/
theorem circleLaplacianEigenval_zero_pos {m j : ℕ} (hj0 : 0 < j) (hjm : j < m) :
    0 < circleLaplacianEigenval m 0 j := by
  rw [circleLaplacianEigenval_def, add_zero,
    show Real.pi * (j : ℝ) / m = (j : ℝ) * Real.pi / m by ring]
  have := sin_div_pos_of_mem_Ioo hj0 hjm; positivity

/-- Strict positivity `0 < circleLaplacianEigenval m β j` when `1 ≤ m` and `β ∉ ℤ`. -/
theorem circleLaplacianEigenval_pos_of_not_int {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) (j : ℕ) : 0 < circleLaplacianEigenval m β j := by
  rw [circleLaplacianEigenval_def,
    show Real.pi * ((j : ℝ) + β) / m = ((j : ℝ) + β) * Real.pi / m by ring]
  have := sin_add_div_ne_zero hm hβ j; positivity

private lemma circleEigenfun_mul_star_general (m : ℕ) (β : ℝ) (j₁ j₂ : ℕ) (x y : ℤ) :
    circleEigenfun m β j₁ x * star (circleEigenfun m β j₂ y) = (m : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((j₁ : ℝ) + β : ℝ) : ℂ) * (x : ℂ) - (((j₂ : ℝ) + β : ℝ) : ℂ) * (y : ℂ)) /
          (m : ℂ)) := by
  rw [circleEigenfun_def, circleEigenfun_def, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, show 2 * (Real.pi : ℂ) * Complex.I * (((j₂ : ℝ) + β : ℝ) : ℂ) *
      (y : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (((((j₂ : ℝ) + β) * (y : ℝ) / m : ℝ) : ℂ)) by push_cast; ring,
    star_cexp_two_pi_I_real, mul_mul_mul_comm, sqrt_inv_mul_self_cast, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Orthonormality of `{circleEigenfun m β j}_{j < m}` on `{0, ..., m - 1}`. -/
theorem sum_circleEigenfun_mul_star {m : ℕ} (hm : 1 ≤ m) (β : ℝ) {j₁ j₂ : ℕ} (hj₁ : j₁ < m)
    (hj₂ : j₂ < m) :
    ∑ x ∈ Finset.range m, circleEigenfun m β j₁ (x : ℤ) * star (circleEigenfun m β j₂ (x : ℤ)) =
      if j₁ = j₂ then 1 else 0 := by
  have hterm (x : ℕ) : circleEigenfun m β j₁ (x : ℤ) * star (circleEigenfun m β j₂ (x : ℤ)) =
      (m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
        (((j₁ : ℤ) - j₂ : ℤ) : ℂ) * (x : ℂ) / (m : ℂ)) := by
    rw [circleEigenfun_mul_star_general]; congr 3; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have horth := twistedCosecSum_zero_exp hm ((j₁ : ℤ) - j₂) 0; rw [twistedCosecSum_def] at horth
  have h0 : (m : ℂ)⁻¹ * ∑ x ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I *
      (((j₁ : ℤ) - j₂ : ℤ) : ℂ) * (x : ℂ) / (m : ℂ)) =
      if (m : ℤ) ∣ (j₁ : ℤ) - j₂ then 1 else 0 := by simpa using horth
  have hdvd : (m : ℤ) ∣ (j₁ : ℤ) - j₂ ↔ j₁ = j₂ :=
    ⟨fun h ↦ by by_contra hne; exact not_dvd_of_abs_lt (by omega) (by omega) (by omega) h,
      fun h ↦ by simp [h]⟩
  rw [h0]; simp_rw [hdvd]

/-- Pointwise Laplacian eigenvalue equation for `circleEigenfun m β j` on `ℤ`. -/
theorem circleEigenfun_laplacian_eq (m : ℕ) (β : ℝ) (j : ℕ) (x : ℤ) :
    circleEigenfun m β j x -
        (1 / 2 : ℂ) * (circleEigenfun m β j (x - 1) + circleEigenfun m β j (x + 1)) =
      (circleLaplacianEigenval m β j : ℂ) * circleEigenfun m β j x := by
  rw [circleLaplacianEigenval_cast, circleEigenfun_def, circleEigenfun_def, circleEigenfun_def]
  have hshift (d : ℤ) : Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) *
        ((x + d : ℤ) : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) * (d : ℂ) / (m : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) * (x : ℂ) / (m : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsub := hshift (-1); have hadd := hshift 1
  rw [show x + -1 = x - 1 by ring,
    show 2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) * ((-1 : ℤ) : ℂ) / (m : ℂ) =
      -2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) / (m : ℂ) by push_cast; ring] at hsub
  rw [show 2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) * ((1 : ℤ) : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) / (m : ℂ) by push_cast; ring] at hadd
  rw [hsub, hadd]; ring

/-- For `1 ≤ m` (`[NeZero m]`), `y ↦ ZMod.stdAddChar ((j : ZMod m) * y)` is an eigenfunction of
`WeightedGraph.normLaplacian (circleWeight m)` with eigenvalue `circleLaplacianEigenval m 0 j`. -/
theorem normLaplacian_stdAddChar_eigenvalue (m : ℕ) [NeZero m] (j : ℕ) :
    WeightedGraph.normLaplacian (circleWeight m) (isSymmWeight_circleWeight m)
        (WeightedGraph.cayleyLpOfFun fun y : ZMod m ↦ ZMod.stdAddChar ((j : ZMod m) * y)) =
      (circleLaplacianEigenval m 0 j : ℂ) •
        WeightedGraph.cayleyLpOfFun fun y : ZMod m ↦ ZMod.stdAddChar ((j : ZMod m) * y) := by
  let χ : AddChar (ZMod m) ℂ :=
    ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft (j : ZMod m))
  have hdeg : 0 < ∑ i : Fin 2, cycleGenWeight i := by
    norm_num [Fin.sum_univ_two, cycleGenWeight_apply]
  have hL := WeightedGraph.normLaplacian_cayleyLpOfFun_addChar (circleGen m) cycleGenWeight
    (isSymmWeight_circleWeight m) hdeg χ
  have hden : (∑ i : Fin 2, cycleGenWeight i : ℂ) = 1 := by
    norm_num [Fin.sum_univ_two, cycleGenWeight_apply]
  have h0 : χ (circleGen m 0) = ZMod.stdAddChar ((j : ℤ) : ZMod m) := by
    change ZMod.stdAddChar ((j : ZMod m) * ((1 : ℤ) : ZMod m)) = _; simp
  have h1 : χ (circleGen m 1) = ZMod.stdAddChar ((-j : ℤ) : ZMod m) := by
    change ZMod.stdAddChar ((j : ZMod m) * ((-1 : ℤ) : ZMod m)) = _; simp
  have hnum : (∑ i : Fin 2, (cycleGenWeight i : ℂ) * χ (circleGen m i)) = (1 / 2 : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + 0 : ℝ) : ℂ) / (m : ℂ)) +
        Complex.exp (-2 * Real.pi * Complex.I * (((j : ℝ) + 0 : ℝ) : ℂ) / (m : ℂ))) := by
    rw [Fin.sum_univ_two, cycleGenWeight_apply, cycleGenWeight_apply, h0, h1,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; push_cast; norm_num; ring
  rw [hden, div_one, hnum, ← circleLaplacianEigenval_cast m 0 j] at hL; exact hL

end CayleyGraph

/-! ### Section 2: Twisted Heat Kernel & Spectral Expansion -/

section TwistedHeatKernel

/-- The `χ_β`-twisted heat kernel on `X_m`, obtained by the method of images from
`Lattice.heatKernel (1 / 2)` (`eq: explicit m,b,beta twisted HK`). -/
def twistedHeatKernel (m : ℕ) (β : ℝ) (x y : ℤ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
    (Lattice.heatKernel (1 / 2) (x - y + k * m) t : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.twistedHeatKernel`. -/
theorem twistedHeatKernel_def (m : ℕ) (β : ℝ) (x y : ℤ) (t : ℝ) : twistedHeatKernel m β x y t =
    ∑' k : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
      (Lattice.heatKernel (1 / 2) (x - y + k * m) t : ℂ) := rfl

/-- Explicit modified Bessel series form of `twistedHeatKernel` (`line 527`). -/
theorem twistedHeatKernel_eq_besselI (m : ℕ) (β : ℝ) (x y : ℤ) (t : ℝ) :
    twistedHeatKernel m β x y t =
      ∑' k : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
        Complex.exp (-(t : ℂ)) * (Real.besselI ((x - y + k * m : ℤ) : ℝ) t : ℂ) := by
  rw [twistedHeatKernel_def]; refine tsum_congr fun k ↦ ?_
  rw [Lattice.heatKernel_def, show (-2 : ℝ) * (1 / 2 : ℝ) * t = -t by ring,
    show 2 * (1 / 2 : ℝ) * t = t by ring, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, ← mul_assoc]

private lemma summable_int_pow_div_factorial (r : ℝ) :
    Summable (fun ℓ : ℤ ↦ r ^ ℓ.natAbs / (ℓ.natAbs.factorial : ℝ)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using Real.summable_pow_div_factorial r,
    by simpa using Real.summable_pow_div_factorial r⟩

private lemma summable_abs_latticeHeatKernel (t : ℝ) :
    Summable (fun ℓ : ℤ ↦ |Lattice.heatKernel (1 / 2) ℓ t|) :=
  ((summable_int_pow_div_factorial |(1 / 2 : ℝ) * t|).mul_left
    (Real.exp (-t) * Real.exp (((1 / 2 : ℝ) * t) ^ 2))).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun ℓ ↦ (Lattice.abs_heatKernel_le_factorial (1 / 2) t ℓ).trans_eq <| by
      rw [show (-2 : ℝ) * (1 / 2 : ℝ) * t = -t by ring]; ring

private lemma shift_mul_injective {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    Function.Injective (fun k : ℤ ↦ a + k * m) := fun _ _ hk ↦
  mul_right_cancel₀ (by omega : (m : ℤ) ≠ 0) (add_left_cancel hk)

/-- Summability of `k ↦ |Real.besselI (x + k * m) t|` over `k : ℕ` for `1 ≤ m`. -/
theorem summable_abs_besselI_add_mul {m : ℕ} (hm : 1 ≤ m) (x : ℤ) (t : ℝ) :
    Summable (fun k : ℕ ↦ |Real.besselI ((x + (k : ℤ) * m : ℤ) : ℝ) t|) := by
  refine ((summable_abs_latticeHeatKernel t).comp_injective
    ((shift_mul_injective hm x).comp Nat.cast_injective) |>.mul_left (Real.exp t)).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Lattice.heatKernel_def, show (-2 : ℝ) * (1 / 2 : ℝ) * t = -t by ring,
    show 2 * (1 / 2 : ℝ) * t = t by ring, abs_mul, abs_of_pos (Real.exp_pos (-t)),
    ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Bessel series domination bound `∑' k : ℕ, |I_{x + k m}(t)| ≤ exp t` for `1 ≤ m`, `0 ≤ t`.
-/
theorem tsum_abs_besselI_add_mul_le_exp {m : ℕ} (hm : 1 ≤ m) (x : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ, |Real.besselI ((x + (k : ℤ) * m : ℤ) : ℝ) t| ≤ Real.exp t := by
  have hinj : Function.Injective (fun k : ℕ ↦ x + (k : ℤ) * m) :=
    (shift_mul_injective hm x).comp Nat.cast_injective
  have hle1 : ∑' k : ℕ, Lattice.heatKernel (1 / 2) (x + (k : ℤ) * m) t ≤ 1 := by
    refine ((Lattice.hasSum_heatKernel (1 / 2) t).summable.comp_injective hinj).tsum_le_of_sum_le
      fun s ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Finset.sum_image (f := fun ℓ ↦ Lattice.heatKernel (1 / 2) ℓ t) (fun _ _ _ _ h ↦ hinj h)]
    exact sum_le_hasSum _ (fun ℓ _ ↦ Lattice.heatKernel_nonneg (by norm_num) ht ℓ)
      (Lattice.hasSum_heatKernel (1 / 2) t)
  have hrew : (fun k : ℕ ↦ |Real.besselI ((x + (k : ℤ) * m : ℤ) : ℝ) t|) =
      fun k : ℕ ↦ Real.exp t * Lattice.heatKernel (1 / 2) (x + (k : ℤ) * m) t := by
    ext k; rw [abs_of_nonneg (Real.besselI_int_nonneg _ ht), Lattice.heatKernel_def,
      show (-2 : ℝ) * (1 / 2 : ℝ) * t = -t by ring, show 2 * (1 / 2 : ℝ) * t = t by ring,
      ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hrew, tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos t).le).trans_eq (mul_one _)

private lemma norm_twistedHeatKernel_term (β : ℝ) (a k : ℤ) (t : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
        (Lattice.heatKernel (1 / 2) a t : ℂ)‖ = |Lattice.heatKernel (1 / 2) a t| := by
  rw [norm_mul, norm_cexp_neg_two_pi_I_mul_int, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Absolute summability of the image series defining `twistedHeatKernel` for `1 ≤ m`. -/
theorem summable_twistedHeatKernel {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) (t : ℝ) :
    Summable fun k : ℤ ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
      (Lattice.heatKernel (1 / 2) (x - y + k * m) t : ℂ) := by
  refine Summable.of_norm ?_; simp_rw [norm_twistedHeatKernel_term]
  exact (summable_abs_latticeHeatKernel t).comp_injective (shift_mul_injective hm (x - y))

/-- Uniform bound `‖twistedHeatKernel m β x y t‖ ≤ 1` for `1 ≤ m` and `0 ≤ t`. -/
theorem norm_twistedHeatKernel_le_one {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) {t : ℝ}
    (ht : 0 ≤ t) : ‖twistedHeatKernel m β x y t‖ ≤ 1 := by
  have hinj := shift_mul_injective hm (x - y)
  have hle_norm :
      ‖twistedHeatKernel m β x y t‖ ≤ ∑' k : ℤ, Lattice.heatKernel (1 / 2) (x - y + k * m) t := by
    rw [twistedHeatKernel_def]
    refine (norm_tsum_le_tsum_norm (summable_twistedHeatKernel hm β x y t).norm).trans_eq
      (tsum_congr fun k ↦ ?_)
    rw [norm_twistedHeatKernel_term, abs_of_nonneg (Lattice.heatKernel_nonneg (by norm_num) ht _)]
  refine hle_norm.trans
    (((Lattice.hasSum_heatKernel (1 / 2) t).summable.comp_injective hinj).tsum_le_of_sum_le
      fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← Finset.sum_image (f := fun ℓ ↦ Lattice.heatKernel (1 / 2) ℓ t) (fun _ _ _ _ h ↦ hinj h)]
  exact sum_le_hasSum _ (fun ℓ _ ↦ Lattice.heatKernel_nonneg (by norm_num) ht ℓ)
    (Lattice.hasSum_heatKernel (1 / 2) t)

/-- Initial value of `twistedHeatKernel` at `t = 0`. -/
theorem twistedHeatKernel_zero_time {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) :
    twistedHeatKernel m β x y 0 = if (m : ℤ) ∣ x - y then
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (((x - y).ediv m : ℤ) : ℂ)) else 0 := by
  rw [twistedHeatKernel_def]; have hm0 : (m : ℤ) ≠ 0 := by omega
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq_eq : q = (x - y).ediv m := by
      change q = (x - y) / m; rw [hq, mul_comm]; exact (Int.mul_ediv_cancel q hm0).symm
    subst hq_eq; rw [tsum_eq_single (-((x - y).ediv m))]
    · rw [show x - y + (-((x - y).ediv m)) * m = 0 by linarith, Lattice.heatKernel_zero_time]
      simp only [↓reduceIte, Complex.ofReal_one, mul_one]; congr 1; push_cast; ring
    · intro k hk; have hne : x - y + k * m ≠ 0 := fun hz ↦ hk (mul_right_cancel₀ hm0 (by linarith))
      rw [Lattice.heatKernel_zero_time]; simp [hne]
  · rw [show (fun k : ℤ ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
        (Lattice.heatKernel (1 / 2) (x - y + k * m) 0 : ℂ)) = fun _ ↦ 0 from funext fun k ↦ by
      have hne : x - y + k * m ≠ 0 := fun h0 ↦ hdvd ⟨-k, by linarith⟩
      rw [Lattice.heatKernel_zero_time]; simp [hne], tsum_zero]

/-- Diagonal initial value `twistedHeatKernel m β x x 0 = 1` for `1 ≤ m`. -/
theorem twistedHeatKernel_zero_time_self {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x : ℤ) :
    twistedHeatKernel m β x x 0 = 1 := by
  rw [twistedHeatKernel_zero_time hm, sub_self]; simp only [dvd_zero, ↓reduceIte]
  change Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (((0 : ℤ) / (m : ℤ) : ℤ) : ℂ)) = 1
  rw [Int.zero_ediv, Int.cast_zero, mul_zero, Complex.exp_zero]

/-- Initial value `twistedHeatKernel m β x y 0 = if x = y then 1 else 0` when `x, y ∈ [0, m)`. -/
theorem twistedHeatKernel_zero_time_of_mem_Ico {m : ℕ} (hm : 1 ≤ m) (β : ℝ) {x y : ℤ}
    (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) :
    twistedHeatKernel m β x y 0 = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy; simp [twistedHeatKernel_zero_time_self hm]
  · rw [twistedHeatKernel_zero_time hm]
    have hndvd := not_dvd_of_abs_lt (m := m) (by omega) (by omega) (sub_ne_zero.mpr hxy)
    simp only [hndvd, ↓reduceIte]; simp [hxy]

private lemma im_twistedHeatKernel_three_one_third :
    (twistedHeatKernel 3 (1 / 3) 3 0 0).im = Real.sqrt 3 / 2 := by
  rw [twistedHeatKernel_zero_time (by norm_num) (1 / 3) 3 0]
  have hdvd : (3 : ℤ) ∣ 3 - 0 := ⟨1, by norm_num⟩
  simp only [Nat.cast_ofNat, hdvd, ↓reduceIte, show ((3 - 0 : ℤ).ediv 3) = 1 by decide]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 3 : ℝ) : ℂ) * ((1 : ℤ) : ℂ) =
      (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

/-- **Erratum #5 (part 1)**: disproves `K_{X_m, \chi_\beta}` being real-valued
(`eq:beta_twisted_HK`). -/
theorem not_twistedHeatKernel_realValued :
    ¬ (∀ (m : ℕ), 1 < m → ∀ (β : ℝ), 0 ≤ β → β < 1 → ∀ (x y : ℤ) (t : ℝ), 0 ≤ t →
      (twistedHeatKernel m β x y t).im = 0) := by
  intro h; have hval := h 3 (by norm_num) (1 / 3) (by norm_num) (by norm_num) 3 0 0 le_rfl
  change (twistedHeatKernel 3 (1 / 3) 3 0 0).im = 0 at hval
  rw [im_twistedHeatKernel_three_one_third] at hval
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- **Erratum #5 (part 2)**: disproves `K_{X_m, \chi_\beta}` being `ZMod m`-periodic
(`eq:beta_twisted_HK`). -/
theorem not_twistedHeatKernel_zmod_periodic :
    ¬ (∀ (m : ℕ), 1 < m → ∀ (β : ℝ), 0 ≤ β → β < 1 → ∀ (x y : ℤ) (t : ℝ), 0 ≤ t →
      twistedHeatKernel m β (x + m) y t = twistedHeatKernel m β x y t) := by
  intro h; have hval := congrArg Complex.im
    (h 3 (by norm_num) (1 / 3) (by norm_num) (by norm_num) 0 0 0 le_rfl)
  change (twistedHeatKernel 3 (1 / 3) 3 0 0).im = (twistedHeatKernel 3 (1 / 3) 0 0 0).im at hval
  rw [im_twistedHeatKernel_three_one_third, twistedHeatKernel_zero_time_self (by norm_num),
    Complex.one_im] at hval; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Left `χ_β`-equivariance of `twistedHeatKernel` under shifts by `k * m`
(`eq: transf property twist`). -/
theorem twistedHeatKernel_add_mul_left (m : ℕ) (β : ℝ) (x y k : ℤ) (t : ℝ) :
    twistedHeatKernel m β (x + k * m) y t =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
        twistedHeatKernel m β x y t := by
  rw [twistedHeatKernel_def, twistedHeatKernel_def, ← tsum_mul_left]
  refine (Equiv.subRight k).tsum_eq _ |>.symm.trans (tsum_congr fun j ↦ ?_)
  change Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * ((j - k : ℤ) : ℂ)) *
      (Lattice.heatKernel (1 / 2) (x + k * m - y + (j - k) * m) t : ℂ) = _
  rw [← mul_assoc, ← Complex.exp_add, show x + k * m - y + (j - k) * m = x - y + j * m by ring]
  congr 2; push_cast; ring

/-- Right conjugate `χ_β`-equivariance of `twistedHeatKernel` under shifts by `k * m`. -/
theorem twistedHeatKernel_add_mul_right (m : ℕ) (β : ℝ) (x y k : ℤ) (t : ℝ) :
    twistedHeatKernel m β x (y + k * m) t =
      Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
        twistedHeatKernel m β x y t := by
  rw [twistedHeatKernel_def, twistedHeatKernel_def, ← tsum_mul_left]
  refine (Equiv.addRight k).tsum_eq _ |>.symm.trans (tsum_congr fun j ↦ ?_)
  change Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * ((j + k : ℤ) : ℂ)) *
      (Lattice.heatKernel (1 / 2) (x - (y + k * m) + (j + k) * m) t : ℂ) = _
  rw [← mul_assoc, ← Complex.exp_add,
    show x - (y + k * m) + (j + k) * m = x - y + j * m by ring]; congr 2; push_cast; ring

/-- Discrete heat equation `∂_t K + Δ K = 0` for `twistedHeatKernel` on all `t : ℝ`
(`eq: heat eq`). -/
theorem hasDerivAt_twistedHeatKernel {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ twistedHeatKernel m β x y s)
      (-(twistedHeatKernel m β x y t - (1 / 2 : ℂ) *
        (twistedHeatKernel m β (x - 1) y t + twistedHeatKernel m β (x + 1) y t))) t := by
  let R : ℝ := |t| + 1; let C : ℝ := Real.exp R * Real.exp (((1 / 2 : ℝ) * R) ^ 2)
  let tb : ℤ → ℤ → ℝ := fun a k ↦
    C * (|(1 / 2 : ℝ) * R| ^ (a + k * m).natAbs / ((a + k * m).natAbs.factorial : ℝ))
  let u : ℤ → ℝ := fun k ↦ tb (x - y) k + (1 / 2 : ℝ) * (tb (x - 1 - y) k + tb (x + 1 - y) k)
  have hsum (a : ℤ) : Summable (tb a) :=
    ((summable_int_pow_div_factorial |(1 / 2 : ℝ) * R|).comp_injective
      (shift_mul_injective hm a)).mul_left C
  have hu : Summable u :=
    (hsum (x - y)).add (((hsum (x - 1 - y)).add (hsum (x + 1 - y))).mul_left _)
  let g : ℤ → ℝ → ℂ := fun k s ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
    (Lattice.heatKernel (1 / 2) (x - y + k * m) s : ℂ)
  let g' : ℤ → ℝ → ℂ := fun k s ↦ Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
    (-(Lattice.heatKernel (1 / 2) (x - y + k * m) s - (1 / 2 : ℝ) *
      (Lattice.heatKernel (1 / 2) (x - 1 - y + k * m) s +
        Lattice.heatKernel (1 / 2) (x + 1 - y + k * m) s)) : ℂ)
  have hg (k : ℤ) (s : ℝ) (_ : s ∈ Set.Ioo (t - 1) (t + 1)) : HasDerivAt (g k) (g' k s) s := by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_latticeHeatKernel_half (x + k * m) y s)).const_mul
        (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · dsimp only [g, Function.comp_apply, Complex.ofRealCLM_apply]
      rw [show x + k * m - y = x - y + k * m by ring]
    · dsimp only [g', Complex.ofRealCLM_apply]; push_cast
      rw [show x + k * m - y = x - y + k * m by ring,
        show x + k * m - 1 - y = x - 1 - y + k * m by ring,
        show x + k * m + 1 - y = x + 1 - y + k * m by ring]
  have hle_R {s : ℝ} (hs : s ∈ Set.Ioo (t - 1) (t + 1)) (a k : ℤ) :
      |Lattice.heatKernel (1 / 2) (a + k * m) s| ≤ tb a k := by
    have hR : 0 ≤ R := by positivity
    have hs_abs : |s| ≤ R := by
      dsimp [R]; rw [abs_le]; constructor <;> linarith [hs.1, hs.2, neg_abs_le t, le_abs_self t]
    have h12 : |(1 / 2 : ℝ) * s| ≤ |(1 / 2 : ℝ) * R| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hR]; exact mul_le_mul_of_nonneg_left hs_abs (abs_nonneg _)
    have hexp1 : Real.exp (-2 * (1 / 2 : ℝ) * s) ≤ Real.exp R :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hs_abs).1])
    have hexp2 : Real.exp (((1 / 2 : ℝ) * s) ^ 2) ≤ Real.exp (((1 / 2 : ℝ) * R) ^ 2) :=
      Real.exp_le_exp.mpr <| by
        rw [← sq_abs ((1 / 2 : ℝ) * s), ← sq_abs ((1 / 2 : ℝ) * R)]
        nlinarith [abs_nonneg ((1 / 2 : ℝ) * s)]
    refine (Lattice.abs_heatKernel_le_factorial (1 / 2) s (a + k * m)).trans ?_; dsimp [tb, C]
    rw [show Real.exp R * Real.exp ((1 / 2 * R) ^ 2) *
        (|1 / 2 * R| ^ (a + k * m).natAbs / ((a + k * m).natAbs.factorial : ℝ)) =
      (Real.exp R * |1 / 2 * R| ^ (a + k * m).natAbs * Real.exp ((1 / 2 * R) ^ 2)) /
        ((a + k * m).natAbs.factorial : ℝ) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hexp1
      (pow_le_pow_left₀ (abs_nonneg _) h12 _) (by positivity) (Real.exp_pos R).le)
      hexp2 (Real.exp_pos _).le (by positivity)) (Nat.cast_nonneg _)
  have hg' (k : ℤ) (s : ℝ) (hs : s ∈ Set.Ioo (t - 1) (t + 1)) : ‖g' k s‖ ≤ u k := by
    dsimp only [g', u]; rw [norm_mul, norm_cexp_neg_two_pi_I_mul_int, one_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_neg]
    refine (abs_sub _ _).trans (add_le_add (hle_R hs _ k) ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (hle_R hs _ k) (hle_R hs _ k))) (by norm_num)
  have ht_mem : t ∈ Set.Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' ht_mem
    (summable_twistedHeatKernel hm β x y t) ht_mem
  have hg'_rew : (fun k : ℤ ↦ g' k t) = fun k : ℤ ↦ -(g k t - (1 / 2 : ℂ) *
      (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
          (Lattice.heatKernel (1 / 2) (x - 1 - y + k * m) t : ℂ) +
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) *
          (Lattice.heatKernel (1 / 2) (x + 1 - y + k * m) t : ℂ))) := by
    ext k; dsimp only [g, g']; push_cast; ring
  have hd_eq : ∑' k : ℤ, g' k t = -(twistedHeatKernel m β x y t -
      (1 / 2 : ℂ) * (twistedHeatKernel m β (x - 1) y t + twistedHeatKernel m β (x + 1) y t)) := by
    rw [hg'_rew, tsum_neg, (summable_twistedHeatKernel hm β x y t).tsum_sub
      (((summable_twistedHeatKernel hm β (x - 1) y t).add
        (summable_twistedHeatKernel hm β (x + 1) y t)).mul_left (1 / 2 : ℂ)),
      Summable.tsum_mul_left _ ((summable_twistedHeatKernel hm β (x - 1) y t).add
        (summable_twistedHeatKernel hm β (x + 1) y t)),
      (summable_twistedHeatKernel hm β (x - 1) y t).tsum_add
        (summable_twistedHeatKernel hm β (x + 1) y t)]
    simp_rw [← twistedHeatKernel_def]
  rw [hd_eq] at hd; exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Continuity of `t ↦ twistedHeatKernel m β x y t` on `ℝ` for `1 ≤ m`. -/
theorem continuous_twistedHeatKernel {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) :
    Continuous (fun t : ℝ ↦ twistedHeatKernel m β x y t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_twistedHeatKernel hm β x y t).continuousAt

/-- Right limit at `0` of `twistedHeatKernel m β x y t` (`eq: heat eq_int`). -/
theorem tendsto_twistedHeatKernel_zero_right {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) :
    Tendsto (fun t : ℝ ↦ twistedHeatKernel m β x y t) (𝓝[>] 0)
      (𝓝 (twistedHeatKernel m β x y 0)) :=
  (continuous_twistedHeatKernel hm β x y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Initial condition `lim_{t ↓ 0} twistedHeatKernel m β x y t = δ_{x, y}` for `x, y ∈ [0, m)`. -/
theorem tendsto_twistedHeatKernel_zero_right_of_mem_Ico {m : ℕ} (hm : 1 ≤ m) (β : ℝ) {x y : ℤ}
    (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) :
    Tendsto (fun t : ℝ ↦ twistedHeatKernel m β x y t) (𝓝[>] 0) (𝓝 (if x = y then 1 else 0)) := by
  rw [← twistedHeatKernel_zero_time_of_mem_Ico hm β hx hy]
  exact tendsto_twistedHeatKernel_zero_right hm β x y

/-- Reduced method-of-images representation of `twistedHeatKernel` via `ℓ = remMod m (x - y)`
(`eq: explicit reduced m,b,beta twisted HK`). -/
theorem twistedHeatKernel_eq_reduced {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) (t : ℝ) :
    twistedHeatKernel m β x y t =
      Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) *
          ((remMod m (x - y) : ℂ) - ((x - y : ℤ) : ℂ)) / (m : ℂ)) *
        ∑' j : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (j : ℂ)) *
          (Lattice.heatKernel (1 / 2) ((remMod m (x - y) : ℤ) + j * m) t : ℂ) := by
  have hsplit : x = ((remMod m (x - y) : ℤ) + y) + (x - y).ediv m * m := by
    linarith [sub_remMod_eq_mul_ediv hm (x - y)]
  have hk_shift : twistedHeatKernel m β x y t =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (((x - y).ediv m : ℤ) : ℂ)) *
        twistedHeatKernel m β ((remMod m (x - y) : ℤ) + y) y t := by
    conv_lhs => rw [hsplit]
    exact twistedHeatKernel_add_mul_left m β _ y _ t
  rw [hk_shift, cexp_two_pi_I_mul_sub_remMod_div hm β (x - y)]
  congr 1; rw [twistedHeatKernel_def]; exact tsum_congr fun j ↦ by rw [add_sub_cancel_right]

/-- Finite spectral heat expansion `∑_{j=0}^{m-1} exp (-λ_j t) ψ_j(x) \overline{ψ_j(y)}`. -/
def spectralHeatSum (m : ℕ) (β : ℝ) (x y : ℤ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, Complex.exp (-((circleLaplacianEigenval m β j : ℂ) * (t : ℂ))) *
    circleEigenfun m β j x * star (circleEigenfun m β j y)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.spectralHeatSum`. -/
theorem spectralHeatSum_def (m : ℕ) (β : ℝ) (x y : ℤ) (t : ℝ) :
    spectralHeatSum m β x y t =
      ∑ j ∈ Finset.range m, Complex.exp (-((circleLaplacianEigenval m β j : ℂ) * (t : ℂ))) *
        circleEigenfun m β j x * star (circleEigenfun m β j y) := rfl

/-- Explicit exponential form of `spectralHeatSum`. -/
theorem spectralHeatSum_eq (m : ℕ) (β : ℝ) (x y : ℤ) (t : ℝ) :
    spectralHeatSum m β x y t =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        Complex.exp (-((circleLaplacianEigenval m β j : ℂ) * (t : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) *
            ((x - y : ℤ) : ℂ) / (m : ℂ)) := by
  rw [spectralHeatSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, circleEigenfun_mul_star_general, mul_left_comm]; congr 3; push_cast; ring

/-- **Erratum #6**: disproves the literal upper limit `m` (`Finset.range (m + 1)`) in
`eq: HK spectral exp`, witnessed at `m = 2, β = 0, x = 0, y = 0, t = 0`. -/
theorem not_twistedHeatKernel_eq_sum_range_succ :
    ¬ (∀ (m : ℕ), 1 < m → ∀ (β : ℝ), 0 ≤ β → β < 1 → ∀ (x y : ℤ) (t : ℝ), 0 ≤ t →
      twistedHeatKernel m β x y t =
        ∑ j ∈ Finset.range (m + 1),
          Complex.exp (-((circleLaplacianEigenval m β j : ℂ) * (t : ℂ))) *
            circleEigenfun m β j x * star (circleEigenfun m β j y)) := by
  intro h; have hval := h 2 (by norm_num) 0 le_rfl zero_lt_one 0 0 0 le_rfl
  rw [twistedHeatKernel_zero_time_self (by norm_num)] at hval
  have hterm (j : ℕ) :
      Complex.exp (-((circleLaplacianEigenval 2 0 j : ℂ) * ((0 : ℝ) : ℂ))) *
          circleEigenfun 2 0 j 0 * star (circleEigenfun 2 0 j 0) = (1 / 2 : ℂ) := by
    rw [circleEigenfun_def, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      one_mul, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
      Complex.star_def, Complex.conj_ofReal, sqrt_inv_mul_self_cast]; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hval; norm_num at hval

private lemma sum_stdAddChar_shift {m : ℕ} [NeZero m] (j : ℕ) (a : ZMod m) (f : ZMod m → ℂ) :
    (∑ q : ZMod m, ZMod.stdAddChar (-(j : ZMod m) * q) * f (q + a)) =
      ZMod.stdAddChar ((j : ZMod m) * a) *
        ∑ q : ZMod m, ZMod.stdAddChar (-(j : ZMod m) * q) * f q := by
  rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun q ↦ ?_
  change ZMod.stdAddChar (-(j : ZMod m) * q) * f (q + a) =
    ZMod.stdAddChar ((j : ZMod m) * a) * (ZMod.stdAddChar (-(j : ZMod m) * (q + a)) * f (q + a))
  rw [← mul_assoc (ZMod.stdAddChar _), ← ZMod.stdAddChar.map_add_eq_mul,
    show (j : ZMod m) * a + -(j : ZMod m) * (q + a) = -(j : ZMod m) * q by ring]

private lemma zmod_stdAddChar_mul_eq_cexp {m : ℕ} [NeZero m] (a b : ℤ) :
    ZMod.stdAddChar ((a : ZMod m) * (b : ZMod m)) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (m : ℂ)) := by
  rw [show (a : ZMod m) * (b : ZMod m) = ((a * b : ℤ) : ZMod m) by simp, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

/-- **Spectral expansion of the twisted heat kernel** (`eq: HK spectral exp`, repaired upper limit
`m - 1`): for `1 ≤ m`, `β : ℝ`, `x, y : ℤ`, and `t : ℝ`,
`twistedHeatKernel m β x y t = spectralHeatSum m β x y t`. -/
theorem twistedHeatKernel_eq_spectral {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x y : ℤ) (t : ℝ) :
    twistedHeatKernel m β x y t = spectralHeatSum m β x y t := by
  have : NeZero m := ⟨by omega⟩; have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ZMod m → ℝ → ℂ := fun q s ↦
    Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (q.val : ℂ) / (m : ℂ)) *
      twistedHeatKernel m β (q.val : ℤ) y s
  have hK_eq (z : ℤ) (s : ℝ) : twistedHeatKernel m β z y s =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (z : ℂ) / (m : ℂ)) * u (z : ZMod m) s := by
    have hz_split : z = ((z : ZMod m).val : ℤ) + z.ediv m * m := by
      rw [zmod_val_eq_remMod hm z]; linarith [sub_remMod_eq_mul_ediv hm z]
    have hK_sh := twistedHeatKernel_add_mul_left m β ((z : ZMod m).val : ℤ) y (z.ediv m) s
    rw [← hz_split] at hK_sh; rw [hK_sh]; dsimp only [u]; rw [← mul_assoc, ← Complex.exp_add]
    have hsplit_C : (z : ℂ) = ((z : ZMod m).val : ℂ) + (z.ediv m : ℂ) * (m : ℂ) := by
      conv_lhs => rw [hz_split]
      push_cast; ring
    congr 2; rw [hsplit_C]; field_simp [hm0]; ring
  let c : ℕ → ℝ → ℂ := fun j s ↦ ∑ q : ZMod m, ZMod.stdAddChar (-(j : ZMod m) * q) * u q s
  have hc_deriv (j : ℕ) (s : ℝ) :
      HasDerivAt (c j) (-((circleLaplacianEigenval m β j : ℂ) * c j s)) s := by
    have hu_deriv (q : ZMod m) : HasDerivAt (u q) (-(u q s - (1 / 2 : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ)) * u (q - 1) s +
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ)) * u (q + 1) s))) s := by
      set Eq : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (q.val : ℂ) / (m : ℂ))
      refine ((hasDerivAt_twistedHeatKernel hm β (q.val : ℤ) y s).const_mul Eq).congr_deriv ?_
      have h1 := hK_eq ((q.val : ℤ) - 1) s; have h2 := hK_eq ((q.val : ℤ) + 1) s
      rw [show (((q.val : ℤ) - 1 : ℤ) : ZMod m) = q - 1 by simp] at h1
      rw [show (((q.val : ℤ) + 1 : ℤ) : ZMod m) = q + 1 by simp] at h2
      have hdiff (d : ℤ) : Eq * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
          (((q.val : ℤ) + d : ℤ) : ℂ) / (m : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (d : ℂ) / (m : ℂ)) := by
        dsimp only [Eq]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hm_e : Eq * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
          (((q.val : ℤ) - 1 : ℤ) : ℂ) / (m : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ)) := by
        simpa [sub_eq_add_neg, neg_mul] using hdiff (-1)
      have hp_e : Eq * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
          (((q.val : ℤ) + 1 : ℤ) : ℂ) / (m : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ)) := by simpa using hdiff 1
      have hu_alg (A B C D E F : ℂ) (hB : A * B = u q s) (hD : A * C = D) (hF : A * E = F) :
          A * (-(B - (1 / 2 : ℂ) * (C * u (q - 1) s + E * u (q + 1) s))) =
            -(u q s - (1 / 2 : ℂ) * (D * u (q - 1) s + F * u (q + 1) s)) := by
        linear_combination -hB + (1 / 2 : ℂ) * u (q - 1) s * hD + (1 / 2 : ℂ) * u (q + 1) s * hF
      rw [h1, h2]; exact hu_alg _ _ _ _ _ _ rfl hm_e hp_e
    refine (HasDerivAt.fun_sum (u := Finset.univ)
      fun q _ ↦ (hu_deriv q).const_mul (ZMod.stdAddChar (-(j : ZMod m) * q))).congr_deriv ?_
    have hsub1 := sum_stdAddChar_shift j (-1) (fun q ↦ u q s)
    have hadd1 := sum_stdAddChar_shift j 1 (fun q ↦ u q s)
    rw [show ZMod.stdAddChar ((j : ZMod m) * -1) =
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) by
      simpa [mul_neg, neg_mul] using zmod_stdAddChar_mul_eq_cexp (m := m) (j : ℤ) (-1)] at hsub1
    rw [show ZMod.stdAddChar ((j : ZMod m) * 1) =
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) by
      simpa using zmod_stdAddChar_mul_eq_cexp (m := m) (j : ℤ) 1] at hadd1
    have halg : ∑ q : ZMod m, ZMod.stdAddChar (-(j : ZMod m) * q) * (-(u q s - (1 / 2 : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ)) * u (q - 1) s +
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ)) * u (q + 1) s))) =
        -(c j s - (1 / 2 : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ)) *
            (∑ q : ZMod m, ZMod.stdAddChar (-(j : ZMod m) * q) * u (q + -1) s) +
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ)) *
            (∑ q : ZMod m, ZMod.stdAddChar (-(j : ZMod m) * q) * u (q + 1) s))) := by
      have hq1 (q : ZMod m) : q - 1 = q + -1 := sub_eq_add_neg q 1
      simp_rw [hq1, mul_neg, mul_sub, mul_add, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, mul_left_comm (ZMod.stdAddChar _) (1/2 : ℂ),
        mul_left_comm (ZMod.stdAddChar _) (Complex.exp _), ← Finset.mul_sum]; dsimp only [c]
    rw [halg, hsub1, hadd1, circleLaplacianEigenval_cast,
      ← mul_assoc _ (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))),
      ← Complex.exp_add,
      show -2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ) +
        -2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) =
        -2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) / (m : ℂ) by push_cast; ring,
      ← mul_assoc _ (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))),
      ← Complex.exp_add,
      show 2 * Real.pi * Complex.I * (β : ℂ) / (m : ℂ) +
        2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) =
        2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) / (m : ℂ) by push_cast; ring]
    ring
  have hc_sol (j : ℕ) (s : ℝ) :
      c j s = Complex.exp (-((circleLaplacianEigenval m β j : ℂ) * (s : ℂ))) * c j 0 := by
    let F : ℝ → ℂ := fun r ↦ Complex.exp ((circleLaplacianEigenval m β j : ℂ) * (r : ℂ)) * c j r
    have hF (r : ℝ) : HasDerivAt F 0 r := by
      refine (((Complex.ofRealCLM.hasDerivAt).const_mul _).cexp.mul (hc_deriv j r)).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring
    have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hF r).differentiableAt)
      (fun r ↦ (hF r).deriv) s 0
    dsimp only [F] at hconst
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
    rw [← hconst, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hc0 (j : ℕ) : c j 0 = Complex.exp
      (-2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) * (y : ℂ) / (m : ℂ)) := by
    dsimp only [c]; rw [Finset.sum_eq_single (y : ZMod m)]
    · dsimp only [u]
      have hdv : (m : ℤ) ∣ (((y : ZMod m).val : ℤ) - y) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
      have hsub : ((y : ZMod m).val : ℤ) - y = -(y.ediv m) * m := by
        rw [zmod_val_eq_remMod hm y]; linarith [sub_remMod_eq_mul_ediv hm y]
      have hediv : (((y : ZMod m).val : ℤ) - y).ediv m = -(y.ediv m) := by
        change (((y : ZMod m).val : ℤ) - y) / m = -(y.ediv m)
        rw [hsub]; exact Int.mul_ediv_cancel (-(y.ediv m)) (by omega)
      rw [twistedHeatKernel_zero_time hm]; simp only [hdv, ↓reduceIte]
      rw [hediv, show -(j : ZMod m) * (y : ZMod m) = ((-(j : ℤ) * y : ℤ) : ZMod m) by simp,
        ZMod.stdAddChar_coe, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      have hsplit_y : (y : ℂ) = ((y : ZMod m).val : ℂ) + ((y.ediv m : ℤ) : ℂ) * (m : ℂ) := by
        have := congrArg (Int.cast : ℤ → ℂ) hsub; push_cast at this; linear_combination -this
      push_cast; rw [hsplit_y]; field_simp [hm0]; ring
    · intro q _ hqy; dsimp only [u]
      have hndvd : ¬ (m : ℤ) ∣ (q.val : ℤ) - y := fun hdvd ↦ hqy <| by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd; simpa [sub_eq_zero] using hdvd
      rw [twistedHeatKernel_zero_time hm]; simp only [hndvd, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hinv (q₀ : ZMod m) :
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, ZMod.stdAddChar ((j : ZMod m) * q₀) * c j t = u q₀ t := by
    dsimp only [c]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_eq_single q₀]
    · have hterm0 (j : ℕ) : (m : ℂ)⁻¹ * (ZMod.stdAddChar ((j : ZMod m) * q₀) *
          (ZMod.stdAddChar (-(j : ZMod m) * q₀) * u q₀ t)) = (m : ℂ)⁻¹ * u q₀ t := by
        have h0 : ZMod.stdAddChar ((j : ZMod m) * q₀) *
            ZMod.stdAddChar (-(j : ZMod m) * q₀) = 1 := by
          rw [← ZMod.stdAddChar.map_add_eq_mul,
            show (j : ZMod m) * q₀ + -(j : ZMod m) * q₀ = 0 by ring,
            ZMod.stdAddChar.map_zero_eq_one]
        rw [← mul_assoc (ZMod.stdAddChar _), h0, one_mul]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm0 j, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
    · intro q _ hq
      have hterm (j : ℕ) : (m : ℂ)⁻¹ * (ZMod.stdAddChar ((j : ZMod m) * q₀) *
            (ZMod.stdAddChar (-(j : ZMod m) * q) * u q t)) =
          ((m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
            (((q₀.val : ℤ) - q.val : ℤ) : ℂ) * (j : ℂ) / (m : ℂ))) * u q t := by
        have hexp : ZMod.stdAddChar ((j : ZMod m) * q₀) * ZMod.stdAddChar (-(j : ZMod m) * q) =
            Complex.exp (2 * Real.pi * Complex.I * (((q₀.val : ℤ) - q.val : ℤ) : ℂ) *
              (j : ℂ) / (m : ℂ)) := by
          rw [← ZMod.stdAddChar.map_add_eq_mul, show (j : ZMod m) * q₀ + -(j : ZMod m) * q =
              ((((((q₀.val : ℤ) - q.val) * (j : ℤ)) : ℤ) : ZMod m)) by simp; ring,
            ZMod.stdAddChar_coe]; congr 1; push_cast; ring
        rw [← mul_assoc (ZMod.stdAddChar _), hexp, ← mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul]
      have hndvd : ¬ (m : ℤ) ∣ (q₀.val : ℤ) - q.val := fun hdvd ↦ hq <| by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
        have hsub : (((q₀.val : ℤ) - q.val : ℤ) : ZMod m) = q₀ - q := by
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hsub, sub_eq_zero] at hdvd; exact hdvd.symm
      have h0 := twistedCosecSum_zero_exp hm ((q₀.val : ℤ) - q.val) 0
      rw [twistedCosecSum_def] at h0
      simp only [mul_zero, pow_zero, one_mul, hndvd, ↓reduceIte] at h0
      rw [← Finset.mul_sum, h0, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hK_eq x t, ← hinv (x : ZMod m), spectralHeatSum_eq, mul_left_comm]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hc_sol j t, hc0 j, show ((j : ZMod m) * (x : ZMod m)) = (((j : ℤ) : ZMod m) * (x : ZMod m))
    by simp, zmod_stdAddChar_mul_eq_cexp (m := m) (j : ℤ) x, Int.cast_natCast]
  have hexp_all : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (x : ℂ) / (m : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) / (m : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) * (y : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) + β : ℝ) : ℂ) *
        ((x - y : ℤ) : ℂ) / (m : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp_all]; ring

end TwistedHeatKernel

end

end Papers.arxiv_2305_00202
