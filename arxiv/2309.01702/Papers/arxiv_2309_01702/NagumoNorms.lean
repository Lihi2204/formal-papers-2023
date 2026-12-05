module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2309_01702.Polydisc

import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Finsupp.Antidiagonal
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Modified Nagumo Norms and Multivariate Majorant Series

This module formalizes the generalized binomial series $\Theta_{\alpha, s}$, formal multivariate
majorant series, and the modified Nagumo norms $\|f\|_{\alpha, r, s}$ on holomorphic functions on
open polydiscs $D_{\rho_1,\dots,\rho_N} \subset \mathbb{C}^N$, establishing their norm axioms,
Vandermonde and Gamma-binomial monotonicity identities, submultiplicativity for
$s \in [1, \infty)^N$ (with sharpness when $0 < s_d < 1$), index-shift estimates, and uniform
supremum bounds on strictly smaller uniform polydiscs.

## Main declarations

* `coordSum`, `binomCoeff`, `thetaSeries`: multi-index coordinate sum $\lambda(\alpha)$,
  generalized rising binomial coefficients $\binom{\alpha + j - 1}{j}$, and formal series
  $\Theta_{\alpha, s}$.
* `IsMajorant`, `IsNagumoAlpha`, `nagumoMajorantSeries`, `modifiedNagumoNorm`: multivariate
  majorant relation $\widetilde{v} \ll \widetilde{V}$, admissible index set
  $[1, \infty)^N \cup \{0\}$, majorant series, and modified Nagumo norms.
* `modifiedNagumoNorm_nonneg`, `modifiedNagumoNorm_zero`, `modifiedNagumoNorm_eq_zero_iff`,
  `modifiedNagumoNorm_smul`, `modifiedNagumoNorm_add_le`, `modifiedNagumoNorm_sum_le`,
  `modifiedNagumoNorm_one`: norm properties on $\mathcal{O}(D_{\rho_1,\dots,\rho_N})$.
* `binomCoeff_vandermonde`, `gammaChoose_add_mono`, `binomCoeff_mono_right`: Vandermonde
  convolution and monotonicity of generalized binomial coefficients.
* `modifiedNagumoNorm_mul_le`, `modifiedNagumoNorm_prod_le`,
  `exists_not_modifiedNagumoNorm_mul_le_of_lt_one`, `modifiedNagumoNorm_add_le_rpow_mul`,
  `exists_sup_norm_le_modifiedNagumoNorm`: product estimate, sharpness counterexample, index-shift
  bound, and uniform polydisc supremum estimate.

## Source correspondence

In `nonlinear_moment_PDE_V11.tex` (`arXiv:2309.01702v1`):
* Notation (lines 137–143) and `\label{Not}` (lines 369–380): `coordSum`, `binomCoeff`,
  `thetaSeries`, `thetaSeries_zero`, `hasSum_thetaSeries_one`.
* Majorant series and `\label{ModifiedNagumoNorm}` / `\label{defi:ModNagumoNorm}` (lines
  382–409): `IsMajorant`, `IsNagumoAlpha`, `nagumoMajorantSeries`,
  `modifiedNagumoNorm`, `isMajorant_nagumoMajorantSeries_iff`,
  `modifiedNagumoNorm_eq_sInf_isMajorant`, `one_le_binomCoeff`, `one_le_binomCoeff_rpow`,
  `exists_admissible_nagumo_bound`, `norm_taylorCoeff_le_modifiedNagumoNorm`,
  `modifiedNagumoNorm_le_of_bound`, `tendsto_binomCoeff_zero_of_mem_Ioo`.
* `\label{norm}` (lines 411–417): `modifiedNagumoNorm_nonneg`, `modifiedNagumoNorm_zero`,
  `modifiedNagumoNorm_eq_zero_iff`, `modifiedNagumoNorm_smul`, `modifiedNagumoNorm_add_le`,
  `modifiedNagumoNorm_sum_le`, `modifiedNagumoNorm_one`.
* Technical lemmas (lines 423–446): `binomCoeff_vandermonde`,
  `gammaChoose_add_mono`, `binomCoeff_mono_right`.
* `\label{NagumoNormProduct}`, Remark, `\label{prop:sup_norm}`
  (lines 450–500, 555–587): `modifiedNagumoNorm_mul_le`, `modifiedNagumoNorm_prod_le`,
  `exists_not_modifiedNagumoNorm_mul_le_of_lt_one`, `modifiedNagumoNorm_add_le_rpow_mul`,
  `exists_sup_norm_le_modifiedNagumoNorm`.

## Formalization Notes

None (in the unlabelled convolution lemma on line 425, the typographical lower index `n - k` is
written `j - k` in its proof on line 434).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_01702

/-! ### Multi-Index Sum and Generalized Binomial Series -/

/-- Coordinate sum `λ(α) = ∑ d, α d` of a real tuple `α : Fin N → ℝ`. -/
def coordSum {N : ℕ} (α : Fin N → ℝ) : ℝ := ∑ d, α d

/-- Definitional unfolding of `coordSum`. -/
theorem coordSum_def {N : ℕ} (α : Fin N → ℝ) : coordSum α = ∑ d, α d := by rw [coordSum]

@[simp]
theorem coordSum_zero {N : ℕ} : coordSum (0 : Fin N → ℝ) = 0 := by rw [coordSum_def]; simp

/-- Additivity of `coordSum`. -/
theorem coordSum_add {N : ℕ} (α β : Fin N → ℝ) :
    coordSum (α + β) = coordSum α + coordSum β := by
  rw [coordSum_def, coordSum_def, coordSum_def, ← Finset.sum_add_distrib]; rfl

/-- Scalar homogeneity of `coordSum`. -/
theorem coordSum_smul {N : ℕ} (c : ℝ) (α : Fin N → ℝ) :
    coordSum (c • α) = c * coordSum α := by
  rw [coordSum_def, coordSum_def, Finset.mul_sum]; rfl

/-- Coordinate sum of a constant vector `(c, …, c)`. -/
theorem coordSum_const (N : ℕ) (c : ℝ) : coordSum (fun _ : Fin N ↦ c) = (N : ℝ) * c := by
  rw [coordSum_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Nonnegativity of `coordSum` on `(ℝ⁺)^N`. -/
theorem coordSum_nonneg {N : ℕ} {α : Fin N → ℝ} (hα : ∀ d, 0 ≤ α d) : 0 ≤ coordSum α := by
  rw [coordSum_def]; exact Finset.sum_nonneg fun d _ ↦ hα d

/-- Coordinate sum of a pointwise product coincides with `dotProduct`. -/
theorem coordSum_mul_eq_dotProduct {N : ℕ} (α β : Fin N → ℝ) :
    coordSum (α * β) = dotProduct α β := by rw [coordSum_def, dotProduct]; rfl

/-- Generalized rising binomial coefficient `binom(α + j - 1, j) = Ring.multichoose α j`. -/
noncomputable def binomCoeff (α : ℝ) (j : ℕ) : ℝ := Ring.multichoose α j

/-- Definitional unfolding of `binomCoeff`. -/
theorem binomCoeff_def (α : ℝ) (j : ℕ) : binomCoeff α j = Ring.multichoose α j := by rw [binomCoeff]

@[simp]
theorem binomCoeff_zero_right (α : ℝ) : binomCoeff α 0 = 1 := by
  rw [binomCoeff_def, Ring.multichoose_zero_right]

@[simp]
theorem binomCoeff_zero_left_succ (j : ℕ) : binomCoeff 0 (j + 1) = 0 := by
  rw [binomCoeff_def, Ring.multichoose_zero_succ]

@[simp]
theorem binomCoeff_one_left (j : ℕ) : binomCoeff 1 j = 1 := by
  rw [binomCoeff_def, Ring.multichoose_one]

@[simp]
theorem binomCoeff_one_right (α : ℝ) : binomCoeff α 1 = α := by
  rw [binomCoeff_def, Ring.multichoose_one_right]

private lemma ascPochhammer_eval_eq_prod (α : ℝ) (q : ℕ) :
    (ascPochhammer ℝ q).eval α = ∏ k ∈ Finset.range q, (α + k) := by
  induction q with
  | zero => simp
  | succ q ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Rising-product identity `q! * binom(α + q - 1, q) = ∏_{k < q} (α + k)`. -/
theorem factorial_mul_binomCoeff_eq_prod (α : ℝ) (q : ℕ) :
    (q.factorial : ℝ) * binomCoeff α q = ∏ k ∈ Finset.range q, (α + k) := by
  rw [binomCoeff_def, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_eval_eq_prod]

/-- Explicit quotient formula for `binomCoeff α (j + 1)`. -/
theorem binomCoeff_succ_eq_prod {α : ℝ} (j : ℕ) :
    binomCoeff α (j + 1) =
      (∏ k ∈ Finset.range (j + 1), (α + k)) / ((j + 1).factorial : ℝ) := by
  have hfac : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hfac, mul_comm, factorial_mul_binomCoeff_eq_prod]

private lemma prod_add_mul_Gamma {α : ℝ} (hα : 0 < α) (j : ℕ) :
    (∏ k ∈ Finset.range j, (α + k)) * Real.Gamma α = Real.Gamma (α + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), Finset.prod_range_succ]
    linear_combination (α + (j : ℝ)) * ih

/-- Euler Gamma representation `binom(α + j - 1, j) = Γ(α + j) / (Γ(1 + j) * Γ(α))` for `0 < α`. -/
theorem binomCoeff_eq_Gamma {α : ℝ} (hα : 0 < α) (j : ℕ) :
    binomCoeff α j = Real.Gamma (α + j) / (Real.Gamma (1 + j) * Real.Gamma α) := by
  have hj : Real.Gamma (1 + (j : ℝ)) = (j.factorial : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hj, eq_div_iff (mul_ne_zero hfac hG), ← mul_assoc, mul_comm (binomCoeff α j),
    factorial_mul_binomCoeff_eq_prod, prod_add_mul_Gamma hα]

/-- Compatibility of `binomCoeff` with `Real.gammaChoose` for `0 < α`. -/
theorem binomCoeff_eq_gammaChoose {α : ℝ} (hα : 0 < α) (j : ℕ) :
    binomCoeff α j = Real.gammaChoose (α + j - 1) j := by
  rw [binomCoeff_eq_Gamma hα, Real.gammaChoose_def,
    show α + (j : ℝ) - 1 + 1 = α + (j : ℝ) by ring, show (j : ℝ) + 1 = 1 + (j : ℝ) by ring,
    show α + (j : ℝ) - 1 - (j : ℝ) + 1 = α by ring]

/-- Nonnegativity of `binomCoeff α j` for `0 ≤ α`. -/
theorem binomCoeff_nonneg {α : ℝ} (hα : 0 ≤ α) (j : ℕ) : 0 ≤ binomCoeff α j := by
  have hprod : 0 ≤ ∏ k ∈ Finset.range j, (α + k) := Finset.prod_nonneg fun _ _ ↦ by positivity
  rw [← factorial_mul_binomCoeff_eq_prod] at hprod
  exact nonneg_of_mul_nonneg_right hprod (Nat.cast_pos.mpr (Nat.factorial_pos j))

/-- Strict positivity of `binomCoeff α j` for `0 < α`. -/
theorem binomCoeff_pos {α : ℝ} (hα : 0 < α) (j : ℕ) : 0 < binomCoeff α j := by
  have hprod : 0 < ∏ k ∈ Finset.range j, (α + k) := Finset.prod_pos fun _ _ ↦ by positivity
  rw [← factorial_mul_binomCoeff_eq_prod] at hprod
  exact pos_of_mul_pos_right hprod (Nat.cast_nonneg _)

/-- Absorption step `binom(α + j, j + 1) = (α / (j + 1)) * binom(α + j, j)` for `0 < α`. -/
theorem binomCoeff_add_one_step {α : ℝ} (hα : 0 < α) (j : ℕ) :
    binomCoeff α (j + 1) = (α / (j + 1 : ℝ)) * binomCoeff (α + 1) j := by
  rw [binomCoeff_eq_Gamma hα (j + 1), binomCoeff_eq_Gamma (by linarith : 0 < α + 1) j,
    show α + ((j + 1 : ℕ) : ℝ) = α + 1 + (j : ℝ) by push_cast; ring,
    show 1 + ((j + 1 : ℕ) : ℝ) = (1 + (j : ℝ)) + 1 by push_cast; ring,
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one hα.ne']
  have hG1 : Real.Gamma (1 + (j : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  field_simp [hα.ne', (by positivity : (j : ℝ) + 1 ≠ 0), hG1, hG2]; ring

/-- The formal power series `Θ_{α, s}(X) = ∑_{j ≥ 0} binom(α + j - 1, j)^s X^j`. -/
noncomputable def thetaSeries (α s : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun j ↦ (binomCoeff α j) ^ s

@[simp]
theorem coeff_thetaSeries (α s : ℝ) (j : ℕ) :
    PowerSeries.coeff j (thetaSeries α s) = (binomCoeff α j) ^ s := by
  rw [thetaSeries, PowerSeries.coeff_mk]

/-- At `α = 0` and `0 < s`, `Θ_{0, s}(X) = 1`. -/
theorem thetaSeries_zero {s : ℝ} (hs : 0 < s) : thetaSeries 0 s = 1 := by
  ext (_ | j) <;> simp [Real.zero_rpow hs.ne']

/-- Analytic binomial expansion `∑_{j ≥ 0} coeff j (Θ_{α, 1}) * x^j = 1 / (1 - x)^α` for `|x| < 1`.
-/
theorem hasSum_thetaSeries_one {α x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ PowerSeries.coeff j (thetaSeries α 1) * x ^ j) (1 / (1 - x) ^ α) := by
  simpa only [coeff_thetaSeries, Real.rpow_one, binomCoeff_def] using
    TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := α) hx

/-! ### Majorant Series and Modified Nagumo Norms -/

/-- Formal multivariate majorant relation `v ≪ V`: every coefficient of `v` has norm at most the
corresponding coefficient of `V`. -/
def IsMajorant {N : ℕ} (v : MvPowerSeries (Fin N) ℂ) (V : MvPowerSeries (Fin N) ℝ) : Prop :=
  ∀ β : Fin N →₀ ℕ, ‖MvPowerSeries.coeff β v‖ ≤ MvPowerSeries.coeff β V

/-- Definitional unfolding of `IsMajorant`. -/
theorem isMajorant_def {N : ℕ} (v : MvPowerSeries (Fin N) ℂ) (V : MvPowerSeries (Fin N) ℝ) :
    IsMajorant v V ↔ ∀ β : Fin N →₀ ℕ, ‖MvPowerSeries.coeff β v‖ ≤ MvPowerSeries.coeff β V := by
  rw [IsMajorant]

/-- Every majorant series has nonnegative coefficients. -/
theorem IsMajorant.coeff_nonneg {N : ℕ} {v : MvPowerSeries (Fin N) ℂ}
    {V : MvPowerSeries (Fin N) ℝ} (hv : IsMajorant v V) (β : Fin N →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff β V := (norm_nonneg _).trans (hv β)

/-- Coefficientwise monotonicity on the right of `IsMajorant`. -/
theorem IsMajorant.trans_le {N : ℕ} {v : MvPowerSeries (Fin N) ℂ}
    {V W : MvPowerSeries (Fin N) ℝ} (hv : IsMajorant v V)
    (hVW : ∀ β : Fin N →₀ ℕ, MvPowerSeries.coeff β V ≤ MvPowerSeries.coeff β W) :
    IsMajorant v W := fun β ↦ (hv β).trans (hVW β)

/-- Majorant relation is preserved under addition. -/
theorem IsMajorant.add {N : ℕ} {u v : MvPowerSeries (Fin N) ℂ}
    {U V : MvPowerSeries (Fin N) ℝ} (hu : IsMajorant u U) (hv : IsMajorant v V) :
    IsMajorant (u + v) (U + V) := fun β ↦ by
  rw [map_add, map_add]; exact (norm_add_le _ _).trans (add_le_add (hu β) (hv β))

/-- Majorant relation is compatible with scalar multiplication. -/
theorem IsMajorant.smul {N : ℕ} (c : ℂ) {v : MvPowerSeries (Fin N) ℂ}
    {V : MvPowerSeries (Fin N) ℝ} (hv : IsMajorant v V) :
    IsMajorant (c • v) (‖c‖ • V) := fun β ↦ by
  rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hv β) (norm_nonneg c)

/-- Majorant relation is preserved under Cauchy multiplication of formal power series. -/
theorem IsMajorant.mul {N : ℕ} {u v : MvPowerSeries (Fin N) ℂ}
    {U V : MvPowerSeries (Fin N) ℝ} (hu : IsMajorant u U) (hv : IsMajorant v V) :
    IsMajorant (u * v) (U * V) := fun β ↦ by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [norm_mul]; exact mul_le_mul (hu p.1) (hv p.2) (norm_nonneg _) (hu.coeff_nonneg p.1)

/-- Admissible Nagumo multi-index domain `[1, +∞)^N ∪ {0}`. -/
def IsNagumoAlpha {N : ℕ} (α : Fin N → ℝ) : Prop := α = 0 ∨ ∀ d, 1 ≤ α d

/-- Definitional unfolding of `IsNagumoAlpha`. -/
theorem isNagumoAlpha_def {N : ℕ} (α : Fin N → ℝ) :
    IsNagumoAlpha α ↔ α = 0 ∨ ∀ d, 1 ≤ α d := by rw [IsNagumoAlpha]

/-- The zero multi-index belongs to `[1, +∞)^N ∪ {0}`. -/
theorem isNagumoAlpha_zero {N : ℕ} : IsNagumoAlpha (0 : Fin N → ℝ) := Or.inl rfl

/-- Any multi-index with all coordinates `≥ 1` belongs to `[1, +∞)^N ∪ {0}`. -/
theorem isNagumoAlpha_of_one_le {N : ℕ} {α : Fin N → ℝ} (hα : ∀ d, 1 ≤ α d) :
    IsNagumoAlpha α := Or.inr hα

/-- Every coordinate of an admissible Nagumo multi-index is nonnegative. -/
theorem IsNagumoAlpha.nonneg {N : ℕ} {α : Fin N → ℝ} (hα : IsNagumoAlpha α) (d : Fin N) :
    0 ≤ α d := by rcases hα with rfl | h1; · simp
                  linarith [h1 d]

/-- Closure of `IsNagumoAlpha` under addition. -/
theorem IsNagumoAlpha.add {N : ℕ} {α β : Fin N → ℝ} (hα : IsNagumoAlpha α)
    (hβ : IsNagumoAlpha β) : IsNagumoAlpha (α + β) := by
  rcases hα with rfl | hα1
  · simpa only [zero_add] using hβ
  · exact Or.inr fun d ↦ by simp only [Pi.add_apply]; linarith [hα1 d, hβ.nonneg d]

/-- Closure of `IsNagumoAlpha` under nonnegative integer scaling `(j : ℝ) • α`. -/
theorem IsNagumoAlpha.natCast_smul {N : ℕ} {α : Fin N → ℝ} (hα : IsNagumoAlpha α) (j : ℕ) :
    IsNagumoAlpha ((j : ℝ) • α) := by
  cases j with
  | zero => simpa using isNagumoAlpha_zero
  | succ j =>
    rcases hα with rfl | hα1
    · simpa using isNagumoAlpha_zero
    · refine Or.inr fun d ↦ ?_
      have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      simpa only [Pi.smul_apply, smul_eq_mul] using one_le_mul_of_one_le_of_one_le hj (hα1 d)

private lemma ne_zero_of_one_le {N : ℕ} [NeZero N] {α : Fin N → ℝ} (hα : ∀ d, 1 ≤ α d) :
    α ≠ 0 := fun h0 ↦ by have h1 := hα 0; rw [h0] at h1; norm_num at h1

/-- Formal majorant series `A ∏_{d=1}^N r^{-α_d} Θ_{α_d, s_d}(X_d / r)`. -/
noncomputable def nagumoMajorantSeries {N : ℕ} (α : Fin N → ℝ) (r : ℝ) (s : Fin N → ℝ)
    (A : ℝ) : MvPowerSeries (Fin N) ℝ :=
  fun β ↦ A * ∏ d : Fin N, (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ)))

/-- Definitional unfolding of `nagumoMajorantSeries`. -/
theorem nagumoMajorantSeries_def {N : ℕ} (α : Fin N → ℝ) (r : ℝ) (s : Fin N → ℝ) (A : ℝ) :
    nagumoMajorantSeries α r s A =
      fun β ↦ A * ∏ d : Fin N,
        (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ))) := by
  funext β; rw [nagumoMajorantSeries]

@[simp]
theorem coeff_nagumoMajorantSeries {N : ℕ} (α : Fin N → ℝ) (r : ℝ) (s : Fin N → ℝ) (A : ℝ)
    (β : Fin N →₀ ℕ) :
    MvPowerSeries.coeff β (nagumoMajorantSeries α r s A) =
      A * ∏ d : Fin N, (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ))) := by
  rw [MvPowerSeries.coeff_apply, nagumoMajorantSeries_def]

/-- Modified Nagumo norm `‖f‖_{α, r, s}` on `HolomorphicPolydisc ρ`. -/
noncomputable def modifiedNagumoNorm {N : ℕ} {ρ : Fin N → ℝ} (α : Fin N → ℝ) (r : ℝ)
    (s : Fin N → ℝ) (f : HolomorphicPolydisc ρ) : ℝ :=
  if α = 0 then ∑' β : Fin N → ℕ, ‖taylorCoeff f β‖ * r ^ (∑ d, β d)
  else sInf {A : ℝ | 0 ≤ A ∧ ∀ β : Fin N → ℕ,
    ‖taylorCoeff f β‖ ≤ A * ∏ d,
      (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ)))}

/-- Definitional unfolding of `modifiedNagumoNorm`. -/
theorem modifiedNagumoNorm_def {N : ℕ} {ρ : Fin N → ℝ} (α : Fin N → ℝ) (r : ℝ)
    (s : Fin N → ℝ) (f : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm α r s f =
      if α = 0 then ∑' β : Fin N → ℕ, ‖taylorCoeff f β‖ * r ^ (∑ d, β d)
      else sInf {A : ℝ | 0 ≤ A ∧ ∀ β : Fin N → ℕ,
        ‖taylorCoeff f β‖ ≤ A * ∏ d,
          (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ)))} := by
  rw [modifiedNagumoNorm]

/-- Evaluation of `modifiedNagumoNorm` at `α = 0`. -/
theorem modifiedNagumoNorm_zero_alpha {N : ℕ} {ρ : Fin N → ℝ} (r : ℝ) (s : Fin N → ℝ)
    (f : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm 0 r s f = ∑' β : Fin N → ℕ, ‖taylorCoeff f β‖ * r ^ (∑ d, β d) := by
  simp [modifiedNagumoNorm_def]

/-- Evaluation of `modifiedNagumoNorm` when `α ≠ 0`. -/
theorem modifiedNagumoNorm_of_ne_zero {N : ℕ} {ρ α : Fin N → ℝ} (hα : α ≠ 0) (r : ℝ)
    (s : Fin N → ℝ) (f : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm α r s f = sInf {A : ℝ | 0 ≤ A ∧ ∀ β : Fin N → ℕ,
      ‖taylorCoeff f β‖ ≤ A * ∏ d,
        (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ)))} := by
  simp [modifiedNagumoNorm_def, hα]

/-- Equivalence between `IsMajorant (toMvPowerSeries hρ f) (nagumoMajorantSeries α r s A)` and the
pointwise Taylor-coefficient bound. -/
theorem isMajorant_nagumoMajorantSeries_iff {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {α : Fin N → ℝ} {r : ℝ} {s : Fin N → ℝ} {A : ℝ} {f : HolomorphicPolydisc ρ} :
    IsMajorant (toMvPowerSeries hρ f) (nagumoMajorantSeries α r s A) ↔
      ∀ β : Fin N → ℕ, ‖taylorCoeff f β‖ ≤ A * ∏ d,
        (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ))) := by
  rw [isMajorant_def]
  refine ⟨fun h β ↦ ?_, fun h β ↦ by simpa using h β⟩
  have hβ := h (Finsupp.equivFunOnFinite.symm β)
  have hcoe : (Finsupp.equivFunOnFinite.symm β : Fin N → ℕ) = β := by ext d; simp
  simpa only [coeff_toMvPowerSeries, coeff_nagumoMajorantSeries,
    Finsupp.equivFunOnFinite_symm_apply_apply, hcoe] using hβ

/-- Representation of `modifiedNagumoNorm` for `α ≠ 0` via `IsMajorant`. -/
theorem modifiedNagumoNorm_eq_sInf_isMajorant {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {α : Fin N → ℝ} (hα : α ≠ 0) (r : ℝ) (s : Fin N → ℝ) (f : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm α r s f =
      sInf {A : ℝ | 0 ≤ A ∧ IsMajorant (toMvPowerSeries hρ f) (nagumoMajorantSeries α r s A)} := by
  rw [modifiedNagumoNorm_of_ne_zero hα]
  congr 1; ext A
  simp only [Set.mem_ofPred_eq, isMajorant_nagumoMajorantSeries_iff hρ]

private lemma prod_le_prod_univ {N : ℕ} {f g : Fin N → ℝ} (hf : ∀ d, 0 ≤ f d)
    (h : ∀ d, f d ≤ g d) : (∏ d, f d) ≤ ∏ d, g d :=
  Finset.prod_le_prod₀ (fun d _ ↦ hf d) (fun d _ ↦ h d)

private lemma one_le_prod_univ {N : ℕ} {f : Fin N → ℝ} (h : ∀ d, 1 ≤ f d) : 1 ≤ ∏ d, f d := by
  simpa using prod_le_prod_univ (fun _ ↦ zero_le_one) h

private lemma prod_add_one_eq_factorial (j : ℕ) :
    (∏ k ∈ Finset.range j, ((k : ℝ) + 1)) = (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Lower bound `1 ≤ binom(α + j - 1, j)` for `1 ≤ α`. -/
theorem one_le_binomCoeff {α : ℝ} (hα : 1 ≤ α) (j : ℕ) : 1 ≤ binomCoeff α j := by
  have hle : (j.factorial : ℝ) * 1 ≤ (j.factorial : ℝ) * binomCoeff α j := by
    rw [mul_one, factorial_mul_binomCoeff_eq_prod, ← prod_add_one_eq_factorial]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ by linarith
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr (Nat.factorial_pos j))

/-- Lower bound `1 ≤ binom(α + j - 1, j)^s` for `1 ≤ α` and `0 ≤ s`. -/
theorem one_le_binomCoeff_rpow {α s : ℝ} (hα : 1 ≤ α) (hs : 0 ≤ s) (j : ℕ) :
    1 ≤ (binomCoeff α j) ^ s :=
  Real.one_le_rpow (one_le_binomCoeff hα j) hs

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (t : Finset ι) {r : ℝ} (hr : 0 < r)
    (g : ι → ℝ) : (∏ i ∈ t, r ^ g i) = r ^ (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, Real.rpow_add hr]

private noncomputable def nagumoWeight {N : ℕ} (α : Fin N → ℝ) (r : ℝ) (s : Fin N → ℝ)
    (β : Fin N → ℕ) : ℝ :=
  ∏ d, (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ)))

private lemma nagumoWeight_pos {N : ℕ} {α s : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hα : ∀ d, 0 < α d) (β : Fin N → ℕ) : 0 < nagumoWeight α r s β :=
  Finset.prod_pos fun d _ ↦ mul_pos
    (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (binomCoeff_pos (hα d) _) _))
    (Real.rpow_pos_of_pos hr _)

private lemma nagumoWeight_nonneg {N : ℕ} {α s : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hα : ∀ d, 0 ≤ α d) (β : Fin N → ℕ) : 0 ≤ nagumoWeight α r s β :=
  Finset.prod_nonneg fun d _ ↦ mul_nonneg
    (mul_nonneg (Real.rpow_pos_of_pos hr _).le
      (Real.rpow_nonneg (binomCoeff_nonneg (hα d) _) (s d)))
    (Real.rpow_pos_of_pos hr _).le

private lemma nagumoWeight_zero_index {N : ℕ} (α : Fin N → ℝ) {r : ℝ} (hr : 0 < r)
    (s : Fin N → ℝ) : nagumoWeight α r s 0 = r ^ (-coordSum α) := by
  simp [nagumoWeight, prod_rpow_eq_rpow_sum _ hr, coordSum_def]

private lemma nagumoWeight_eq_mul {N : ℕ} (α : Fin N → ℝ) {r : ℝ} (hr : 0 < r) (s : Fin N → ℝ)
    (β : Fin N → ℕ) :
    nagumoWeight α r s β =
      r ^ (-coordSum α) * (∏ d, (binomCoeff (α d) (β d)) ^ (s d)) * ∏ d, r⁻¹ ^ β d := by
  rw [nagumoWeight, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_rpow_eq_rpow_sum _ hr, Finset.sum_neg_distrib, ← coordSum_def]
  congr 1
  exact Finset.prod_congr rfl fun d _ ↦ by rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]

/-- Nonemptiness of the admissible majorant constant set for `0 < r < minRadius ρ`, `∀ d, 1 ≤ α d`,
and `∀ d, 0 < s d`. -/
theorem exists_admissible_nagumo_bound {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r : ℝ}
    (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hα : ∀ d, 1 ≤ α d) (hs : ∀ d, 0 < s d)
    (f : HolomorphicPolydisc ρ) :
    {A : ℝ | 0 ≤ A ∧ ∀ β : Fin N → ℕ,
      ‖taylorCoeff f β‖ ≤ A * ∏ d,
        (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ)))}.Nonempty := by
  obtain ⟨M, hM₀, hM⟩ := exists_cauchy_bound_taylorCoeff (fun _ ↦ hr₀)
    (lt_minRadius_iff.mp hrρ) f
  refine ⟨M * r ^ coordSum α, mul_nonneg hM₀ (Real.rpow_pos_of_pos hr₀ _).le, fun β ↦ ?_⟩
  change ‖taylorCoeff f β‖ ≤ (M * r ^ coordSum α) * nagumoWeight α r s β
  rw [nagumoWeight_eq_mul α hr₀ s β]
  have hcancel : r ^ coordSum α * r ^ (-coordSum α) = 1 := by
    rw [← Real.rpow_add hr₀, add_neg_cancel, Real.rpow_zero]
  have h1 : (1 : ℝ) ≤ ∏ d, (binomCoeff (α d) (β d)) ^ (s d) :=
    one_le_prod_univ fun d ↦ one_le_binomCoeff_rpow (hα d) (hs d).le (β d)
  have hpow_nn : 0 ≤ ∏ d, r⁻¹ ^ β d := Finset.prod_nonneg fun _ _ ↦ by positivity
  calc ‖taylorCoeff f β‖
      ≤ M * 1 * ∏ d, r⁻¹ ^ β d := by simpa only [mul_one] using hM β
    _ ≤ M * (∏ d, (binomCoeff (α d) (β d)) ^ (s d)) * ∏ d, r⁻¹ ^ β d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM₀) hpow_nn
    _ = (M * r ^ coordSum α) *
        (r ^ (-coordSum α) * (∏ d, (binomCoeff (α d) (β d)) ^ (s d)) * ∏ d, r⁻¹ ^ β d) := by
      linear_combination -M * (∏ d, (binomCoeff (α d) (β d)) ^ (s d)) *
        (∏ d, r⁻¹ ^ β d) * hcancel

/-- Attainment of the majorant inequality at `A = modifiedNagumoNorm α r s f` when
`∀ d, 1 ≤ α d`. -/
theorem norm_taylorCoeff_le_modifiedNagumoNorm {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r : ℝ}
    (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hα : ∀ d, 1 ≤ α d) (hs : ∀ d, 0 < s d)
    (f : HolomorphicPolydisc ρ) (β : Fin N → ℕ) :
    ‖taylorCoeff f β‖ ≤ modifiedNagumoNorm α r s f *
      ∏ d, (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ))) := by
  rw [modifiedNagumoNorm_of_ne_zero (ne_zero_of_one_le hα)]
  change ‖taylorCoeff f β‖ ≤ sInf _ * nagumoWeight α r s β
  have hW := nagumoWeight_pos hr₀ (fun d ↦ zero_lt_one.trans_le (hα d)) (s := s) β
  rw [← div_le_iff₀ hW]
  exact le_csInf (exists_admissible_nagumo_bound hr₀ hrρ hα hs f) fun _ hA ↦
    (div_le_iff₀ hW).mpr (hA.2 β)

/-- Upper bound criterion for `modifiedNagumoNorm` when `∀ d, 1 ≤ α d`. -/
theorem modifiedNagumoNorm_le_of_bound {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r A : ℝ}
    (hα : ∀ d, 1 ≤ α d) (hA₀ : 0 ≤ A) {f : HolomorphicPolydisc ρ}
    (hA : ∀ β : Fin N → ℕ, ‖taylorCoeff f β‖ ≤ A *
      ∏ d, (r ^ (-α d) * (binomCoeff (α d) (β d)) ^ (s d) * r ^ (-(β d : ℝ)))) :
    modifiedNagumoNorm α r s f ≤ A := by
  rw [modifiedNagumoNorm_of_ne_zero (ne_zero_of_one_le hα)]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hA₀, hA⟩

/-- Sharpness of `1 ≤ α`: for `α ∈ (0, 1)`, `j ↦ binomCoeff α j` is strictly decreasing. -/
theorem strictAnti_binomCoeff_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 0 1) :
    StrictAnti (binomCoeff α) := fun j k hjk ↦ by
  have hmul := mul_lt_mul_of_pos_left (Real.strictAnti_shiftedGammaRatio_nat hα.1 hα.2 hjk)
    (inv_pos.mpr (Real.Gamma_pos_of_pos hα.1))
  have hrew : ∀ m : ℕ, (Real.Gamma α)⁻¹ * Real.shiftedGammaRatio α 1 m = binomCoeff α m :=
    fun m ↦ by rw [binomCoeff_eq_Gamma hα.1 m, Real.shiftedGammaRatio_def]; ring
  rwa [hrew, hrew] at hmul

/-- Sharpness of `1 ≤ α`: for `α ∈ (0, 1)`, `lim_{j → ∞} binomCoeff α j = 0`. -/
theorem tendsto_binomCoeff_zero_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 0 1) :
    Tendsto (binomCoeff α) atTop (𝓝 0) := by
  have hmul := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_shiftedGammaRatio_nat_atTop hα.1 hα.2)).const_mul (Real.Gamma α)⁻¹
  rw [mul_zero] at hmul
  exact hmul.congr fun j ↦ by
    dsimp only [Function.comp_def]
    rw [← Real.shiftedGammaRatio_swap, Real.shiftedGammaRatio_def, binomCoeff_eq_Gamma hα.1 j]; ring

/-! ### Norm Properties on Holomorphic Polydiscs -/

private lemma pos_radii_of_lt_minRadius {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {r : ℝ}
    (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (d : Fin N) : 0 < ρ d :=
  hr₀.trans (lt_minRadius_iff.mp hrρ d)

private lemma summable_norm_taylorCoeff_mul_pow {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {r : ℝ}
    (hr₀ : 0 ≤ r) (hrρ : r < minRadius ρ) (f : HolomorphicPolydisc ρ) :
    Summable (fun β : Fin N → ℕ ↦ ‖taylorCoeff f β‖ * r ^ (∑ d, β d)) :=
  (summable_prod_rpow_mul_norm_taylorCoeff (fun _ ↦ hr₀) (lt_minRadius_iff.mp hrρ) f).congr
    fun _ ↦ by rw [Finset.prod_pow_eq_pow_sum, mul_comm]

/-- Nonnegativity of `modifiedNagumoNorm`. -/
theorem modifiedNagumoNorm_nonneg {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r : ℝ}
    (hα : IsNagumoAlpha α) (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d)
    (f : HolomorphicPolydisc ρ) : 0 ≤ modifiedNagumoNorm α r s f := by
  rcases hα with rfl | hα1
  · rw [modifiedNagumoNorm_zero_alpha]
    exact (by positivity : 0 ≤ ‖taylorCoeff f 0‖ * r ^ (∑ d : Fin N, (0 : Fin N → ℕ) d)).trans
      ((summable_norm_taylorCoeff_mul_pow hr₀.le hrρ f).le_tsum 0 fun _ _ ↦ by positivity)
  · exact nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs f 0))
      (nagumoWeight_pos hr₀ (fun d ↦ zero_lt_one.trans_le (hα1 d)) (s := s) 0)

@[simp]
theorem modifiedNagumoNorm_zero {N : ℕ} {ρ : Fin N → ℝ} (α : Fin N → ℝ) (r : ℝ)
    (s : Fin N → ℝ) : modifiedNagumoNorm α r s (0 : HolomorphicPolydisc ρ) = 0 := by
  by_cases hα : α = 0
  · subst hα; rw [modifiedNagumoNorm_zero_alpha]; simp
  · rw [modifiedNagumoNorm_of_ne_zero hα]
    exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, fun _ ↦ by simp⟩)
      (Real.sInf_nonneg fun _ h ↦ h.1)

/-- Definiteness of `modifiedNagumoNorm`: `‖f‖_{α, r, s} = 0 ↔ f = 0`. -/
theorem modifiedNagumoNorm_eq_zero_iff {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r : ℝ}
    (hα : IsNagumoAlpha α) (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d)
    {f : HolomorphicPolydisc ρ} : modifiedNagumoNorm α r s f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ eq_zero_of_taylorCoeff_eq_zero fun β ↦
    norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)), fun h ↦ h ▸ modifiedNagumoNorm_zero α r s⟩
  rcases hα with rfl | hα1
  · rw [modifiedNagumoNorm_zero_alpha] at h0
    have hle := (summable_norm_taylorCoeff_mul_pow hr₀.le hrρ f).le_tsum β fun _ _ ↦ by positivity
    rw [h0] at hle; exact nonpos_of_mul_nonpos_left hle (pow_pos hr₀ _)
  · have hle := norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs f β
    rwa [h0, zero_mul] at hle

/-- Absolute homogeneity `‖c • f‖_{α, r, s} = ‖c‖ * ‖f‖_{α, r, s}` for `c : ℂ`. -/
theorem modifiedNagumoNorm_smul {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r : ℝ}
    (hα : IsNagumoAlpha α) (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d)
    (c : ℂ) (f : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm α r s (c • f) = ‖c‖ * modifiedNagumoNorm α r s f := by
  have hρ := pos_radii_of_lt_minRadius hr₀ hrρ
  by_cases hc : c = 0
  · subst hc; simp
  · rcases hα with rfl | hα1
    · rw [modifiedNagumoNorm_zero_alpha, modifiedNagumoNorm_zero_alpha, ← tsum_mul_left]
      congr 1; ext β; rw [taylorCoeff_smul hρ, norm_mul, mul_assoc]
    · refine le_antisymm ?_ ?_
      · refine modifiedNagumoNorm_le_of_bound hα1
          (mul_nonneg (norm_nonneg c) (modifiedNagumoNorm_nonneg (Or.inr hα1) hr₀ hrρ hs f))
          fun β ↦ ?_
        rw [taylorCoeff_smul hρ, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs f β) (norm_nonneg c)
      · have hinv : modifiedNagumoNorm α r s f ≤ ‖c⁻¹‖ * modifiedNagumoNorm α r s (c • f) := by
          refine modifiedNagumoNorm_le_of_bound hα1 (mul_nonneg (norm_nonneg _)
            (modifiedNagumoNorm_nonneg (Or.inr hα1) hr₀ hrρ hs (c • f))) fun β ↦ ?_
          rw [show taylorCoeff f β = c⁻¹ * taylorCoeff (c • f) β by
            rw [taylorCoeff_smul hρ, inv_mul_cancel_left₀ hc], norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs (c • f) β) (norm_nonneg _)
        have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
        rwa [norm_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- Triangle inequality for `modifiedNagumoNorm`. -/
theorem modifiedNagumoNorm_add_le {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r : ℝ}
    (hα : IsNagumoAlpha α) (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d)
    (f g : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm α r s (f + g) ≤
      modifiedNagumoNorm α r s f + modifiedNagumoNorm α r s g := by
  have hρ := pos_radii_of_lt_minRadius hr₀ hrρ
  rcases hα with rfl | hα1
  · rw [modifiedNagumoNorm_zero_alpha, modifiedNagumoNorm_zero_alpha, modifiedNagumoNorm_zero_alpha]
    have hsf := summable_norm_taylorCoeff_mul_pow hr₀.le hrρ f
    have hsg := summable_norm_taylorCoeff_mul_pow hr₀.le hrρ g
    rw [← hsf.tsum_add hsg]
    refine (summable_norm_taylorCoeff_mul_pow hr₀.le hrρ (f + g)).tsum_le_tsum (fun β ↦ ?_)
      (hsf.add hsg)
    rw [taylorCoeff_add hρ, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  · refine modifiedNagumoNorm_le_of_bound hα1
      (add_nonneg (modifiedNagumoNorm_nonneg (Or.inr hα1) hr₀ hrρ hs f)
        (modifiedNagumoNorm_nonneg (Or.inr hα1) hr₀ hrρ hs g)) fun β ↦ ?_
    rw [taylorCoeff_add hρ, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs f β)
      (norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs g β))

/-- Finite-sum triangle inequality for `modifiedNagumoNorm`. -/
theorem modifiedNagumoNorm_sum_le {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r : ℝ}
    (hα : IsNagumoAlpha α) (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d)
    {ι : Type*} (t : Finset ι) (F : ι → HolomorphicPolydisc ρ) :
    modifiedNagumoNorm α r s (∑ i ∈ t, F i) ≤ ∑ i ∈ t, modifiedNagumoNorm α r s (F i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (modifiedNagumoNorm_add_le hα hr₀ hrρ hs _ _).trans (by gcongr)

/-- Exact modified Nagumo norm of `1 : HolomorphicPolydisc ρ`: `‖1‖_{α, r, s} = r^{λ(α)}`. -/
theorem modifiedNagumoNorm_one {N : ℕ} [NeZero N] {ρ α s : Fin N → ℝ} {r : ℝ}
    (hα : IsNagumoAlpha α) (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d) :
    modifiedNagumoNorm α r s (1 : HolomorphicPolydisc ρ) = r ^ coordSum α := by
  have hρ := pos_radii_of_lt_minRadius hr₀ hrρ
  rcases hα with rfl | hα1
  · rw [modifiedNagumoNorm_zero_alpha, coordSum_zero, Real.rpow_zero]
    have hcongr : (fun β : Fin N → ℕ ↦ ‖taylorCoeff (1 : HolomorphicPolydisc ρ) β‖ * r ^ ∑ d, β d) =
        fun β ↦ if β = 0 then (1 : ℝ) else 0 := by
      ext β; rw [taylorCoeff_one_fun hρ]; by_cases hβ : β = 0 <;> simp [hβ]
    rw [hcongr, tsum_ite_eq]
  · refine le_antisymm (modifiedNagumoNorm_le_of_bound hα1 (Real.rpow_pos_of_pos hr₀ _).le
      fun β ↦ ?_) ?_
    · change ‖taylorCoeff (1 : HolomorphicPolydisc ρ) β‖ ≤ r ^ coordSum α * nagumoWeight α r s β
      rw [taylorCoeff_one_fun hρ]
      by_cases hβ : β = 0
      · subst hβ
        simp only [↓reduceIte, norm_one]
        rw [nagumoWeight_zero_index α hr₀ s, ← Real.rpow_add hr₀, add_neg_cancel, Real.rpow_zero]
      · simp only [hβ, ↓reduceIte, norm_zero]
        exact mul_nonneg (Real.rpow_pos_of_pos hr₀ _).le
          (nagumoWeight_nonneg hr₀ (fun d ↦ by linarith [hα1 d]) β)
    · have h0 := norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs
        (1 : HolomorphicPolydisc ρ) 0
      change ‖taylorCoeff (1 : HolomorphicPolydisc ρ) 0‖ ≤
        modifiedNagumoNorm α r s 1 * nagumoWeight α r s 0 at h0
      rw [taylorCoeff_one_fun hρ] at h0
      simp only [↓reduceIte, norm_one] at h0
      rw [nagumoWeight_zero_index α hr₀ s] at h0
      have hmul := mul_le_mul_of_nonneg_right h0 (Real.rpow_pos_of_pos hr₀ (coordSum α)).le
      rwa [one_mul, mul_assoc, ← Real.rpow_add hr₀, neg_add_cancel, Real.rpow_zero, mul_one] at hmul

/-! ### Vandermonde Convolution and Gamma-Binomial Monotonicity -/

private lemma eq_zero_of_hasSum_pow_zero {d : ℕ → ℝ}
    (hd : ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ ↦ d n * x ^ n) 0)
    (hsum : Summable (fun n : ℕ ↦ |d n| * (1 / 2 : ℝ) ^ n)) : ∀ j : ℕ, d j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have htail : Summable (fun m : ℕ ↦ |d (m + 1 + j)| * (1 / 2 : ℝ) ^ m) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (((summable_nat_add_iff (1 + j)).mpr hsum).mul_right ((2 : ℝ) ^ (1 + j)))
      have h1 : (1 / 2 : ℝ) ^ (1 + j) * (2 : ℝ) ^ (1 + j) = 1 := by rw [← mul_pow]; norm_num
      rw [show m + 1 + j = m + (1 + j) by omega, pow_add, mul_assoc, mul_assoc, h1, mul_one]
    set M : ℝ := ∑' m : ℕ, |d (m + 1 + j)| * (1 / 2 : ℝ) ^ m
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
    have hbound : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → |d j| ≤ x * M := fun x hx0 hx2 ↦ by
      have hpre : ∑ k ∈ Finset.range j, d k * x ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      have h_all : HasSum (fun n : ℕ ↦ d n * x ^ n) 0 :=
        hd x (by rw [abs_of_pos hx0]; linarith)
      have hshift : HasSum (fun m : ℕ ↦ d (m + j) * x ^ (m + j)) 0 := by
        have h1 := (hasSum_nat_add_iff' j).mpr h_all
        rwa [hpre, sub_zero] at h1
      have hdiv : HasSum (fun m : ℕ ↦ d (m + j) * x ^ m) 0 := by
        simpa only [mul_zero] using (hshift.mul_left (x ^ j)⁻¹).congr_fun fun m ↦ by
          rw [pow_add]; field_simp [pow_ne_zero j hx0.ne']
      have hstep : HasSum (fun m : ℕ ↦ d (m + 1 + j) * x ^ (m + 1)) (-d j) := by
        have h1 := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ d (m + j) * x ^ m) 1).mpr hdiv
        simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at h1
        refine h1.congr_fun fun m ↦ ?_
        rw [add_assoc, add_comm 1 j, ← add_assoc]
      have htsum_eq : d j = -(∑' m : ℕ, x * (d (m + 1 + j) * x ^ m)) := by
        have heq := hstep.tsum_eq
        have hc : (∑' m : ℕ, d (m + 1 + j) * x ^ (m + 1)) =
            ∑' m : ℕ, x * (d (m + 1 + j) * x ^ m) := by congr 1; ext m; rw [pow_succ]; ring
        linarith
      have hle_m : ∀ m, ‖d (m + 1 + j) * x ^ m‖ ≤ |d (m + 1 + j)| * (1 / 2 : ℝ) ^ m := fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx2 m) (abs_nonneg _)
      have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_m htail
      rw [htsum_eq, abs_neg, tsum_mul_left, abs_mul, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans
        ((norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle_m htail))) hx0.le
    by_contra hne
    have hpos : 0 < |d j| := abs_pos.mpr hne
    set x : ℝ := min (1 / 4) (|d j| / (2 * (M + 1)))
    have hxM : x * M < |d j| := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nn).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    exact (hbound x (lt_min (by norm_num) (by positivity))
      ((min_le_left _ _).trans (by norm_num))).not_gt hxM

/-- Chu–Vandermonde convolution identity for generalized rising binomial coefficients (`0 ≤ α`,
`0 ≤ β`). -/
theorem binomCoeff_vandermonde {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), binomCoeff α k * binomCoeff β (j - k) = binomCoeff (α + β) j := by
  let c : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), binomCoeff α k * binomCoeff β (n - k)
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (binomCoeff_nonneg hα k) (binomCoeff_nonneg hβ (n - k))
  have hc_hasSum : ∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ ↦ c n * x ^ n) (1 / (1 - x) ^ (α + β)) := fun x hx ↦ by
    let u : ℕ → ℝ := fun k ↦ binomCoeff α k * x ^ k
    let v : ℕ → ℝ := fun k ↦ binomCoeff β k * x ^ k
    have hx_abs : |(|x|)| < 1 := by simpa using hx
    have hu_sum : HasSum u (1 / (1 - x) ^ α) := by
      simpa only [coeff_thetaSeries, Real.rpow_one] using hasSum_thetaSeries_one (α := α) hx
    have hv_sum : HasSum v (1 / (1 - x) ^ β) := by
      simpa only [coeff_thetaSeries, Real.rpow_one] using hasSum_thetaSeries_one (α := β) hx
    have hu_norm : Summable (fun k : ℕ ↦ ‖u k‖) :=
      (hasSum_thetaSeries_one (α := α) hx_abs).summable.congr fun k ↦ by
        simp [u, coeff_thetaSeries, abs_of_nonneg (binomCoeff_nonneg hα k)]
    have hv_norm : Summable (fun k : ℕ ↦ ‖v k‖) :=
      (hasSum_thetaSeries_one (α := β) hx_abs).summable.congr fun k ↦ by
        simp [v, coeff_thetaSeries, abs_of_nonneg (binomCoeff_nonneg hβ k)]
    have huv := summable_mul_of_summable_norm hu_norm hv_norm
    have htsum : 1 / (1 - x) ^ (α + β) = ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, u p.1 * v p.2 := by
      rw [Real.rpow_add (by linarith [(abs_lt.mp hx).2] : 0 < 1 - x), ← one_div_mul_one_div,
        ← hu_sum.tsum_eq, ← hv_sum.tsum_eq]
      exact hu_sum.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv_sum.summable huv
    refine (htsum ▸ (summable_sum_mul_antidiagonal_of_summable_mul huv).hasSum).congr_fun fun n ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦ u k * v l)]
    simp only [c, u, v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : x ^ k * x ^ (n - k) = x ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    calc binomCoeff α k * binomCoeff β (n - k) * x ^ n
        = binomCoeff α k * binomCoeff β (n - k) * (x ^ k * x ^ (n - k)) := by rw [hpow]
      _ = binomCoeff α k * x ^ k * (binomCoeff β (n - k) * x ^ (n - k)) := by ring
  have hab_hasSum : ∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ ↦ binomCoeff (α + β) n * x ^ n) (1 / (1 - x) ^ (α + β)) := fun x hx ↦ by
    simpa only [coeff_thetaSeries, Real.rpow_one] using hasSum_thetaSeries_one (α := α + β) hx
  have hd_zero : ∀ x : ℝ, |x| < 1 →
      HasSum (fun n : ℕ ↦ (c n - binomCoeff (α + β) n) * x ^ n) 0 := fun x hx ↦ by
    simpa only [sub_self, sub_mul] using (hc_hasSum x hx).sub (hab_hasSum x hx)
  have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hsum_d : Summable (fun n : ℕ ↦ |c n - binomCoeff (α + β) n| * (1 / 2 : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hc_hasSum (1 / 2) hhalf).summable.add (hab_hasSum (1 / 2) hhalf).summable)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans_eq ?_) (by positivity)
    rw [abs_of_nonneg (hc_nn n), abs_of_nonneg (binomCoeff_nonneg (add_nonneg hα hβ) n)]
  exact sub_eq_zero.mp (eq_zero_of_hasSum_pow_zero hd_zero hsum_d j)

/-- Monotonicity of `a ↦ Real.gammaChoose (a + α) a` for `0 ≤ a ≤ b` and `0 ≤ α`. -/
theorem gammaChoose_add_mono {a b α : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hα : 0 ≤ α) :
    Real.gammaChoose (a + α) a ≤ Real.gammaChoose (b + α) b := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [add_zero, add_zero, Real.gammaChoose_self_of_lt (by linarith),
      Real.gammaChoose_self_of_lt (by linarith)]
  · have hrew : ∀ x : ℝ, Real.gammaChoose (x + α) x =
        (Real.Gamma (α + 1))⁻¹ * Real.shiftedGammaRatio (α + 1) 1 x := fun x ↦ by
      rw [Real.gammaChoose_def, Real.shiftedGammaRatio_def,
        show x + α + 1 = α + 1 + x by ring, show x + 1 = 1 + x by ring,
        show x + α - x + 1 = α + 1 by ring]; ring
    rw [hrew a, hrew b]
    exact mul_le_mul_of_nonneg_left
      ((Real.strictMonoOn_shiftedGammaRatio (by linarith : (1 : ℝ) < α + 1)).monotoneOn
        (show (0 : ℝ) < 1 + a by linarith) (show (0 : ℝ) < 1 + b by linarith) hab)
      (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le)

/-- Monotonicity of `j ↦ binomCoeff β j` for `1 ≤ β`. -/
theorem binomCoeff_mono_right {β : ℝ} (hβ : 1 ≤ β) {k j : ℕ} (hkj : k ≤ j) :
    binomCoeff β k ≤ binomCoeff β j := by
  rw [binomCoeff_eq_gammaChoose (by linarith) k, binomCoeff_eq_gammaChoose (by linarith) j,
    show β + (k : ℝ) - 1 = (k : ℝ) + (β - 1) by ring,
    show β + (j : ℝ) - 1 = (j : ℝ) + (β - 1) by ring]
  exact gammaChoose_add_mono (Nat.cast_nonneg k) (Nat.cast_le.mpr hkj) (sub_nonneg.mpr hβ)

/-! ### Submultiplicativity, Index Shift, and Uniform Polydisc Supremum Bound -/

private lemma sum_rpow_le_rpow_sum {ι : Type*} (t : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ t, 0 ≤ f i) {s : ℝ} (hs : 1 ≤ s) :
    ∑ i ∈ t, (f i) ^ s ≤ (∑ i ∈ t, f i) ^ s := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow (by linarith : s ≠ 0)]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _).trans
      (Real.add_rpow_le_rpow_add (hf a (Finset.mem_insert_self a t))
        (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hs)

private lemma coeff_nagumoMajorantSeries_mul_le {N : ℕ} {α β s : Fin N → ℝ} {r A B : ℝ}
    (hα : ∀ d, 1 ≤ α d) (hβ : ∀ d, 1 ≤ β d) (hr : 0 < r) (hs : ∀ d, 1 ≤ s d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (γ : Fin N →₀ ℕ) :
    MvPowerSeries.coeff γ (nagumoMajorantSeries α r s A * nagumoMajorantSeries β r s B) ≤
      MvPowerSeries.coeff γ (nagumoMajorantSeries (α + β) r s (A * B)) := by
  classical
  let e := Finsupp.equivFunOnFinite (α := Fin N) (M := ℕ)
  rw [MvPowerSeries.coeff_mul, coeff_nagumoMajorantSeries]
  have hbij : ∑ pq ∈ Finset.antidiagonal γ,
      MvPowerSeries.coeff pq.1 (nagumoMajorantSeries α r s A) *
        MvPowerSeries.coeff pq.2 (nagumoMajorantSeries β r s B) =
      (A * B) * ∑ p ∈ Fintype.piFinset (fun d : Fin N ↦ Finset.range (γ d + 1)),
        ∏ d : Fin N, (r ^ (-(α d + β d)) *
          ((binomCoeff (α d) (p d)) ^ (s d) * (binomCoeff (β d) (γ d - p d)) ^ (s d)) *
          r ^ (-(γ d : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun pq _ ↦ ⇑pq.1) ?_ ?_ ?_ ?_
    · intro pq hpq
      rw [Fintype.mem_piFinset]; intro d
      have hd := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpq) d
      rw [Finsupp.add_apply] at hd; exact Finset.mem_range.mpr (by omega)
    · intro pq₁ hpq₁ pq₂ hpq₂ heq
      have hu : pq₁.1 = pq₂.1 := e.injective heq
      exact Prod.ext hu (add_left_cancel
        ((Finset.mem_antidiagonal.mp hpq₁).trans (hu ▸ (Finset.mem_antidiagonal.mp hpq₂).symm)))
    · intro p hp
      rw [Fintype.mem_piFinset] at hp
      refine ⟨(e.symm p, γ - e.symm p), Finset.mem_antidiagonal.mpr ?_, by simp [e]⟩
      ext d
      have hd : p d ≤ γ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hp d))
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, e,
        Finsupp.equivFunOnFinite_symm_apply_apply]; omega
    · intro pq hpq
      rw [coeff_nagumoMajorantSeries, coeff_nagumoMajorantSeries, mul_mul_mul_comm A _ B _,
        ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
      have hd : pq.1 d + pq.2 d = γ d :=
        by simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpq) d
      have hsub : pq.2 d = γ d - pq.1 d := by omega
      have hr1 : r ^ (-α d) * r ^ (-β d) = r ^ (-(α d + β d)) := by
        rw [← Real.rpow_add hr, neg_add]
      have hr2 : r ^ (-(pq.1 d : ℝ)) * r ^ (-(pq.2 d : ℝ)) = r ^ (-(γ d : ℝ)) := by
        rw [← Real.rpow_add hr, ← neg_add, ← Nat.cast_add, hd]
      calc r ^ (-α d) * binomCoeff (α d) (pq.1 d) ^ s d * r ^ (-(pq.1 d : ℝ)) *
            (r ^ (-β d) * binomCoeff (β d) (pq.2 d) ^ s d * r ^ (-(pq.2 d : ℝ)))
          = (r ^ (-α d) * r ^ (-β d)) *
              (binomCoeff (α d) (pq.1 d) ^ s d * binomCoeff (β d) (pq.2 d) ^ s d) *
              (r ^ (-(pq.1 d : ℝ)) * r ^ (-(pq.2 d : ℝ))) := by ring
        _ = r ^ (-(α d + β d)) *
              (binomCoeff (α d) (pq.1 d) ^ s d * binomCoeff (β d) (γ d - pq.1 d) ^ s d) *
              r ^ (-(γ d : ℝ)) := by rw [hr1, hr2, hsub]
  rw [hbij, ← Finset.prod_univ_sum (fun d : Fin N ↦ Finset.range (γ d + 1))
    (fun d k ↦ r ^ (-(α d + β d)) *
      ((binomCoeff (α d) k) ^ (s d) * (binomCoeff (β d) (γ d - k)) ^ (s d)) * r ^ (-(γ d : ℝ)))]
  refine mul_le_mul_of_nonneg_left (prod_le_prod_univ (fun d ↦ Finset.sum_nonneg fun k _ ↦ by
    have hα0 : 0 ≤ α d := by linarith [hα d]
    have hβ0 : 0 ≤ β d := by linarith [hβ d]
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hr _).le (mul_nonneg
      (Real.rpow_nonneg (binomCoeff_nonneg hα0 k) _)
      (Real.rpow_nonneg (binomCoeff_nonneg hβ0 _) _))) (Real.rpow_pos_of_pos hr _).le)
    fun d ↦ ?_) (mul_nonneg hA hB)
  have hα0 : 0 ≤ α d := by linarith [hα d]
  have hβ0 : 0 ≤ β d := by linarith [hβ d]
  have hfac : ∑ k ∈ Finset.range (γ d + 1), r ^ (-(α d + β d)) *
        (binomCoeff (α d) k ^ s d * binomCoeff (β d) (γ d - k) ^ s d) * r ^ (-(γ d : ℝ)) =
      r ^ (-(α d + β d)) * (∑ k ∈ Finset.range (γ d + 1),
        (binomCoeff (α d) k * binomCoeff (β d) (γ d - k)) ^ s d) * r ^ (-(γ d : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.mul_rpow (binomCoeff_nonneg hα0 k) (binomCoeff_nonneg hβ0 (γ d - k))]
  rw [hfac, Pi.add_apply]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_pos_of_pos hr _).le) (Real.rpow_pos_of_pos hr _).le
  exact (sum_rpow_le_rpow_sum _ (fun k _ ↦ mul_nonneg (binomCoeff_nonneg hα0 k)
    (binomCoeff_nonneg hβ0 (γ d - k))) (hs d)).trans_eq
    (by rw [binomCoeff_vandermonde hα0 hβ0])

private lemma modifiedNagumoNorm_mul_le_zero_zero {N : ℕ} [NeZero N] {ρ s : Fin N → ℝ} {r : ℝ}
    (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (f g : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm 0 r s (f * g) ≤
      modifiedNagumoNorm 0 r s f * modifiedNagumoNorm 0 r s g := by
  classical
  have hρ := pos_radii_of_lt_minRadius hr₀ hrρ
  let e := Finsupp.equivFunOnFinite (α := Fin N) (M := ℕ)
  let u₀ : (Fin N → ℕ) → ℝ := fun p ↦ ‖taylorCoeff f p‖ * r ^ (∑ d, p d)
  let v₀ : (Fin N → ℕ) → ℝ := fun q ↦ ‖taylorCoeff g q‖ * r ^ (∑ d, q d)
  let w₀ : (Fin N → ℕ) → ℝ := fun n ↦ ‖taylorCoeff (f * g) n‖ * r ^ (∑ d, n d)
  let u : (Fin N →₀ ℕ) → ℝ := fun p ↦ u₀ (e p)
  let v : (Fin N →₀ ℕ) → ℝ := fun q ↦ v₀ (e q)
  let w : (Fin N →₀ ℕ) → ℝ := fun n ↦ w₀ (e n)
  have hu : Summable u := e.summable_iff.mpr (summable_norm_taylorCoeff_mul_pow hr₀.le hrρ f)
  have hv : Summable v := e.summable_iff.mpr (summable_norm_taylorCoeff_mul_pow hr₀.le hrρ g)
  have hw : Summable w := e.summable_iff.mpr (summable_norm_taylorCoeff_mul_pow hr₀.le hrρ (f * g))
  have huv : Summable (fun pq : (Fin N →₀ ℕ) × (Fin N →₀ ℕ) ↦ u pq.1 * v pq.2) :=
    summable_mul_of_summable_norm
      (hu.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (hv.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
  rw [modifiedNagumoNorm_zero_alpha, modifiedNagumoNorm_zero_alpha, modifiedNagumoNorm_zero_alpha,
    show (∑' β : Fin N → ℕ, ‖taylorCoeff (f * g) β‖ * r ^ (∑ d, β d)) = ∑' n, w n from
      (e.tsum_eq w₀).symm,
    show (∑' β : Fin N → ℕ, ‖taylorCoeff f β‖ * r ^ (∑ d, β d)) = ∑' p, u p from
      (e.tsum_eq u₀).symm,
    show (∑' β : Fin N → ℕ, ‖taylorCoeff g β‖ * r ^ (∑ d, β d)) = ∑' q, v q from
      (e.tsum_eq v₀).symm,
    hu.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv huv]
  refine hw.tsum_le_tsum (fun n ↦ ?_) (summable_sum_mul_antidiagonal_of_summable_mul huv)
  dsimp [w, w₀]
  rw [taylorCoeff_mul hρ, show e.symm (e n) = n from e.symm_apply_apply n]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun pq hpq ↦ ?_
  have hdeg : (∑ d, (e pq.1) d) + (∑ d, (e pq.2) d) = ∑ d, (e n) d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpq) d
  dsimp [u, v, u₀, v₀]
  rw [norm_mul, ← hdeg, pow_add]
  have he1 : e pq.1 = ⇑pq.1 := by ext d; simp [e]
  have he2 : e pq.2 = ⇑pq.2 := by ext d; simp [e]
  rw [he1, he2]; exact le_of_eq (by ring)

private lemma modifiedNagumoNorm_mul_le_zero_left {N : ℕ} [NeZero N] {ρ β s : Fin N → ℝ}
    {r : ℝ} (hβ : ∀ d, 1 ≤ β d) (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d)
    (f g : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm β r s (f * g) ≤
      modifiedNagumoNorm 0 r s f * modifiedNagumoNorm β r s g := by
  classical
  have hρ := pos_radii_of_lt_minRadius hr₀ hrρ
  let e := Finsupp.equivFunOnFinite (α := Fin N) (M := ℕ)
  have hf_nn := modifiedNagumoNorm_nonneg isNagumoAlpha_zero hr₀ hrρ hs f
  have hg_nn := modifiedNagumoNorm_nonneg (Or.inr hβ) hr₀ hrρ hs g
  refine modifiedNagumoNorm_le_of_bound hβ (mul_nonneg hf_nn hg_nn) fun γ ↦ ?_
  change ‖taylorCoeff (f * g) γ‖ ≤
    (modifiedNagumoNorm 0 r s f * modifiedNagumoNorm β r s g) * nagumoWeight β r s γ
  rw [taylorCoeff_mul hρ]
  let term : (Fin N → ℕ) → ℝ := fun p ↦ ‖taylorCoeff f p‖ * r ^ (∑ d, p d)
  have hstep : ‖∑ pq ∈ Finset.antidiagonal (e.symm γ),
      taylorCoeff f pq.1 * taylorCoeff g pq.2‖ ≤
      (∑ pq ∈ Finset.antidiagonal (e.symm γ), term pq.1) *
        (modifiedNagumoNorm β r s g * nagumoWeight β r s γ) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun pq hpq ↦ ?_)
    rw [norm_mul]
    have hg_b := norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hβ hs g pq.2
    change ‖taylorCoeff g pq.2‖ ≤ modifiedNagumoNorm β r s g * nagumoWeight β r s pq.2 at hg_b
    have hw_le : nagumoWeight β r s pq.2 ≤ r ^ (∑ d, pq.1 d) * nagumoWeight β r s γ := by
      rw [← Finset.prod_pow_eq_pow_sum, nagumoWeight, nagumoWeight, ← Finset.prod_mul_distrib]
      refine prod_le_prod_univ (fun d ↦ by
        have hβ0 : 0 ≤ β d := by linarith [hβ d]
        exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hr₀ _).le
          (Real.rpow_nonneg (binomCoeff_nonneg hβ0 _) _)) (Real.rpow_pos_of_pos hr₀ _).le)
        fun d ↦ ?_
      have hβ0 : 0 ≤ β d := by linarith [hβ d]
      have hd : pq.1 d + pq.2 d = γ d := by
        simpa [e] using DFunLike.congr_fun (Finset.mem_antidiagonal.mp hpq) d
      have hmono : binomCoeff (β d) (pq.2 d) ^ s d ≤ binomCoeff (β d) (γ d) ^ s d :=
        Real.rpow_le_rpow (binomCoeff_nonneg hβ0 _)
          (binomCoeff_mono_right (hβ d) (by omega)) (hs d).le
      have hr_pow : r ^ pq.1 d * r ^ (-(γ d : ℝ)) = r ^ (-(pq.2 d : ℝ)) := by
        rw [← Real.rpow_natCast r (pq.1 d), ← Real.rpow_add hr₀]
        congr 1
        have hdc : (pq.1 d : ℝ) + (pq.2 d : ℝ) = (γ d : ℝ) := by exact_mod_cast hd
        linarith
      calc r ^ (-β d) * binomCoeff (β d) (pq.2 d) ^ s d * r ^ (-(pq.2 d : ℝ))
          ≤ r ^ (-β d) * binomCoeff (β d) (γ d) ^ s d * r ^ (-(pq.2 d : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
              (Real.rpow_pos_of_pos hr₀ _).le) (Real.rpow_pos_of_pos hr₀ _).le
        _ = r ^ pq.1 d * (r ^ (-β d) * binomCoeff (β d) (γ d) ^ s d * r ^ (-(γ d : ℝ))) := by
            rw [← hr_pow]; ring
    calc ‖taylorCoeff f pq.1‖ * ‖taylorCoeff g pq.2‖
        ≤ ‖taylorCoeff f pq.1‖ * (modifiedNagumoNorm β r s g * nagumoWeight β r s pq.2) :=
          mul_le_mul_of_nonneg_left hg_b (norm_nonneg _)
      _ ≤ ‖taylorCoeff f pq.1‖ *
            (modifiedNagumoNorm β r s g * (r ^ (∑ d, pq.1 d) * nagumoWeight β r s γ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_le hg_nn) (norm_nonneg _)
      _ = term pq.1 * (modifiedNagumoNorm β r s g * nagumoWeight β r s γ) := by dsimp [term]; ring
  refine hstep.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hg_nn
    (nagumoWeight_nonneg hr₀ (fun d ↦ by linarith [hβ d]) γ))
  rw [modifiedNagumoNorm_zero_alpha]
  have hinj : Set.InjOn (fun pq : (Fin N →₀ ℕ) × (Fin N →₀ ℕ) ↦ (pq.1 : Fin N → ℕ))
      (Finset.antidiagonal (e.symm γ)) := fun pq₁ hpq₁ pq₂ hpq₂ heq ↦ by
    have hu : pq₁.1 = pq₂.1 := e.injective heq
    exact Prod.ext hu (add_left_cancel
      ((Finset.mem_antidiagonal.mp hpq₁).trans (hu ▸ (Finset.mem_antidiagonal.mp hpq₂).symm)))
  rw [← Finset.sum_image hinj]
  exact (summable_norm_taylorCoeff_mul_pow hr₀.le hrρ f).sum_le_tsum _ fun _ _ ↦ by positivity

/-- Submultiplicativity of `modifiedNagumoNorm` for `s ∈ [1, +∞)^N` and `α, β ∈ [1, +∞)^N ∪ {0}`:
`‖f * g‖_{α + β, r, s} ≤ ‖f‖_{α, r, s} * ‖g‖_{β, r, s}`. -/
theorem modifiedNagumoNorm_mul_le {N : ℕ} [NeZero N] {ρ α β s : Fin N → ℝ} {r : ℝ}
    (hα : IsNagumoAlpha α) (hβ : IsNagumoAlpha β) (hr₀ : 0 < r) (hrρ : r < minRadius ρ)
    (hs : ∀ d, 1 ≤ s d) (f g : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm (α + β) r s (f * g) ≤
      modifiedNagumoNorm α r s f * modifiedNagumoNorm β r s g := by
  have hs0 : ∀ d, 0 < s d := fun d ↦ zero_lt_one.trans_le (hs d)
  have hρ := pos_radii_of_lt_minRadius hr₀ hrρ
  rcases hα with rfl | hα1
  · rcases hβ with rfl | hβ1
    · simpa only [add_zero] using modifiedNagumoNorm_mul_le_zero_zero hr₀ hrρ f g
    · simpa only [zero_add] using modifiedNagumoNorm_mul_le_zero_left hβ1 hr₀ hrρ hs0 f g
  · rcases hβ with rfl | hβ1
    · rw [add_zero, mul_comm f g, mul_comm (modifiedNagumoNorm α r s f)]
      exact modifiedNagumoNorm_mul_le_zero_left hα1 hr₀ hrρ hs0 g f
    · have hf_nn := modifiedNagumoNorm_nonneg (Or.inr hα1) hr₀ hrρ hs0 f
      have hg_nn := modifiedNagumoNorm_nonneg (Or.inr hβ1) hr₀ hrρ hs0 g
      have hmaj_f := (isMajorant_nagumoMajorantSeries_iff hρ).mpr
        (norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs0 f)
      have hmaj_g := (isMajorant_nagumoMajorantSeries_iff hρ).mpr
        (norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hβ1 hs0 g)
      have hmaj_fg : IsMajorant (toMvPowerSeries hρ (f * g))
          (nagumoMajorantSeries (α + β) r s
            (modifiedNagumoNorm α r s f * modifiedNagumoNorm β r s g)) := by
        rw [map_mul]
        exact (hmaj_f.mul hmaj_g).trans_le
          (coeff_nagumoMajorantSeries_mul_le hα1 hβ1 hr₀ hs hf_nn hg_nn)
      exact modifiedNagumoNorm_le_of_bound
        (fun d ↦ by simp only [Pi.add_apply]; linarith [hα1 d, hβ1 d])
        (mul_nonneg hf_nn hg_nn) ((isMajorant_nagumoMajorantSeries_iff hρ).mp hmaj_fg)

/-- Iterated finite-product submultiplicativity of `modifiedNagumoNorm` for `s ∈ [1, +∞)^N`. -/
theorem modifiedNagumoNorm_prod_le {N : ℕ} [NeZero N] {ρ s : Fin N → ℝ} {r : ℝ}
    (hr₀ : 0 < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 1 ≤ s d) {ι : Type*} (t : Finset ι)
    (α : ι → Fin N → ℝ) (hα : ∀ i ∈ t, IsNagumoAlpha (α i)) (F : ι → HolomorphicPolydisc ρ) :
    modifiedNagumoNorm (∑ i ∈ t, α i) r s (∏ i ∈ t, F i) ≤
      ∏ i ∈ t, modifiedNagumoNorm (α i) r s (F i) := by
  classical
  have hs0 : ∀ d, 0 < s d := fun d ↦ zero_lt_one.trans_le (hs d)
  have hsum_alpha : ∀ u : Finset ι, (∀ i ∈ u, IsNagumoAlpha (α i)) →
      IsNagumoAlpha (∑ i ∈ u, α i) := fun u ↦ by
    induction u using Finset.induction with
    | empty => intro _; simpa using isNagumoAlpha_zero
    | insert a u hau ihu =>
      intro hu; rw [Finset.sum_insert hau]
      exact (hu a (Finset.mem_insert_self a u)).add
        (ihu fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty,
      modifiedNagumoNorm_one isNagumoAlpha_zero hr₀ hrρ hs0, coordSum_zero, Real.rpow_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat, Finset.prod_insert hat]
    have ha := hα a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, IsNagumoAlpha (α i) := fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    exact (modifiedNagumoNorm_mul_le ha (hsum_alpha t ht) hr₀ hrρ hs _ _).trans
      (mul_le_mul_of_nonneg_left (ih ht) (modifiedNagumoNorm_nonneg ha hr₀ hrρ hs0 _))

private lemma prod_single_one {N : ℕ} {M : Type*} [CommMonoid M] (d₀ : Fin N) (f : Fin N → ℕ → M)
    (h0 : ∀ d, f d 0 = 1) : (∏ d : Fin N, f d ((Pi.single d₀ 1 : Fin N → ℕ) d)) = f d₀ 1 := by
  rw [Finset.prod_eq_single d₀]
  · simp
  · intro d _ hd; rw [Pi.single_eq_of_ne hd, h0]
  · intro h; exact absurd (Finset.mem_univ d₀) h

/-- Sharpness of `∀ d, 1 ≤ s d` in `modifiedNagumoNorm_mul_le`: whenever `0 < s d` for all `d` and
some coordinate satisfies `s d₀ < 1`, there exist `α, β` and holomorphic polynomials `f, g`
violating submultiplicativity. -/
theorem exists_not_modifiedNagumoNorm_mul_le_of_lt_one {N : ℕ} [NeZero N]
    {ρ s : Fin N → ℝ} {r : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius ρ)
    (hs₀ : ∀ d, 0 < s d) (hs₁ : ∃ d, s d < 1) :
    ∃ (α β : Fin N → ℝ) (f g : HolomorphicPolydisc ρ),
      IsNagumoAlpha α ∧ IsNagumoAlpha β ∧
        ¬ modifiedNagumoNorm (α + β) r s (f * g) ≤
          modifiedNagumoNorm α r s f * modifiedNagumoNorm β r s g := by
  classical
  obtain ⟨d₀, hd₀⟩ := hs₁
  have hρ := pos_radii_of_lt_minRadius hr₀ hrρ
  let α : Fin N → ℝ := fun _ ↦ 1
  let hdiff : DifferentiableOn ℂ (fun z : Fin N → ℂ ↦ 1 + (r : ℂ)⁻¹ * z d₀) (polydisc ρ) :=
    (differentiableOn_const 1).add ((differentiableOn_const _).mul
      (differentiable_apply d₀).differentiableOn)
  let h : HolomorphicPolydisc ρ := HolomorphicOn.of (polydisc ρ)
    (fun z ↦ 1 + (r : ℂ)⁻¹ * z d₀) hdiff
  let e₁ : Fin N → ℕ := Pi.single d₀ 1
  have he₁_ne : e₁ ≠ 0 := fun heq ↦ by simpa [e₁] using congrFun heq d₀
  have htaylor_h : taylorCoeff h = fun β : Fin N → ℕ ↦
      if β = 0 then 1 else if β = e₁ then (r : ℂ)⁻¹ else 0 := by
    symm; refine eq_taylorCoeff_of_hasSum hρ h fun z hz ↦ ?_
    rw [HolomorphicOn.extend_of_mem _ hdiff hz]
    refine ((hasSum_ite_eq (0 : Fin N → ℕ) (1 : ℂ)).add
      (hasSum_ite_eq e₁ ((r : ℂ)⁻¹ * z d₀))).congr_fun fun β ↦ ?_
    by_cases hβ0 : β = 0
    · subst hβ0; simp [he₁_ne.symm]
    · by_cases hβ1 : β = e₁
      · subst hβ1
        have hp : (∏ d : Fin N, z d ^ e₁ d) = z d₀ := by
          simpa using prod_single_one d₀ (fun d k ↦ z d ^ k) (fun _ ↦ pow_zero _)
        simp [hβ0, hp, mul_comm]
      · simp [hβ0, hβ1]
  have hnorm_h : modifiedNagumoNorm α r s h ≤ r ^ (N : ℝ) := by
    refine modifiedNagumoNorm_le_of_bound (fun _ ↦ le_rfl) (Real.rpow_pos_of_pos hr₀ _).le
      fun β ↦ ?_
    change ‖taylorCoeff h β‖ ≤ r ^ (N : ℝ) * nagumoWeight α r s β
    rw [nagumoWeight_eq_mul α hr₀ s β, coordSum_const, mul_one, htaylor_h,
      show (∏ d : Fin N, (binomCoeff 1 (β d)) ^ (s d)) = 1 by simp, mul_one, ← mul_assoc,
      ← Real.rpow_add hr₀, add_neg_cancel, Real.rpow_zero, one_mul]
    by_cases hβ0 : β = 0
    · subst hβ0; simp
    · by_cases hβ1 : β = e₁
      · subst hβ1
        have hprod : (∏ d : Fin N, r⁻¹ ^ e₁ d) = r⁻¹ := by
          simpa using prod_single_one d₀ (fun _ k ↦ r⁻¹ ^ k) (fun _ ↦ pow_zero _)
        dsimp only
        simp only [he₁_ne, ↓reduceIte, hprod, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr₀.le, le_refl]
      · dsimp only
        simp only [hβ0, hβ1, ↓reduceIte, norm_zero]
        positivity
  have hcoeff_sq : ‖taylorCoeff (h * h) e₁‖ = 2 * r⁻¹ := by
    let e := Finsupp.equivFunOnFinite (α := Fin N) (M := ℕ)
    rw [taylorCoeff_mul hρ]
    have he_s : e.symm e₁ = Finsupp.single d₀ 1 := by
      ext d; simp [e, e₁, Finsupp.single_apply]
    have hanti1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
    have hanti : Finset.antidiagonal (e.symm e₁) = {(0, e.symm e₁), (e.symm e₁, 0)} := by
      rw [he_s, Finsupp.antidiagonal_single, hanti1]; simp
    have hp_ne : ((0 : Fin N →₀ ℕ), e.symm e₁) ≠ (e.symm e₁, 0) := fun hp ↦
      he₁_ne (by simpa [e] using (congrArg (fun q ↦ (q.1 : Fin N → ℕ)) hp).symm)
    rw [hanti, Finset.sum_pair hp_ne, show ((0 : Fin N →₀ ℕ) : Fin N → ℕ) = 0 from rfl,
      show ((e.symm e₁ : Fin N →₀ ℕ) : Fin N → ℕ) = e₁ by simp [e], htaylor_h]
    simp only [↓reduceIte, he₁_ne, one_mul, mul_one, ← two_mul, norm_mul, Complex.norm_ofNat,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  have hα2 : ∀ d, 1 ≤ (α + α) d := fun _ ↦ by simp [α]
  have hlower_sq : 2 * (2 : ℝ) ^ (-s d₀) * r ^ (2 * (N : ℝ)) ≤
      modifiedNagumoNorm (α + α) r s (h * h) := by
    have hb := norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα2 hs₀ (h * h) e₁
    change ‖taylorCoeff (h * h) e₁‖ ≤
      modifiedNagumoNorm (α + α) r s (h * h) * nagumoWeight (α + α) r s e₁ at hb
    have hw2 : nagumoWeight (α + α) r s e₁ =
        r ^ (-(2 * (N : ℝ))) * (2 : ℝ) ^ (s d₀) * r⁻¹ := by
      rw [nagumoWeight_eq_mul (α + α) hr₀ s e₁,
        show coordSum (α + α) = 2 * (N : ℝ) by
          rw [show α + α = fun _ : Fin N ↦ (2 : ℝ) by ext; simp [α]; norm_num,
            coordSum_const]; ring,
        show (∏ d : Fin N, (binomCoeff ((α + α) d) (e₁ d)) ^ (s d)) = (2 : ℝ) ^ (s d₀) by
          simpa [α, show (1 : ℝ) + 1 = 2 by norm_num] using
            prod_single_one d₀ (fun d k ↦ (binomCoeff ((α + α) d) k) ^ (s d)) (fun _ ↦ by simp),
        show (∏ d : Fin N, r⁻¹ ^ e₁ d) = r⁻¹ by
          simpa using prod_single_one d₀ (fun _ k ↦ r⁻¹ ^ k) (fun _ ↦ pow_zero _)]
    rw [hcoeff_sq, hw2] at hb
    have hmul := mul_le_mul_of_nonneg_right hb
      (by positivity : 0 ≤ r * (2 : ℝ) ^ (-s d₀) * r ^ (2 * (N : ℝ)))
    have hcr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr₀.ne'
    have hc2 : (2 : ℝ) ^ (s d₀) * (2 : ℝ) ^ (-s d₀) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hcN : r ^ (-(2 * (N : ℝ))) * r ^ (2 * (N : ℝ)) = 1 := by
      rw [← Real.rpow_add hr₀, neg_add_cancel, Real.rpow_zero]
    have hlhs : 2 * r⁻¹ * (r * (2 : ℝ) ^ (-s d₀) * r ^ (2 * (N : ℝ))) =
        2 * (2 : ℝ) ^ (-s d₀) * r ^ (2 * (N : ℝ)) := by
      linear_combination 2 * (2 : ℝ) ^ (-s d₀) * r ^ (2 * (N : ℝ)) * hcr
    have hrhs : modifiedNagumoNorm (α + α) r s (h * h) *
        (r ^ (-(2 * (N : ℝ))) * (2 : ℝ) ^ (s d₀) * r⁻¹) *
        (r * (2 : ℝ) ^ (-s d₀) * r ^ (2 * (N : ℝ))) =
        modifiedNagumoNorm (α + α) r s (h * h) := by
      calc modifiedNagumoNorm (α + α) r s (h * h) *
            (r ^ (-(2 * (N : ℝ))) * (2 : ℝ) ^ (s d₀) * r⁻¹) *
            (r * (2 : ℝ) ^ (-s d₀) * r ^ (2 * (N : ℝ)))
          = modifiedNagumoNorm (α + α) r s (h * h) *
              (r ^ (-(2 * (N : ℝ))) * r ^ (2 * (N : ℝ))) *
              ((2 : ℝ) ^ (s d₀) * (2 : ℝ) ^ (-s d₀)) * (r⁻¹ * r) := by ring
        _ = modifiedNagumoNorm (α + α) r s (h * h) := by rw [hcN, hc2, hcr]; ring
    rwa [hlhs, hrhs] at hmul
  refine ⟨α, α, h, h, isNagumoAlpha_of_one_le (fun _ ↦ le_rfl),
    isNagumoAlpha_of_one_le (fun _ ↦ le_rfl), not_le.mpr ?_⟩
  have hprod_le : modifiedNagumoNorm α r s h * modifiedNagumoNorm α r s h ≤ r ^ (2 * (N : ℝ)) := by
    have hnn := modifiedNagumoNorm_nonneg (isNagumoAlpha_of_one_le (fun _ ↦ le_rfl)) hr₀ hrρ hs₀ h
    exact (mul_le_mul hnorm_h hnorm_h hnn (by positivity)).trans_eq
      (by rw [← Real.rpow_add hr₀]; congr 1; ring)
  have hgt_one : 1 < 2 * (2 : ℝ) ^ (-s d₀) := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hd₀
    rw [Real.rpow_one] at hlt
    rwa [Real.rpow_neg two_pos.le, ← div_eq_mul_inv, one_lt_div (by positivity)]
  exact (by simpa using hprod_le : _ ≤ 1 * r ^ (2 * (N : ℝ))).trans_lt
    ((mul_lt_mul_of_pos_right hgt_one (Real.rpow_pos_of_pos hr₀ _)).trans_le hlower_sq)

private lemma binomCoeff_mono_left {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (j : ℕ) :
    binomCoeff α j ≤ binomCoeff (α + β) j := by
  have hle : (j.factorial : ℝ) * binomCoeff α j ≤ (j.factorial : ℝ) * binomCoeff (α + β) j := by
    rw [factorial_mul_binomCoeff_eq_prod, factorial_mul_binomCoeff_eq_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ by linarith
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr (Nat.factorial_pos j))

/-- Index-shift inequality `‖f‖_{α + β, r, s} ≤ r^{λ(β)} * ‖f‖_{α, r, s}` for
`α ∈ [1, +∞)^N`, arbitrary nonnegative shift `β ∈ [0, +∞)^N`, and `s ∈ (ℝ^*_+)^N`. -/
theorem modifiedNagumoNorm_add_le_rpow_mul_of_nonneg {N : ℕ} [NeZero N] {ρ α β s : Fin N → ℝ}
    {r : ℝ} (hα1 : ∀ d, 1 ≤ α d) (hβ : ∀ d, 0 ≤ β d) (hr₀ : 0 < r)
    (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d) (f : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm (α + β) r s f ≤ r ^ coordSum β * modifiedNagumoNorm α r s f := by
  have hf_nn := modifiedNagumoNorm_nonneg (Or.inr hα1) hr₀ hrρ hs f
  refine modifiedNagumoNorm_le_of_bound
    (fun d ↦ by simp only [Pi.add_apply]; linarith [hα1 d, hβ d])
    (mul_nonneg (Real.rpow_pos_of_pos hr₀ _).le hf_nn) fun γ ↦ ?_
  change ‖taylorCoeff f γ‖ ≤
    (r ^ coordSum β * modifiedNagumoNorm α r s f) * nagumoWeight (α + β) r s γ
  have hbound := norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs f γ
  change ‖taylorCoeff f γ‖ ≤ modifiedNagumoNorm α r s f * nagumoWeight α r s γ at hbound
  refine hbound.trans ?_
  rw [mul_comm (r ^ coordSum β), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hf_nn
  rw [nagumoWeight_eq_mul α hr₀ s γ, nagumoWeight_eq_mul (α + β) hr₀ s γ, coordSum_add]
  have hr_rel : r ^ coordSum β * r ^ (-(coordSum α + coordSum β)) = r ^ (-coordSum α) := by
    rw [← Real.rpow_add hr₀]; congr 1; ring
  have hb_le : ∏ d, (binomCoeff (α d) (γ d)) ^ (s d) ≤
      ∏ d, (binomCoeff ((α + β) d) (γ d)) ^ (s d) :=
    prod_le_prod_univ (fun d ↦ Real.rpow_nonneg (binomCoeff_nonneg (by linarith [hα1 d]) _) _)
      fun d ↦ Real.rpow_le_rpow (binomCoeff_nonneg (by linarith [hα1 d]) _)
        (by simpa only [Pi.add_apply] using
          binomCoeff_mono_left (by linarith [hα1 d]) (hβ d) (γ d)) (hs d).le
  calc r ^ (-coordSum α) * (∏ d, (binomCoeff (α d) (γ d)) ^ (s d)) * ∏ d, r⁻¹ ^ γ d
      ≤ r ^ (-coordSum α) * (∏ d, (binomCoeff ((α + β) d) (γ d)) ^ (s d)) * ∏ d, r⁻¹ ^ γ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le
          (Real.rpow_pos_of_pos hr₀ _).le) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = r ^ coordSum β * (r ^ (-(coordSum α + coordSum β)) *
          (∏ d, (binomCoeff ((α + β) d) (γ d)) ^ (s d)) * ∏ d, r⁻¹ ^ γ d) := by
        rw [← hr_rel]; ring

/-- Index-shift inequality `‖f‖_{α + β, r, s} ≤ r^{λ(β)} * ‖f‖_{α, r, s}` for
`α ∈ [1, +∞)^N ∪ {0}`, `β ∈ [1, +∞)^N`, and `s ∈ (ℝ^*_+)^N`. -/
theorem modifiedNagumoNorm_add_le_rpow_mul {N : ℕ} [NeZero N] {ρ α β s : Fin N → ℝ} {r : ℝ}
    (hα : IsNagumoAlpha α) (hβ : ∀ d, 1 ≤ β d) (hr₀ : 0 < r) (hrρ : r < minRadius ρ)
    (hs : ∀ d, 0 < s d) (f : HolomorphicPolydisc ρ) :
    modifiedNagumoNorm (α + β) r s f ≤ r ^ coordSum β * modifiedNagumoNorm α r s f := by
  have hf_nn := modifiedNagumoNorm_nonneg hα hr₀ hrρ hs f
  rcases hα with rfl | hα1
  · rw [zero_add]
    refine modifiedNagumoNorm_le_of_bound hβ
      (mul_nonneg (Real.rpow_pos_of_pos hr₀ _).le hf_nn) fun γ ↦ ?_
    change ‖taylorCoeff f γ‖ ≤
      (r ^ coordSum β * modifiedNagumoNorm 0 r s f) * nagumoWeight β r s γ
    rw [nagumoWeight_eq_mul β hr₀ s γ, modifiedNagumoNorm_zero_alpha]
    have hcancel : r ^ coordSum β * r ^ (-coordSum β) = 1 := by
      rw [← Real.rpow_add hr₀, add_neg_cancel, Real.rpow_zero]
    have hle_sum := (summable_norm_taylorCoeff_mul_pow hr₀.le hrρ f).le_tsum γ
      fun _ _ ↦ by positivity
    have h1 : (1 : ℝ) ≤ ∏ d, (binomCoeff (β d) (γ d)) ^ (s d) :=
      one_le_prod_univ fun d ↦ one_le_binomCoeff_rpow (hβ d) (hs d).le (γ d)
    have hpow_inv : r ^ (∑ d, γ d) * (∏ d, r⁻¹ ^ γ d) = 1 := by
      rw [Finset.prod_pow_eq_pow_sum, ← mul_pow, mul_inv_cancel₀ hr₀.ne', one_pow]
    have hinv_nn : 0 ≤ ∏ d, r⁻¹ ^ γ d := Finset.prod_nonneg fun _ _ ↦ by positivity
    have htsum_nn : 0 ≤ ∑' δ : Fin N → ℕ, ‖taylorCoeff f δ‖ * r ^ (∑ d, δ d) :=
      tsum_nonneg fun _ ↦ by positivity
    calc ‖taylorCoeff f γ‖
        = (‖taylorCoeff f γ‖ * r ^ (∑ d, γ d)) * ∏ d, r⁻¹ ^ γ d := by
            rw [mul_assoc, hpow_inv, mul_one]
      _ ≤ (∑' δ : Fin N → ℕ, ‖taylorCoeff f δ‖ * r ^ (∑ d, δ d)) * 1 * ∏ d, r⁻¹ ^ γ d := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hle_sum hinv_nn
      _ ≤ (∑' δ : Fin N → ℕ, ‖taylorCoeff f δ‖ * r ^ (∑ d, δ d)) *
            (∏ d, (binomCoeff (β d) (γ d)) ^ (s d)) * ∏ d, r⁻¹ ^ γ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 htsum_nn) hinv_nn
      _ = (r ^ coordSum β * ∑' δ : Fin N → ℕ, ‖taylorCoeff f δ‖ * r ^ (∑ d, δ d)) *
            (r ^ (-coordSum β) * (∏ d, (binomCoeff (β d) (γ d)) ^ (s d)) * ∏ d, r⁻¹ ^ γ d) := by
          linear_combination -(∑' δ : Fin N → ℕ, ‖taylorCoeff f δ‖ * r ^ (∑ d, δ d)) *
            (∏ d, (binomCoeff (β d) (γ d)) ^ (s d)) * (∏ d, r⁻¹ ^ γ d) * hcancel
  · exact modifiedNagumoNorm_add_le_rpow_mul_of_nonneg hα1 (fun d ↦ zero_le_one.trans (hβ d))
      hr₀ hrρ hs f

private lemma binomCoeff_le_one_add_pow_mul_rpow {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (j : ℕ) :
    binomCoeff p j ≤ (1 + ε) ^ j * ((1 + ε) / ε) ^ p := by
  let a : ℝ := (1 + ε)⁻¹
  have ha0 : 0 < a := by positivity
  have hsum := hasSum_thetaSeries_one (α := p) (x := a)
    (by rw [abs_of_pos ha0]; exact inv_lt_one_of_one_lt₀ (by linarith))
  have hrhs : 1 / (1 - a) ^ p = ((1 + ε) / ε) ^ p := by
    rw [show 1 - a = ε / (1 + ε) by dsimp [a]; field_simp [(by positivity : 1 + ε ≠ 0)]; ring,
      Real.div_rpow hε.le (by positivity), one_div, inv_div, ← Real.div_rpow (by positivity) hε.le]
  have hle : binomCoeff p j * a ^ j ≤ ((1 + ε) / ε) ^ p := by
    rw [← hrhs, ← hsum.tsum_eq,
      show binomCoeff p j * a ^ j = PowerSeries.coeff j (thetaSeries p 1) * a ^ j by simp]
    exact hsum.summable.le_tsum j fun k _ ↦ by
      simp only [coeff_thetaSeries, Real.rpow_one]
      exact mul_nonneg (binomCoeff_nonneg hp k) (pow_nonneg ha0.le k)
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (1 + ε) ^ j)
  rwa [show (1 + ε) ^ j * (binomCoeff p j * a ^ j) = binomCoeff p j by
    dsimp [a]; rw [inv_pow, ← mul_assoc, mul_comm ((1 + ε) ^ j), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero j (by positivity)), mul_one]] at hmul

/-- Uniform supremum estimate on `uniformPolydisc N ρ'` in terms of `modifiedNagumoNorm` for
`0 < ρ' < r < minRadius ρ` and `∀ d, 0 < s d`. -/
theorem exists_sup_norm_le_modifiedNagumoNorm {N : ℕ} [NeZero N] {ρ s : Fin N → ℝ} {ρ' r : ℝ}
    (hρ' : 0 < ρ') (hρ'r : ρ' < r) (hrρ : r < minRadius ρ) (hs : ∀ d, 0 < s d) :
    ∃ A > 0, ∀ (f : HolomorphicPolydisc ρ) (α : Fin N → ℝ), IsNagumoAlpha α →
      ∀ x ∈ uniformPolydisc N ρ',
        ‖HolomorphicOn.extend f x‖ ≤ A ^ coordSum α * modifiedNagumoNorm α r s f := by
  have hr₀ : 0 < r := hρ'.trans hρ'r
  set sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty s
  have hsMax_pos : 0 < sMax := (hs 0).trans_le (Finset.le_sup' s (Finset.mem_univ 0))
  have hs_le : ∀ d, s d ≤ sMax := fun d ↦ Finset.le_sup' s (Finset.mem_univ d)
  set u : ℝ := (r / ρ') ^ (1 / (2 * sMax))
  have hu_gt : 1 < u := Real.one_lt_rpow ((one_lt_div hρ').mpr hρ'r) (by positivity)
  set ε : ℝ := u - 1
  have hε : 0 < ε := sub_pos.mpr hu_gt
  have h1ε : 1 + ε = u := by dsimp [ε]; ring
  set q : ℝ := (ρ' / r) * u ^ sMax
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    have hu_sMax : u ^ sMax = (r / ρ') ^ (1 / 2 : ℝ) := by
      dsimp [u]; rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp [hsMax_pos.ne']
    have hrew : q = (ρ' / r) ^ (1 / 2 : ℝ) := by
      dsimp [q]; rw [hu_sMax]
      have hsq : ρ' / r = (ρ' / r) ^ (1 / 2 : ℝ) * (ρ' / r) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hinv : (ρ' / r) ^ (1 / 2 : ℝ) * (r / ρ') ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          div_mul_div_cancel₀ hr₀.ne', div_self hρ'.ne', Real.one_rpow]
      calc (ρ' / r) * (r / ρ') ^ (1 / 2 : ℝ)
          = (ρ' / r) ^ (1 / 2 : ℝ) * ((ρ' / r) ^ (1 / 2 : ℝ) * (r / ρ') ^ (1 / 2 : ℝ)) := by
              rw [← mul_assoc, ← hsq]
        _ = (ρ' / r) ^ (1 / 2 : ℝ) := by rw [hinv, mul_one]
    rw [hrew]
    exact Real.rpow_lt_one (by positivity) ((div_lt_one hr₀).mpr hρ'r) (by norm_num)
  have hbase_gt : 1 < (1 + ε) / ε := (one_lt_div hε).mpr (by linarith)
  have h1q_gt : 1 < (1 - q)⁻¹ := (one_lt_inv₀ (sub_pos.mpr hq1)).mpr (by linarith)
  set A : ℝ := r⁻¹ * ((1 + ε) / ε) ^ sMax * (1 - q)⁻¹
  refine ⟨A, mul_pos (mul_pos (inv_pos.mpr hr₀) (Real.rpow_pos_of_pos (by positivity) _))
    (inv_pos.mpr (sub_pos.mpr hq1)), fun f α hα x hx ↦ ?_⟩
  have hx_mem : x ∈ polydisc ρ := uniformPolydisc_le_polydisc ((hρ'r.trans hrρ).le) hx
  have hsnorm := summable_norm_taylorCoeff f hx_mem
  have hsum_lhs : Summable (fun β : Fin N → ℕ ↦ ‖taylorCoeff f β‖ * ∏ d, ‖x d‖ ^ β d) :=
    hsnorm.congr fun β ↦ by rw [norm_mul, norm_prod, mul_comm]; simp
  have hnorm_ext : ‖HolomorphicOn.extend f x‖ ≤
      ∑' β : Fin N → ℕ, ‖taylorCoeff f β‖ * ∏ d, ‖x d‖ ^ β d := by
    rw [← (hasSum_taylorCoeff f hx_mem).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsnorm).trans_eq
      (tsum_congr fun β ↦ by rw [norm_mul, norm_prod, mul_comm]; simp)
  rcases hα with rfl | hα1
  · rw [coordSum_zero, Real.rpow_zero, one_mul, modifiedNagumoNorm_zero_alpha]
    refine hnorm_ext.trans (hsum_lhs.tsum_le_tsum (fun β ↦ ?_)
      (summable_norm_taylorCoeff_mul_pow hr₀.le hrρ f))
    rw [← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_left (prod_le_prod_univ (fun _ ↦ by positivity) fun d ↦
      pow_le_pow_left₀ (norm_nonneg _) ((mem_uniformPolydisc_iff.mp hx d).le.trans hρ'r.le) _)
      (norm_nonneg _)
  · have hgeom : HasSum (fun β : Fin N → ℕ ↦ ∏ d : Fin N, q ^ β d) (∏ _d : Fin N, (1 - q)⁻¹) :=
      TauCeti.hasSum_prod_geometric_of_norm_lt_one fun _ ↦ by
        rw [Real.norm_of_nonneg hq0.le]; exact hq1
    have hf_nn := modifiedNagumoNorm_nonneg (Or.inr hα1) hr₀ hrρ hs f
    have hterm_le : ∀ β : Fin N → ℕ, ‖taylorCoeff f β‖ * ∏ d, ‖x d‖ ^ β d ≤
        (modifiedNagumoNorm α r s f * r ^ (-coordSum α) *
          (((1 + ε) / ε) ^ sMax) ^ coordSum α) * ∏ d : Fin N, q ^ β d := fun β ↦ by
      have hb := norm_taylorCoeff_le_modifiedNagumoNorm hr₀ hrρ hα1 hs f β
      change ‖taylorCoeff f β‖ ≤ modifiedNagumoNorm α r s f * nagumoWeight α r s β at hb
      rw [nagumoWeight_eq_mul α hr₀ s β] at hb
      have hprod_x : ∏ d, ‖x d‖ ^ β d ≤ ∏ d, ρ' ^ β d :=
        prod_le_prod_univ (fun _ ↦ by positivity) fun d ↦
          pow_le_pow_left₀ (norm_nonneg _) (mem_uniformPolydisc_iff.mp hx d).le _
      have hcoord : (∏ d, (binomCoeff (α d) (β d)) ^ (s d)) * (∏ d, r⁻¹ ^ β d) * (∏ d, ρ' ^ β d) ≤
          (((1 + ε) / ε) ^ sMax) ^ coordSum α * ∏ d, q ^ β d := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, coordSum_def,
          ← prod_rpow_eq_rpow_sum Finset.univ (Real.rpow_pos_of_pos (by positivity) sMax) α,
          ← Finset.prod_mul_distrib]
        refine prod_le_prod_univ (fun d ↦ mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (binomCoeff_nonneg (by linarith [hα1 d]) _) _) (by positivity))
          (by positivity)) fun d ↦ ?_
        have hα0 : 0 ≤ α d := by linarith [hα1 d]
        have hb_eps0 := Real.rpow_le_rpow (binomCoeff_nonneg hα0 (β d))
          (binomCoeff_le_one_add_pow_mul_rpow hα0 hε (β d)) (hs d).le
        have hb_eps : binomCoeff (α d) (β d) ^ s d ≤
            u ^ ((β d : ℝ) * s d) * ((1 + ε) / ε) ^ (α d * s d) := by
          refine hb_eps0.trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
          congr 1
          rw [h1ε, ← Real.rpow_natCast u (β d), ← Real.rpow_mul (by positivity)]
        have hu_le : u ^ ((β d : ℝ) * s d) ≤ (u ^ sMax) ^ β d := by
          rw [← Real.rpow_natCast (u ^ sMax) (β d),
            ← Real.rpow_mul (zero_le_one.trans hu_gt.le) sMax (β d : ℝ), mul_comm sMax]
          exact Real.rpow_le_rpow_of_exponent_le hu_gt.le
            (mul_le_mul_of_nonneg_left (hs_le d) (Nat.cast_nonneg (β d)))
        have hc_le : ((1 + ε) / ε) ^ (α d * s d) ≤ (((1 + ε) / ε) ^ sMax) ^ α d := by
          rw [← Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hbase_gt.le
            (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hs_le d) hα0)
        calc (binomCoeff (α d) (β d)) ^ (s d) * r⁻¹ ^ β d * ρ' ^ β d
            ≤ ((u ^ sMax) ^ β d * (((1 + ε) / ε) ^ sMax) ^ α d) * r⁻¹ ^ β d * ρ' ^ β d :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (hb_eps.trans (mul_le_mul hu_le hc_le (by positivity) (by positivity)))
                (by positivity)) (by positivity)
          _ = (((1 + ε) / ε) ^ sMax) ^ α d * q ^ β d := by
              dsimp [q]; rw [mul_pow, div_eq_mul_inv ρ' r, mul_pow]; ring
      calc ‖taylorCoeff f β‖ * ∏ d, ‖x d‖ ^ β d
          ≤ modifiedNagumoNorm α r s f * r ^ (-coordSum α) *
              ((∏ d, (binomCoeff (α d) (β d)) ^ (s d)) * (∏ d, r⁻¹ ^ β d) * ∏ d, ρ' ^ β d) := by
            have hm := mul_le_mul hb hprod_x (by positivity) (mul_nonneg hf_nn
              (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hr₀ _).le
                (Finset.prod_nonneg fun d _ ↦ Real.rpow_nonneg
                  (binomCoeff_nonneg (by linarith [hα1 d]) _) _))
                (Finset.prod_nonneg fun _ _ ↦ by positivity)))
            exact hm.trans_eq (by ring)
        _ ≤ (modifiedNagumoNorm α r s f * r ^ (-coordSum α) *
              (((1 + ε) / ε) ^ sMax) ^ coordSum α) * ∏ d, q ^ β d := by
            rw [mul_assoc (modifiedNagumoNorm α r s f * r ^ (-coordSum α))]
            exact mul_le_mul_of_nonneg_left hcoord
              (mul_nonneg hf_nn (Real.rpow_pos_of_pos hr₀ (-coordSum α)).le)
    have h1q_pow : ∏ _d : Fin N, (1 - q)⁻¹ ≤ ((1 - q)⁻¹) ^ coordSum α := by
      rw [coordSum_def,
        ← prod_rpow_eq_rpow_sum Finset.univ (inv_pos.mpr (sub_pos.mpr hq1)) α]
      exact prod_le_prod_univ (fun _ ↦ by positivity) fun d ↦ by
        simpa using Real.rpow_le_rpow_of_exponent_le h1q_gt.le (hα1 d)
    have hA_pow : r ^ (-coordSum α) * (((1 + ε) / ε) ^ sMax) ^ coordSum α *
        ((1 - q)⁻¹) ^ coordSum α = A ^ coordSum α := by
      dsimp [A]
      rw [show r ^ (-coordSum α) = (r⁻¹) ^ coordSum α by
            rw [Real.inv_rpow hr₀.le, Real.rpow_neg hr₀.le],
        Real.mul_rpow (mul_nonneg (by positivity) (by positivity)) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    calc ‖HolomorphicOn.extend f x‖
        ≤ (modifiedNagumoNorm α r s f * r ^ (-coordSum α) *
            (((1 + ε) / ε) ^ sMax) ^ coordSum α) * ∏ _d : Fin N, (1 - q)⁻¹ := by
          refine hnorm_ext.trans ((hsum_lhs.tsum_le_tsum hterm_le
            (hgeom.summable.mul_left _)).trans_eq ?_)
          rw [tsum_mul_left, hgeom.tsum_eq]
      _ ≤ (modifiedNagumoNorm α r s f * r ^ (-coordSum α) *
            (((1 + ε) / ε) ^ sMax) ^ coordSum α) * ((1 - q)⁻¹) ^ coordSum α :=
          mul_le_mul_of_nonneg_left h1q_pow (mul_nonneg (mul_nonneg hf_nn
            (Real.rpow_pos_of_pos hr₀ _).le) (by positivity))
      _ = A ^ coordSum α * modifiedNagumoNorm α r s f := by rw [← hA_pow]; ring

end Papers.arxiv_2309_01702
