module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, G. Murugusundaramoorthy,
   D. J. Prabhakaran, "Univalent Functions with Non-Negative Coefficients involving Clausen's
   Hypergeometric Function", arXiv:2301.12927, https://arxiv.org/abs/2301.12927. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Function Classes and Clausen Convolution Operator for `arxiv-2301.12927`

Defines the analytic function subclasses on the unit disc `Metric.ball (0 : ℂ) 1` and the
Clausen hypergeometric convolution operator from `main.tex`
(`arXiv:2301.12927`):

- Non-negative Taylor coefficient normalized analytic class `IsNonnegCoeffAnalytic` ($\mathcal{V}$)
- Upper-starlike and upper-convex classes `IsUpperStarlikeOfOrder` ($\mathcal{M}(\alpha)$) and
  `IsUpperConvexOfOrder` ($\mathcal{N}(\alpha)$), with their Alexander equivalence
- $\lambda$-deformed classes `IsLambdaUpperStarlike` ($\mathcal{M}(\lambda, \alpha)$),
  `IsLambdaUpperConvex` ($\mathcal{N}(\lambda, \alpha)$),
  `IsLambdaUpperStarlikeNonneg` ($\mathcal{M}^*(\lambda, \alpha)$), and
  `IsLambdaUpperConvexNonneg` ($\mathcal{N}^*(\lambda, \alpha)$), plus a non-univalence
  counterexample documenting the prose claim $\mathcal{M}(\lambda,\alpha) \subseteq \mathcal{S}$
- Dixit–Pal class `IsDixitPalClass` ($\mathcal{R}^\tau(A, B)$) and Padmanabhan specialization
- Clausen's ${}_3F_2$ function `clausenThreeTwo`, shifted series `shiftedClausen`, and convolution
  operator `clausenConvOp` ($\mathcal{I}_{b+1,c+1}^{a,b,c}$) with explicit Taylor coefficients

## Source correspondence

- `main.tex` (`\label{chp2inteq0}`, lines 68–80):
  `IsNonnegCoeffAnalytic` ($\mathcal{V}$).
- `main.tex` (lines 85–94):
  `IsUpperStarlikeOfOrder` ($\mathcal{M}(\alpha)$), `IsUpperConvexOfOrder` ($\mathcal{N}(\alpha)$),
  `isUpperConvexOfOrder_iff_isUpperStarlikeOfOrder`.
- `main.tex` (lines 99–113):
  `lambdaOp`, `IsLambdaUpperStarlike`, `IsLambdaUpperConvex`, `IsLambdaUpperStarlikeNonneg`,
  `IsLambdaUpperConvexNonneg`, `isLambdaUpperConvex_iff_isLambdaUpperStarlike`,
  `not_isSchlicht_fourFifths_sq`, `isLambdaUpperStarlikeNonneg_fourFifths_sq`.
- `main.tex` (`\label{dp01}`, lines 116–123):
  `IsDixitPalClass`, `isDixitPalClass_iff_norm_div_lt`, `isDixitPalClass_one_beta_neg_beta_iff`.
- `main.tex` (`\label{chp2inteq5}`, lines 126–139):
  `clausenThreeTwo`, `shiftedClausen`, `clausenConvOp`, `taylorCoeffZero_shiftedClausen_succ`,
  `taylorCoeffZero_clausenConvOp_succ`.

## Formalization notes

See `Papers/arxiv_2301_12927/README.md` (`## Formalization Notes`): `main.tex` lines 99–110 refer
to $\mathcal{M}(\lambda, \alpha)$ and $\mathcal{N}(\lambda, \alpha)$ as subclasses of
$\mathcal{S}$, whereas the defining inequality on $\mathcal{A}$ admits non-univalent members such
as $z + \frac{4}{5} z^2 \in \mathcal{M}^*(1/4, 4/3) \setminus \mathcal{S}$
(`not_isSchlicht_fourFifths_sq`). Formalized faithfully on `Complex.IsNormalizedAnalytic`
($\mathcal{A}$).
-/

public section
noncomputable section

open Complex Filter Metric Set Topology
open scoped Nat

namespace Papers.arxiv_2301_12927

/-! ### 1. Non-Negative Coefficient Class $\mathcal{V}$ -/

/-- The subclass $\mathcal{V} \subset \mathcal{A}$ of normalized analytic functions on
`Metric.ball (0 : ℂ) 1` whose Taylor coefficients `Complex.taylorCoeffZero f n` for `2 ≤ n`
are real and non-negative. -/
def IsNonnegCoeffAnalytic (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ n : ℕ, 2 ≤ n → (taylorCoeffZero f n).im = 0 ∧ 0 ≤ (taylorCoeffZero f n).re

/-- Definitional expansion of `IsNonnegCoeffAnalytic`. -/
theorem isNonnegCoeffAnalytic_def {f : ℂ → ℂ} :
    IsNonnegCoeffAnalytic f ↔ IsNormalizedAnalytic f ∧
      ∀ n : ℕ, 2 ≤ n → (taylorCoeffZero f n).im = 0 ∧ 0 ≤ (taylorCoeffZero f n).re := Iff.rfl

@[simp, grind =] theorem isNonnegCoeffAnalytic_iff {f : ℂ → ℂ} :
    IsNonnegCoeffAnalytic f ↔ IsNormalizedAnalytic f ∧
      ∀ n : ℕ, 2 ≤ n → (taylorCoeffZero f n).im = 0 ∧ 0 ≤ (taylorCoeffZero f n).re := Iff.rfl

/-- Every `f` in `IsNonnegCoeffAnalytic` is in `Complex.IsNormalizedAnalytic`. -/
theorem IsNonnegCoeffAnalytic.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNonnegCoeffAnalytic f) :
    IsNormalizedAnalytic f := hf.1

/-- Non-negative real-cast representation of Taylor coefficients for `IsNonnegCoeffAnalytic`. -/
theorem IsNonnegCoeffAnalytic.taylorCoeffZero_eq_ofReal {f : ℂ → ℂ}
    (hf : IsNonnegCoeffAnalytic f) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero f n = ((taylorCoeffZero f n).re : ℂ) :=
  Complex.ext rfl (hf.2 n hn).1

/-- Non-negativity of the real part of Taylor coefficients for `IsNonnegCoeffAnalytic`. -/
theorem IsNonnegCoeffAnalytic.re_taylorCoeffZero_nonneg {f : ℂ → ℂ}
    (hf : IsNonnegCoeffAnalytic f) {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (taylorCoeffZero f n).re := (hf.2 n hn).2

/-- Congruence of `IsNonnegCoeffAnalytic` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNonnegCoeffAnalytic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsNonnegCoeffAnalytic f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsNonnegCoeffAnalytic f₂ := by
  refine ⟨hf.1.congr heq, fun n hn ↦ ?_⟩
  have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have htc : taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq]
  rw [← htc]; exact hf.2 n hn

/-- Closure of `IsNonnegCoeffAnalytic` under `Complex.hadamardProd`. -/
theorem IsNonnegCoeffAnalytic.hadamardProd {f g : ℂ → ℂ}
    (hf : IsNonnegCoeffAnalytic f) (hg : IsNonnegCoeffAnalytic g) :
    IsNonnegCoeffAnalytic (Complex.hadamardProd f g) := by
  refine ⟨isNormalizedHolomorphicOn_ball_iff.mp
    ((isNormalizedHolomorphicOn_ball_iff.mpr hf.1).hadamardProd
      (isNormalizedHolomorphicOn_ball_iff.mpr hg.1)), fun n hn ↦ ?_⟩
  rw [taylorCoeffZero_hadamardProd hf.1.differentiableOn hg.1.differentiableOn,
    hf.taylorCoeffZero_eq_ofReal hn, hg.taylorCoeffZero_eq_ofReal hn, ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, mul_nonneg (hf.re_taylorCoeffZero_nonneg hn)
    (hg.re_taylorCoeffZero_nonneg hn)⟩

/-- Positive witness: `id` lies in `IsNonnegCoeffAnalytic`. -/
theorem isNonnegCoeffAnalytic_id : IsNonnegCoeffAnalytic id := by
  refine ⟨isNormalizedAnalytic_id, fun n hn ↦ ?_⟩
  have h0 : iteratedDeriv n (id : ℂ → ℂ) 0 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (id : ℂ → ℂ) = Function.const ℂ (1 : ℂ) := funext fun z ↦ deriv_id z
    rw [hd]; simp
  simp [taylorCoeffZero_def, h0]

/-- Positive witness: `fun z ↦ z * deriv f z` lies in `IsNonnegCoeffAnalytic` when `f` does. -/
theorem IsNonnegCoeffAnalytic.mul_deriv {f : ℂ → ℂ} (hf : IsNonnegCoeffAnalytic f) :
    IsNonnegCoeffAnalytic (fun z ↦ z * deriv f z) := by
  have hdf : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.1.differentiableOn.deriv isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun z ↦ z * deriv f z) (Metric.ball 0 1) :=
    differentiableOn_id.mul hdf
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((n : ℂ) * taylorCoeffZero f n) * z ^ n) (z * deriv f z) := by
    intro z hz
    have hs := hasSum_taylorCoeffZero_mul_pow hdf hz
    have h0 : (0 : ℂ) * taylorCoeffZero f 0 * z ^ 0 = 0 := by simp
    have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) * z ^ n)
        (deriv f z) := hs.congr_fun fun n ↦ by
      rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1, hnf]
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul,
      sub_zero]
    exact (hshift.mul_left z).congr_fun fun n ↦ by rw [pow_succ]; push_cast; ring
  have hcoeff : ∀ n : ℕ, taylorCoeffZero (fun z ↦ z * deriv f z) n =
      (n : ℂ) * taylorCoeffZero f n := fun n ↦ taylorCoeffZero_eq_of_hasSum_on_ball hsum n
  have hnorm : IsNormalizedAnalytic (fun z ↦ z * deriv f z) := by
    rw [isNormalizedAnalytic_iff]
    refine ⟨hdiff, by simp, ?_⟩
    simpa [taylorCoeffZero_one, hf.1.deriv_zero] using hcoeff 1
  refine ⟨hnorm, fun n hn ↦ ?_⟩
  rw [hcoeff n, hf.taylorCoeffZero_eq_ofReal hn, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_im _, mul_nonneg (Nat.cast_nonneg n) (hf.re_taylorCoeffZero_nonneg hn)⟩

/-- Negative witness: `z ↦ z - z ^ 2` does not belong to `IsNonnegCoeffAnalytic`. -/
theorem not_isNonnegCoeffAnalytic_sub_sq :
    ¬ IsNonnegCoeffAnalytic (fun z : ℂ ↦ z - z ^ 2) := by
  intro h
  have h2 := (h.2 2 le_rfl).2
  have hderiv : iteratedDeriv 2 (fun z : ℂ ↦ z - z ^ 2) 0 = -2 := by
    have hd1 : deriv (fun z : ℂ ↦ z - z ^ 2) = fun z ↦ 1 - 2 * z := funext fun z ↦ by
      have hp : HasDerivAt (fun w : ℂ ↦ w - w ^ 2) (1 - 2 * z) z := by
        simpa using (hasDerivAt_id' z).fun_sub (hasDerivAt_pow 2 z)
      exact hp.deriv
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1]
    have hp2 : HasDerivAt (fun w : ℂ ↦ 1 - 2 * w) (-2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_sub 1
    exact hp2.deriv
  rw [taylorCoeffZero_def, hderiv] at h2
  norm_num at h2

/-! ### 2. Classes $\mathcal{M}(\alpha)$ and $\mathcal{N}(\alpha)$ -/

/-- The class $\mathcal{M}(\alpha)$ of normalized analytic functions on `Metric.ball (0 : ℂ) 1`
satisfying $\mathrm{Re}(z f'(z) / f(z)) < \alpha$ on `Metric.ball (0 : ℂ) 1`. -/
def IsUpperStarlikeOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < α

/-- Definitional expansion of `IsUpperStarlikeOfOrder`. -/
theorem isUpperStarlikeOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeOfOrder α f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < α := Iff.rfl

@[simp, grind =] theorem isUpperStarlikeOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeOfOrder α f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < α := Iff.rfl

/-- Every `f ∈ IsUpperStarlikeOfOrder α` forces `1 < α`. -/
theorem IsUpperStarlikeOfOrder.one_lt {α : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeOfOrder α f) : 1 < α := by
  simpa [logDerivNormalized_zero] using hf.2.2 0 (mem_ball_self one_pos)

/-- Pole-exclusion characterization of `IsUpperStarlikeOfOrder`: checking the upper bound on
`Metric.ball (0 : ℂ) 1 \ {0}` where `f z ≠ 0` suffices when `1 < α`. -/
theorem isUpperStarlikeOfOrder_iff_re_mul_deriv_div_lt {α : ℝ} (hα : 1 < α) {f : ℂ → ℂ} :
    IsUpperStarlikeOfOrder α f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 → (z * deriv f z / f z).re < α := by
  refine ⟨fun hf ↦ ⟨hf.1, fun z hz hz0 hfz ↦ ?_⟩, fun ⟨hf, hlt⟩ ↦ ?_⟩
  · have hd := (hf.1.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
    rw [← logDerivNormalized_eq_mul_deriv_div hd hf.1.map_zero hz0 hfz]
    exact hf.2.2 z hz
  · exact ⟨hf, hf.dslope_ne_zero_of_re_mul_deriv_div_lt hlt,
      hf.re_logDerivNormalized_lt_of_re_mul_deriv_div_lt hα hlt⟩

/-- The class $\mathcal{N}(\alpha)$ of normalized analytic functions on `Metric.ball (0 : ℂ) 1`
satisfying `deriv f z ≠ 0` and $\mathrm{Re}(1 + z f''(z) / f'(z)) < \alpha$ on
`Metric.ball (0 : ℂ) 1`. -/
def IsUpperConvexOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < α

/-- Definitional expansion of `IsUpperConvexOfOrder`. -/
theorem isUpperConvexOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexOfOrder α f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < α := Iff.rfl

@[simp, grind =] theorem isUpperConvexOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexOfOrder α f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < α := Iff.rfl

private lemma isNormalizedAnalytic_mul_deriv {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (fun z ↦ z * deriv f z) := by
  have hd : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  refine (isNormalizedAnalytic_iff).mpr ⟨differentiableOn_id.mul hd, by simp, ?_⟩
  have h1 : HasDerivAt (fun z ↦ z * deriv f z)
      (1 * deriv f 0 + 0 * deriv (deriv f) 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).fun_mul
      ((hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt)
  simpa [hf.deriv_zero] using h1.deriv

private lemma dslope_mul_deriv_eqOn {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn (dslope (fun z ↦ z * deriv f z) 0) (deriv f) (Metric.ball 0 1) := fun z _ ↦ by
  by_cases hz : z = 0
  · subst hz; rw [dslope_same, (isNormalizedAnalytic_mul_deriv hf).deriv_zero, hf.deriv_zero]
  · rw [dslope_of_ne _ hz, slope_def_field]; simp [mul_div_cancel_left₀ _ hz]

/-- Alexander characterization: `f ∈ IsUpperConvexOfOrder α` if and only if
`f ∈ IsNormalizedAnalytic` and `z ↦ z * deriv f z ∈ IsUpperStarlikeOfOrder α`. -/
theorem isUpperConvexOfOrder_iff_isUpperStarlikeOfOrder {α : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexOfOrder α f ↔
      IsNormalizedAnalytic f ∧ IsUpperStarlikeOfOrder α (fun z ↦ z * deriv f z) := by
  refine ⟨fun ⟨hf, hne, hlt⟩ ↦ ?_, fun ⟨hf, hst⟩ ↦ ?_⟩
  · have hg := isNormalizedAnalytic_mul_deriv hf
    have hd_eq := dslope_mul_deriv_eqOn hf
    refine ⟨hf, hg, fun z hz ↦ (hd_eq hz).symm ▸ hne z hz, fun z hz ↦ ?_⟩
    rw [hg.logDerivNormalized_eq_deriv_div_dslope hz ((hd_eq hz).symm ▸ hne z hz), hd_eq hz]
    have hd : DifferentiableAt ℂ (deriv f) z :=
      (hf.differentiableOn.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdg : deriv (fun w ↦ w * deriv f w) z = deriv f z + z * deriv (deriv f) z := by
      simpa using ((hasDerivAt_id' z).fun_mul hd.hasDerivAt).deriv
    rw [hdg, add_div, div_self (hne z hz)]; exact hlt z hz
  · have hd_eq := dslope_mul_deriv_eqOn hf
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦
      (hd_eq hz) ▸ hst.2.1 z hz
    refine ⟨hf, hne, fun z hz ↦ ?_⟩
    have hre := hst.2.2 z hz
    rw [hst.1.logDerivNormalized_eq_deriv_div_dslope hz (hst.2.1 z hz), hd_eq hz] at hre
    have hd : DifferentiableAt ℂ (deriv f) z :=
      (hf.differentiableOn.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdg : deriv (fun w ↦ w * deriv f w) z = deriv f z + z * deriv (deriv f) z := by
      simpa using ((hasDerivAt_id' z).fun_mul hd.hasDerivAt).deriv
    rwa [hdg, add_div, div_self (hne z hz)] at hre

/-! ### 3. $\lambda$-Deformed Classes -/

/-- The auxiliary linear differential operator $(1 - \lambda) f(z) + \lambda z f'(z)$. -/
def lambdaOp (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z)

/-- Definitional expansion of `lambdaOp`. -/
theorem lambdaOp_def (lam : ℝ) (f : ℂ → ℂ) :
    lambdaOp lam f = fun z ↦ (1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z) := by
  ext z; rw [lambdaOp]

@[simp, grind =] theorem lambdaOp_apply (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    lambdaOp lam f z = (1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z) := by
  rw [lambdaOp]

@[simp] theorem lambdaOp_zero (f : ℂ → ℂ) : lambdaOp 0 f = f := by
  ext z; simp [lambdaOp_apply]

/-- Preservation of `Complex.IsNormalizedAnalytic` by `lambdaOp lam`. -/
theorem isNormalizedAnalytic_lambdaOp {lam : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (lambdaOp lam f) := by
  have hmul := isNormalizedAnalytic_mul_deriv hf
  rw [isNormalizedAnalytic_iff, lambdaOp_def]
  refine ⟨((differentiableOn_const _).mul hf.differentiableOn).add
    ((differentiableOn_const _).mul hmul.differentiableOn), ?_, ?_⟩
  · simp [hf.map_zero]
  · have h1 := (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt.const_mul (1 - (lam : ℂ))
    have h2 := (hmul.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt.const_mul (lam : ℂ)
    have h0 : HasDerivAt (fun z ↦ (1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z))
        ((1 - (lam : ℂ)) * deriv f 0 + (lam : ℂ) * deriv (fun w ↦ w * deriv f w) 0) 0 :=
      h1.fun_add h2
    rw [h0.deriv, hf.deriv_zero, hmul.deriv_zero]; ring

/-- Value of `dslope (lambdaOp lam f) 0` on `ℂ`. -/
theorem dslope_lambdaOp_eq {lam : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (z : ℂ) :
    dslope (lambdaOp lam f) 0 z =
      (1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z := by
  have hlam := isNormalizedAnalytic_lambdaOp (lam := lam) hf
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, hlam.deriv_zero, dslope_same, hf.deriv_zero]; ring
  · rw [dslope_of_ne _ hz0, slope_def_field, hlam.map_zero, sub_zero,
      sub_zero, lambdaOp_apply, dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero,
      sub_zero]
    field_simp [hz0]

/-- The class $\mathcal{M}(\lambda, \alpha)$ of normalized analytic functions on
`Metric.ball (0 : ℂ) 1` satisfying $\mathrm{Re}(z f'(z) / ((1 - \lambda) f(z) +
\lambda z f'(z))) < \alpha$ (written uniformly at the origin via `dslope`). -/
def IsLambdaUpperStarlike (lam α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (lambdaOp lam f) 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (deriv f z / dslope (lambdaOp lam f) 0 z).re < α

/-- Definitional expansion of `IsLambdaUpperStarlike`. -/
theorem isLambdaUpperStarlike_def {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlike lam α f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (lambdaOp lam f) 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (deriv f z / dslope (lambdaOp lam f) 0 z).re < α := Iff.rfl

@[simp, grind =] theorem isLambdaUpperStarlike_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlike lam α f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (lambdaOp lam f) 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (deriv f z / dslope (lambdaOp lam f) 0 z).re < α := Iff.rfl

/-- At `lam = 0`, `IsLambdaUpperStarlike 0 α` coincides with `IsUpperStarlikeOfOrder α`. -/
theorem isLambdaUpperStarlike_zero_iff {α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlike 0 α f ↔ IsUpperStarlikeOfOrder α f := by
  simp only [isLambdaUpperStarlike_iff, isUpperStarlikeOfOrder_iff, lambdaOp_zero]
  refine ⟨fun ⟨hf, hne, hlt⟩ ↦ ⟨hf, hne, fun z hz ↦ ?_⟩,
    fun ⟨hf, hne, hlt⟩ ↦ ⟨hf, hne, fun z hz ↦ ?_⟩⟩
  · simpa [hf.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz)] using hlt z hz
  · simpa [← hf.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz)] using hlt z hz

/-- Pointwise equivalence off `0` with
`(z * deriv f z) / ((1 - lam) * f z + lam * z * deriv f z)`. -/
theorem isLambdaUpperStarlike_iff_nonzero_div {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlike lam α f ↔ IsNormalizedAnalytic f ∧ 1 < α ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        (1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z) ≠ 0 ∧
        (z * deriv f z / ((1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z))).re < α) := by
  refine ⟨fun ⟨hf, hne, hlt⟩ ↦ ⟨hf, ?_, fun z hz hz0 ↦ ?_⟩, fun ⟨hf, hα, hnz⟩ ↦ ?_⟩
  · have hlam := isNormalizedAnalytic_lambdaOp (lam := lam) hf
    have h0 := hlt 0 (mem_ball_self one_pos)
    rwa [hf.deriv_zero, dslope_same, hlam.deriv_zero, div_one, one_re] at h0
  · have hlam := isNormalizedAnalytic_lambdaOp (lam := lam) hf
    have hdz := hne z hz
    rw [dslope_of_ne _ hz0, slope_def_field, hlam.map_zero, sub_zero,
      sub_zero, lambdaOp_apply] at hdz
    have hq := hlt z hz
    rw [dslope_of_ne _ hz0, slope_def_field, hlam.map_zero, sub_zero,
      sub_zero, lambdaOp_apply] at hq
    refine ⟨div_ne_zero_iff.mp hdz |>.1, ?_⟩
    have heq : deriv f z / (((1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z)) / z) =
        z * deriv f z / ((1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z)) := by
      field_simp [hz0]
    rwa [← heq]
  · have hlam := isNormalizedAnalytic_lambdaOp (lam := lam) hf
    refine ⟨hf, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, hlam.deriv_zero]; exact one_ne_zero
      · rw [dslope_of_ne _ hz0, slope_def_field, hlam.map_zero, sub_zero,
          sub_zero, lambdaOp_apply]
        exact div_ne_zero (hnz z hz hz0).1 hz0
    · by_cases hz0 : z = 0
      · subst hz0; simpa [hf.deriv_zero, dslope_same, hlam.deriv_zero] using hα
      · rw [dslope_of_ne _ hz0, slope_def_field, hlam.map_zero, sub_zero,
          sub_zero, lambdaOp_apply]
        have heq : deriv f z / (((1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z)) / z) =
            z * deriv f z / ((1 - (lam : ℂ)) * f z + (lam : ℂ) * (z * deriv f z)) := by
          field_simp [hz0]
        rw [heq]; exact (hnz z hz hz0).2

/-- The class $\mathcal{N}(\lambda, \alpha)$ of normalized analytic functions on
`Metric.ball (0 : ℂ) 1` satisfying $\mathrm{Re}((f'(z) + z f''(z)) / (f'(z) +
\lambda z f''(z))) < \alpha$. -/
def IsLambdaUpperConvex (lam α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * (z * deriv (deriv f) z) ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((deriv f z + z * deriv (deriv f) z) /
        (deriv f z + (lam : ℂ) * (z * deriv (deriv f) z))).re < α

/-- Definitional expansion of `IsLambdaUpperConvex`. -/
theorem isLambdaUpperConvex_def {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvex lam α f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * (z * deriv (deriv f) z) ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((deriv f z + z * deriv (deriv f) z) /
          (deriv f z + (lam : ℂ) * (z * deriv (deriv f) z))).re < α := Iff.rfl

@[simp, grind =] theorem isLambdaUpperConvex_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvex lam α f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * (z * deriv (deriv f) z) ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((deriv f z + z * deriv (deriv f) z) /
          (deriv f z + (lam : ℂ) * (z * deriv (deriv f) z))).re < α := Iff.rfl

/-- At `lam = 0`, `IsLambdaUpperConvex 0 α` coincides with `IsUpperConvexOfOrder α`. -/
theorem isLambdaUpperConvex_zero_iff {α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvex 0 α f ↔ IsUpperConvexOfOrder α f := by
  simp only [isLambdaUpperConvex_iff, isUpperConvexOfOrder_iff, Complex.ofReal_zero, zero_mul,
    add_zero]
  refine ⟨fun ⟨hf, hne, hlt⟩ ↦ ⟨hf, hne, fun z hz ↦ ?_⟩,
    fun ⟨hf, hne, hlt⟩ ↦ ⟨hf, hne, fun z hz ↦ ?_⟩⟩
  · have h := hlt z hz; rwa [add_div, div_self (hne z hz)] at h
  · rw [add_div, div_self (hne z hz)]; exact hlt z hz

/-- Alexander characterization for $(\lambda, \alpha)$ classes: `f ∈ IsLambdaUpperConvex lam α`
if and only if `f ∈ IsNormalizedAnalytic` and `z ↦ z * deriv f z ∈ IsLambdaUpperStarlike lam α`.
-/
theorem isLambdaUpperConvex_iff_isLambdaUpperStarlike {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvex lam α f ↔
      IsNormalizedAnalytic f ∧ IsLambdaUpperStarlike lam α (fun z ↦ z * deriv f z) := by
  have hd_val : ∀ {g : ℂ → ℂ}, IsNormalizedAnalytic g → ∀ {z : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 →
      deriv (fun w ↦ w * deriv g w) z = deriv g z + z * deriv (deriv g) z := by
    intro g hg z hz
    have hd := (hg.differentiableOn.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
    simpa using ((hasDerivAt_id' z).fun_mul hd.hasDerivAt).deriv
  have hsl_val : ∀ {g : ℂ → ℂ}, IsNormalizedAnalytic g → ∀ {z : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 →
      dslope (lambdaOp lam (fun w ↦ w * deriv g w)) 0 z =
        deriv g z + (lam : ℂ) * (z * deriv (deriv g) z) := by
    intro g hg z hz
    have hmg := isNormalizedAnalytic_mul_deriv hg
    rw [dslope_lambdaOp_eq hmg z, dslope_mul_deriv_eqOn hg hz, hd_val hg hz]; ring
  refine ⟨fun ⟨hf, hne, hlt⟩ ↦ ⟨hf, isNormalizedAnalytic_mul_deriv hf, fun z hz ↦ ?_,
      fun z hz ↦ ?_⟩, fun ⟨hf, hst⟩ ↦ ⟨hf, fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · rw [hsl_val hf hz]; exact hne z hz
  · rw [hd_val hf hz, hsl_val hf hz]; exact hlt z hz
  · rw [← hsl_val hf hz]; exact hst.2.1 z hz
  · rw [← hd_val hf hz, ← hsl_val hf hz]; exact hst.2.2 z hz

/-- The subclass $\mathcal{M}^*(\lambda, \alpha) = \mathcal{M}(\lambda, \alpha) \cap \mathcal{V}$.
-/
def IsLambdaUpperStarlikeNonneg (lam α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsLambdaUpperStarlike lam α f ∧ IsNonnegCoeffAnalytic f

@[simp, grind =] theorem isLambdaUpperStarlikeNonneg_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlikeNonneg lam α f ↔
      IsLambdaUpperStarlike lam α f ∧ IsNonnegCoeffAnalytic f := Iff.rfl

/-- The subclass $\mathcal{N}^*(\lambda, \alpha) = \mathcal{N}(\lambda, \alpha) \cap \mathcal{V}$.
-/
def IsLambdaUpperConvexNonneg (lam α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsLambdaUpperConvex lam α f ∧ IsNonnegCoeffAnalytic f

@[simp, grind =] theorem isLambdaUpperConvexNonneg_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvexNonneg lam α f ↔
      IsLambdaUpperConvex lam α f ∧ IsNonnegCoeffAnalytic f := Iff.rfl

/-- Alexander equivalence on $\mathcal{V}$: `f ∈ IsLambdaUpperConvexNonneg lam α` iff
`f ∈ IsNonnegCoeffAnalytic` and `z ↦ z * deriv f z ∈ IsLambdaUpperStarlikeNonneg lam α`. -/
theorem isLambdaUpperConvexNonneg_iff_isLambdaUpperStarlikeNonneg {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvexNonneg lam α f ↔
      IsNonnegCoeffAnalytic f ∧ IsLambdaUpperStarlikeNonneg lam α (fun z ↦ z * deriv f z) := by
  simp only [isLambdaUpperConvexNonneg_iff, isLambdaUpperStarlikeNonneg_iff,
    isLambdaUpperConvex_iff_isLambdaUpperStarlike]
  exact ⟨fun ⟨⟨_, hst⟩, hv⟩ ↦ ⟨hv, hst, hv.mul_deriv⟩, fun ⟨hv, hst, _⟩ ↦ ⟨⟨hv.1, hst⟩, hv⟩⟩

/-- Non-univalence witness (proving $\mathcal{M}^*(1/4, 4/3) \not\subseteq \mathcal{S}$):
`f(z) = z + (4/5) z^2` is not univalent (`¬ Complex.IsSchlicht`) on `Metric.ball (0 : ℂ) 1`. -/
theorem not_isSchlicht_fourFifths_sq :
    ¬ IsSchlicht (fun z : ℂ ↦ z + (4 / 5 : ℂ) * z ^ 2) := by
  intro hs
  have h1 : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have h2 : (-3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have heq : (-1 / 2 : ℂ) + (4 / 5 : ℂ) * (-1 / 2 : ℂ) ^ 2 =
      (-3 / 4 : ℂ) + (4 / 5 : ℂ) * (-3 / 4 : ℂ) ^ 2 := by ring
  have hinj := hs.injOn h1 h2 heq
  norm_num at hinj

/-- Non-univalence witness: `f(z) = z + (4/5) z^2` belongs to
`IsLambdaUpperStarlikeNonneg (1/4) (4/3)`. -/
theorem isLambdaUpperStarlikeNonneg_fourFifths_sq :
    IsLambdaUpperStarlikeNonneg (1 / 4) (4 / 3) (fun z : ℂ ↦ z + (4 / 5 : ℂ) * z ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ z + (4 / 5 : ℂ) * z ^ 2
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
  have hdf : ∀ z : ℂ, deriv f z = 1 + (8 / 5 : ℂ) * z := fun z ↦ by
    have hd : HasDerivAt f (1 + (8 / 5 : ℂ) * z) z := by
      have hp : HasDerivAt (fun w : ℂ ↦ (4 / 5 : ℂ) * w ^ 2) ((8 / 5 : ℂ) * z) z :=
        ((hasDerivAt_pow 2 z).const_mul (4 / 5 : ℂ)).congr_deriv (by ring)
      exact (hasDerivAt_id' z).fun_add hp
    exact hd.deriv
  have hnorm : IsNormalizedAnalytic f :=
    (isNormalizedAnalytic_iff).mpr ⟨hdiff, by simp [f], by simp [hdf 0]⟩
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | 1 => 1 | 2 => 4 / 5 | _ => 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := fun z _ ↦ by
    have h3 : HasSum (fun n : ℕ ↦ a n * z ^ n)
        (∑ n ∈ Finset.range 3, a n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by rw [Finset.mem_range, not_lt] at hn; omega⟩
        simp [a]
    simpa [Finset.sum_range_succ, a, f] using h3
  have hv : IsNonnegCoeffAnalytic f := ⟨hnorm, fun n hn ↦ by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · norm_num [a]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp [a]⟩
  refine ⟨?_, hv⟩
  rw [isLambdaUpperStarlike_iff_nonzero_div]
  refine ⟨hnorm, by norm_num, fun z hz hz0 ↦ ?_⟩
  have hden_eq : (1 - ((1 / 4 : ℝ) : ℂ)) * f z + ((1 / 4 : ℝ) : ℂ) * (z * deriv f z) =
      z * (1 + z) := by
    simp only [f, hdf z]; push_cast; ring
  have h1z : 1 + z ≠ 0 := by
    intro h0
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [mem_ball_zero_iff, hz1, norm_neg, norm_one] at hz; linarith
  have hden_ne : (1 - ((1 / 4 : ℝ) : ℂ)) * f z + ((1 / 4 : ℝ) : ℂ) * (z * deriv f z) ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero hz0 h1z
  refine ⟨hden_ne, ?_⟩
  have hq : z * deriv f z /
      ((1 - ((1 / 4 : ℝ) : ℂ)) * f z + ((1 / 4 : ℝ) : ℂ) * (z * deriv f z)) =
      (8 / 5 : ℂ) - (3 / 5 : ℂ) * (1 + z)⁻¹ := by
    rw [hden_eq, hdf z]; field_simp [hz0, h1z]; ring
  have hre : (1 / 2 : ℝ) < ((1 + z)⁻¹).re := by
    refine (norm_sub_one_lt_one_iff_re_inv_gt_half.mp ?_).2
    simpa [add_sub_cancel_left] using mem_ball_zero_iff.mp hz
  rw [hq, sub_re]
  have hr1 : ((8 / 5 : ℂ)).re = 8 / 5 := by norm_num
  have hr2 : ((3 / 5 : ℂ) * (1 + z)⁻¹).re = (3 / 5) * ((1 + z)⁻¹).re := by
    rw [show (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) by norm_num, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero]
  rw [hr1, hr2]; linarith

/-! ### 4. Dixit–Pal Class $\mathcal{R}^\tau(A, B)$ -/

/-- The Dixit–Pal class $\mathcal{R}^\tau(A, B)$ of functions $f \in \mathcal{A}$ satisfying
$\|(f'(z) - 1) / ((A - B)\tau - B(f'(z) - 1))\| < 1$ on `Metric.ball (0 : ℂ) 1` with
nonvanishing denominator (equivalently `‖deriv f z - 1‖ < ‖(A - B) * τ - B * (deriv f z - 1)‖`).
-/
def IsDixitPalClass (τ : ℂ) (A B : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv f z - 1‖ < ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)‖

/-- Definitional expansion of `IsDixitPalClass`. -/
theorem isDixitPalClass_def {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ} :
    IsDixitPalClass τ A B f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv f z - 1‖ < ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)‖ := Iff.rfl

@[simp, grind =] theorem isDixitPalClass_iff {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ} :
    IsDixitPalClass τ A B f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv f z - 1‖ < ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)‖ := Iff.rfl

/-- Quotient formulation of `IsDixitPalClass` with explicit denominator nonvanishing. -/
theorem isDixitPalClass_iff_norm_div_lt {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ} :
    IsDixitPalClass τ A B f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1) ≠ 0 ∧
        ‖(deriv f z - 1) / (((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1))‖ < 1 := by
  refine ⟨fun ⟨hf, hlt⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩, fun ⟨hf, hdiv⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩⟩
  · have hpos : 0 < ‖((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1)‖ :=
      (norm_nonneg _).trans_lt (hlt z hz)
    have hne : ((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1) ≠ 0 := norm_pos_iff.mp hpos
    refine ⟨hne, ?_⟩
    rw [norm_div, div_lt_one hpos]; exact hlt z hz
  · have hne := (hdiv z hz).1
    have hnorm := (hdiv z hz).2
    rwa [norm_div, div_lt_one (norm_pos_iff.mpr hne)] at hnorm

/-- Specialization to Padmanabhan's class ($\tau = 1$, $A = \beta$, $B = -\beta$, $0 < \beta$):
`‖(f'(z) - 1) / (f'(z) + 1)‖ < β`. -/
theorem isDixitPalClass_one_beta_neg_beta_iff {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ} :
    IsDixitPalClass 1 β (-β) f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv f z + 1 ≠ 0 ∧ ‖(deriv f z - 1) / (deriv f z + 1)‖ < β := by
  rw [isDixitPalClass_iff_norm_div_lt]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  have hden : ((β - -β : ℝ) : ℂ) * (1 : ℂ) - ((-β : ℝ) : ℂ) * (deriv f z - 1) =
      (β : ℂ) * (deriv f z + 1) := by push_cast; ring
  rw [hden]
  have hβc : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  refine ⟨fun ⟨hne, hlt⟩ ↦ ?_, fun ⟨hne, hlt⟩ ↦ ?_⟩
  · have hne' : deriv f z + 1 ≠ 0 := right_ne_zero_of_mul hne
    have hpos : 0 < ‖deriv f z + 1‖ := norm_pos_iff.mpr hne'
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      div_lt_one (mul_pos hβ hpos), ← div_lt_iff₀ hpos, ← norm_div] at hlt
    exact ⟨hne', hlt⟩
  · have hpos : 0 < ‖deriv f z + 1‖ := norm_pos_iff.mpr hne
    refine ⟨mul_ne_zero hβc hne, ?_⟩
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le,
      div_lt_one (mul_pos hβ hpos), ← div_lt_iff₀ hpos, ← norm_div]
    exact hlt

/-! ### 5. Clausen's ${}_3F_2$ Series and Convolution Operator $\mathcal{I}_{b+1,c+1}^{a,b,c}$ -/

/-- Clausen's generalized hypergeometric function ${}_3F_2(a, b, c; d, e; z)$. -/
def clausenThreeTwo (a b c d e z : ℂ) : ℂ := Hypergeometric.generalized ![a, b, c] ![d, e] z

/-- Definitional expansion of `clausenThreeTwo`. -/
theorem clausenThreeTwo_def (a b c d e z : ℂ) :
    clausenThreeTwo a b c d e z = Hypergeometric.generalized ![a, b, c] ![d, e] z := by
  rw [clausenThreeTwo]

/-- The normalized shifted Clausen function $z \, {}_3F_2(a, b, c; b + 1, c + 1; z)$. -/
def shiftedClausen (a b c z : ℂ) : ℂ := z * clausenThreeTwo a b c (b + 1) (c + 1) z

/-- Definitional expansion of `shiftedClausen`. -/
theorem shiftedClausen_def (a b c : ℂ) :
    shiftedClausen a b c = fun z ↦ z * clausenThreeTwo a b c (b + 1) (c + 1) z := by
  ext z; rw [shiftedClausen]

@[simp, grind =] theorem shiftedClausen_apply (a b c z : ℂ) :
    shiftedClausen a b c z = z * clausenThreeTwo a b c (b + 1) (c + 1) z := by
  rw [shiftedClausen]

/-- The linear convolution operator $\mathcal{I}_{b+1, c+1}^{a, b, c}(f) =
(z \, {}_3F_2(a, b, c; b + 1, c + 1; z)) * f(z)$. -/
def clausenConvOp (a b c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  Complex.hadamardProd (shiftedClausen a b c) f

/-- Definitional expansion of `clausenConvOp`. -/
theorem clausenConvOp_def (a b c : ℂ) (f : ℂ → ℂ) :
    clausenConvOp a b c f = Complex.hadamardProd (shiftedClausen a b c) f := by
  rw [clausenConvOp]

@[simp, grind =] theorem clausenConvOp_apply (a b c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    clausenConvOp a b c f z = Complex.hadamardProd (shiftedClausen a b c) f z := by
  rw [clausenConvOp]

/-- Non-resonance of the lower parameters `![b + 1, c + 1]` when `b, c : ℝ` are positive. -/
theorem nonResonantLower_succ_of_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Hypergeometric.NonResonantLower ![(b : ℂ) + 1, (c : ℂ) + 1] := by
  rw [Hypergeometric.nonResonantLower_iff]
  intro j m
  fin_cases j
  · dsimp; exact_mod_cast (by positivity : (0 : ℝ) < b + 1 + m).ne'
  · dsimp; exact_mod_cast (by positivity : (0 : ℝ) < c + 1 + m).ne'

/-- Analyticity of `clausenThreeTwo a b c d e` on `Metric.ball (0 : ℂ) 1` when `![d, e]` is
non-resonant. -/
theorem differentiableOn_clausenThreeTwo {a b c d e : ℂ}
    (hde : Hypergeometric.NonResonantLower ![d, e]) :
    DifferentiableOn ℂ (clausenThreeTwo a b c d e) (Metric.ball 0 1) := by
  have hd : DifferentiableOn ℂ (Hypergeometric.generalized ![a, b, c] ![d, e]) (Metric.ball 0 1) :=
    (Hypergeometric.analyticOnNhd_generalized_ball ![a, b, c] hde).differentiableOn
  exact hd.congr fun z _ ↦ clausenThreeTwo_def a b c d e z

/-- `shiftedClausen a b c` is normalized analytic on `Metric.ball (0 : ℂ) 1` when
`![b + 1, c + 1]` is non-resonant. -/
theorem isNormalizedAnalytic_shiftedClausen {a b c : ℂ}
    (hbc : Hypergeometric.NonResonantLower ![b + 1, c + 1]) :
    IsNormalizedAnalytic (shiftedClausen a b c) := by
  have hg := differentiableOn_clausenThreeTwo (a := a) (b := b) (c := c) hbc
  have hg0 : clausenThreeTwo a b c (b + 1) (c + 1) 0 = 1 := by
    rw [clausenThreeTwo_def, Hypergeometric.generalized_zero]
  rw [isNormalizedAnalytic_iff, shiftedClausen_def]
  refine ⟨differentiableOn_id.mul hg, by simp, ?_⟩
  have hd := ((hasDerivAt_id' (0 : ℂ)).fun_mul
    ((hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt)).deriv
  simpa [hg0] using hd

/-- Series expansion of `shiftedClausen a b c` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_shiftedClausen {a b c : ℂ}
    (hbc : Hypergeometric.NonResonantLower ![b + 1, c + 1]) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n *
      z ^ (n + 1)) (shiftedClausen a b c z) := by
  have hs := Hypergeometric.hasSum_generalized_of_norm_lt_one (by decide : 3 ≤ 2 + 1)
    ![a, b, c] hbc (mem_ball_zero_iff.mp hz)
  rw [shiftedClausen_apply, clausenThreeTwo_def]
  exact (hs.mul_left z).congr_fun fun n ↦ by rw [pow_succ]; ring

/-- Taylor coefficients of `shiftedClausen a b c` at `0`: `0` at `n = 0`, and
`Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n` at `n + 1`. -/
theorem taylorCoeffZero_shiftedClausen_succ {a b c : ℂ}
    (hbc : Hypergeometric.NonResonantLower ![b + 1, c + 1]) (n : ℕ) :
    taylorCoeffZero (shiftedClausen a b c) (n + 1) =
      Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n := by
  let coeff : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 m
  exact taylorCoeffZero_eq_of_hasSum_on_ball (a := coeff) (fun z hz ↦
    (hasSum_nat_add_iff' (f := fun k ↦ coeff k * z ^ k) 1).mp
      (by simpa [coeff] using hasSum_shiftedClausen hbc hz)) (n + 1)

/-- Explicit formula for `Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n`
matching `(a)_n (b)_n (c)_n / ((b+1)_n (c+1)_n (1)_n)`. -/
theorem generalizedCoeff_clausen_eq (a b c : ℂ) (n : ℕ) :
    Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n =
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ n).eval c) /
        ((ascPochhammer ℂ n).eval (b + 1) * (ascPochhammer ℂ n).eval (c + 1) *
          (ascPochhammer ℂ n).eval 1) := by
  have h1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by
    induction n with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
  rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one, h1]
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `clausenConvOp a b c` preserves `Complex.IsNormalizedAnalytic` when `![b + 1, c + 1]` is
non-resonant. -/
theorem isNormalizedAnalytic_clausenConvOp {a b c : ℂ}
    (hbc : Hypergeometric.NonResonantLower ![b + 1, c + 1]) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) : IsNormalizedAnalytic (clausenConvOp a b c f) := by
  rw [clausenConvOp_def]
  have hs := isNormalizedHolomorphicOn_ball_iff.mpr
    (isNormalizedAnalytic_shiftedClausen (a := a) hbc)
  exact isNormalizedHolomorphicOn_ball_iff.mp
    (hs.hadamardProd (isNormalizedHolomorphicOn_ball_iff.mpr hf))

/-- Taylor coefficient formula for `clausenConvOp a b c f` at `n + 1`. -/
theorem taylorCoeffZero_clausenConvOp_succ {a b c : ℂ}
    (hbc : Hypergeometric.NonResonantLower ![b + 1, c + 1]) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (clausenConvOp a b c f) (n + 1) =
      Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n *
        taylorCoeffZero f (n + 1) := by
  rw [clausenConvOp_def,
    taylorCoeffZero_hadamardProd (isNormalizedAnalytic_shiftedClausen hbc).differentiableOn hf,
    taylorCoeffZero_shiftedClausen_succ hbc n]

end Papers.arxiv_2301_12927
