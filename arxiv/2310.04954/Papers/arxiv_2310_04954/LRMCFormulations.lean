module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Yong Wang, Hing Cheung So, "A framework
   to generate sparsity-inducing regularizers for enhanced low-rank matrix completion",
   arXiv:2310.04954, https://arxiv.org/abs/2310.04954. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.MatrixCompletion.Basic
public import PaperLib.Optimization.MatrixCompletion.SingularValueProx
public import PaperLib.Optimization.VariationalAnalysis.LegendreRegularizer
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_04954.MoreauProximity
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Half-Quadratic Non-SIR Losses and Low-Rank Matrix Completion Formulations

Formalization under standard Lean axioms of the non-SIR half-quadratic loss analysis (Welsch,
Cauchy, and Geman–McClure) in Section 2.1 and the low-rank matrix completion formulations in
Section 2.2 of Zhi-Yong Wang and Hing Cheung So, *A framework to generate sparsity-inducing
regularizers for enhanced low-rank matrix completion* (`arXiv:2310.04954v1`).

## Main declarations

* **Non-SIR analysis of standard half-quadratic loss functions**: `welschLoss`, `cauchyLoss`, and
  `gmcLoss`, derivative formulas and convexity of the half-quadratic residuals
  (`convexOn_halfQuadResidual_welschLoss`, `convexOn_halfQuadResidual_cauchyLoss`,
  `convexOn_halfQuadResidual_gmcLoss`), vanishing solely at `0`, and non-SIR theorems at both the
  proximity-operator and generated-regularizer levels
  (`not_isSparsityInducing_deriv_sub_welschLoss`, `not_isSparsityInducingReg_welschLoss`,
  `not_isSparsityInducing_deriv_sub_cauchyLoss`, `not_isSparsityInducingReg_cauchyLoss`,
  `not_isSparsityInducing_deriv_sub_gmcLoss`, `not_isSparsityInducingReg_gmcLoss`).
* **Observation mask projection and LRMC formulations**: `maskProj` with idempotence, mask
  agreement equivalences, complementary splitting `maskProj_add_compl`, and Frobenius orthogonal
  decomposition `frobenius_norm_sq_eq_maskProj_add_compl`; nuclear-norm LRMC
  `IsNuclearLRMCMinimizer`, general spectral LRMC `IsPhiLRMCMinimizer`, rank-indexed spectral sum
  identity `spectralSum_eq_sum_rank`, equivalence `isPhiLRMCMinimizer_id_iff`, weighted nuclear norm
  `weightedNuclearNorm` with `weightedNuclearNorm_const_eq`, and concrete `Fin 2` witnesses.

## Source correspondence

Corresponds to Section 2 (`\label{sec:pro-for}`, Eqs. (4)–(5)) of
`ICASSP2024_2.tex`:
* Subsection 2.1, non-SIR property of Welsch, Cauchy, and GMC half-quadratic regularizers:
  `welschLoss`, `cauchyLoss`, `gmcLoss`, `not_isSparsityInducing_deriv_sub_welschLoss`,
  `not_isSparsityInducingReg_welschLoss`, `not_isSparsityInducing_deriv_sub_cauchyLoss`,
  `not_isSparsityInducingReg_cauchyLoss`, `not_isSparsityInducing_deriv_sub_gmcLoss`,
  `not_isSparsityInducingReg_gmcLoss`.
* Subsection 2.2, observation projection `X_Ω`, Eq. (4) (`\label{nuclear-norm}`), Eq. (5)
  (`\label{nonconvex-norm}`), and weighted nuclear norm: `maskProj`, `spectralSum_eq_sum_rank`,
  `IsNuclearLRMCMinimizer`, `IsPhiLRMCMinimizer`, `isPhiLRMCMinimizer_id_iff`,
  `weightedNuclearNorm`, `weightedNuclearNorm_const_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04954

/-! ### 1. Non-SIR Proof for Standard Half-Quadratic Loss Functions -/

section HalfQuadraticNonSIR

/-- Welsch loss function `σ ^ 2 / 2 * (1 - exp (-x ^ 2 / σ ^ 2))`. -/
noncomputable def welschLoss (σ x : ℝ) : ℝ :=
  σ ^ 2 / 2 * (1 - Real.exp (-x ^ 2 / σ ^ 2))

/-- Definitional expansion of `welschLoss`. -/
theorem welschLoss_def (σ x : ℝ) :
    welschLoss σ x = σ ^ 2 / 2 * (1 - Real.exp (-x ^ 2 / σ ^ 2)) :=
  rfl

@[simp, grind =]
theorem welschLoss_apply (σ x : ℝ) :
    welschLoss σ x = σ ^ 2 / 2 * (1 - Real.exp (-x ^ 2 / σ ^ 2)) :=
  rfl

/-- Cauchy loss function `γ ^ 2 / 2 * log (1 + x ^ 2 / γ ^ 2)`. -/
noncomputable def cauchyLoss (γ x : ℝ) : ℝ :=
  γ ^ 2 / 2 * Real.log (1 + x ^ 2 / γ ^ 2)

/-- Definitional expansion of `cauchyLoss`. -/
theorem cauchyLoss_def (γ x : ℝ) :
    cauchyLoss γ x = γ ^ 2 / 2 * Real.log (1 + x ^ 2 / γ ^ 2) :=
  rfl

@[simp, grind =]
theorem cauchyLoss_apply (γ x : ℝ) :
    cauchyLoss γ x = γ ^ 2 / 2 * Real.log (1 + x ^ 2 / γ ^ 2) :=
  rfl

/-- Geman–McClure (GMC) loss function `τ ^ 2 * x ^ 2 / (2 * (x ^ 2 + τ ^ 2))`. -/
noncomputable def gmcLoss (τ x : ℝ) : ℝ :=
  τ ^ 2 * x ^ 2 / (2 * (x ^ 2 + τ ^ 2))

/-- Definitional expansion of `gmcLoss`. -/
theorem gmcLoss_def (τ x : ℝ) :
    gmcLoss τ x = τ ^ 2 * x ^ 2 / (2 * (x ^ 2 + τ ^ 2)) :=
  rfl

@[simp, grind =]
theorem gmcLoss_apply (τ x : ℝ) :
    gmcLoss τ x = τ ^ 2 * x ^ 2 / (2 * (x ^ 2 + τ ^ 2)) :=
  rfl

/-- Any operator `P : ℝ → ℝ` whose zero set is `{0}` cannot be sparsity-inducing. -/
theorem not_isSparsityInducing_of_eq_zero_iff {P : ℝ → ℝ} (hP : ∀ x : ℝ, P x = 0 ↔ x = 0) :
    ¬ IsSparsityInducing P := by
  rintro ⟨τ, hτ, hzero⟩
  have hle : |τ| ≤ τ := (abs_of_pos hτ).le
  exact hτ.ne' ((hP τ).mp (hzero τ hle))

/-- Derivative of `welschLoss σ` for `σ ≠ 0`. -/
theorem hasDerivAt_welschLoss {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    HasDerivAt (welschLoss σ) (x * Real.exp (-x ^ 2 / σ ^ 2)) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / σ ^ 2) (-2 * x / σ ^ 2) x := by
    convert (hasDerivAt_pow 2 x).neg.div_const (σ ^ 2) using 1
    ring
  have hfull := ((hasDerivAt_const x (1 : ℝ)).sub harg.exp).const_mul (σ ^ 2 / 2)
  convert hfull using 1
  · ext y
    simp [welschLoss]
  · field_simp [hσ]
    ring

/-- Derivative of the Welsch half-quadratic residual `t ↦ t ^ 2 / 2 - welschLoss σ t` for `σ ≠ 0`.
-/
theorem deriv_sub_welschLoss {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 2 / 2 - welschLoss σ t) x = x * (1 - Real.exp (-x ^ 2 / σ ^ 2)) := by
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    ring
  have hdiff : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - welschLoss σ t)
      (x * (1 - Real.exp (-x ^ 2 / σ ^ 2))) x := by
    convert hquad.sub (hasDerivAt_welschLoss hσ x) using 1
    ring
  exact hdiff.deriv

/-- For `0 < σ`, the derivative of `t ↦ t ^ 2 / 2 - welschLoss σ t` vanishes if and only if
`x = 0`. -/
theorem deriv_sub_welschLoss_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 2 / 2 - welschLoss σ t) x = 0 ↔ x = 0 := by
  rw [deriv_sub_welschLoss hσ.ne' x, mul_eq_zero, sub_eq_zero,
    eq_comm (a := (1 : ℝ)), Real.exp_eq_one_iff]
  refine ⟨fun h ↦ h.elim id fun hdiv ↦ ?_, fun hx ↦ Or.inl hx⟩
  have hsq : x ^ 2 = 0 := by
    have hpos : 0 < σ ^ 2 := sq_pos_of_pos hσ
    field_simp [hpos.ne'] at hdiv
    linarith
  exact sq_eq_zero_iff.mp hsq

/-- For `0 < σ`, the proximity operator `deriv (fun x ↦ x ^ 2 / 2 - welschLoss σ x)` of the
Welsch half-quadratic regularizer is not sparsity-inducing. -/
theorem not_isSparsityInducing_deriv_sub_welschLoss {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsSparsityInducing (deriv fun x ↦ x ^ 2 / 2 - welschLoss σ x) :=
  not_isSparsityInducing_of_eq_zero_iff (deriv_sub_welschLoss_eq_zero_iff hσ)

/-- Derivative of `cauchyLoss γ` for `γ ≠ 0`. -/
theorem hasDerivAt_cauchyLoss {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    HasDerivAt (cauchyLoss γ) (x / (1 + x ^ 2 / γ ^ 2)) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / γ ^ 2) (2 * x / γ ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const (γ ^ 2)) using 1
    ring
  have hpos : 0 < 1 + x ^ 2 / γ ^ 2 := by positivity
  have hfull := (harg.log hpos.ne').const_mul (γ ^ 2 / 2)
  convert hfull using 1
  · ext y
    simp [cauchyLoss]
  · field_simp [hγ, hpos.ne']

/-- Derivative of the Cauchy half-quadratic residual `t ↦ t ^ 2 / 2 - cauchyLoss γ t` for `γ ≠ 0`.
-/
theorem deriv_sub_cauchyLoss {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 2 / 2 - cauchyLoss γ t) x = x ^ 3 / (γ ^ 2 + x ^ 2) := by
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    ring
  have hpos1 : 0 < 1 + x ^ 2 / γ ^ 2 := by positivity
  have hpos2 : 0 < γ ^ 2 + x ^ 2 := by positivity
  have hdiff : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - cauchyLoss γ t)
      (x ^ 3 / (γ ^ 2 + x ^ 2)) x := by
    convert hquad.sub (hasDerivAt_cauchyLoss hγ x) using 1
    field_simp [hpos1.ne', hpos2.ne']
    ring
  exact hdiff.deriv

/-- For `0 < γ`, the derivative of `t ↦ t ^ 2 / 2 - cauchyLoss γ t` vanishes if and only if
`x = 0`. -/
theorem deriv_sub_cauchyLoss_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 2 / 2 - cauchyLoss γ t) x = 0 ↔ x = 0 := by
  have hpos : 0 < γ ^ 2 + x ^ 2 := by positivity
  rw [deriv_sub_cauchyLoss hγ.ne' x, div_eq_zero_iff, or_iff_left hpos.ne',
    pow_eq_zero_iff (by norm_num)]

/-- For `0 < γ`, the proximity operator `deriv (fun x ↦ x ^ 2 / 2 - cauchyLoss γ x)` of the
Cauchy half-quadratic regularizer is not sparsity-inducing. -/
theorem not_isSparsityInducing_deriv_sub_cauchyLoss {γ : ℝ} (hγ : 0 < γ) :
    ¬ IsSparsityInducing (deriv fun x ↦ x ^ 2 / 2 - cauchyLoss γ x) :=
  not_isSparsityInducing_of_eq_zero_iff (deriv_sub_cauchyLoss_eq_zero_iff hγ)

/-- Derivative of `gmcLoss τ` for `τ ≠ 0`. -/
theorem hasDerivAt_gmcLoss {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) :
    HasDerivAt (gmcLoss τ) (τ ^ 4 * x / (x ^ 2 + τ ^ 2) ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ τ ^ 2 * t ^ 2) (τ ^ 2 * (2 * x)) x := by
    convert (hasDerivAt_pow 2 x).const_mul (τ ^ 2) using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (t ^ 2 + τ ^ 2)) (2 * (2 * x)) x := by
    convert ((hasDerivAt_pow 2 x).add_const (τ ^ 2)).const_mul 2 using 1
    ring
  have hpos : 0 < x ^ 2 + τ ^ 2 := by positivity
  have hden_pos : 0 < 2 * (x ^ 2 + τ ^ 2) := by positivity
  refine (hnum.div hden hden_pos.ne').congr_deriv ?_
  field_simp [hpos.ne']
  ring

/-- Derivative of the GMC half-quadratic residual `t ↦ t ^ 2 / 2 - gmcLoss τ t` for `τ ≠ 0`. -/
theorem deriv_sub_gmcLoss {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 2 / 2 - gmcLoss τ t) x =
      x ^ 3 * (x ^ 2 + 2 * τ ^ 2) / (x ^ 2 + τ ^ 2) ^ 2 := by
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    ring
  have hpos : 0 < x ^ 2 + τ ^ 2 := by positivity
  have hdiff : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - gmcLoss τ t)
      (x ^ 3 * (x ^ 2 + 2 * τ ^ 2) / (x ^ 2 + τ ^ 2) ^ 2) x := by
    convert hquad.sub (hasDerivAt_gmcLoss hτ x) using 1
    field_simp [hpos.ne']
    ring
  exact hdiff.deriv

/-- For `0 < τ`, the derivative of `t ↦ t ^ 2 / 2 - gmcLoss τ t` vanishes if and only if
`x = 0`. -/
theorem deriv_sub_gmcLoss_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 2 / 2 - gmcLoss τ t) x = 0 ↔ x = 0 := by
  have hden : 0 < (x ^ 2 + τ ^ 2) ^ 2 := by positivity
  have hfac : 0 < x ^ 2 + 2 * τ ^ 2 := by positivity
  rw [deriv_sub_gmcLoss hτ.ne' x, div_eq_zero_iff, or_iff_left hden.ne',
    mul_eq_zero, or_iff_left hfac.ne', pow_eq_zero_iff (by norm_num)]

/-- For `0 < τ`, the proximity operator `deriv (fun x ↦ x ^ 2 / 2 - gmcLoss τ x)` of the
Geman–McClure half-quadratic regularizer is not sparsity-inducing. -/
theorem not_isSparsityInducing_deriv_sub_gmcLoss {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsSparsityInducing (deriv fun x ↦ x ^ 2 / 2 - gmcLoss τ x) :=
  not_isSparsityInducing_of_eq_zero_iff (deriv_sub_gmcLoss_eq_zero_iff hτ)

private lemma monotone_of_odd_monotone_nonneg {f : ℝ → ℝ} (hodd : ∀ x : ℝ, f (-x) = -f x)
    (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ f b) :
    Monotone f := by
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact hmono x y hx hxy
  · rcases le_total 0 y with hy | hy
    · exact (show f x ≤ 0 by linarith [hodd x, hnonneg (-x) (neg_nonneg.2 hx)]).trans
        (hnonneg y hy)
    · have h := hmono (-y) (-x) (neg_nonneg.2 hy) (neg_le_neg hxy)
      rw [hodd y, hodd x] at h
      linarith

private lemma not_isSparsityInducingReg_legendreReg_of_convex {L : ℝ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hdiff : Differentiable ℝ L)
    (hconv : ConvexOn ℝ Set.univ (Optimization.halfQuadResidual L))
    (hnot : ¬ IsSparsityInducing (deriv (Optimization.halfQuadResidual L))) :
    ¬ IsSparsityInducingReg (Optimization.legendreReg L lam) lam := by
  rintro ⟨r, hr, hzero⟩
  refine hnot ⟨r, hr, fun x hx ↦ ?_⟩
  have hmin := hzero x hx
  rw [isProxMinimizer_def] at hmin
  exact ((Optimization.isMinOn_moreau_obj_legendreReg_iff hlam hconv hdiff x 0).mp hmin).symm

/-- Global convexity of the Welsch half-quadratic residual `Optimization.halfQuadResidual
(welschLoss σ)` for `0 < σ`. -/
theorem convexOn_halfQuadResidual_welschLoss {σ : ℝ} (hσ : 0 < σ) :
    ConvexOn ℝ Set.univ (Optimization.halfQuadResidual (welschLoss σ)) := by
  have hdiff : Differentiable ℝ (welschLoss σ) :=
    fun x ↦ (hasDerivAt_welschLoss hσ.ne' x).differentiableAt
  refine Monotone.convexOn_univ_of_deriv (Optimization.differentiable_halfQuadResidual hdiff) ?_
  have hderiv : deriv (Optimization.halfQuadResidual (welschLoss σ)) =
      fun x : ℝ ↦ x * (1 - Real.exp (-x ^ 2 / σ ^ 2)) :=
    funext fun x ↦ deriv_sub_welschLoss hσ.ne' x
  rw [hderiv]
  refine monotone_of_odd_monotone_nonneg (fun x ↦ by simp only [neg_sq]; ring)
    (fun x hx ↦ mul_nonneg hx (sub_nonneg.2 (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (sq_nonneg σ))))) ?_
  intro a b ha hab
  have hexp : Real.exp (-b ^ 2 / σ ^ 2) ≤ Real.exp (-a ^ 2 / σ ^ 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ ha hab 2)) (sq_nonneg σ))
  exact mul_le_mul hab (sub_le_sub_left hexp 1)
    (sub_nonneg.2 (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg a)) (sq_nonneg σ))))
    (ha.trans hab)

/-- For `0 < σ` and `0 < lam`, the Legendre–Fenchel half-quadratic regularizer generated by
`welschLoss σ` is not a sparsity-inducing regularizer (`¬ IsSparsityInducingReg`). -/
theorem not_isSparsityInducingReg_welschLoss {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ¬ IsSparsityInducingReg (Optimization.legendreReg (welschLoss σ) lam) lam :=
  not_isSparsityInducingReg_legendreReg_of_convex hlam
    (fun x ↦ (hasDerivAt_welschLoss hσ.ne' x).differentiableAt)
    (convexOn_halfQuadResidual_welschLoss hσ)
    (not_isSparsityInducing_deriv_sub_welschLoss hσ)

/-- Global convexity of the Cauchy half-quadratic residual `Optimization.halfQuadResidual
(cauchyLoss γ)` for `0 < γ`. -/
theorem convexOn_halfQuadResidual_cauchyLoss {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ Set.univ (Optimization.halfQuadResidual (cauchyLoss γ)) := by
  have hdiff : Differentiable ℝ (cauchyLoss γ) :=
    fun x ↦ (hasDerivAt_cauchyLoss hγ.ne' x).differentiableAt
  refine Monotone.convexOn_univ_of_deriv (Optimization.differentiable_halfQuadResidual hdiff) ?_
  have hderiv : deriv (Optimization.halfQuadResidual (cauchyLoss γ)) =
      fun x : ℝ ↦ x ^ 3 / (γ ^ 2 + x ^ 2) :=
    funext fun x ↦ deriv_sub_cauchyLoss hγ.ne' x
  rw [hderiv]
  refine monotone_of_odd_monotone_nonneg (fun x ↦ by simp only [neg_sq]; ring)
    (fun x hx ↦ div_nonneg (pow_nonneg hx 3) (by positivity)) ?_
  intro a b ha hab
  have ha2 : 0 < γ ^ 2 + a ^ 2 := by positivity
  have hb2 : 0 < γ ^ 2 + b ^ 2 := by positivity
  rw [← sub_nonneg, (by field_simp [ha2.ne', hb2.ne']; ring :
    b ^ 3 / (γ ^ 2 + b ^ 2) - a ^ 3 / (γ ^ 2 + a ^ 2) =
      (b - a) * (γ ^ 2 * (a ^ 2 + a * b + b ^ 2) + a ^ 2 * b ^ 2) /
        ((γ ^ 2 + a ^ 2) * (γ ^ 2 + b ^ 2)))]
  have hb : 0 ≤ b := ha.trans hab
  have hsub : 0 ≤ b - a := sub_nonneg.2 hab
  positivity

/-- For `0 < γ` and `0 < lam`, the Legendre–Fenchel half-quadratic regularizer generated by
`cauchyLoss γ` is not a sparsity-inducing regularizer (`¬ IsSparsityInducingReg`). -/
theorem not_isSparsityInducingReg_cauchyLoss {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ¬ IsSparsityInducingReg (Optimization.legendreReg (cauchyLoss γ) lam) lam :=
  not_isSparsityInducingReg_legendreReg_of_convex hlam
    (fun x ↦ (hasDerivAt_cauchyLoss hγ.ne' x).differentiableAt)
    (convexOn_halfQuadResidual_cauchyLoss hγ)
    (not_isSparsityInducing_deriv_sub_cauchyLoss hγ)

/-- Global convexity of the Geman–McClure half-quadratic residual `Optimization.halfQuadResidual
(gmcLoss τ)` for `0 < τ`. -/
theorem convexOn_halfQuadResidual_gmcLoss {τ : ℝ} (hτ : 0 < τ) :
    ConvexOn ℝ Set.univ (Optimization.halfQuadResidual (gmcLoss τ)) := by
  have hdiff : Differentiable ℝ (gmcLoss τ) :=
    fun x ↦ (hasDerivAt_gmcLoss hτ.ne' x).differentiableAt
  refine Monotone.convexOn_univ_of_deriv (Optimization.differentiable_halfQuadResidual hdiff) ?_
  have hderiv : deriv (Optimization.halfQuadResidual (gmcLoss τ)) =
      fun x : ℝ ↦ x * (1 - τ ^ 4 / (x ^ 2 + τ ^ 2) ^ 2) := by
    ext x
    change deriv (fun t : ℝ ↦ t ^ 2 / 2 - gmcLoss τ t) x = _
    rw [deriv_sub_gmcLoss hτ.ne' x]
    have hpos : x ^ 2 + τ ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  rw [hderiv]
  refine monotone_of_odd_monotone_nonneg (fun x ↦ by simp only [neg_sq]; ring)
    (fun x hx ↦ mul_nonneg hx (sub_nonneg.2 (div_le_one_of_le₀
      (by nlinarith [sq_nonneg x, sq_nonneg τ]) (by positivity)))) ?_
  intro a b ha hab
  have hden : (a ^ 2 + τ ^ 2) ^ 2 ≤ (b ^ 2 + τ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [pow_le_pow_left₀ ha hab 2]) 2
  have hfrac : τ ^ 4 / (b ^ 2 + τ ^ 2) ^ 2 ≤ τ ^ 4 / (a ^ 2 + τ ^ 2) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  exact mul_le_mul hab (sub_le_sub_left hfrac 1)
    (sub_nonneg.2 (div_le_one_of_le₀
      (by nlinarith [sq_nonneg a, sq_nonneg τ]) (by positivity)))
    (ha.trans hab)

/-- For `0 < τ` and `0 < lam`, the Legendre–Fenchel half-quadratic regularizer generated by
`gmcLoss τ` is not a sparsity-inducing regularizer (`¬ IsSparsityInducingReg`). -/
theorem not_isSparsityInducingReg_gmcLoss {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    ¬ IsSparsityInducingReg (Optimization.legendreReg (gmcLoss τ) lam) lam :=
  not_isSparsityInducingReg_legendreReg_of_convex hlam
    (fun x ↦ (hasDerivAt_gmcLoss hτ.ne' x).differentiableAt)
    (convexOn_halfQuadResidual_gmcLoss hτ)
    (not_isSparsityInducing_deriv_sub_gmcLoss hτ)

end HalfQuadraticNonSIR

/-! ### 2. Incomplete Matrix Projection and LRMC Formulations -/

section MaskAndLRMC

/-- Orthogonal projection `X_Ω` onto an observation mask `Ω ⊆ Fin m × Fin n`, retaining entries
in `Ω` and zeroing out entries in `Ωᶜ`. -/
noncomputable def maskProj {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := by
  classical exact fun i j ↦ if (i, j) ∈ Ω then X i j else 0

/-- Definitional expansion of `maskProj`. -/
theorem maskProj_def {m n : ℕ} (Ω : Set (Fin m × Fin n)) (X : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω X = by classical exact fun i j ↦ if (i, j) ∈ Ω then X i j else 0 :=
  rfl

@[simp, grind =]
theorem maskProj_apply_mem {m n : ℕ} {Ω : Set (Fin m × Fin n)}
    (X : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n} (hij : (i, j) ∈ Ω) :
    maskProj Ω X i j = X i j := by
  classical
  rw [maskProj_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hij)

@[simp, grind =]
theorem maskProj_apply_notMem {m n : ℕ} {Ω : Set (Fin m × Fin n)}
    (X : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n} (hij : (i, j) ∉ Ω) :
    maskProj Ω X i j = 0 := by
  classical
  rw [maskProj_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)

/-- Idempotence of the mask projection operator: `maskProj Ω (maskProj Ω X) = maskProj Ω X`. -/
@[simp]
theorem maskProj_idem {m n : ℕ} (Ω : Set (Fin m × Fin n)) (X : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω (maskProj Ω X) = maskProj Ω X := by
  ext i j
  by_cases hij : (i, j) ∈ Ω
  · rw [maskProj_apply_mem _ hij, maskProj_apply_mem _ hij]
  · rw [maskProj_apply_notMem _ hij, maskProj_apply_notMem _ hij]

/-- The projection `maskProj Ω X` agrees with `X` on the observation set `Ω`. -/
theorem agreesOnMask_maskProj {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.AgreesOnMask Ω (maskProj Ω X) X := by
  rw [Matrix.agreesOnMask_iff]
  intro i j hij
  exact maskProj_apply_mem X hij

/-- Two matrices agree on `Ω` if and only if their `Ω`-projections coincide. -/
theorem agreesOnMask_iff_maskProj_eq {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (M X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.AgreesOnMask Ω M X ↔ maskProj Ω M = maskProj Ω X := by
  rw [Matrix.agreesOnMask_iff]
  refine ⟨fun h ↦ ?_, fun h i j hij ↦ ?_⟩
  · ext i j
    by_cases hij : (i, j) ∈ Ω
    · rw [maskProj_apply_mem M hij, maskProj_apply_mem X hij, h i j hij]
    · rw [maskProj_apply_notMem M hij, maskProj_apply_notMem X hij]
  · have hij' := congrFun (congrFun h i) j
    rwa [maskProj_apply_mem M hij, maskProj_apply_mem X hij] at hij'

/-- Complementary decomposition of a matrix across `Ω` and `Ωᶜ`:
`maskProj Ω X + maskProj Ωᶜ X = X`. -/
theorem maskProj_add_compl {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω X + maskProj Ωᶜ X = X := by
  ext i j
  rw [Matrix.add_apply]
  by_cases hij : (i, j) ∈ Ω
  · have hijc : (i, j) ∉ Ωᶜ := fun h ↦ h hij
    rw [maskProj_apply_mem X hij, maskProj_apply_notMem X hijc, add_zero]
  · have hijc : (i, j) ∈ Ωᶜ := hij
    rw [maskProj_apply_notMem X hij, maskProj_apply_mem X hijc, zero_add]

open scoped Matrix.Norms.Frobenius in
/-- Orthogonal Pythagoras decomposition of the squared Frobenius norm across `Ω` and `Ωᶜ`:
`‖X‖_F ^ 2 = ‖maskProj Ω X‖_F ^ 2 + ‖maskProj Ωᶜ X‖_F ^ 2`. -/
theorem frobenius_norm_sq_eq_maskProj_add_compl {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ‖maskProj Ω X‖ ^ 2 + ‖maskProj Ωᶜ X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq X, ← real_inner_self_eq_norm_sq (maskProj Ω X),
    ← real_inner_self_eq_norm_sq (maskProj Ωᶜ X), Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : (i, j) ∈ Ω
  · have hijc : (i, j) ∉ Ωᶜ := fun h ↦ h hij
    rw [maskProj_apply_mem X hij, maskProj_apply_notMem X hijc, mul_zero, add_zero]
  · have hijc : (i, j) ∈ Ωᶜ := hij
    rw [maskProj_apply_notMem X hij, maskProj_apply_mem X hijc, mul_zero, zero_add]

/-- Mask projection of the zero matrix vanishes: `maskProj Ω 0 = 0`. -/
@[simp]
theorem maskProj_zero {m n : ℕ} (Ω : Set (Fin m × Fin n)) :
    maskProj Ω (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext i j; by_cases hij : (i, j) ∈ Ω <;> simp [hij]

/-- Additivity of the mask projection operator: `maskProj Ω (A + B) = maskProj Ω A + maskProj Ω B`.
-/
theorem maskProj_add {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω (A + B) = maskProj Ω A + maskProj Ω B := by
  ext i j; by_cases hij : (i, j) ∈ Ω <;> simp [hij]

/-- Subtractivity of the mask projection operator:
`maskProj Ω (A - B) = maskProj Ω A - maskProj Ω B`. -/
theorem maskProj_sub {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A B : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω (A - B) = maskProj Ω A - maskProj Ω B := by
  ext i j; by_cases hij : (i, j) ∈ Ω <;> simp [hij]

/-- Scalar homogeneity of the mask projection operator:
`maskProj Ω (c • A) = c • maskProj Ω A`. -/
theorem maskProj_smul {m n : ℕ} (Ω : Set (Fin m × Fin n)) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω (c • A) = c • maskProj Ω A := by
  ext i j; by_cases hij : (i, j) ∈ Ω <;> simp [hij]

/-- Orthogonality of complementary mask projections: `maskProj Ω (maskProj Ωᶜ A) = 0`. -/
@[simp]
theorem maskProj_compl_self {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω (maskProj Ωᶜ A) = 0 := by
  ext i j; by_cases hij : (i, j) ∈ Ω
  · rw [maskProj_apply_mem _ hij, maskProj_apply_notMem A (fun h : (i, j) ∈ Ωᶜ ↦ h hij),
      Matrix.zero_apply]
  · rw [maskProj_apply_notMem _ hij, Matrix.zero_apply]

/-- Entrywise characterization of `maskProj Ω A = 0`. -/
theorem maskProj_eq_zero_iff {m n : ℕ} (Ω : Set (Fin m × Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) :
    maskProj Ω A = 0 ↔ ∀ i j, (i, j) ∈ Ω → A i j = 0 := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · simpa [maskProj_apply_mem A hij] using congrFun (congrFun h i) j
  · ext i j; by_cases hij : (i, j) ∈ Ω
    · rw [maskProj_apply_mem A hij, Matrix.zero_apply, h i j hij]
    · rw [maskProj_apply_notMem A hij, Matrix.zero_apply]

open scoped Matrix.Norms.Frobenius in
/-- Nonexpansiveness of the orthogonal mask projection in the Frobenius norm:
`‖maskProj Ω A‖_F ≤ ‖A‖_F`. -/
theorem frobenius_norm_maskProj_le {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖maskProj Ω A‖ ≤ ‖A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg A)
  rw [frobenius_norm_sq_eq_maskProj_add_compl Ω A]
  linarith [sq_nonneg ‖maskProj Ωᶜ A‖]

/-- Rank upper bound `M.rank ≤ min n m` for an `m × n` real matrix `M`. -/
theorem rank_le_min {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.rank ≤ min n m :=
  le_min
    (by simpa only [Fintype.card_fin] using M.rank_le_card_width)
    (by simpa only [Fintype.card_fin] using M.rank_le_card_height)

/-- When `φ 0 = 0`, summing `φ (σᵢ(M))` over the `M.rank` leading singular values coincides with
`Matrix.spectralSum φ M` over `Fin (min n m)`. -/
theorem spectralSum_eq_sum_rank {m n : ℕ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.spectralSum φ M =
      ∑ i : Fin M.rank,
        φ ((Matrix.toEuclideanLin M).singularValues
          (Fin.castLE (rank_le_min M) i)) := by
  have hr : M.rank ≤ min n m := rank_le_min M
  rw [Matrix.spectralSum_def]
  have himg :
      (∑ x ∈ Finset.univ.image (Fin.castLE hr),
        φ ((Matrix.toEuclideanLin M).singularValues x)) =
      ∑ i : Fin M.rank,
        φ ((Matrix.toEuclideanLin M).singularValues (Fin.castLE hr i)) :=
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hr h
  symm
  refine himg.symm.trans (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_)
  have hle : M.rank ≤ k.1 := by
    by_contra hlt
    exact hk (Finset.mem_image.mpr
      ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  have hrank : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin M)) ≤ k.1 := by
    rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hsv0 : (Matrix.toEuclideanLin M).singularValues k = 0 :=
    (LinearMap.singularValues_eq_zero_iff_le_finrank_range
      (Matrix.toEuclideanLin M)).mpr hrank
  rw [hsv0, hφ0]

/-- A matrix `M` is a nuclear-norm low-rank matrix completion (NNM) minimizer for observation
mask `Ω` and observed matrix `X` if `maskProj Ω M = maskProj Ω X` and `M` minimizes
`Matrix.nuclearNorm` among all matrices matching `X` on `Ω`. -/
def IsNuclearLRMCMinimizer {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  maskProj Ω M = maskProj Ω X ∧
    ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
      Matrix.nuclearNorm M ≤ Matrix.nuclearNorm Y

/-- Definitional expansion of `IsNuclearLRMCMinimizer`. -/
theorem isNuclearLRMCMinimizer_def {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsNuclearLRMCMinimizer Ω X M ↔
      maskProj Ω M = maskProj Ω X ∧
        ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
          Matrix.nuclearNorm M ≤ Matrix.nuclearNorm Y :=
  Iff.rfl

@[simp, grind =]
theorem isNuclearLRMCMinimizer_iff {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsNuclearLRMCMinimizer Ω X M ↔
      maskProj Ω M = maskProj Ω X ∧
        ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
          Matrix.nuclearNorm M ≤ Matrix.nuclearNorm Y :=
  Iff.rfl

/-- Equivalence between `IsNuclearLRMCMinimizer` and `Matrix.IsNuclearCompletionMinimizer`. -/
theorem isNuclearLRMCMinimizer_iff_isNuclearCompletionMinimizer {m n : ℕ}
    (Ω : Set (Fin m × Fin n)) (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsNuclearLRMCMinimizer Ω X M ↔ Matrix.IsNuclearCompletionMinimizer Ω X M := by
  rw [isNuclearLRMCMinimizer_def, Matrix.isNuclearCompletionMinimizer_iff]
  simp only [agreesOnMask_iff_maskProj_eq]

/-- A matrix `M` is a `φ`-regularized low-rank matrix completion (LRMC) minimizer for observation
mask `Ω` and observed matrix `X` if `maskProj Ω M = maskProj Ω X` and `M` minimizes
`Matrix.spectralSum φ` among all matrices matching `X` on `Ω`. -/
def IsPhiLRMCMinimizer {m n : ℕ} (φ : ℝ → ℝ) (Ω : Set (Fin m × Fin n))
    (X M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  maskProj Ω M = maskProj Ω X ∧
    ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
      Matrix.spectralSum φ M ≤ Matrix.spectralSum φ Y

/-- Definitional expansion of `IsPhiLRMCMinimizer`. -/
theorem isPhiLRMCMinimizer_def {m n : ℕ} (φ : ℝ → ℝ) (Ω : Set (Fin m × Fin n))
    (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsPhiLRMCMinimizer φ Ω X M ↔
      maskProj Ω M = maskProj Ω X ∧
        ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
          Matrix.spectralSum φ M ≤ Matrix.spectralSum φ Y :=
  Iff.rfl

@[simp, grind =]
theorem isPhiLRMCMinimizer_iff {m n : ℕ} (φ : ℝ → ℝ) (Ω : Set (Fin m × Fin n))
    (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsPhiLRMCMinimizer φ Ω X M ↔
      maskProj Ω M = maskProj Ω X ∧
        ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
          Matrix.spectralSum φ M ≤ Matrix.spectralSum φ Y :=
  Iff.rfl

/-- For `φ = id`, `IsPhiLRMCMinimizer id` coincides with `IsNuclearLRMCMinimizer`. -/
theorem isPhiLRMCMinimizer_id_iff {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsPhiLRMCMinimizer id Ω X M ↔ IsNuclearLRMCMinimizer Ω X M := by
  simp only [isPhiLRMCMinimizer_def, isNuclearLRMCMinimizer_def,
    Matrix.spectralSum_id_eq_nuclearNorm]

/-- Weighted nuclear norm `∑ i : Fin (min n m), w i * σᵢ(M)` with singular-value weights
`w : Fin (min n m) → ℝ`. -/
noncomputable def weightedNuclearNorm {m n : ℕ} (w : Fin (min n m) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin (min n m), w i * (Matrix.toEuclideanLin M).singularValues i

/-- Definitional expansion of `weightedNuclearNorm`. -/
theorem weightedNuclearNorm_def {m n : ℕ} (w : Fin (min n m) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    weightedNuclearNorm w M =
      ∑ i : Fin (min n m), w i * (Matrix.toEuclideanLin M).singularValues i :=
  rfl

@[simp, grind =]
theorem weightedNuclearNorm_apply {m n : ℕ} (w : Fin (min n m) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    weightedNuclearNorm w M =
      ∑ i : Fin (min n m), w i * (Matrix.toEuclideanLin M).singularValues i :=
  rfl

/-- With constant weight `w = fun _ ↦ c`, `weightedNuclearNorm` reduces to
`c * Matrix.nuclearNorm M`. -/
theorem weightedNuclearNorm_const_eq {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    weightedNuclearNorm (fun _ ↦ c) M = c * Matrix.nuclearNorm M := by
  rw [weightedNuclearNorm_def, ← Finset.mul_sum, ← Matrix.spectralSum_id_eq_nuclearNorm M,
    Matrix.spectralSum_def]
  rfl

/-- Nonnegativity of `weightedNuclearNorm` when all weights are nonnegative. -/
theorem weightedNuclearNorm_nonneg {m n : ℕ} {w : Fin (min n m) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ weightedNuclearNorm w M :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i) ((Matrix.toEuclideanLin M).singularValues_nonneg i)

/-- Weighted nuclear-norm minimization (WNNM) problem: `M` agrees with `X` on `Ω` and minimizes
`weightedNuclearNorm w` among all matrices matching `X` on `Ω`. -/
def IsWeightedNuclearLRMCMinimizer {m n : ℕ} (w : Fin (min n m) → ℝ)
    (Ω : Set (Fin m × Fin n)) (X M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  maskProj Ω M = maskProj Ω X ∧
    ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
      weightedNuclearNorm w M ≤ weightedNuclearNorm w Y

/-- Definitional expansion of `IsWeightedNuclearLRMCMinimizer`. -/
theorem isWeightedNuclearLRMCMinimizer_def {m n : ℕ} (w : Fin (min n m) → ℝ)
    (Ω : Set (Fin m × Fin n)) (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsWeightedNuclearLRMCMinimizer w Ω X M ↔
      maskProj Ω M = maskProj Ω X ∧
        ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
          weightedNuclearNorm w M ≤ weightedNuclearNorm w Y :=
  Iff.rfl

@[simp, grind =]
theorem isWeightedNuclearLRMCMinimizer_iff {m n : ℕ} (w : Fin (min n m) → ℝ)
    (Ω : Set (Fin m × Fin n)) (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsWeightedNuclearLRMCMinimizer w Ω X M ↔
      maskProj Ω M = maskProj Ω X ∧
        ∀ Y : Matrix (Fin m) (Fin n) ℝ, maskProj Ω Y = maskProj Ω X →
          weightedNuclearNorm w M ≤ weightedNuclearNorm w Y :=
  Iff.rfl

/-- For positive constant weight `0 < c`, WNNM coincides with nuclear-norm LRMC. -/
theorem isWeightedNuclearLRMCMinimizer_const_iff {m n : ℕ} {c : ℝ} (hc : 0 < c)
    (Ω : Set (Fin m × Fin n)) (X M : Matrix (Fin m) (Fin n) ℝ) :
    IsWeightedNuclearLRMCMinimizer (fun _ ↦ c) Ω X M ↔ IsNuclearLRMCMinimizer Ω X M := by
  simp only [isWeightedNuclearLRMCMinimizer_def, isNuclearLRMCMinimizer_def,
    weightedNuclearNorm_const_eq, mul_le_mul_iff_right₀ hc]

end MaskAndLRMC

/-! ### 3. Benchmark Witnesses -/

section Witnesses

open scoped Matrix Matrix.Norms.L2Operator

/-- Concrete `Fin 2` non-vacuity witness for `IsNuclearLRMCMinimizer`: for diagonal observation
mask `Ω = {(0, 0), (1, 1)}` and `X = Matrix.diagonal ![3, 2]`, `X` is a global nuclear-norm
LRMC minimizer. -/
theorem isNuclearLRMCMinimizer_diagonal_witness_fin_two :
    let Ω : Set (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    IsNuclearLRMCMinimizer Ω X X := by
  intro Ω X
  refine ⟨rfl, fun Y hY ↦ ?_⟩
  have hY00 : Y 0 0 = 3 := by
    simpa [maskProj_apply_mem _ (by simp [Ω] : ((0 : Fin 2), (0 : Fin 2)) ∈ Ω), X] using
      congrFun (congrFun hY 0) 0
  have hY11 : Y 1 1 = 2 := by
    simpa [maskProj_apply_mem _ (by simp [Ω] : ((1 : Fin 2), (1 : Fin 2)) ∈ Ω), X] using
      congrFun (congrFun hY 1) 1
  have hXnn : Matrix.nuclearNorm X = 5 := by
    rw [Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]; norm_num [X]
  have hop : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by simp
  have htr : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Y).trace = 5 := by
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, hY00, hY11]; norm_num
  have hdual := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm
    (1 : Matrix (Fin 2) (Fin 2) ℝ) Y
  rw [htr] at hdual
  linarith [(le_abs_self 5).trans hdual,
    mul_le_of_le_one_left (Matrix.nuclearNorm_nonneg Y) hop]

/-- Concrete `Fin 2` non-triviality witness showing zero-filling `maskProj Ω X` is not a
nuclear-norm LRMC minimizer when a rank-1 completion exists: on `Ω = {(0, 0), (0, 1), (1, 0)}`
and all-ones matrix `X`, `maskProj Ω X` fails `IsNuclearLRMCMinimizer Ω X`. -/
theorem not_isNuclearLRMCMinimizer_maskProj_fin_two :
    let Ω : Set (Fin 2 × Fin 2) := {p | p ≠ (1, 1)}
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    ¬ IsNuclearLRMCMinimizer Ω X (maskProj Ω X) := by
  intro Ω X hmin
  have hle : Matrix.nuclearNorm (maskProj Ω X) ≤ Matrix.nuclearNorm X := hmin.2 X rfl
  have hXeq : X = Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; simp [X, Matrix.vecMulVec_apply]
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ = √2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]; norm_num
  have hXnn : Matrix.nuclearNorm X = 2 := by
    rw [hXeq, Matrix.nuclearNorm_vecMulVec, hnorm]; exact Real.mul_self_sqrt (by norm_num)
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / √2) • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
  have hinv2 : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hGtG : Gᵀ * G = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, G, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> linarith [hinv2]
  have hop : ‖G‖ ≤ 1 := by
    simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self
      (U := G) (V := (1 : Matrix (Fin 2) (Fin 2) ℝ)) hGtG (by simp)
  have hm00 : maskProj Ω X 0 0 = 1 := maskProj_apply_mem X (by simp [Ω])
  have hm01 : maskProj Ω X 0 1 = 1 := maskProj_apply_mem X (by simp [Ω])
  have hm10 : maskProj Ω X 1 0 = 1 := maskProj_apply_mem X (by simp [Ω])
  have hm11 : maskProj Ω X 1 1 = 0 := maskProj_apply_notMem X (by simp [Ω])
  have htr : (Gᵀ * maskProj Ω X).trace = 3 / √2 := by
    simp only [G, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_two]
    rw [hm00, hm01, hm10, hm11]; norm_num; ring
  have hdual := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G (maskProj Ω X)
  rw [htr] at hdual
  have h3 : 3 / √2 ≤ Matrix.nuclearNorm (maskProj Ω X) :=
    (le_abs_self _).trans (hdual.trans (mul_le_of_le_one_left
      (Matrix.nuclearNorm_nonneg (maskProj Ω X)) hop))
  have hlt : (2 : ℝ) < 3 / √2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

end Witnesses

end Papers.arxiv_2310_04954
