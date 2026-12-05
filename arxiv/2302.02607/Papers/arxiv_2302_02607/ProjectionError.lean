module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Wilder Lavington, Sharan Vaswani,
   Reza Babanezhad, Mark Schmidt, Nicolas Le Roux, "Target-based Surrogates for Stochastic
   Optimization", arXiv:2302.02607 (v1), https://arxiv.org/abs/2302.02607v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02607.Defs
public import Papers.arxiv_2302_02607.HelperLemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Controlling the Projection Error and Necessity of Surrogate Dissimilarity

Projection error bounds under inner-loop gradient descent, vanishing variance in the interpolation
regime, the two-quadratic exact-SSO lower bound, and a multi-sample intended-domain witness for
`arXiv:2302.02607v1` under standard Lean axioms.

## Main declarations & source correspondence

- `exists_isMinOn_of_strongConvexOn_of_hasLipschitzGrad`, `norm_innerGDLoop_sub_sq_le_exp`,
  `norm_innerGDLoop_sub_bar_sq_le`: inner-loop gradient-descent linear convergence bounds.
- `funcGapVariance_eq_expect_sub`, `funcGapVariance_le_grad_variance`,
  `two_mul_expect_norm_minimizer_sub_sq_le_surrogateDissimilarity`: functional gap variance,
  gradient-variance bound, and stochastic-versus-auxiliary minimizer mismatch bound.
- `prop_proj_error_cond`, `prop_proj_error`, `prop_proj_error_interpolation`: conditional,
  full-expectation, and interpolation-regime projection error bounds (`prop:proj-err`).
- `ssoQuadLinearMap`, `ssoQuadCoordLoss`, `ssoQuadCoordDeriv`, `ssoQuadStep`, `ssoQuadSeq`,
  `expect_argmin_stochTargetSurrogate_ne_argmin_finiteSum`, `expect_ssoQuadSeq_eq`,
  `sso_quadratic_lower_bound`, `prop_proj_error_two_sample_witness`: two-quadratic exact-SSO lower
  bound (`prop:sso-lb`), `argmin` non-commutativity, and positive-noise intended-domain witness.
- Source: `Sections/Stochastic.tex` (`sec:method-stochastic`, `sec:proj-error-control`,
  `prop:proj-err`, `prop:sso-lb`) and `Appendix/Proofs.tex` (`app:proj-err-cnt`,
  `app:counter-example`). Errata: None in this module; see `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02607

open Filter Set Topology TauCeti
open scoped BigOperators InnerProductSpace NNReal

/-! ### Inner-loop gradient-descent linear convergence -/
section InnerLoopConvergence
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

private lemma norm_add_sq_le_two_mul_add_two_mul (u v : Θ) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

/-- Global minimizer existence for `μg`-strongly convex (`0 < μg`), `Lg`-smooth (`0 < Lg`) `g`. -/
theorem exists_isMinOn_of_strongConvexOn_of_hasLipschitzGrad [CompleteSpace Θ] {μg Lg : ℝ}
    {g : Θ → ℝ} {gradG : Θ → Θ} (hμg : 0 < μg) (hLg : 0 < Lg)
    (hconv : StrongConvexOn univ μg g) (hsmooth : HasLipschitzGrad Lg g gradG) :
    ∃ θTilde : Θ, IsMinOn g univ θTilde := by
  rcases subsingleton_or_nontrivial Θ with hsub | hnt
  · exact ⟨0, fun θ _ ↦ by change g 0 ≤ g θ; rw [Subsingleton.elim θ 0]⟩
  · have hμL : μg ≤ Lg := hconv.le_of_hasLipschitzGrad hsmooth
    have hα : 1 / Lg ≤ 2 / (μg + Lg) := by rw [div_le_div_iff₀ hLg (add_pos hμg hLg)]; linarith
    set K : ℝ≥0 := Real.toNNReal (1 - μg * (1 / Lg))
    have hK : (K : ℝ) = 1 - μg * (1 / Lg) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr (by rw [mul_one_div]; exact (div_le_one hLg).mpr hμL))
    have hK_lt : K < 1 := by
      rw [← NNReal.coe_lt_coe, hK, NNReal.coe_one, mul_one_div]; linarith [div_pos hμg hLg]
    have hlip : LipschitzWith K (innerGDStep gradG (1 / Lg)) := LipschitzWith.of_dist_le_mul
      fun x y ↦ by rw [dist_eq_norm, dist_eq_norm, hK, innerGDStep_apply, innerGDStep_apply]
                   exact norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
                     hμg hLg hconv hsmooth (by positivity) hα x y
    obtain ⟨θTilde, hfix, -, -⟩ := ContractingWith.exists_fixedPoint ⟨hK_lt, hlip⟩ 0
      (edist_ne_top 0 _)
    have heq : innerGDStep gradG (1 / Lg) θTilde = θTilde := hfix; rw [innerGDStep_apply] at heq
    have hgrad0 := (smul_eq_zero.mp (sub_eq_self.mp heq)).resolve_left (one_div_ne_zero hLg.ne')
    refine ⟨θTilde, fun θ _ ↦ ?_⟩; change g θTilde ≤ g θ
    have hsupp := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt θTilde) θ
    rw [hgrad0, inner_zero_left, add_zero] at hsupp
    linarith [show 0 ≤ μg / 2 * ‖θ - θTilde‖ ^ 2 by positivity]
/-- `m` inner GD steps at `1 / Lg` contract squared distance by `exp(-m / (Lg / μg))`. -/
theorem norm_innerGDLoop_sub_sq_le_exp {μg Lg : ℝ} {g : Θ → ℝ} {gradG : Θ → Θ} {θTilde : Θ}
    (hμg : 0 < μg) (hLg : 0 < Lg) (hconv : StrongConvexOn univ μg g)
    (hsmooth : HasLipschitzGrad Lg g gradG) (hmin : IsMinOn g univ θTilde) (m : ℕ) (θt : Θ) :
    ‖innerGDLoop gradG (1 / Lg) m θt - θTilde‖ ^ 2 ≤
      Real.exp (-(m : ℝ) / (Lg / μg)) * ‖θt - θTilde‖ ^ 2 := by
  rcases subsingleton_or_nontrivial Θ with hsub | hnt
  · rw [Subsingleton.elim (innerGDLoop gradG (1 / Lg) m θt) θTilde, Subsingleton.elim θt θTilde]
    simp
  · have hμL : μg ≤ Lg := hconv.le_of_hasLipschitzGrad hsmooth
    have hα : 1 / Lg ≤ 2 / (μg + Lg) := by rw [div_le_div_iff₀ hLg (add_pos hμg hLg)]; linarith
    have hgrad0 : gradG θTilde = 0 := hsmooth.grad_eq_zero_of_isMin hmin
    have hsq : (1 - μg * (1 / Lg)) ^ 2 ≤ Real.exp (-(μg / Lg)) := by
      rw [mul_one_div]; have hmul : (1 - μg / Lg) ^ 2 ≤ 1 - μg / Lg := by
        rw [sq]; simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (div_pos hμg hLg).le)
          (sub_nonneg.mpr ((div_le_one hLg).mpr hμL))
      linarith [Real.add_one_le_exp (-(μg / Lg))]
    have hpow : ‖innerGDLoop gradG (1 / Lg) m θt - θTilde‖ ^ 2 ≤
        (Real.exp (-(μg / Lg))) ^ m * ‖θt - θTilde‖ ^ 2 := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [innerGDLoop_succ, innerGDStep_apply]
        have hstep := norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad hμg hLg hconv
          hsmooth (by positivity) hα (innerGDLoop gradG (1 / Lg) k θt) θTilde
        rw [hgrad0, smul_zero, sub_zero] at hstep
        exact hstep.trans ((mul_le_mul hsq ih (sq_nonneg _) (Real.exp_pos _).le).trans_eq
          (by rw [pow_succ']; ring))
    rwa [show (Real.exp (-(μg / Lg))) ^ m = Real.exp (-(m : ℝ) / (Lg / μg)) by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hμg.ne', hLg.ne']] at hpow
/-- Decomposes `‖innerGDLoop gradG (1 / Lg) m θt - θBar‖ ^ 2` via `g θt - g θTilde` and mismatch. -/
theorem norm_innerGDLoop_sub_bar_sq_le {μg Lg : ℝ} {g : Θ → ℝ} {gradG : Θ → Θ} {θTilde : Θ}
    (hμg : 0 < μg) (hLg : 0 < Lg) (hconv : StrongConvexOn univ μg g)
    (hsmooth : HasLipschitzGrad Lg g gradG) (hmin : IsMinOn g univ θTilde) (m : ℕ) (θt θBar : Θ) :
    ‖innerGDLoop gradG (1 / Lg) m θt - θBar‖ ^ 2 ≤
      4 / μg * Real.exp (-(m : ℝ) / (Lg / μg)) * (g θt - g θTilde) + 2 * ‖θTilde - θBar‖ ^ 2 := by
  set θNext := innerGDLoop gradG (1 / Lg) m θt
  have hsplit : ‖θNext - θBar‖ ^ 2 ≤ 2 * ‖θNext - θTilde‖ ^ 2 + 2 * ‖θTilde - θBar‖ ^ 2 := by
    rw [show θNext - θBar = (θNext - θTilde) + (θTilde - θBar) by abel]
    exact norm_add_sq_le_two_mul_add_two_mul _ _
  have hm := mul_le_mul_of_nonneg_left (hconv.half_mul_norm_sub_sq_le_of_isMin hmin θt)
    (show (0 : ℝ) ≤ 4 / μg by positivity)
  rw [show 4 / μg * (μg / 2 * ‖θt - θTilde‖ ^ 2) = 2 * ‖θt - θTilde‖ ^ 2 by
    field_simp [hμg.ne']; ring] at hm
  linarith [mul_le_mul_of_nonneg_left (norm_innerGDLoop_sub_sq_le_exp hμg hLg hconv hsmooth hmin m
    θt) zero_le_two, mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(m : ℝ) / (Lg / μg))).le]
end InnerLoopConvergence

/-! ### Functional gap variance, gradient-variance bound, and surrogate mismatch -/
private lemma csInf_image_eq_of_isMinOn {α : Type*} {s : Set α} {φ : α → ℝ} {xStar : α}
    (hx : xStar ∈ s) (hmin : IsMinOn φ s xStar) : sInf (φ '' s) = φ xStar :=
  IsLeast.csInf_eq ⟨⟨xStar, hx, rfl⟩, by rintro _ ⟨x, hxs, rfl⟩; exact hmin hxs⟩
private lemma csInf_range_eq_of_isMinOn {α : Type*} {φ : α → ℝ} {xStar : α}
    (hmin : IsMinOn φ univ xStar) : sInf (Set.range φ) = φ xStar := by
  rw [← image_univ]; exact csInf_image_eq_of_isMinOn (mem_univ xStar) hmin

/-- Expresses `funcGapVariance φ` as `𝔼_i [φ_i(θPrime) - φ_i(θTilde_i)]` at global minimizers. -/
theorem funcGapVariance_eq_expect_sub {α : Type*} {n : ℕ} {φ : Fin n → α → ℝ}
    {θTilde : Fin n → α} {θPrime : α} (hmin : ∀ i : Fin n, IsMinOn (φ i) univ (θTilde i))
    (hminAvg : IsMinOn (fun θ ↦ 𝔼 i : Fin n, φ i θ) univ θPrime) :
    funcGapVariance φ = 𝔼 i : Fin n, (φ i θPrime - φ i (θTilde i)) := by
  rw [funcGapVariance_def, csInf_range_eq_of_isMinOn hminAvg,
    show (𝔼 i : Fin n, sInf (Set.range (φ i))) = 𝔼 i : Fin n, φ i (θTilde i) by
      congr 1; ext i; exact csInf_range_eq_of_isMinOn (hmin i), ← Finset.expect_sub_distrib]

/-- Strong-convexity gradient-variance upper bound on `funcGapVariance gTilde` at `θPrime`. -/
theorem funcGapVariance_le_grad_variance {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    {n : ℕ} {μg : ℝ} {gTilde : Fin n → Θ → ℝ} {gradGTilde : Fin n → Θ → Θ} {θPrime : Θ}
    (hμg : 0 < μg) (hconv : ∀ i : Fin n, StrongConvexOn univ μg (gTilde i))
    (hd : ∀ (i : Fin n) (θ : Θ), HasFDerivAt (gTilde i) (innerSL ℝ (gradGTilde i θ)) θ)
    (hminPrime : IsMinOn (fun θ ↦ 𝔼 i : Fin n, gTilde i θ) univ θPrime) :
    funcGapVariance gTilde ≤ 2 / μg * 𝔼 i : Fin n,
      ‖gradGTilde i θPrime - (n : ℝ)⁻¹ • ∑ j : Fin n, gradGTilde j θPrime‖ ^ 2 := by
  set avgGrad : Θ := (n : ℝ)⁻¹ • ∑ j : Fin n, gradGTilde j θPrime
  have havg_fd : HasFDerivAt (fun θ ↦ 𝔼 i : Fin n, gTilde i θ) (innerSL ℝ avgGrad) θPrime := by
    have hscale := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hd i θPrime).const_mul
      (n : ℝ)⁻¹
    rw [show (fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ, gTilde i θ) = fun θ ↦ 𝔼 i, gTilde i θ by
      ext θ; simp [expect_univ_eq_inv_card_mul]] at hscale
    convert hscale using 1; ext v; simp [avgGrad, Finset.mul_sum]
  have hf0 : innerSL ℝ avgGrad = 0 :=
    havg_fd.fderiv ▸ (hminPrime.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have havg0 : avgGrad = 0 := by simpa using ContinuousLinearMap.ext_iff.mp hf0 avgGrad
  have hpt (i : Fin n) :
      gTilde i θPrime - sInf (Set.range (gTilde i)) ≤ 2 / μg * ‖gradGTilde i θPrime‖ ^ 2 := by
    have hlb : gTilde i θPrime - 1 / (2 * μg) * ‖gradGTilde i θPrime‖ ^ 2 ≤
        sInf (Set.range (gTilde i)) := le_csInf (range_nonempty _) (by
      rintro _ ⟨θ, rfl⟩; have hsc := (hconv i).add_inner_add_half_le_of_hasFDerivAt (hd i θPrime) θ
      have hsq : 0 ≤ 1 / (2 * μg) * ‖gradGTilde i θPrime + μg • (θ - θPrime)‖ ^ 2 := by positivity
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hμg.le, real_inner_smul_right,
        mul_pow] at hsq
      have hexp : 1 / (2 * μg) * (‖gradGTilde i θPrime‖ ^ 2 +
          2 * (μg * ⟪gradGTilde i θPrime, θ - θPrime⟫_ℝ) + μg ^ 2 * ‖θ - θPrime‖ ^ 2) =
          1 / (2 * μg) * ‖gradGTilde i θPrime‖ ^ 2 + ⟪gradGTilde i θPrime, θ - θPrime⟫_ℝ +
            μg / 2 * ‖θ - θPrime‖ ^ 2 := by field_simp [hμg.ne']
      linarith)
    have hc : 1 / (2 * μg) ≤ 2 / μg := by rw [div_le_div_iff₀ (by positivity) hμg]; linarith
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖gradGTilde i θPrime‖)]
  rw [funcGapVariance_def, csInf_range_eq_of_isMinOn hminPrime, ← Finset.expect_sub_distrib, havg0]
  simp only [sub_zero]; rw [Finset.mul_expect]; exact expect_univ_le_expect_univ hpt

/-- Bounds `2 * 𝔼_i ‖θTilde i - θBar i‖ ^ 2` by `surrogateDissimilarity μg μq gTilde qTilde`. -/
theorem two_mul_expect_norm_minimizer_sub_sq_le_surrogateDissimilarity {Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] {n : ℕ} {μg μq : ℝ}
    {gTilde qTilde : Fin n → Θ → ℝ} {θTilde θBar : Fin n → Θ} (hμg : 0 < μg) (hμq : 0 < μq)
    (hexp : ∀ θ : Θ, (𝔼 i : Fin n, gTilde i θ) = 𝔼 i : Fin n, qTilde i θ)
    (hconvG : ∀ i : Fin n, StrongConvexOn univ μg (gTilde i))
    (hconvQ : ∀ i : Fin n, StrongConvexOn univ μq (qTilde i))
    (hminG : ∀ i : Fin n, IsMinOn (gTilde i) univ (θTilde i))
    (hminQ : ∀ i : Fin n, IsMinOn (qTilde i) univ (θBar i)) :
    2 * (𝔼 i : Fin n, ‖θTilde i - θBar i‖ ^ 2) ≤ surrogateDissimilarity μg μq gTilde qTilde := by
  set c := 8 / min μg μq; set A := 2 * (𝔼 i : Fin n, ‖θTilde i - θBar i‖ ^ 2)
  set eg := 𝔼 i : Fin n, sInf (Set.range (gTilde i))
  set eq := 𝔼 i : Fin n, sInf (Set.range (qTilde i))
  have hsc_step {μ : ℝ} {φ : Θ → ℝ} {θ0 : Θ} (hμ : 0 < μ) (hge : min μg μq ≤ μ)
      (hsc : StrongConvexOn univ μ φ) (hmin : IsMinOn φ univ θ0) (θ : Θ) :
      4 * ‖θ - θ0‖ ^ 2 ≤ c * (φ θ - sInf (Set.range φ)) := by
    have hm := mul_le_mul_of_nonneg_left (hsc.half_mul_norm_sub_sq_le_of_isMin hmin θ)
      (show (0 : ℝ) ≤ 8 / μ by positivity)
    rw [show 8 / μ * (μ / 2 * ‖θ - θ0‖ ^ 2) = 4 * ‖θ - θ0‖ ^ 2 by field_simp [hμ.ne']; ring,
      ← csInf_range_eq_of_isMinOn hmin] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (lt_min hμg hμq) hge)
      (by rw [csInf_range_eq_of_isMinOn hmin]; exact sub_nonneg.mpr (hmin (mem_univ θ))))
  have hcpos : 0 < 2 * c := by have := lt_min hμg hμq; positivity
  have hfor_all (θ : Θ) : (A + c * (eg + eq)) / (2 * c) ≤ 𝔼 i : Fin n, gTilde i θ := by
    have h1 := expect_univ_le_expect_univ fun i : Fin n ↦
      show 2 * ‖θTilde i - θBar i‖ ^ 2 ≤ c * (gTilde i θ - sInf (Set.range (gTilde i))) +
          c * (qTilde i θ - sInf (Set.range (qTilde i))) by
        have htri : ‖θTilde i - θBar i‖ ^ 2 ≤ 2 * ‖θ - θTilde i‖ ^ 2 + 2 * ‖θ - θBar i‖ ^ 2 := by
          rw [show θTilde i - θBar i = (θTilde i - θ) + (θ - θBar i) by abel]
          exact (norm_add_sq_le_two_mul_add_two_mul _ _).trans_eq (by rw [norm_sub_rev])
        linarith [hsc_step hμg (min_le_left _ _) (hconvG i) (hminG i) θ,
          hsc_step hμq (min_le_right _ _) (hconvQ i) (hminQ i) θ]
    rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
      Finset.expect_sub_distrib, Finset.expect_sub_distrib, ← hexp θ] at h1
    rw [div_le_iff₀ hcpos]; linarith
  have hmul := (div_le_iff₀ hcpos).mp
    (le_csInf (range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hfor_all θ))
  rw [surrogateDissimilarity_def, funcGapVariance_def, funcGapVariance_def,
    show (fun θ ↦ 𝔼 i : Fin n, qTilde i θ) = fun θ ↦ 𝔼 i : Fin n, gTilde i θ from
      funext fun θ ↦ (hexp θ).symm]
  change A ≤ c * (sInf (Set.range fun θ ↦ 𝔼 i : Fin n, gTilde i θ) - eg) +
    c * (sInf (Set.range fun θ ↦ 𝔼 i : Fin n, gTilde i θ) - eq); linarith
/-! ### Projection error control and the interpolation regime -/
private lemma sepTargetLoss_eq_expect {n : ℕ} (ℓCoord : Fin n → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : sepTargetLoss ℓCoord z = 𝔼 i, sepCoordLoss ℓCoord i z := by
  simp [sepTargetLoss_def]
/-- `stochTargetSurrogate` majorizes `sepCoordLoss ℓCoord i (f θ)` for `0 < η ≤ 1 / L`. -/
theorem sepCoordLoss_le_stochTargetSurrogate {Θ : Type*} {n : ℕ} {ℓCoord dℓCoord : Fin n → ℝ → ℝ}
    (f : Θ → EuclideanSpace ℝ (Fin n)) {L η : ℝ} {i : Fin n}
    (hsmooth : HasLipschitzGrad L (ℓCoord i) (dℓCoord i)) (hL : 0 < L) (hη : 0 < η)
    (hηL : η ≤ 1 / L) (θt θ : Θ) :
    sepCoordLoss ℓCoord i (f θ) ≤ stochTargetSurrogate ℓCoord dℓCoord f η (f θt) i θ := by
  have hub := le_paramSurrogate_of_hasLipschitzGrad hsmooth hL hη hηL (f θt i) (f θ i)
  rw [paramSurrogate_def, show ⟪dℓCoord i (f θt i), f θ i - f θt i⟫_ℝ =
    dℓCoord i (f θt i) * (f θ i - f θt i) by simp [mul_comm], Real.norm_eq_abs, sq_abs] at hub
  simpa only [sepCoordLoss_apply, stochTargetSurrogate_def] using hub
/-- Average coordinate optimality gap at `f θStar` equals `targetOptGapNoise`. -/
theorem expect_sepCoordLoss_sub_csInf_eq {Θ : Type*} {n : ℕ} {ℓCoord : Fin n → ℝ → ℝ}
    {f : Θ → EuclideanSpace ℝ (Fin n)} {θStar : Θ}
    (hStar : IsMinOn (sepTargetLoss ℓCoord) (Set.range f) (f θStar)) :
    (𝔼 i : Fin n, (sepCoordLoss ℓCoord i (f θStar) - sInf (sepCoordLoss ℓCoord i '' Set.range f))) =
      targetOptGapNoise (Set.range f) (sepCoordLoss ℓCoord) := by
  rw [targetOptGapNoise_def, show (fun z ↦ 𝔼 i : Fin n, sepCoordLoss ℓCoord i z) =
      sepTargetLoss ℓCoord from funext fun z ↦ (sepTargetLoss_eq_expect ℓCoord z).symm,
    csInf_image_eq_of_isMinOn (mem_range_self θStar) hStar, sepTargetLoss_eq_expect,
    ← Finset.expect_sub_distrib]
/-- Common minimizer across all coordinate losses implies `targetOptGapNoise = 0`. -/
theorem targetOptGapNoise_eq_zero_of_common_isMinOn {Θ : Type*} {n : ℕ} {ℓCoord : Fin n → ℝ → ℝ}
    {f : Θ → EuclideanSpace ℝ (Fin n)} {θStar : Θ}
    (hInterp : ∀ i : Fin n, IsMinOn (sepCoordLoss ℓCoord i) (Set.range f) (f θStar)) :
    targetOptGapNoise (Set.range f) (sepCoordLoss ℓCoord) = 0 := by
  have hStar : IsMinOn (sepTargetLoss ℓCoord) (Set.range f) (f θStar) := fun z hz ↦ by
    change sepTargetLoss ℓCoord (f θStar) ≤ sepTargetLoss ℓCoord z
    rw [sepTargetLoss_eq_expect, sepTargetLoss_eq_expect]
    exact expect_univ_le_expect_univ fun i ↦ hInterp i hz
  rw [← expect_sepCoordLoss_sub_csInf_eq hStar, expect_univ_eq_inv_card_mul, Finset.sum_eq_zero
    fun i _ ↦ sub_eq_zero.mpr (csInf_image_eq_of_isMinOn (mem_range_self _) (hInterp i)).symm]
  exact mul_zero _
/-- Common global minimizers for `gTilde` and `qTilde` imply `surrogateDissimilarity = 0`. -/
theorem surrogateDissimilarity_eq_zero_of_common_isMinOn {α : Type*} {n : ℕ} (μg μq : ℝ)
    {gTilde qTilde : Fin n → α → ℝ} {θG θQ : α} (hG : ∀ i : Fin n, IsMinOn (gTilde i) univ θG)
    (hQ : ∀ i : Fin n, IsMinOn (qTilde i) univ θQ) :
    surrogateDissimilarity μg μq gTilde qTilde = 0 := by
  have hfg {φ : Fin n → α → ℝ} {θ0 : α} (h0 : ∀ i, IsMinOn (φ i) univ θ0) : funcGapVariance φ = 0 :=
    by rw [funcGapVariance_eq_expect_sub h0 (fun _ hθ ↦ expect_univ_le_expect_univ fun i ↦ h0 i hθ)]
       simp
  rw [surrogateDissimilarity_def, hfg hG, hfg hQ]; ring
section MainProjError
variable {Ω Θ : Type*} [Fintype Ω] [Nonempty Ω] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [CompleteSpace Θ] {n : ℕ} [NeZero n] {ℓCoord dℓCoord : Fin n → ℝ → ℝ}
  {f : Θ → EuclideanSpace ℝ (Fin n)} {Lf : ℝ≥0} {L η μg Lg μq : ℝ}

/-- Conditional projection error bound at outer iterate `θt` after `mt` inner GD steps. -/
theorem prop_proj_error_cond (hfLip : LipschitzWith Lf f) (hL : 0 < L) (hη : 0 < η)
    (hηL : η ≤ 1 / L) (hsmoothL : ∀ i : Fin n, HasLipschitzGrad L (ℓCoord i) (dℓCoord i))
    {θt : Θ} {gradGTilde : Fin n → Θ → Θ} (hμg : 0 < μg) (hLg : 0 < Lg)
    (hconvG : ∀ i, StrongConvexOn univ μg (stochTargetSurrogate ℓCoord dℓCoord f η (f θt) i))
    (hsmoothG : ∀ i, HasLipschitzGrad Lg (stochTargetSurrogate ℓCoord dℓCoord f η (f θt) i)
      (gradGTilde i)) (hμq : 0 < μq)
    (hconvQ : ∀ i, StrongConvexOn univ μq (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f θt) i))
    {θBar : Fin n → Θ} (hminQ : ∀ i, IsMinOn
      (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f θt) i) univ (θBar i))
    (hbdd : ∀ i : Fin n, BddBelow (sepCoordLoss ℓCoord i '' Set.range f))
    {θStar : Θ} (hStar : IsMinOn (sepTargetLoss ℓCoord) (Set.range f) (f θStar)) (mt : ℕ) :
    (𝔼 i : Fin n, (projError (f (innerGDLoop (gradGTilde i) (1 / Lg) mt θt)) (f (θBar i))) ^ 2) ≤
      (Lf : ℝ) ^ 2 * surrogateDissimilarity μg μq (stochTargetSurrogate ℓCoord dℓCoord f η (f θt))
        (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f θt)) +
      (4 * (Lf : ℝ) ^ 2 / μg) * (Real.exp (-(mt : ℝ) / (Lg / μg)) *
        ((sepTargetLoss ℓCoord (f θt) - sepTargetLoss ℓCoord (f θStar)) +
          targetOptGapNoise (Set.range f) (sepCoordLoss ℓCoord))) := by
  classical
  set gTilde := stochTargetSurrogate ℓCoord dℓCoord f η (f θt)
  have hexG (i : Fin n) := exists_isMinOn_of_strongConvexOn_of_hasLipschitzGrad hμg hLg
    (hconvG i) (hsmoothG i)
  let θTilde : Fin n → Θ := fun i ↦ (hexG i).choose
  have hmismatch := two_mul_expect_norm_minimizer_sub_sq_le_surrogateDissimilarity hμg hμq
    (fun θ ↦ by rw [expect_stochTargetSurrogate_eq, expect_stochAuxSurrogate_eq])
    hconvG hconvQ (fun i ↦ (hexG i).choose_spec) hminQ
  have hgap := expect_univ_le_expect_univ fun i : Fin n ↦ show gTilde i θt - gTilde i (θTilde i) ≤
      (sepCoordLoss ℓCoord i (f θt) - sepCoordLoss ℓCoord i (f θStar)) +
        (sepCoordLoss ℓCoord i (f θStar) - sInf (sepCoordLoss ℓCoord i '' Set.range f)) by
    have hself : gTilde i θt = sepCoordLoss ℓCoord i (f θt) := by
      simp [gTilde, stochTargetSurrogate_at_self]
    linarith [sepCoordLoss_le_stochTargetSurrogate f (hsmoothL i) hL hη hηL θt (θTilde i),
      csInf_le (hbdd i) ⟨f (θTilde i), mem_range_self _, rfl⟩]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib _ (fun i ↦ sepCoordLoss ℓCoord i (f θt)),
    ← sepTargetLoss_eq_expect, ← sepTargetLoss_eq_expect,
    expect_sepCoordLoss_sub_csInf_eq hStar] at hgap
  have h1 := expect_univ_le_expect_univ fun i ↦ norm_innerGDLoop_sub_bar_sq_le hμg hLg (hconvG i)
    (hsmoothG i) (hexG i).choose_spec mt θt (θBar i)
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect] at h1
  have hparam := h1.trans (add_le_add (mul_le_mul_of_nonneg_left hgap (by positivity)) hmismatch)
  have hlip : (𝔼 i, (projError (f (innerGDLoop (gradGTilde i) (1 / Lg) mt θt)) (f (θBar i))) ^ 2) ≤
      (Lf : ℝ) ^ 2 * 𝔼 i : Fin n, ‖innerGDLoop (gradGTilde i) (1 / Lg) mt θt - θBar i‖ ^ 2 := by
    rw [Finset.mul_expect]; refine expect_univ_le_expect_univ fun i ↦ ?_; rw [projError_apply]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (hfLip.norm_sub_le (innerGDLoop (gradGTilde i) (1 / Lg) mt θt) (θBar i)) 2
  exact (hlip.trans (mul_le_mul_of_nonneg_left hparam (sq_nonneg _))).trans_eq (by ring)

/-- Total-expectation projection error bound over a random outer iterate `θt : Ω → Θ`. -/
theorem prop_proj_error (hfLip : LipschitzWith Lf f) (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    (hsmoothL : ∀ i : Fin n, HasLipschitzGrad L (ℓCoord i) (dℓCoord i)) (θt : Ω → Θ)
    {gradGTilde : Ω → Fin n → Θ → Θ} (hμg : 0 < μg) (hLg : 0 < Lg)
    (hconvG : ∀ ω i, StrongConvexOn univ μg (stochTargetSurrogate ℓCoord dℓCoord f η (f (θt ω)) i))
    (hsmoothG : ∀ ω i, HasLipschitzGrad Lg (stochTargetSurrogate ℓCoord dℓCoord f η (f (θt ω)) i)
      (gradGTilde ω i)) (hμq : 0 < μq) (hconvQ : ∀ ω i,
      StrongConvexOn univ μq (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f (θt ω)) i))
    {θBar : Ω → Fin n → Θ} (hminQ : ∀ ω i,
      IsMinOn (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f (θt ω)) i) univ (θBar ω i))
    (hbdd : ∀ i : Fin n, BddBelow (sepCoordLoss ℓCoord i '' Set.range f))
    {θStar : Θ} (hStar : IsMinOn (sepTargetLoss ℓCoord) (Set.range f) (f θStar)) (mt : ℕ) :
    (𝔼 ω, 𝔼 i, (projError (f (innerGDLoop (gradGTilde ω i) (1 / Lg) mt (θt ω))) (f (θBar ω i))) ^ 2)
      ≤ (Lf : ℝ) ^ 2 * (𝔼 ω : Ω, surrogateDissimilarity μg μq
          (stochTargetSurrogate ℓCoord dℓCoord f η (f (θt ω)))
          (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f (θt ω)))) +
        (4 * (Lf : ℝ) ^ 2 / μg) * (Real.exp (-(mt : ℝ) / (Lg / μg)) *
          ((𝔼 ω : Ω, (sepTargetLoss ℓCoord (f (θt ω)) - sepTargetLoss ℓCoord (f θStar))) +
            targetOptGapNoise (Set.range f) (sepCoordLoss ℓCoord))) := by
  have hexp := expect_univ_le_expect_univ fun ω ↦ prop_proj_error_cond hfLip hL hη hηL hsmoothL
    hμg hLg (hconvG ω) (hsmoothG ω) hμq (hconvQ ω) (hminQ ω) hbdd hStar mt
  rwa [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, ← Finset.mul_expect,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at hexp

/-- Interpolation-regime corollary (`σ_z^2 = 0` and `ζ_t^2 = 0` at a common minimizer). -/
theorem prop_proj_error_interpolation (hfLip : LipschitzWith Lf f) (hL : 0 < L) (hη : 0 < η)
    (hηL : η ≤ 1 / L) (hsmoothL : ∀ i : Fin n, HasLipschitzGrad L (ℓCoord i) (dℓCoord i))
    (θt : Ω → Θ) {gradGTilde : Ω → Fin n → Θ → Θ} (hμg : 0 < μg) (hLg : 0 < Lg)
    (hconvG : ∀ ω i, StrongConvexOn univ μg (stochTargetSurrogate ℓCoord dℓCoord f η (f (θt ω)) i))
    (hsmoothG : ∀ ω i, HasLipschitzGrad Lg (stochTargetSurrogate ℓCoord dℓCoord f η (f (θt ω)) i)
      (gradGTilde ω i)) (hμq : 0 < μq) (hconvQ : ∀ ω i,
      StrongConvexOn univ μq (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f (θt ω)) i))
    {θG θQ : Ω → Θ} (hminG : ∀ ω i,
      IsMinOn (stochTargetSurrogate ℓCoord dℓCoord f η (f (θt ω)) i) univ (θG ω))
    (hminQ : ∀ ω i, IsMinOn (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f (θt ω)) i) univ (θQ ω))
    {θStar : Θ} (hInterp : ∀ i, IsMinOn (sepCoordLoss ℓCoord i) (Set.range f) (f θStar)) (mt : ℕ) :
    targetOptGapNoise (Set.range f) (sepCoordLoss ℓCoord) = 0 ∧
      (∀ ω : Ω, surrogateDissimilarity μg μq (stochTargetSurrogate ℓCoord dℓCoord f η (f (θt ω)))
        (stochAuxSurrogate ℓCoord dℓCoord f (η * n) (f (θt ω))) = 0) ∧
      (𝔼 ω, 𝔼 i, (projError (f (innerGDLoop (gradGTilde ω i) (1 / Lg) mt (θt ω))) (f (θQ ω))) ^ 2) ≤
        (4 * (Lf : ℝ) ^ 2 / μg) * (Real.exp (-(mt : ℝ) / (Lg / μg)) *
          𝔼 ω : Ω, (sepTargetLoss ℓCoord (f (θt ω)) - sepTargetLoss ℓCoord (f θStar))) := by
  have hσ0 := targetOptGapNoise_eq_zero_of_common_isMinOn hInterp
  have hζ0 := fun ω ↦ surrogateDissimilarity_eq_zero_of_common_isMinOn μg μq (hminG ω) (hminQ ω)
  have hbdd (i : Fin n) : BddBelow (sepCoordLoss ℓCoord i '' Set.range f) :=
    ⟨sepCoordLoss ℓCoord i (f θStar), by rintro _ ⟨z, hz, rfl⟩; exact hInterp i hz⟩
  have hStar : IsMinOn (sepTargetLoss ℓCoord) (Set.range f) (f θStar) := fun z hz ↦ by
    change sepTargetLoss ℓCoord (f θStar) ≤ sepTargetLoss ℓCoord z
    rw [sepTargetLoss_eq_expect, sepTargetLoss_eq_expect]
    exact expect_univ_le_expect_univ fun i ↦ hInterp i hz
  have hmain := prop_proj_error hfLip hL hη hηL hsmoothL θt hμg hLg hconvG hsmoothG hμq hconvQ
    (θBar := fun ω _ ↦ θQ ω) (fun ω i ↦ hminQ ω i) hbdd hStar mt
  simp only [hζ0, Finset.expect_const_zero, mul_zero, zero_add, hσ0, add_zero] at hmain
  exact ⟨hσ0, hζ0, hmain⟩
end MainProjError

/-! ### Two-quadratic lower bound and intended-domain two-sample witness -/
private lemma quad_real_strongConvex_smooth_isMinOn {a b c : ℝ} (ha : 0 < a) :
    StrongConvexOn univ (2 * a) (fun θ : ℝ ↦ a * θ ^ 2 + b * θ + c) ∧
      HasLipschitzGrad (2 * a) (fun θ : ℝ ↦ a * θ ^ 2 + b * θ + c) (fun θ ↦ 2 * a * θ + b) ∧
      ∀ θ : ℝ, IsMinOn (fun x : ℝ ↦ a * x ^ 2 + b * x + c) univ θ ↔ θ = -b / (2 * a) := by
  refine ⟨?_, ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩, fun θ ↦ ?_⟩
  · rw [strongConvexOn_iff_convex, show (fun x : ℝ ↦ (a * x ^ 2 + b * x + c) - 2 * a / 2 * ‖x‖ ^ 2)
      = fun x ↦ b * x + c by ext x; rw [Real.norm_eq_abs, sq_abs]; ring]
    exact ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ by
      simp only [smul_eq_mul]; linarith [congr_arg (· * c) huv]⟩
  · have hd : HasDerivAt (fun z : ℝ ↦ a * z ^ 2 + b * z + c) (2 * a * x + b) x :=
      ((((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const
        c).congr_deriv (by simp; ring)
    rwa [hasDerivAt_iff_hasFDerivAt, show ContinuousLinearMap.toSpanSingleton ℝ (2 * a * x + b) =
      innerSL ℝ (2 * a * x + b) by ext; simp] at hd
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, show 2 * a * x + b - (2 * a * y + b) = 2 * a * (x - y)
      by ring, abs_mul, abs_of_pos (by positivity)]
  · set θ₀ := -b / (2 * a)
    have hcomp (x : ℝ) : a * x ^ 2 + b * x + c = (c - b ^ 2 / (4 * a)) + a * (x - θ₀) ^ 2 := by
      dsimp [θ₀]; field_simp [ha.ne']; ring
    refine ⟨fun hmin ↦ ?_, fun hθ x _ ↦ ?_⟩
    · have hle : a * θ ^ 2 + b * θ + c ≤ a * θ₀ ^ 2 + b * θ₀ + c := hmin (mem_univ θ₀)
      rw [hcomp θ, hcomp θ₀, sub_self, zero_pow (by decide), mul_zero, add_zero] at hle
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) ha) (sq_nonneg _)))
    · subst hθ; change a * θ₀ ^ 2 + b * θ₀ + c ≤ a * x ^ 2 + b * x + c
      rw [hcomp θ₀, hcomp x, sub_self]; linarith [show 0 ≤ a * (x - θ₀) ^ 2 by positivity]
/-- Linear parameterization `f(θ) = (θ, 2 θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def ssoQuadLinearMap (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  θ • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2)
lemma ssoQuadLinearMap_def (θ : ℝ) :
    ssoQuadLinearMap θ = θ • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2) := by rfl
@[simp] theorem ssoQuadLinearMap_apply_zero (θ : ℝ) : ssoQuadLinearMap θ 0 = θ := by
  rw [ssoQuadLinearMap_def]; simp
@[simp] theorem ssoQuadLinearMap_apply_one (θ : ℝ) : ssoQuadLinearMap θ 1 = 2 * θ := by
  rw [ssoQuadLinearMap_def]; simp [mul_comm]
/-- Separable coordinate losses `ℓ_0(u) = (1/2)(u - 1)^2` and `ℓ_1(u) = (1/2)(u + 1/2)^2`. -/
def ssoQuadCoordLoss (i : Fin 2) (u : ℝ) : ℝ :=
  if i = 0 then 1 / 2 * (u - 1) ^ 2 else 1 / 2 * (u + 1 / 2) ^ 2
lemma ssoQuadCoordLoss_def (i : Fin 2) (u : ℝ) : ssoQuadCoordLoss i u =
    if i = 0 then 1 / 2 * (u - 1) ^ 2 else 1 / 2 * (u + 1 / 2) ^ 2 := by rfl
@[simp] theorem ssoQuadCoordLoss_zero (u : ℝ) : ssoQuadCoordLoss 0 u = 1 / 2 * (u - 1) ^ 2 := by rfl
@[simp] theorem ssoQuadCoordLoss_one (u : ℝ) : ssoQuadCoordLoss 1 u = 1 / 2 * (u + 1 / 2) ^ 2 := by
  rfl
/-- Coordinate derivatives `ℓ_0'(u) = u - 1` and `ℓ_1'(u) = u + 1 / 2`. -/
def ssoQuadCoordDeriv (i : Fin 2) (u : ℝ) : ℝ := if i = 0 then u - 1 else u + 1 / 2
lemma ssoQuadCoordDeriv_def (i : Fin 2) (u : ℝ) :
    ssoQuadCoordDeriv i u = if i = 0 then u - 1 else u + 1 / 2 := by rfl
@[simp] theorem ssoQuadCoordDeriv_zero (u : ℝ) : ssoQuadCoordDeriv 0 u = u - 1 := by rfl
@[simp] theorem ssoQuadCoordDeriv_one (u : ℝ) : ssoQuadCoordDeriv 1 u = u + 1 / 2 := by rfl
private lemma expect_fin_two (φ : Fin 2 → ℝ) : (𝔼 i : Fin 2, φ i) = (φ 0 + φ 1) / 2 := by
  rw [expect_univ_eq_inv_card_mul, Fintype.card_fin, Fin.sum_univ_two]; ring
private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
/-- Composite objective `sepTargetLoss ssoQuadCoordLoss (ssoQuadLinearMap θ) = 5/4 * θ^2 + 5/16`
with unique global minimizer `θStar = 0`. -/
theorem ssoQuadObjective_eq_and_isMinOn_iff (θ : ℝ) :
    sepTargetLoss ssoQuadCoordLoss (ssoQuadLinearMap θ) = 5 / 4 * θ ^ 2 + 5 / 16 ∧
      (IsMinOn (fun x ↦ sepTargetLoss ssoQuadCoordLoss (ssoQuadLinearMap x)) univ θ ↔ θ = 0) := by
  have heq (x : ℝ) : sepTargetLoss ssoQuadCoordLoss (ssoQuadLinearMap x) =
      5 / 4 * x ^ 2 + 0 * x + 5 / 16 := by rw [sepTargetLoss_def, expect_fin_two]; simp; ring
  refine ⟨by rw [heq θ]; ring, ?_⟩; simp only [heq]
  rw [(quad_real_strongConvex_smooth_isMinOn (a := 5 / 4) (b := 0) (c := 5 / 16)
    (by norm_num)).2.2]; norm_num
/-- Exact-minimization (`m_t = ∞`) one-step SSO update on `ssoQuadCoordLoss`. -/
def ssoQuadStep (η θt : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (1 - η) * θt + η else (1 - η) * θt - 1 / 4 * η
lemma ssoQuadStep_def (η θt : ℝ) (i : Fin 2) :
    ssoQuadStep η θt i = if i = 0 then (1 - η) * θt + η else (1 - η) * θt - 1 / 4 * η := by rfl
@[simp] theorem ssoQuadStep_zero (η θt : ℝ) : ssoQuadStep η θt 0 = (1 - η) * θt + η := by rfl
@[simp] theorem ssoQuadStep_one (η θt : ℝ) : ssoQuadStep η θt 1 = (1 - η) * θt - 1 / 4 * η := by rfl
/-- For `0 < η`, `ssoQuadStep η θt i` uniquely minimizes `stochTargetSurrogate` at sample `i`. -/
theorem isMinOn_stochTargetSurrogate_ssoQuad_iff {η : ℝ} (hη : 0 < η) (θt : ℝ) (i : Fin 2)
    (θ : ℝ) : IsMinOn (stochTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap η
      (ssoQuadLinearMap θt) i) univ θ ↔ θ = ssoQuadStep η θt i := by
  let w : ℝ := if i = 0 then 1 else 2
  have hw : 0 < w ^ 2 / (2 * η) := by rcases fin_two_cases i with rfl | rfl <;> simp [w, hη]
  rw [show stochTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap η
        (ssoQuadLinearMap θt) i = fun x ↦ w ^ 2 / (2 * η) * x ^ 2 +
          (w * ssoQuadCoordDeriv i (w * θt) - w ^ 2 * θt / η) * x + (ssoQuadCoordLoss i (w * θt) -
            w * θt * ssoQuadCoordDeriv i (w * θt) + w ^ 2 * θt ^ 2 / (2 * η)) by
      ext x; rcases fin_two_cases i with rfl | rfl <;>
        (rw [stochTargetSurrogate_def]; simp [w]; field_simp [hη.ne']; ring),
    (quad_real_strongConvex_smooth_isMinOn hw).2.2]
  rcases fin_two_cases i with rfl | rfl <;> (simp [w]; field_simp [hη.ne']; ring_nf)
/-- Conditional expectation of one exact-minimization step on the two-quadratic problem. -/
theorem expect_ssoQuadStep_eq (η θt : ℝ) :
    (𝔼 i : Fin 2, ssoQuadStep η θt i) = (1 - η) * θt + 3 / 8 * η := by
  rw [expect_fin_two, ssoQuadStep_zero, ssoQuadStep_one]; ring
/-- Non-commutativity of `argmin` with uniform expectation for `stochTargetSurrogate` (`0 < η`). -/
theorem expect_argmin_stochTargetSurrogate_ne_argmin_finiteSum {η : ℝ} (hη : 0 < η) :
    (∀ θ : ℝ, (𝔼 i : Fin 2, stochTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv
      ssoQuadLinearMap η (ssoQuadLinearMap 0) i θ) = finiteSumTargetSurrogate ssoQuadCoordLoss
        ssoQuadCoordDeriv ssoQuadLinearMap η (ssoQuadLinearMap 0) θ) ∧
      (∀ θ : ℝ, IsMinOn (finiteSumTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv
        ssoQuadLinearMap η (ssoQuadLinearMap 0)) univ θ ↔ θ = 0) ∧
      (∀ (i : Fin 2) (θ : ℝ), IsMinOn (stochTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv
        ssoQuadLinearMap η (ssoQuadLinearMap 0) i) univ θ ↔ θ = ssoQuadStep η 0 i) ∧
      (𝔼 i : Fin 2, ssoQuadStep η 0 i) ≠ 0 := by
  refine ⟨expect_stochTargetSurrogate_eq _ _ _ _ _, fun θ ↦ ?_,
    fun i θ ↦ isMinOn_stochTargetSurrogate_ssoQuad_iff hη 0 i θ,
    by rw [expect_ssoQuadStep_eq]; linarith⟩
  rw [show finiteSumTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap η
      (ssoQuadLinearMap 0) = fun x : ℝ ↦ (5 / (4 * η)) * x ^ 2 + 0 * x + 5 / 16 by
    ext x; rw [← expect_stochTargetSurrogate_eq, expect_fin_two, stochTargetSurrogate_def,
      stochTargetSurrogate_def]; simp; field_simp [hη.ne']; ring,
    (quad_real_strongConvex_smooth_isMinOn (by positivity)).2.2]; norm_num
/-- Exact-minimization (`m_t = ∞`) trajectory of SSO with step-sizes `η_t = c * α t`. -/
def ssoQuadSeq (c : ℝ) (α : ℕ → ℝ) (θ₁ : ℝ) : ∀ (T : ℕ), (Fin T → Fin 2) → ℝ
  | 0, _ => θ₁
  | t + 1, ω => ssoQuadStep (c * α t) (ssoQuadSeq c α θ₁ t (Fin.init ω)) (ω (Fin.last t))
@[simp] theorem ssoQuadSeq_zero (c : ℝ) (α : ℕ → ℝ) (θ₁ : ℝ) (ω : Fin 0 → Fin 2) :
    ssoQuadSeq c α θ₁ 0 ω = θ₁ := by rfl
@[simp] theorem ssoQuadSeq_succ (c : ℝ) (α : ℕ → ℝ) (θ₁ : ℝ) (t : ℕ)
    (ω : Fin (t + 1) → Fin 2) : ssoQuadSeq c α θ₁ (t + 1) ω =
      ssoQuadStep (c * α t) (ssoQuadSeq c α θ₁ t (Fin.init ω)) (ω (Fin.last t)) := by rfl
private lemma expect_pi_fin_succ {t : ℕ} (φ : (Fin (t + 1) → Fin 2) → ℝ) :
    (𝔼 ω : Fin (t + 1) → Fin 2, φ ω) = 𝔼 ω₀ : Fin t → Fin 2, 𝔼 i : Fin 2, φ (Fin.snoc ω₀ i) := by
  let e : Fin 2 × (Fin t → Fin 2) ≃ (Fin (t + 1) → Fin 2) := Fin.snocEquiv fun _ ↦ Fin 2
  have hsum : (∑ ω : Fin (t + 1) → Fin 2, φ ω) =
      ∑ ω₀ : Fin t → Fin 2, ∑ i : Fin 2, φ (Fin.snoc ω₀ i) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]; rfl
  simp only [expect_univ_eq_inv_card_mul, hsum, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]; rw [pow_succ]; push_cast; ring
/-- Closed-form expectation of `ssoQuadSeq` after `T` exact-SSO outer iterations. -/
theorem expect_ssoQuadSeq_eq (c : ℝ) (α : ℕ → ℝ) (θ₁ : ℝ) (T : ℕ) :
    (𝔼 ω : Fin T → Fin 2, ssoQuadSeq c α θ₁ T ω) =
      θ₁ * (∏ t ∈ Finset.range T, (1 - c * α t)) + 3 / 8 * ∑ t ∈ Finset.range T,
        (c * α t) * (∏ i ∈ Finset.Ico (t + 1) T, (1 - c * α i)) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [expect_pi_fin_succ]; have hstep (ω₀ : Fin t → Fin 2) :
        (𝔼 i : Fin 2, ssoQuadSeq c α θ₁ (t + 1) (Fin.snoc ω₀ i)) =
          (1 - c * α t) * ssoQuadSeq c α θ₁ t ω₀ + 3 / 8 * (c * α t) := by
      simp_rw [ssoQuadSeq_succ, Fin.init_snoc, Fin.snoc_last, expect_ssoQuadStep_eq]
    simp_rw [hstep]; rw [Finset.expect_add_distrib, ← Finset.mul_expect,
      Finset.expect_const Finset.univ_nonempty, ih, Finset.prod_range_succ, Finset.sum_range_succ,
      Finset.Ico_self, Finset.prod_empty, mul_one, show ∑ k ∈ Finset.range t,
          (c * α k) * (∏ i ∈ Finset.Ico (k + 1) (t + 1), (1 - c * α i)) = (1 - c * α t) *
            ∑ k ∈ Finset.range t, (c * α k) * (∏ i ∈ Finset.Ico (k + 1) t, (1 - c * α i)) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp hk)]; ring]; ring
/-- Exact-SSO (`m_t = ∞`) lower bound `𝔼_ω [θ_T - 0] ≥ min(θ₁, 3 / 8) > 0` for `c ∈ (0, 1]`. -/
theorem sso_quadratic_lower_bound {c : ℝ} {α : ℕ → ℝ} {θ₁ : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hα : ∀ t, 0 < α t) (hcα : ∀ t, c * α t ≤ 1) (hθ₁ : 0 < θ₁) (T : ℕ) :
    (∀ (t : ℕ) (ω : Fin (t + 1) → Fin 2), IsMinOn (stochTargetSurrogate ssoQuadCoordLoss
      ssoQuadCoordDeriv ssoQuadLinearMap (c * α t) (ssoQuadLinearMap (ssoQuadSeq c α θ₁ t
        (Fin.init ω))) (ω (Fin.last t))) univ (ssoQuadSeq c α θ₁ (t + 1) ω)) ∧
      0 < min θ₁ (3 / 8) ∧ min θ₁ (3 / 8) ≤ 𝔼 ω : Fin T → Fin 2, (ssoQuadSeq c α θ₁ T ω - 0) := by
  refine ⟨fun t ω ↦ by
      rw [isMinOn_stochTargetSurrogate_ssoQuad_iff (mul_pos hc.1 (hα t)), ssoQuadSeq_succ],
    lt_min hθ₁ (by norm_num), ?_⟩
  simp only [sub_zero]; rw [expect_ssoQuadSeq_eq]
  set P := ∏ t ∈ Finset.range T, (1 - c * α t)
  set S := ∑ t ∈ Finset.range T, (c * α t) * (∏ i ∈ Finset.Ico (t + 1) T, (1 - c * α i))
  have hPS : P + S = 1 := prod_one_sub_add_sum_mul_prod_range (fun t ↦ c * α t) T
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun t _ ↦ sub_nonneg.mpr (hcα t)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ ↦
    mul_nonneg (mul_pos hc.1 (hα t)).le (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hcα i))
  have hid : min θ₁ (3 / 8) = min θ₁ (3 / 8) * P + min θ₁ (3 / 8) * S := by
    linear_combination -min θ₁ (3 / 8) * hPS
  linarith [mul_le_mul_of_nonneg_right (min_le_left θ₁ (3 / 8)) hP0,
    mul_le_mul_of_nonneg_right (min_le_right θ₁ (3 / 8)) hS0]
/-- Gradient of `stochTargetSurrogate` at `η = 1 / 4` on the two-sample linear model. -/
def ssoQuadTargetSurrogateGrad (θt : ℝ) (i : Fin 2) (θ : ℝ) : ℝ :=
  if i = 0 then 4 * θ + (-3 * θt - 1) else 16 * θ + (-12 * θt + 1)
lemma ssoQuadTargetSurrogateGrad_def (θt : ℝ) (i : Fin 2) (θ : ℝ) : ssoQuadTargetSurrogateGrad θt i
    θ = if i = 0 then 4 * θ + (-3 * θt - 1) else 16 * θ + (-12 * θt + 1) := by rfl
/-- Minimizer of `stochAuxSurrogate` at `η' = 1 / 2` on the two-sample linear model. -/
def ssoQuadAuxMinimizer (θt : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (9 * θt + 1) / 10 else (6 * θt - 1) / 10
lemma ssoQuadAuxMinimizer_def (θt : ℝ) (i : Fin 2) : ssoQuadAuxMinimizer θt i =
    if i = 0 then (9 * θt + 1) / 10 else (6 * θt - 1) / 10 := by rfl
/-- Intended-domain witness instantiating `prop_proj_error_cond` at `η = 1 / 4` with `Lf = √5 > 0`,
`μg = 4`, `Lg = 16`, `μq = 10`, and `targetGradNoiseSq = 5 / 16 > 0`. -/
theorem prop_proj_error_two_sample_witness (θt : ℝ) (mt : ℕ) :
    let Lf := Real.toNNReal (Real.sqrt 5)
    0 < (Lf : ℝ) ∧ targetGradNoiseSq (sepTargetGrad ssoQuadCoordDeriv)
        (sepCoordGrad ssoQuadCoordDeriv) (ssoQuadLinearMap 0) = 5 / 16 ∧
      (𝔼 i : Fin 2, (projError (ssoQuadLinearMap (innerGDLoop (ssoQuadTargetSurrogateGrad θt i)
          (1 / 16) mt θt)) (ssoQuadLinearMap (ssoQuadAuxMinimizer θt i))) ^ 2) ≤
        (Lf : ℝ) ^ 2 * surrogateDissimilarity 4 10
          (stochTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap (1 / 4)
            (ssoQuadLinearMap θt)) (stochAuxSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv
            ssoQuadLinearMap ((1 / 4 : ℝ) * ((2 : ℕ) : ℝ)) (ssoQuadLinearMap θt)) +
        (4 * (Lf : ℝ) ^ 2 / 4) * (Real.exp (-(mt : ℝ) / (16 / 4)) *
          ((sepTargetLoss ssoQuadCoordLoss (ssoQuadLinearMap θt) -
            sepTargetLoss ssoQuadCoordLoss (ssoQuadLinearMap 0)) +
            targetOptGapNoise (Set.range ssoQuadLinearMap) (sepCoordLoss ssoQuadCoordLoss))) := by
  intro Lf; have hv : ‖(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2 :
      EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp; norm_num
  have hlip : LipschitzWith Lf ssoQuadLinearMap := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg 5),
      ssoQuadLinearMap_def, ssoQuadLinearMap_def, ← sub_smul, norm_smul, hv, mul_comm]
  have hsmoothL (i : Fin 2) : HasLipschitzGrad 1 (ssoQuadCoordLoss i) (ssoQuadCoordDeriv i) := by
    let s : ℝ := if i = 0 then 1 else -(1 / 2)
    have hq := (quad_real_strongConvex_smooth_isMinOn (a := 1 / 2) (b := -s)
      (c := 1 / 2 * s ^ 2) (by norm_num)).2.1; rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hq
    rwa [show ssoQuadCoordLoss i = fun u ↦ 1 / 2 * u ^ 2 + (-s) * u + 1 / 2 * s ^ 2 by
        ext u; rcases fin_two_cases i with rfl | rfl <;> (simp [s]; ring),
      show ssoQuadCoordDeriv i = fun u ↦ 1 * u + (-s) by
        ext u; rcases fin_two_cases i with rfl | rfl <;> simp [s, sub_eq_add_neg]]
  have hbdd (i : Fin 2) :
      BddBelow (sepCoordLoss ssoQuadCoordLoss i '' Set.range ssoQuadLinearMap) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; rcases fin_two_cases i with rfl | rfl <;>
      simp only [sepCoordLoss_apply, ssoQuadCoordLoss_zero, ssoQuadCoordLoss_one] <;> positivity⟩
  have hStar : IsMinOn (sepTargetLoss ssoQuadCoordLoss) (Set.range ssoQuadLinearMap)
      (ssoQuadLinearMap 0) := by
    rintro _ ⟨θ, rfl⟩; change sepTargetLoss ssoQuadCoordLoss (ssoQuadLinearMap 0) ≤
      sepTargetLoss ssoQuadCoordLoss (ssoQuadLinearMap θ)
    rw [(ssoQuadObjective_eq_and_isMinOn_iff 0).1, (ssoQuadObjective_eq_and_isMinOn_iff θ).1]
    linarith [show 0 ≤ 5 / 4 * θ ^ 2 by positivity]
  have hnoise : targetGradNoiseSq (sepTargetGrad ssoQuadCoordDeriv) (sepCoordGrad ssoQuadCoordDeriv)
      (ssoQuadLinearMap 0) = 5 / 16 := by
    rw [targetGradNoiseSq_def, expect_fin_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp only [sepTargetGrad_def, Fin.sum_univ_two,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rw [sepCoordGrad_apply_same, sepCoordGrad_apply_same,
      sepCoordGrad_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      sepCoordGrad_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]; simp; norm_num
  have hsurr (i : Fin 2) :
      StrongConvexOn univ 4 (stochTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv
        ssoQuadLinearMap (1 / 4) (ssoQuadLinearMap θt) i) ∧
      HasLipschitzGrad 16 (stochTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap
        (1 / 4) (ssoQuadLinearMap θt) i) (ssoQuadTargetSurrogateGrad θt i) ∧
      StrongConvexOn univ 10 (stochAuxSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap
        ((1 / 4 : ℝ) * ((2 : ℕ) : ℝ)) (ssoQuadLinearMap θt) i) ∧
      IsMinOn (stochAuxSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap
        ((1 / 4 : ℝ) * ((2 : ℕ) : ℝ)) (ssoQuadLinearMap θt) i) univ (ssoQuadAuxMinimizer θt i) := by
    let aG : ℝ := if i = 0 then 2 else 8; let bG : ℝ := if i = 0 then -3 * θt - 1 else -12 * θt + 1
    let cG : ℝ := if i = 0 then 3 / 2 * θt ^ 2 + 1 / 2 else 6 * θt ^ 2 + 1 / 8
    let bQ : ℝ := if i = 0 then -9 * θt - 1 else -6 * θt + 1
    let cQ : ℝ := if i = 0 then 9 / 2 * θt ^ 2 + 1 / 2 else 3 * θt ^ 2 + 1 / 8
    have hG := quad_real_strongConvex_smooth_isMinOn (a := aG) (b := bG) (c := cG)
      (by rcases fin_two_cases i with rfl | rfl <;> simp [aG])
    have hQ := quad_real_strongConvex_smooth_isMinOn (a := 5) (b := bQ) (c := cQ) (by norm_num)
    rw [show stochTargetSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap (1 / 4)
          (ssoQuadLinearMap θt) i = fun θ ↦ aG * θ ^ 2 + bG * θ + cG by
        ext θ; rcases fin_two_cases i with rfl | rfl <;>
          (rw [stochTargetSurrogate_def]; simp [aG, bG, cG]; ring),
      show ssoQuadTargetSurrogateGrad θt i = fun θ ↦ 2 * aG * θ + bG by
        ext θ; rw [ssoQuadTargetSurrogateGrad_def]; rcases fin_two_cases i with rfl | rfl <;>
          (dsimp [aG, bG]; ring),
      show stochAuxSurrogate ssoQuadCoordLoss ssoQuadCoordDeriv ssoQuadLinearMap
          ((1 / 4 : ℝ) * ((2 : ℕ) : ℝ)) (ssoQuadLinearMap θt) i = fun θ ↦ 5 * θ ^ 2 + bQ * θ + cQ by
        ext θ; rw [stochAuxSurrogate_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        rcases fin_two_cases i with rfl | rfl <;> (simp [bQ, cQ, Real.norm_eq_abs, sq_abs]; ring)]
    exact ⟨hG.1.mono (by rcases fin_two_cases i with rfl | rfl <;> simp [aG] <;> norm_num),
      hG.2.1.mono (by rcases fin_two_cases i with rfl | rfl <;> simp [aG] <;> norm_num),
      hQ.1.mono (by norm_num), by rw [hQ.2.2, ssoQuadAuxMinimizer_def]
                                  rcases fin_two_cases i with rfl | rfl <;> (simp [bQ]; ring)⟩
  exact ⟨by rw [Real.coe_toNNReal _ (Real.sqrt_nonneg 5)]; exact Real.sqrt_pos.mpr (by norm_num),
    hnoise, prop_proj_error_cond hlip zero_lt_one (by norm_num) (by norm_num) hsmoothL (by norm_num)
      (by norm_num) (fun i ↦ (hsurr i).1) (fun i ↦ (hsurr i).2.1) (by norm_num)
      (fun i ↦ (hsurr i).2.2.1) (fun i ↦ (hsurr i).2.2.2) hbdd hStar mt⟩
end Papers.arxiv_2302_02607
