module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some generalizations of
   Hadamard's inversion theorem beyond differentiability", arXiv:2309.12277v1,
   https://arxiv.org/abs/2309.12277v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Papers.arxiv_2309_12277.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2309_12277.CoderivativeRegularity
import Papers.arxiv_2309_12277.Section2A

/-!
# Section 1: Introductory Example, Pourciau's Theorem, and Hadamard's Theorem

Formalization of Section 1 (`Pall2.tex:162-290`) of Amos Uderzo, *"On some generalizations of
Hadamard's inversion theorem beyond differentiability"* (`arXiv:2309.12277`, `Pall2.tex`):

1. **Introductory Example (`Pall2.tex:175-191`)**: `introExampleFun`, sending rationals to `x` and
   irrationals to `-x`. We prove that `introExampleFun` is an involution (hence globally
   invertible with inverse equal to itself), continuous exclusively at `0`, and nowhere
   differentiable on `ℝ`.
2. **Pourciau's Inversion Theorem (`thm:Pourciau`, `Pall2.tex:266-290`)**: every locally Lipschitz
   mapping `f : E → E` on a finite-dimensional real inner product space whose Clarke generalized
   Jacobians consist of bijective operators with uniformly `κ`-bounded inverses is a global
   homeomorphism with `κ`-Lipschitz inverse
   (`pourciau_inversion`, `pourciau_inversion_homeomorph`).
3. **Hadamard's Inversion Theorem (`thm:Hadamard`, `Pall2.tex:212-235`)**: derived from Pourciau's
   theorem together with the $C^1$ collapse of the Clarke generalized Jacobian and the local
   inverse derivative theorem, yielding a global $C^1$ diffeomorphism (`hadamard_inversion`).

## Main declarations

- `Papers.«arxiv-2309.12277».introExampleFun`, `introExampleFun_eq_indicator`,
  `introExampleFun_involutive`, `introExampleFun_left_right_inverse`, `introExampleFun_bijective`,
  `continuousAt_introExampleFun_iff`, `not_differentiableAt_introExampleFun`
- `Papers.«arxiv-2309.12277».locallyLipschitzAt_iff_lipBound_lt_top`
- `Papers.«arxiv-2309.12277».pourciau_inversion`,
  `Papers.«arxiv-2309.12277».pourciau_inversion_homeomorph`
- `Papers.«arxiv-2309.12277».hadamard_inversion`

## Source correspondence

Corresponds to the Introductory Example (`Pall2.tex:175-191`), Theorem `\ref{thm:Hadamard}`
(`Pall2.tex:212-235`), the local Lipschitz modulus characterization (`in:Lipcondef`,
`Pall2.tex:245-253`), and Theorem `\ref{thm:Pourciau}` (`Pall2.tex:266-290`) of
`Pall2.tex` (`arXiv:2309.12277`).
-/

public section

open Filter Metric Set
open scoped Topology NNReal

namespace Papers.arxiv_2309_12277

/-! ### 1. Introductory Example (`Pall2.tex:175-191`) -/

section IntroExample

/-- Introductory example mapping `f : ℝ → ℝ` sending rationals to `x` and irrationals to `-x`
(`Pall2.tex:175-185`). -/
noncomputable def introExampleFun (x : ℝ) : ℝ :=
  @ite _ (x ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) x (-x)

theorem introExampleFun_def (x : ℝ) :
    introExampleFun x =
      @ite _ (x ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) x (-x) := by
  rfl

@[simp]
theorem introExampleFun_apply_rat {x : ℝ} (hx : x ∈ Set.range ((↑) : ℚ → ℝ)) :
    introExampleFun x = x := by
  rw [introExampleFun_def]
  split_ifs
  rfl

@[simp]
theorem introExampleFun_apply_irrat {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) :
    introExampleFun x = -x := by
  rw [introExampleFun_def]
  split_ifs
  rfl

theorem introExampleFun_zero : introExampleFun 0 = 0 :=
  introExampleFun_apply_rat ⟨0, Rat.cast_zero⟩

/-- Indicator-function representation `x * χ_ℚ(x) - x * χ_{ℝ \ ℚ}(x)` of `introExampleFun`
(`Pall2.tex:178`). -/
theorem introExampleFun_eq_indicator (x : ℝ) :
    introExampleFun x =
      x * (Set.range ((↑) : ℚ → ℝ)).indicator (fun _ ↦ (1 : ℝ)) x -
        x * (Set.range ((↑) : ℚ → ℝ))ᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · simp [hx]
  · simp [hx]

/-- `introExampleFun` is an involution on `ℝ`, hence globally invertible with inverse equal to
itself (`Pall2.tex:188-190`). -/
@[simp]
theorem introExampleFun_involutive (x : ℝ) : introExampleFun (introExampleFun x) = x := by
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [introExampleFun_apply_rat hx, introExampleFun_apply_rat hx]
  · have hneg : -x ∉ Set.range ((↑) : ℚ → ℝ) := by
      rintro ⟨q, hq⟩
      exact hx ⟨-q, by push_cast; linarith⟩
    rw [introExampleFun_apply_irrat hx, introExampleFun_apply_irrat hneg, neg_neg]

/-- `introExampleFun` is both a global left inverse and a global right inverse to itself
(`Pall2.tex:188-190`). -/
theorem introExampleFun_left_right_inverse :
    Function.LeftInverse introExampleFun introExampleFun ∧
      Function.RightInverse introExampleFun introExampleFun :=
  ⟨introExampleFun_involutive, introExampleFun_involutive⟩

/-- Global bijectivity of `introExampleFun` (`Pall2.tex:188-190`). -/
theorem introExampleFun_bijective : Function.Bijective introExampleFun :=
  Function.Involutive.bijective introExampleFun_involutive

private lemma abs_introExampleFun (x : ℝ) : |introExampleFun x| = |x| := by
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · simp [hx]
  · simp [hx]

/-- `introExampleFun` is continuous at `x : ℝ` if and only if `x = 0` (`Pall2.tex:187-188`). -/
@[simp]
theorem continuousAt_introExampleFun_iff {x : ℝ} :
    ContinuousAt introExampleFun x ↔ x = 0 := by
  constructor
  · intro hc
    by_contra hx0
    have hpos : 0 < |x| / 2 := half_pos (abs_pos.mpr hx0)
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hc (|x| / 2) hpos
    let δ' : ℝ := min δ (|x| / 2)
    have hδ' : 0 < δ' := lt_min hδ hpos
    by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
    · obtain ⟨y, hy_irr, hy_lo, hy_hi⟩ :=
        exists_irrational_btwn (by linarith : x - δ' < x + δ')
      have hy_dist : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left δ (|x| / 2)], by linarith [min_le_left δ (|x| / 2)]⟩
      have hfy_dist := hcont hy_dist
      rw [Real.dist_eq, introExampleFun_apply_rat hx,
        introExampleFun_apply_irrat hy_irr] at hfy_dist
      have hyx_bd : |y - x| < |x| / 2 := by
        rw [abs_lt]
        exact ⟨by linarith [min_le_right δ (|x| / 2)], by linarith [min_le_right δ (|x| / 2)]⟩
      have htri : |2 * x| - |y - x| ≤ |-y - x| := by
        have heq : 2 * x = -((y - x) + (-y - x)) := by ring
        have h1 : |2 * x| ≤ |y - x| + |-y - x| := by
          calc |2 * x| = |-((y - x) + (-y - x))| := by rw [heq]
            _ = |(y - x) + (-y - x)| := abs_neg _
            _ ≤ |y - x| + |-y - x| := abs_add_le _ _
        linarith
      rw [abs_mul, Nat.abs_ofNat] at htri
      linarith
    · obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (by linarith : x - δ' < x + δ')
      have hq_dist : dist (q : ℝ) x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left δ (|x| / 2)], by linarith [min_le_left δ (|x| / 2)]⟩
      have hfq_dist := hcont hq_dist
      rw [Real.dist_eq, introExampleFun_apply_irrat hx,
        introExampleFun_apply_rat ⟨q, rfl⟩] at hfq_dist
      have hqx_bd : |(q : ℝ) - x| < |x| / 2 := by
        rw [abs_lt]
        exact ⟨by linarith [min_le_right δ (|x| / 2)], by linarith [min_le_right δ (|x| / 2)]⟩
      have htri : |2 * x| - |(q : ℝ) - x| ≤ |(q : ℝ) - -x| := by
        have heq : 2 * x = ((q : ℝ) - -x) - ((q : ℝ) - x) := by ring
        have h1 : |2 * x| ≤ |(q : ℝ) - -x| + |(q : ℝ) - x| := by
          calc |2 * x| = |((q : ℝ) - -x) - ((q : ℝ) - x)| := by rw [heq]
            _ ≤ |(q : ℝ) - -x| + |(q : ℝ) - x| := abs_sub _ _
        linarith
      rw [abs_mul, Nat.abs_ofNat] at htri
      linarith
  · rintro rfl
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    simpa [Real.dist_eq, abs_introExampleFun] using hy

/-- `introExampleFun` is nowhere differentiable on `ℝ` (`Pall2.tex:187`). -/
theorem not_differentiableAt_introExampleFun (x : ℝ) :
    ¬ DifferentiableAt ℝ introExampleFun x := by
  intro hdiff
  have hx0 : x = 0 := continuousAt_introExampleFun_iff.mp hdiff.continuousAt
  subst hx0
  obtain ⟨δ, hδ, hsl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt) (1 / 2) (by norm_num)
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hδ
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hq_dist : dist (q : ℝ) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hq_pos]
    exact hq_lt
  have h1 : |1 - deriv introExampleFun 0| < 1 / 2 := by
    have hs := hsl hq_ne hq_dist
    rw [Real.dist_eq, slope_def_field, sub_zero, introExampleFun_zero, sub_zero,
      introExampleFun_apply_rat ⟨q, rfl⟩, div_self hq_ne] at hs
    exact hs
  obtain ⟨y, hy_irr, hy_pos, hy_lt⟩ := exists_irrational_btwn hδ
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hy_dist : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
    exact hy_lt
  have h2 : |-1 - deriv introExampleFun 0| < 1 / 2 := by
    have hs := hsl hy_ne hy_dist
    rw [Real.dist_eq, slope_def_field, sub_zero, introExampleFun_zero, sub_zero,
      introExampleFun_apply_irrat hy_irr, neg_div, div_self hy_ne] at hs
    exact hs
  have htri : |(2 : ℝ)| ≤ |1 - deriv introExampleFun 0| + |-1 - deriv introExampleFun 0| := by
    calc |(2 : ℝ)| = |(1 - deriv introExampleFun 0) - (-1 - deriv introExampleFun 0)| := by
          norm_num
      _ ≤ |1 - deriv introExampleFun 0| + |-1 - deriv introExampleFun 0| := abs_sub _ _
  norm_num at htri
  linarith

end IntroExample

/-! ### 2. Pourciau's Inversion Theorem (`thm:Pourciau`, `Pall2.tex:266-290`) -/

section PourciauTheorem

/-- Equivalence between `VariationalAnalysis.LocallyLipschitzAt f xBar` and finite local
Lipschitz modulus `lipBound f xBar < ⊤` (`Pall2.tex:245-253`). -/
theorem locallyLipschitzAt_iff_lipBound_lt_top {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F} {xBar : E} :
    VariationalAnalysis.LocallyLipschitzAt f xBar ↔ lipBound f xBar < ⊤ := by
  rw [VariationalAnalysis.locallyLipschitzAt_iff, lipBound_lt_top_iff]
  constructor
  · rintro ⟨K, U, hU, hlip⟩
    refine ⟨(K : ℝ), isLocallyLipschitzWithAt_iff.mpr
      ⟨K.coe_nonneg, U, hU, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩⟩
    simpa [dist_eq_norm] using hlip.dist_le_mul x₁ hx₁ x₂ hx₂
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨hℓ0, U, hU, hlip⟩ := isLocallyLipschitzWithAt_iff.mp hℓ
    refine ⟨⟨ℓ, hℓ0⟩, U, hU, lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x₁ hx₁ x₂ hx₂

/-- **Pourciau's inversion theorem** (`Pall2.tex:266-290`): if `f : E → E` on a finite-dimensional
real inner product space is locally Lipschitz everywhere, every element `M ∈ clarkeJacobian f x`
is bijective, and every right inverse of `M` has operator norm at most `κ > 0`, then `f` admits
a global `κ`-Lipschitz inverse `finv : E → E`. -/
theorem pourciau_inversion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {κ : ℝ} (hκ : 0 < κ)
    (hlip : ∀ x : E, VariationalAnalysis.LocallyLipschitzAt f x)
    (hmax : ∀ x : E, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x, Function.Bijective M)
    (hbd : ∀ x : E, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x,
      ∀ M_inv : E →L[ℝ] E, M.comp M_inv = ContinuousLinearMap.id ℝ E → ‖M_inv‖ ≤ κ) :
    ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      LipschitzWith (Real.toNNReal κ) finv := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun x ↦ (hlip x).continuousAt
  have hf_inj : isLocallyInjective f := isLocallyInjective_iff.mpr fun x ↦ by
    obtain ⟨r, hr, _, _, _, _, hinj, _⟩ :=
      (hlip x).clarke_inverse_function rfl (hmax x)
    exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, hinj⟩
  have hrightInv : ∀ x : E, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x,
      ∃ M_inv : E →L[ℝ] E, M.comp M_inv = ContinuousLinearMap.id ℝ E ∧ ‖M_inv‖ ≤ κ := by
    intro x M hM
    let e : E ≃L[ℝ] E :=
      (LinearEquiv.ofBijective M.toLinearMap (hmax x M hM)).toContinuousLinearEquiv
    have hcomp : M.comp (e.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      ext v
      exact e.apply_symm_apply v
    exact ⟨(e.symm : E →L[ℝ] E), hcomp, hbd x M hM (e.symm : E →L[ℝ] E) hcomp⟩
  have hcoder : ∀ z ∈ Set.univ, ∀ w ∈ Metric.sphere (0 : E) 1,
      ∀ u ∈ VariationalAnalysis.innerRegularCoderivative (fun t ↦ {f t}) z (f z) w,
        κ⁻¹ ≤ ‖u‖ := fun z _ w hw u hu ↦
    inv_le_norm_of_mem_innerRegularCoderivative_of_clarkeJacobian_rightInv
      (hlip z) hw hκ (hrightInv z) hu
  have hcov_rate : ∀ {α : ℝ}, 0 < α → α < κ⁻¹ → ∀ x : E, coveringAt α f x := by
    intro α hα_pos hα_lt x
    have hopen : isLinearlyOpenAtRateAround α f x :=
      isLinearlyOpenAtRateAround_of_innerRegularCoderivative_bound
        Filter.univ_mem hf_cont.continuousOn (inv_pos.2 hκ) hcoder hα_pos hα_lt
    exact coveringAt_of_isLinearlyOpenAtRateAround
      ⟨Set.univ, Filter.univ_mem, hf_cont.continuousOn⟩ hopen
  have hα0_pos : 0 < κ⁻¹ / 2 := half_pos (inv_pos.2 hκ)
  have hα0_lt : κ⁻¹ / 2 < κ⁻¹ := half_lt_self (inv_pos.2 hκ)
  obtain ⟨finv, hleft, hright, _⟩ :=
    globallyInvertible_of_continuous_locallyInjective_coveringAt
      hf_cont hf_inj (hcov_rate hα0_pos hα0_lt)
  refine ⟨finv, hleft, hright, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.coe_toNNReal κ hκ.le]
  by_cases hy : y₁ = y₂
  · simp [hy]
  · have hdist_pos : 0 < dist y₁ y₂ := dist_pos.2 hy
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let c : ℝ := κ + ε / dist y₁ y₂
    have hc_gt : κ < c := lt_add_of_pos_right κ (div_pos hε hdist_pos)
    have hc_pos : 0 < c := hκ.trans hc_gt
    have hcinv_pos : 0 < c⁻¹ := inv_pos.2 hc_pos
    have hcinv_lt : c⁻¹ < κ⁻¹ := (inv_lt_inv₀ hc_pos hκ).2 hc_gt
    obtain ⟨finv', hleft', hright', hlip'⟩ :=
      globallyInvertible_of_continuous_locallyInjective_coveringAt
        hf_cont hf_inj (hcov_rate hcinv_pos hcinv_lt)
    have hfinv_eq : finv' = finv := funext fun y ↦ by
      calc finv' y = finv (f (finv' y)) := (hleft (finv' y)).symm
        _ = finv y := by rw [hright' y]
    have hbd_c := hlip'.dist_le_mul y₁ y₂
    rw [hfinv_eq, Real.coe_toNNReal (c⁻¹)⁻¹ (inv_nonneg.2 hcinv_pos.le), inv_inv] at hbd_c
    calc dist (finv y₁) (finv y₂) ≤ c * dist y₁ y₂ := hbd_c
      _ = κ * dist y₁ y₂ + ε := by
          dsimp [c]; rw [add_mul, div_mul_cancel₀ ε hdist_pos.ne']

/-- Homeomorphism form of Pourciau's inversion theorem (`Pall2.tex:266-290`): under the hypotheses
of `pourciau_inversion`, `f` defines a global homeomorphism `E ≃ₜ E` with `κ`-Lipschitz inverse.
-/
theorem pourciau_inversion_homeomorph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {κ : ℝ} (hκ : 0 < κ)
    (hlip : ∀ x : E, VariationalAnalysis.LocallyLipschitzAt f x)
    (hmax : ∀ x : E, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x, Function.Bijective M)
    (hbd : ∀ x : E, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x,
      ∀ M_inv : E →L[ℝ] E, M.comp M_inv = ContinuousLinearMap.id ℝ E → ‖M_inv‖ ≤ κ) :
    ∃ e : E ≃ₜ E, (e : E → E) = f ∧ LipschitzWith (Real.toNNReal κ) e.symm := by
  obtain ⟨finv, hleft, hright, hlip_inv⟩ := pourciau_inversion hκ hlip hmax hbd
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hlip x).continuousAt
  exact ⟨⟨⟨f, finv, hleft, hright⟩, hf_cont, hlip_inv.continuous⟩, rfl, hlip_inv⟩

end PourciauTheorem

/-! ### 3. Hadamard's Inversion Theorem (`thm:Hadamard`, `Pall2.tex:212-235`) -/

section HadamardTheorem

/-- **Hadamard's inversion theorem** (`Pall2.tex:212-235`): if `f : E → E` on a finite-dimensional
real inner product space is `C^1`, has bijective Fréchet derivative everywhere, and has uniformly
bounded derivative inverses `‖(fderiv ℝ f x)⁻¹‖ ≤ κ`, then `f` admits a global `C^1` inverse
`finv : E → E`. -/
theorem hadamard_inversion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (hc1 : ContDiff ℝ 1 f)
    (hinv : ∀ x : E, Function.Bijective (fderiv ℝ f x))
    (hbd : ∃ κ : ℝ, 0 < κ ∧ ∀ x : E, ∀ M_inv : E →L[ℝ] E,
      (fderiv ℝ f x).comp M_inv = ContinuousLinearMap.id ℝ E → ‖M_inv‖ ≤ κ) :
    ∃ finv : E → E, Function.LeftInverse finv f ∧ Function.RightInverse finv f ∧
      Differentiable ℝ finv ∧ ContDiff ℝ 1 finv := by
  obtain ⟨κ, hκ, hbd_κ⟩ := hbd
  have hlip : ∀ x : E, VariationalAnalysis.LocallyLipschitzAt f x :=
    fun x ↦ (hc1.contDiffAt (x := x)).locallyLipschitzAt
  have hcj : ∀ x : E, VariationalAnalysis.clarkeJacobian f x = {fderiv ℝ f x} :=
    fun x ↦ (hc1.contDiffAt (x := x)).clarkeJacobian_eq_singleton
  have hmax : ∀ x : E, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x, Function.Bijective M := by
    intro x M hM
    rw [hcj x, Set.mem_singleton_iff] at hM
    rw [hM]
    exact hinv x
  have hbd' : ∀ x : E, ∀ M ∈ VariationalAnalysis.clarkeJacobian f x,
      ∀ M_inv : E →L[ℝ] E, M.comp M_inv = ContinuousLinearMap.id ℝ E → ‖M_inv‖ ≤ κ := by
    intro x M hM M_inv hcomp
    rw [hcj x, Set.mem_singleton_iff] at hM
    subst hM
    exact hbd_κ x M_inv hcomp
  obtain ⟨finv, hleft, hright, hlip_inv⟩ := pourciau_inversion hκ hlip hmax hbd'
  have hcont_inv : Continuous finv := hlip_inv.continuous
  have hdiff_inv : Differentiable ℝ finv := fun y ↦ by
    let x : E := finv y
    let e : E ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap (hinv x)).toContinuousLinearEquiv
    have hf_deriv : HasFDerivAt f (e : E →L[ℝ] E) x :=
      (hc1.differentiable one_ne_zero x).hasFDerivAt
    exact (HasFDerivAt.of_local_left_inverse hcont_inv.continuousAt hf_deriv
      (Filter.Eventually.of_forall hright)).differentiableAt
  have hc1_inv : ContDiff ℝ 1 finv := contDiff_iff_contDiffAt.2 fun y ↦ by
    let x : E := finv y
    let e : E ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap (hinv x)).toContinuousLinearEquiv
    have hca : ContDiffAt ℝ 1 f x := hc1.contDiffAt
    have hf_deriv : HasFDerivAt f (e : E →L[ℝ] E) x :=
      (hc1.differentiable one_ne_zero x).hasFDerivAt
    have hlocal : ContDiffAt ℝ 1 (hca.localInverse hf_deriv one_ne_zero) (f x) :=
      hca.to_localInverse hf_deriv one_ne_zero
    have hev : ∀ᶠ z in 𝓝 (f x), finv z = hca.localInverse hf_deriv one_ne_zero z :=
      (hca.hasStrictFDerivAt hf_deriv one_ne_zero).localInverse_unique
        (Filter.Eventually.of_forall hleft)
    rw [hright y] at hlocal hev
    exact hlocal.congr_of_eventuallyEq hev
  exact ⟨finv, hleft, hright, hdiff_inv, hc1_inv⟩

end HadamardTheorem

end Papers.arxiv_2309_12277
