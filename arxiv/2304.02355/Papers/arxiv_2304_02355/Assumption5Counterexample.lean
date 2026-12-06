module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2304_02355.MixedStrategy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2304_02355.GaussianGrowth

/-!
# Formal Counterexamples to Literal Assumption 5

Formal counterexamples demonstrating why literal Assumption 5 (`HasTwiceDiffPseudoGrad`,
`ECC2024_Arxiv.tex` L455–458) in Section IV of Tatarenko and Kamgarpour (`arXiv:2304.02355v2`)
neither implies global or local Lipschitz continuity of the pseudo-gradient Jacobian nor suffices
for the uniform `O(σ^2)` mixed-strategy perturbation bound in Proposition 1:

1. **Failure of global Jacobian Lipschitzness under `C^2` regularity**: the 1-player polynomial
   game `quarticGameCost` (`J_0(x) = x^4 + x^2` on `[-1, 1]`) satisfies `IsCompactConvexGame`,
   `IsStronglyVariationallyStableOn` (`ν = 2`, `a^* = 0`), `HasSubGaussianExpGrowth`,
   `HasC2PseudoGrad`, and `HasTwiceDiffPseudoGrad`, yet `fderiv ℝ (costPseudoGradient J)`
   (`12 x^2 + 2`) is not globally Lipschitz on `JointAction 1 1`.
2. **Failure of local Jacobian Lipschitzness and of the uniform `O(σ^2)` smoothing bound under
   mere twice differentiability**: the 1-player oscillatory game `oscTwiceDiffCost`
   (`J_0(x) = 50 x^2 + 2 x^8 + x^8 sin(x^{-2})` on `[-1, 1]`) satisfies `IsCompactConvexGame`,
   `IsStronglyVariationallyStableOn` (`ν = 1`, `a^* = 0`), `HasSubGaussianExpGrowth`, and
   `HasTwiceDiffPseudoGrad` (`M_0''(0) = 0`), yet fails both `HasLocallyLipschitzGradPseudoGrad`
   and `exists_bound_norm_mixedPseudoGrad_sub_costPseudoGradient` because `M_0''(x_n) ~ 8 √(2 π n)`
   along `x_n = (2 π n)^{-1/2} → 0^+`.

## Main declarations

- `Papers.arxiv_2304_02355.unitIntervalActionSet`,
  `Papers.arxiv_2304_02355.quarticGameCost`,
  `Papers.arxiv_2304_02355.isCompactConvexGame_quarticGame`,
  `Papers.arxiv_2304_02355.isStronglyVariationallyStableOn_quarticGame_zero`,
  `Papers.arxiv_2304_02355.hasSubGaussianExpGrowth_quarticGameCost`,
  `Papers.arxiv_2304_02355.hasC2PseudoGrad_quarticGameCost`,
  `Papers.arxiv_2304_02355.hasTwiceDiffPseudoGrad_quarticGameCost`,
  `Papers.arxiv_2304_02355.not_exists_lipschitzWith_fderiv_quarticGameCost`,
  `Papers.arxiv_2304_02355.exists_c2_game_not_lipschitz_fderiv_pseudoGrad`.
- `Papers.arxiv_2304_02355.oscTwiceDiffCost`,
  `Papers.arxiv_2304_02355.isCompactConvexGame_oscTwiceDiff`,
  `Papers.arxiv_2304_02355.isStronglyVariationallyStableOn_oscTwiceDiff_zero`,
  `Papers.arxiv_2304_02355.hasSubGaussianExpGrowth_oscTwiceDiffCost`,
  `Papers.arxiv_2304_02355.hasTwiceDiffPseudoGrad_oscTwiceDiffCost`,
  `Papers.arxiv_2304_02355.not_hasLocallyLipschitzGradPseudoGrad_oscTwiceDiffCost`,
  `Papers.arxiv_2304_02355.not_uniform_sq_bound_mixedPseudoGrad_oscTwiceDiffCost`,
  `Papers.arxiv_2304_02355.exists_twiceDiff_game_not_locallyLipschitz_and_not_uniform_sq_bound`.

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`),
Section IV, Assumption 5 (L455–458) and
Proposition 1 (L506–544); see `README.md` (`## Formalization Notes`).
-/

public section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set GameTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02355

section Assumption5Counterexamples

/-- Single-player closed interval action set `[-1, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalActionSet : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ ↦ {x | x 0 ∈ Set.Icc (-1) 1}

/-- Definitional equality for `Papers.arxiv_2304_02355.unitIntervalActionSet`. -/
theorem unitIntervalActionSet_def :
    unitIntervalActionSet = fun _ ↦ {x | x 0 ∈ Set.Icc (-1) 1} := by rfl

@[grind =]
theorem mem_unitIntervalActionSet_iff {i : Fin 1} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalActionSet i ↔ (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 := by exact Iff.rfl

private noncomputable def ja11Equiv : JointAction 1 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
  map_add' x y := by simp
  map_smul' c x := by simp
  left_inv x := by
    ext i k
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rfl
  right_inv _ := rfl
  norm_map' x := by
    have hsq : ‖x‖ ^ 2 = (x 0 0) ^ 2 := by
      rw [jointAction_norm_sq_eq_sum_sum, Fin.sum_univ_one, Fin.sum_univ_one]
    change ‖(x 0 0 : ℝ)‖ = ‖x‖
    rw [Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg x), sq_abs, hsq]

private lemma ja11Equiv_apply (x : JointAction 1 1) : ja11Equiv x = x 0 0 := rfl

private lemma ja11Equiv_symm_apply (t : ℝ) (i k : Fin 1) : ja11Equiv.symm t i k = t := rfl

private lemma costPseudoGradient_oneDim_eq {g g₁ : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (x : JointAction 1 1) :
    costPseudoGradient (fun (_ : Fin 1) (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ g (a 0 0)) x =
      ja11Equiv.symm (g₁ (ja11Equiv x)) := by
  ext i k
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [costPseudoGradient_apply]
  have hupd : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      g (Function.update (WithLp.ofLp x) 0 y 0 0)) = fun y ↦ g (y 0) := by
    ext y; simp
  rw [hupd]
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (g₁ (x 0 0) • p₀) (x 0) := by
    refine ((hg (x 0 0)).hasFDerivAt.comp (x 0) p₀.hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul]
    ring
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ g₁ (x 0 0))) = g₁ (x 0 0) • p₀ := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [smul_apply, smul_eq_mul, p₀, EuclideanSpace.proj]
    change v 0 * g₁ (x 0 0) = g₁ (x 0 0) * v 0
    ring
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ g₁ (x 0 0))) (x 0) := by
    rwa [hasGradientAt_iff_hasFDerivAt, hdual]
  rw [hgrad.gradient]
  rfl

private lemma fderiv_costPseudoGradient_oneDim {g g₁ g₂ : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t) :
    fderiv ℝ (costPseudoGradient
      (fun (_ : Fin 1) (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ g (a 0 0))) =
      fun x ↦ g₂ (ja11Equiv x) • ContinuousLinearMap.id ℝ (JointAction 1 1) := by
  ext x v i k
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : k = 0 := Subsingleton.elim k 0
  have hfun : costPseudoGradient
      (fun (_ : Fin 1) (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ g (a 0 0)) =
      fun y ↦ ja11Equiv.symm (g₁ (ja11Equiv y)) :=
    funext (costPseudoGradient_oneDim_eq hg)
  have hfd : HasFDerivAt (fun y : JointAction 1 1 ↦ ja11Equiv.symm (g₁ (ja11Equiv y)))
      (g₂ (ja11Equiv x) • ContinuousLinearMap.id ℝ (JointAction 1 1)) x := by
    refine (ja11Equiv.symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hg₁ (ja11Equiv x)).hasFDerivAt.comp x ja11Equiv.toContinuousLinearMap.hasFDerivAt)
      |>.congr_fderiv ?_)
    ext w j l
    obtain rfl : j = 0 := Subsingleton.elim j 0
    obtain rfl : l = 0 := Subsingleton.elim l 0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    change ja11Equiv w * g₂ (ja11Equiv x) = g₂ (ja11Equiv x) * w 0 0
    rw [ja11Equiv_apply, mul_comm]
  rw [hfun, hfd.fderiv]

private lemma isCompactConvexGame_unitInterval_of_hasDerivAt {g g₁ g₂ : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (hg₂_nn : ∀ t, 0 ≤ g₂ t) :
    IsCompactConvexGame unitIntervalActionSet
      (fun (_ : Fin 1) (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ g (a 0 0)) := by
  have hd_g : Differentiable ℝ g := fun t ↦ (hg t).differentiableAt
  have hd_g1 : Differentiable ℝ g₁ := fun t ↦ (hg₁ t).differentiableAt
  have hderiv_g : deriv g = g₁ := funext fun t ↦ (hg t).deriv
  have hderiv_g1 : deriv g₁ = g₂ := funext fun t ↦ (hg₁ t).deriv
  have hconv_g : ConvexOn ℝ Set.univ g := by
    refine convexOn_univ_of_deriv2_nonneg hd_g (by rwa [hderiv_g]) fun t ↦ ?_
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
      hderiv_g, hderiv_g1]
    exact hg₂_nn t
  have hc1_g : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.mpr ⟨hd_g, by rw [hderiv_g]; exact hd_g1.continuous⟩
  rw [isCompactConvexGame_iff, isConvexGame_iff]
  refine ⟨⟨fun _ ↦ ⟨⟨0, by simp [mem_unitIntervalActionSet_iff]⟩, ?_, ?_⟩, fun _ ↦ ?_,
    fun i x ↦ ?_⟩, fun i ↦ ?_⟩
  · intro u hu v hv a b ha hb hab
    simp only [mem_unitIntervalActionSet_iff, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hu hv ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · exact isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  · exact hc1_g.comp ja11Equiv.toContinuousLinearMap.contDiff
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [Function.update_self, PiLp.add_apply, PiLp.smul_apply]
    exact hconv_g.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
    have himg : φ '' Set.Icc (-1) 1 = unitIntervalActionSet i := by
      ext x
      simp only [Set.mem_image, Set.mem_Icc, mem_unitIntervalActionSet_iff, φ]
      refine ⟨fun ⟨t, ht, htx⟩ ↦ by rw [← htx]; exact ht, fun hx ↦ ⟨x 0, hx, ?_⟩⟩
      ext k
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rfl
    rw [← himg]
    exact isCompact_Icc.image
      ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id))

/-! ### Quartic `C^2` Game Failing Global Jacobian Lipschitz Continuity -/

/-- Single-player quartic cost `J_0(a) = (a_0)^4 + (a_0)^2` on `JointAction 1 1`. -/
def quarticGameCost : Fin 1 → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ :=
  fun _ a ↦ a 0 0 ^ 4 + a 0 0 ^ 2

/-- Definitional equality for `Papers.arxiv_2304_02355.quarticGameCost`. -/
theorem quarticGameCost_def :
    quarticGameCost = fun _ a ↦ a 0 0 ^ 4 + a 0 0 ^ 2 := by rfl

@[simp, grind =]
theorem quarticGameCost_apply (i : Fin 1) (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    quarticGameCost i a = a 0 0 ^ 4 + a 0 0 ^ 2 := by rfl

private lemma hasDerivAt_quartic (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 4 + s ^ 2) (4 * t ^ 3 + 2 * t) t :=
  ((hasDerivAt_pow 4 t).add (hasDerivAt_pow 2 t)).congr_deriv (by ring)

private lemma hasDerivAt_quarticDeriv1 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 + 2 * s) (12 * t ^ 2 + 2) t :=
  (((hasDerivAt_pow 3 t).const_mul 4).add ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)

/-- `unitIntervalActionSet` and `quarticGameCost` form a compact convex game. -/
theorem isCompactConvexGame_quarticGame :
    IsCompactConvexGame unitIntervalActionSet quarticGameCost :=
  isCompactConvexGame_unitInterval_of_hasDerivAt hasDerivAt_quartic hasDerivAt_quarticDeriv1
    fun t ↦ by positivity

/-- The origin `0` is globally `2`-strongly variationally stable for `quarticGameCost` on
`unitIntervalActionSet`. -/
theorem isStronglyVariationallyStableOn_quarticGame_zero :
    IsStronglyVariationallyStableOn unitIntervalActionSet quarticGameCost 2 0 := by
  rw [isStronglyVariationallyStableOn_iff]
  refine ⟨by norm_num, ?_, fun a _ ↦ ?_⟩
  · rw [isCostNashEquilibriumOn_iff]
    refine ⟨fun _ ↦ by simp [mem_unitIntervalActionSet_iff], fun i y _ ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [quarticGameCost_apply, WithLp.ofLp_zero, Pi.zero_apply, PiLp.zero_apply,
      Function.update_self]
    norm_num
    positivity
  · rw [sub_zero, quarticGameCost_def, costPseudoGradient_oneDim_eq hasDerivAt_quartic,
      jointAction_inner_eq_sum_sum, jointAction_norm_sq_eq_sum_sum]
    simp_rw [Fin.sum_univ_one]
    simp only [Fin.isValue, ja11Equiv_apply, ja11Equiv_symm_apply]
    nlinarith [sq_nonneg ((a 0 0) ^ 2)]

/-- `quarticGameCost` satisfies sub-Gaussian exponential growth (`α = 1 < 2`). -/
theorem hasSubGaussianExpGrowth_quarticGameCost :
    ∀ j : Fin 1,
      HasSubGaussianExpGrowth (fun x : JointAction 1 1 ↦ quarticGameCost j (WithLp.ofLp x)) := by
  intro _
  rw [hasSubGaussianExpGrowth_iff]
  refine ⟨1, one_lt_two, Asymptotics.IsBigO.of_bound 26 (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  have hx_eq : |x 0 0| = ‖x‖ := by
    simpa only [ja11Equiv_apply, Real.norm_eq_abs] using ja11Equiv.norm_map x
  have hp4 := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) 4
  have hp2 := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) 2
  norm_num [Nat.factorial] at hp4 hp2
  have h2 : (x 0 0) ^ 2 = ‖x‖ ^ 2 := by rw [← hx_eq, sq_abs]
  have h4 : (x 0 0) ^ 4 = ‖x‖ ^ 4 := by
    calc (x 0 0) ^ 4 = ((x 0 0) ^ 2) ^ 2 := by ring
      _ = (‖x‖ ^ 2) ^ 2 := by rw [h2]
      _ = ‖x‖ ^ 4 := by ring
  have hval : |quarticGameCost 0 (WithLp.ofLp x)| = ‖x‖ ^ 4 + ‖x‖ ^ 2 := by
    rw [quarticGameCost_apply, h4, h2, abs_of_nonneg (by positivity)]
  simpa only [Subsingleton.elim _ (0 : Fin 1), hval, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.rpow_one] using (by linarith :
      ‖x‖ ^ 4 + ‖x‖ ^ 2 ≤ 26 * Real.exp ‖x‖)

/-- `quarticGameCost` has a `C²` pseudo-gradient everywhere on `JointAction 1 1`. -/
theorem hasC2PseudoGrad_quarticGameCost : HasC2PseudoGrad quarticGameCost := by
  rw [hasC2PseudoGrad_iff]
  have hfun : costPseudoGradient quarticGameCost =
      fun x ↦ ja11Equiv.symm (4 * (ja11Equiv x) ^ 3 + 2 * ja11Equiv x) :=
    funext (costPseudoGradient_oneDim_eq hasDerivAt_quartic)
  rw [hfun]
  have hpoly : ContDiff ℝ 2 (fun t : ℝ ↦ 4 * t ^ 3 + 2 * t) :=
    (contDiff_const.mul (contDiff_id.pow 3)).add (contDiff_const.mul contDiff_id)
  exact ja11Equiv.symm.toContinuousLinearMap.contDiff.comp
    (hpoly.comp ja11Equiv.toContinuousLinearMap.contDiff)

/-- `quarticGameCost` has a twice Fréchet differentiable pseudo-gradient everywhere. -/
theorem hasTwiceDiffPseudoGrad_quarticGameCost : HasTwiceDiffPseudoGrad quarticGameCost :=
  hasC2PseudoGrad_quarticGameCost.hasTwiceDiffPseudoGrad

/-- Formal counterexample to the literal Jacobian-Lipschitzness remark in Assumption 5
(`ECC2024_Arxiv.tex` L458): `fderiv ℝ (costPseudoGradient quarticGameCost)` is not
globally Lipschitz on `JointAction 1 1`. -/
theorem not_exists_lipschitzWith_fderiv_quarticGameCost :
    ¬ ∃ K : NNReal, LipschitzWith K (fderiv ℝ (costPseudoGradient quarticGameCost)) := by
  rintro ⟨K, hK⟩
  let t : ℝ := (K : ℝ) + 1
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let x : JointAction 1 1 := ja11Equiv.symm t
  let e : JointAction 1 1 := ja11Equiv.symm 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hx_norm : ‖x‖ = t := by simp [x, abs_of_pos ht_pos]
  have hxt : ja11Equiv x = t := ja11Equiv.apply_symm_apply t
  have hlip := hK.norm_sub_le x 0
  rw [sub_zero, hx_norm] at hlip
  have hfd_eq := fderiv_costPseudoGradient_oneDim hasDerivAt_quartic hasDerivAt_quarticDeriv1
  rw [← quarticGameCost_def] at hfd_eq
  have happ : ‖(fderiv ℝ (costPseudoGradient quarticGameCost) x -
      fderiv ℝ (costPseudoGradient quarticGameCost) 0) e‖ = 12 * t ^ 2 := by
    rw [hfd_eq]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_zero, hxt]
    have hvec : (12 * t ^ 2 + 2) • e - (12 * (0 : ℝ) ^ 2 + 2) • e = (12 * t ^ 2) • e := by
      rw [← sub_smul]; congr 1; ring
    rw [hvec, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hle_op := (fderiv ℝ (costPseudoGradient quarticGameCost) x -
    fderiv ℝ (costPseudoGradient quarticGameCost) 0).le_opNorm e
  rw [happ, he_norm, mul_one] at hle_op
  have htot : 12 * t ^ 2 ≤ (K : ℝ) * t := hle_op.trans hlip
  have hgt : (K : ℝ) * t < 12 * t ^ 2 := by dsimp [t]; nlinarith [K.coe_nonneg]
  linarith

/-- Packaged smooth (`C²` and twice differentiable) compact convex SVS counterexample whose
pseudo-gradient Jacobian is not globally Lipschitz over `ℝ^{Nd}`. -/
theorem exists_c2_game_not_lipschitz_fderiv_pseudoGrad :
    ∃ (A : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)))
      (J : Fin 1 → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsCompactConvexGame A J ∧
      IsStronglyVariationallyStableOn A J 2 0 ∧
      (∀ j, HasSubGaussianExpGrowth (fun x : JointAction 1 1 ↦ J j (WithLp.ofLp x))) ∧
      HasC2PseudoGrad J ∧
      HasTwiceDiffPseudoGrad J ∧
      ¬ (∃ K : NNReal, LipschitzWith K (fderiv ℝ (costPseudoGradient J))) :=
  ⟨unitIntervalActionSet, quarticGameCost, isCompactConvexGame_quarticGame,
    isStronglyVariationallyStableOn_quarticGame_zero, hasSubGaussianExpGrowth_quarticGameCost,
    hasC2PseudoGrad_quarticGameCost, hasTwiceDiffPseudoGrad_quarticGameCost,
    not_exists_lipschitzWith_fderiv_quarticGameCost⟩

/-! ### Twice-Differentiable Oscillatory Game Failing `HasLocallyLipschitzGradPseudoGrad` -/

private noncomputable def oscFun (t : ℝ) : ℝ :=
  50 * t ^ 2 + 2 * t ^ 8 + t ^ 8 * Real.sin ((t ^ 2)⁻¹)

private noncomputable def oscDeriv1 (t : ℝ) : ℝ :=
  100 * t + 16 * t ^ 7 + 8 * t ^ 7 * Real.sin ((t ^ 2)⁻¹) - 2 * t ^ 5 * Real.cos ((t ^ 2)⁻¹)

private noncomputable def oscDeriv2 (t : ℝ) : ℝ :=
  100 + 112 * t ^ 6 + (56 * t ^ 6 - 4 * t ^ 2) * Real.sin ((t ^ 2)⁻¹) -
    26 * t ^ 4 * Real.cos ((t ^ 2)⁻¹)

private noncomputable def oscDeriv3 (t : ℝ) : ℝ :=
  672 * t ^ 5 + (336 * t ^ 5 - 60 * t) * Real.sin ((t ^ 2)⁻¹) +
    (8 / t - 216 * t ^ 3) * Real.cos ((t ^ 2)⁻¹)

/-- Single-player oscillatory cost `J_0(a) = 50 x^2 + 2 x^8 + x^8 sin(x^{-2})` on
`JointAction 1 1`, whose pseudo-gradient is twice differentiable everywhere on `ℝ` (`M''(0) = 0`)
while `M''(x) ~ (8 / x) cos(x^{-2})` is unbounded near `0`. -/
noncomputable def oscTwiceDiffCost : Fin 1 → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ :=
  fun _ a ↦ 50 * a 0 0 ^ 2 + 2 * a 0 0 ^ 8 + a 0 0 ^ 8 * Real.sin ((a 0 0 ^ 2)⁻¹)

/-- Definitional equality for `Papers.arxiv_2304_02355.oscTwiceDiffCost`. -/
theorem oscTwiceDiffCost_def :
    oscTwiceDiffCost = fun _ a ↦ 50 * a 0 0 ^ 2 + 2 * a 0 0 ^ 8 +
      a 0 0 ^ 8 * Real.sin ((a 0 0 ^ 2)⁻¹) := by rfl

@[simp, grind =]
theorem oscTwiceDiffCost_apply (i : Fin 1) (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    oscTwiceDiffCost i a = 50 * a 0 0 ^ 2 + 2 * a 0 0 ^ 8 +
      a 0 0 ^ 8 * Real.sin ((a 0 0 ^ 2)⁻¹) := by rfl

private lemma oscTwiceDiffCost_eq_oscFun :
    oscTwiceDiffCost = fun _ a ↦ oscFun (a 0 0) := rfl

private lemma hasDerivAt_inv_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-2 / t ^ 3) t := by
  refine ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).congr_deriv ?_
  field_simp [ht]
  ring

private lemma hasDerivAt_zero_of_abs_le_sq {g : ℝ → ℝ} {C : ℝ} (hg0 : g 0 = 0)
    (hb : ∀ t : ℝ, |t| ≤ 1 → |g t| ≤ C * t ^ 2) : HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have htend : Tendsto (fun t : ℝ ↦ |C| * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul |C|)
  refine squeeze_zero_norm' ?_ htend
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one)
  filter_upwards [hball, self_mem_nhdsWithin] with t ht_ball ht_ne
  rw [Set.mem_compl_singleton_iff] at ht_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht_ball
  simp only [zero_add, hg0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
  have hgt := (hb t ht_ball.le).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t))
  have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
  calc |t|⁻¹ * |g t|
      ≤ |t|⁻¹ * (|C| * t ^ 2) := mul_le_mul_of_nonneg_left hgt (inv_nonneg.mpr ht_pos.le)
    _ = |t|⁻¹ * (|C| * |t| ^ 2) := by rw [sq_abs]
    _ = |C| * |t| := by field_simp [ht_pos.ne']

private lemma pow_le_sq_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    |t| ^ k ≤ t ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)

private lemma hasDerivAt_oscFun (t : ℝ) : HasDerivAt oscFun (oscDeriv1 t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : oscDeriv1 0 = 0 := by simp [oscDeriv1]
    rw [h0]
    refine hasDerivAt_zero_of_abs_le_sq (by simp [oscFun]) (C := 53) fun s hs ↦ ?_
    have hs8 : |s ^ 8| ≤ s ^ 2 := by rw [abs_pow]; exact pow_le_sq_of_abs_le_one hs (by omega)
    have hsin : |s ^ 8 * Real.sin ((s ^ 2)⁻¹)| ≤ s ^ 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hs8
    dsimp [oscFun]
    have htri := (abs_add_le (50 * s ^ 2 + 2 * s ^ 8) (s ^ 8 * Real.sin ((s ^ 2)⁻¹))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_of_nonneg (by positivity : 0 ≤ 50 * s ^ 2), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith
  · dsimp [oscFun, oscDeriv1]
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((s ^ 2)⁻¹))
        (Real.cos ((t ^ 2)⁻¹) * (-2 / t ^ 3)) t :=
      (Real.hasDerivAt_sin _).comp t (hasDerivAt_inv_sq ht)
    refine ((((hasDerivAt_pow 2 t).const_mul 50).add ((hasDerivAt_pow 8 t).const_mul 2)).add
      ((hasDerivAt_pow 8 t).mul hsin)).congr_deriv ?_
    field_simp [ht]
    ring

private lemma hasDerivAt_oscDeriv1 (t : ℝ) : HasDerivAt oscDeriv1 (oscDeriv2 t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : oscDeriv2 0 = 100 := by simp [oscDeriv2]
    rw [h0]
    let rem : ℝ → ℝ := fun s ↦
      16 * s ^ 7 + 8 * s ^ 7 * Real.sin ((s ^ 2)⁻¹) - 2 * s ^ 5 * Real.cos ((s ^ 2)⁻¹)
    have hrem : HasDerivAt rem 0 0 := by
      refine hasDerivAt_zero_of_abs_le_sq (by simp [rem]) (C := 26) fun s hs ↦ ?_
      have hs7 : |s| ^ 7 ≤ s ^ 2 := pow_le_sq_of_abs_le_one hs (by omega)
      have hs5 : |s| ^ 5 ≤ s ^ 2 := pow_le_sq_of_abs_le_one hs (by omega)
      have h1 : |16 * s ^ 7| ≤ 16 * s ^ 2 := by
        rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
      have h2 : |8 * s ^ 7 * Real.sin ((s ^ 2)⁻¹)| ≤ 8 * s ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans (by linarith)
      have h3 : |2 * s ^ 5 * Real.cos ((s ^ 2)⁻¹)| ≤ 2 * s ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (by linarith)
      have htri := (abs_sub (16 * s ^ 7 + 8 * s ^ 7 * Real.sin ((s ^ 2)⁻¹))
        (2 * s ^ 5 * Real.cos ((s ^ 2)⁻¹))).trans (add_le_add (abs_add_le _ _) le_rfl)
      dsimp [rem]; linarith
    have heq : oscDeriv1 = fun s ↦ 100 * id s + rem s := by ext s; dsimp [oscDeriv1, rem]; ring
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ ↦ 100 * id s) (100 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul 100
    exact (hlin.add hrem).congr_deriv (by ring)
  · dsimp [oscDeriv1, oscDeriv2]
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((s ^ 2)⁻¹))
        (Real.cos ((t ^ 2)⁻¹) * (-2 / t ^ 3)) t :=
      (Real.hasDerivAt_sin _).comp t (hasDerivAt_inv_sq ht)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((s ^ 2)⁻¹))
        (-Real.sin ((t ^ 2)⁻¹) * (-2 / t ^ 3)) t :=
      (Real.hasDerivAt_cos _).comp t (hasDerivAt_inv_sq ht)
    refine (((((hasDerivAt_id t).const_mul 100).add ((hasDerivAt_pow 7 t).const_mul 16)).add
      (((hasDerivAt_pow 7 t).const_mul 8).mul hsin)).sub
      (((hasDerivAt_pow 5 t).const_mul 2).mul hcos)).congr_deriv ?_
    field_simp [ht]
    ring

private lemma hasDerivAt_oscDeriv2 (t : ℝ) : HasDerivAt oscDeriv2 (oscDeriv3 t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : oscDeriv3 0 = 0 := by simp [oscDeriv3]
    rw [h0]
    let rem : ℝ → ℝ := fun s ↦
      112 * s ^ 6 + (56 * s ^ 6 - 4 * s ^ 2) * Real.sin ((s ^ 2)⁻¹) -
        26 * s ^ 4 * Real.cos ((s ^ 2)⁻¹)
    have hrem : HasDerivAt rem 0 0 := by
      refine hasDerivAt_zero_of_abs_le_sq (by simp [rem]) (C := 198) fun s hs ↦ ?_
      have hs6 : |s| ^ 6 ≤ s ^ 2 := pow_le_sq_of_abs_le_one hs (by omega)
      have hs4 : |s| ^ 4 ≤ s ^ 2 := pow_le_sq_of_abs_le_one hs (by omega)
      have h1 : |112 * s ^ 6| ≤ 112 * s ^ 2 := by
        rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 112)]; linarith
      have h2 : |(56 * s ^ 6 - 4 * s ^ 2) * Real.sin ((s ^ 2)⁻¹)| ≤ 60 * s ^ 2 := by
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
        have ha := abs_sub (56 * s ^ 6) (4 * s ^ 2)
        rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 56),
          abs_of_nonneg (by positivity : 0 ≤ 4 * s ^ 2)] at ha
        linarith
      have h3 : |26 * s ^ 4 * Real.cos ((s ^ 2)⁻¹)| ≤ 26 * s ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 26)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (by linarith)
      have htri := (abs_sub (112 * s ^ 6 + (56 * s ^ 6 - 4 * s ^ 2) * Real.sin ((s ^ 2)⁻¹))
        (26 * s ^ 4 * Real.cos ((s ^ 2)⁻¹))).trans (add_le_add (abs_add_le _ _) le_rfl)
      dsimp [rem]; linarith
    have heq : oscDeriv2 = fun s ↦ 100 + rem s := by ext s; dsimp [oscDeriv2, rem]; ring
    rw [heq]
    exact hrem.const_add 100
  · dsimp [oscDeriv2, oscDeriv3]
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((s ^ 2)⁻¹))
        (Real.cos ((t ^ 2)⁻¹) * (-2 / t ^ 3)) t :=
      (Real.hasDerivAt_sin _).comp t (hasDerivAt_inv_sq ht)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((s ^ 2)⁻¹))
        (-Real.sin ((t ^ 2)⁻¹) * (-2 / t ^ 3)) t :=
      (Real.hasDerivAt_cos _).comp t (hasDerivAt_inv_sq ht)
    have hpoly : HasDerivAt (fun s : ℝ ↦ 56 * s ^ 6 - 4 * s ^ 2) (336 * t ^ 5 - 8 * t) t :=
      (((hasDerivAt_pow 6 t).const_mul 56).sub
        ((hasDerivAt_pow 2 t).const_mul 4)).congr_deriv (by ring)
    refine (((((hasDerivAt_pow 6 t).const_mul 112).const_add 100).add
      (hpoly.mul hsin)).sub (((hasDerivAt_pow 4 t).const_mul 26).mul hcos)).congr_deriv ?_
    field_simp [ht]
    ring

private lemma oscDeriv2_nonneg (t : ℝ) : 0 ≤ oscDeriv2 t := by
  have hs_le : |(56 * t ^ 6 - 4 * t ^ 2) * Real.sin ((t ^ 2)⁻¹)| ≤ 56 * t ^ 6 + 4 * t ^ 2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    have ha := abs_sub (56 * t ^ 6) (4 * t ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ 56 * t ^ 6),
      abs_of_nonneg (by positivity : 0 ≤ 4 * t ^ 2)] at ha
    exact ha
  have hc_le : |26 * t ^ 4 * Real.cos ((t ^ 2)⁻¹)| ≤ 26 * t ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 26 * t ^ 4)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hs_low := neg_le_of_abs_le hs_le
  have hc_hi := le_of_abs_le hc_le
  have hsos1 : 0 ≤ t ^ 2 * (t ^ 2 - 1) ^ 2 := by positivity
  have hsos2 : 0 ≤ (t ^ 2 - 1) ^ 2 * (t ^ 2 + 2) := by positivity
  have ht6 : 0 ≤ t ^ 6 := by positivity
  have hpoly : 56 * t ^ 6 - 26 * t ^ 4 - 4 * t ^ 2 + 100 =
      13 * (t ^ 2 * (t ^ 2 - 1) ^ 2) + (17 / 3) * ((t ^ 2 - 1) ^ 2 * (t ^ 2 + 2)) +
        (112 / 3) * t ^ 6 + 266 / 3 := by ring
  dsimp [oscDeriv2]
  linarith

/-- `unitIntervalActionSet` and `oscTwiceDiffCost` form a compact convex game (Assumptions 1–2). -/
theorem isCompactConvexGame_oscTwiceDiff :
    IsCompactConvexGame unitIntervalActionSet oscTwiceDiffCost := by
  rw [oscTwiceDiffCost_eq_oscFun]
  exact isCompactConvexGame_unitInterval_of_hasDerivAt hasDerivAt_oscFun hasDerivAt_oscDeriv1
    oscDeriv2_nonneg

/-- The origin `0` is globally `1`-strongly variationally stable for `oscTwiceDiffCost` on
`unitIntervalActionSet` (Assumption 3). -/
theorem isStronglyVariationallyStableOn_oscTwiceDiff_zero :
    IsStronglyVariationallyStableOn unitIntervalActionSet oscTwiceDiffCost 1 0 := by
  rw [isStronglyVariationallyStableOn_iff]
  refine ⟨zero_lt_one, ?_, fun a ha ↦ ?_⟩
  · rw [isCostNashEquilibriumOn_iff]
    refine ⟨fun _ ↦ by simp [mem_unitIntervalActionSet_iff], fun i y _ ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [oscTwiceDiffCost_apply, WithLp.ofLp_zero, Pi.zero_apply, PiLp.zero_apply,
      Function.update_self]
    have hsin : -1 ≤ Real.sin ((y 0 ^ 2)⁻¹) := Real.neg_one_le_sin _
    have hy8 : 0 ≤ y 0 ^ 8 := by positivity
    have hy2 : 0 ≤ y 0 ^ 2 := sq_nonneg _
    nlinarith
  · rw [mem_piLpStrategySet_iff] at ha
    have ha0 := mem_unitIntervalActionSet_iff.mp (ha 0)
    have habs : |a 0 0| ≤ 1 := abs_le.mpr ha0
    rw [sub_zero, oscTwiceDiffCost_eq_oscFun,
      costPseudoGradient_oneDim_eq hasDerivAt_oscFun, jointAction_inner_eq_sum_sum,
      jointAction_norm_sq_eq_sum_sum]
    simp_rw [Fin.sum_univ_one]
    simp only [Fin.isValue, ja11Equiv_apply, ja11Equiv_symm_apply, oscDeriv1]
    set t := a 0 0
    have ht6 : t ^ 6 ≤ t ^ 2 := by
      have h := pow_le_sq_of_abs_le_one habs (k := 6) (by omega)
      have h6 : |t| ^ 6 = t ^ 6 := by
        calc |t| ^ 6 = (|t| ^ 2) ^ 3 := by ring
          _ = (t ^ 2) ^ 3 := by rw [sq_abs]
          _ = t ^ 6 := by ring
      rwa [h6] at h
    have ht8 : 0 ≤ t ^ 8 := by positivity
    have hsin : -1 ≤ Real.sin ((t ^ 2)⁻¹) := Real.neg_one_le_sin _
    have hcos : Real.cos ((t ^ 2)⁻¹) ≤ 1 := Real.cos_le_one _
    have ht6_nn : 0 ≤ t ^ 6 := by positivity
    nlinarith

/-- `oscTwiceDiffCost` satisfies sub-Gaussian exponential growth with `α = 1 < 2` (Assumption 4). -/
theorem hasSubGaussianExpGrowth_oscTwiceDiffCost :
    ∀ j : Fin 1,
      HasSubGaussianExpGrowth (fun x : JointAction 1 1 ↦ oscTwiceDiffCost j (WithLp.ofLp x)) := by
  intro _
  rw [hasSubGaussianExpGrowth_iff]
  refine ⟨1, one_lt_two,
    Asymptotics.IsBigO.of_bound 121060 (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  have hx_eq : |x 0 0| = ‖x‖ := by
    simpa only [ja11Equiv_apply, Real.norm_eq_abs] using ja11Equiv.norm_map x
  have hp8 := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) 8
  have hp2 := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) 2
  norm_num [Nat.factorial] at hp8 hp2
  have h2 : (x 0 0) ^ 2 = ‖x‖ ^ 2 := by rw [← hx_eq, sq_abs]
  have h8 : (x 0 0) ^ 8 = ‖x‖ ^ 8 := by
    calc (x 0 0) ^ 8 = ((x 0 0) ^ 2) ^ 4 := by ring
      _ = (‖x‖ ^ 2) ^ 4 := by rw [h2]
      _ = ‖x‖ ^ 8 := by ring
  have hsin : |(x 0 0) ^ 8 * Real.sin (((x 0 0) ^ 2)⁻¹)| ≤ ‖x‖ ^ 8 := by
    rw [abs_mul, h8, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have htri : |oscTwiceDiffCost 0 (WithLp.ofLp x)| ≤ 50 * ‖x‖ ^ 2 + 3 * ‖x‖ ^ 8 := by
    rw [oscTwiceDiffCost_apply]
    have ha1 := abs_add_le (50 * (x 0 0) ^ 2 + 2 * (x 0 0) ^ 8)
      ((x 0 0) ^ 8 * Real.sin (((x 0 0) ^ 2)⁻¹))
    have ha2 := abs_add_le (50 * (x 0 0) ^ 2) (2 * (x 0 0) ^ 8)
    have ha3 : |50 * (x 0 0) ^ 2| = 50 * ‖x‖ ^ 2 := by
      rw [h2, abs_of_nonneg (by positivity)]
    have ha4 : |2 * (x 0 0) ^ 8| = 2 * ‖x‖ ^ 8 := by
      rw [h8, abs_of_nonneg (by positivity)]
    linarith
  simpa only [Subsingleton.elim _ (0 : Fin 1), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.rpow_one] using htri.trans (by linarith :
      50 * ‖x‖ ^ 2 + 3 * ‖x‖ ^ 8 ≤ 121060 * Real.exp ‖x‖)

/-- `oscTwiceDiffCost` satisfies literal Assumption 5 (`HasTwiceDiffPseudoGrad`): both
`costPseudoGradient oscTwiceDiffCost` and `fderiv ℝ (costPseudoGradient oscTwiceDiffCost)` are
everywhere Fréchet differentiable on `JointAction 1 1`. -/
theorem hasTwiceDiffPseudoGrad_oscTwiceDiffCost : HasTwiceDiffPseudoGrad oscTwiceDiffCost := by
  rw [hasTwiceDiffPseudoGrad_iff, oscTwiceDiffCost_eq_oscFun]
  have hM : costPseudoGradient
      (fun (_ : Fin 1) (a : Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ oscFun (a 0 0)) =
      fun x ↦ ja11Equiv.symm (oscDeriv1 (ja11Equiv x)) :=
    funext (costPseudoGradient_oneDim_eq hasDerivAt_oscFun)
  have hd1 : Differentiable ℝ oscDeriv1 := fun t ↦ (hasDerivAt_oscDeriv1 t).differentiableAt
  have hd2 : Differentiable ℝ oscDeriv2 := fun t ↦ (hasDerivAt_oscDeriv2 t).differentiableAt
  refine ⟨?_, ?_⟩
  · rw [hM]
    exact ja11Equiv.symm.toContinuousLinearMap.differentiable.comp
      (hd1.comp ja11Equiv.toContinuousLinearMap.differentiable)
  · rw [fderiv_costPseudoGradient_oneDim hasDerivAt_oscFun hasDerivAt_oscDeriv1]
    let smulId : ℝ →L[ℝ] (JointAction 1 1 →L[ℝ] JointAction 1 1) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ (JointAction 1 1))
    have hsmul : (fun x : JointAction 1 1 ↦
        oscDeriv2 (ja11Equiv x) • ContinuousLinearMap.id ℝ (JointAction 1 1)) =
        fun x ↦ smulId (oscDeriv2 (ja11Equiv x)) := by
      ext x v; simp [smulId]
    rw [hsmul]
    exact smulId.differentiable.comp (hd2.comp ja11Equiv.toContinuousLinearMap.differentiable)

private lemma exists_oscPoint_lt_and_oscDeriv3_gt {r M : ℝ} (hr : 0 < r) :
    ∃ x : ℝ, 0 < x ∧ x < r ∧ x ≤ 1 ∧ M < oscDeriv3 x := by
  let r₀ : ℝ := min r 1
  have hr₀ : 0 < r₀ := lt_min hr zero_lt_one
  let B : ℝ := max (max M 0 + 217) (2 / r₀)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (B ^ 2)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := (sq_pos_of_pos hB_pos).trans hn_gt
  have h2pi_gt1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have harg_gt : B ^ 2 < 2 * Real.pi * (n : ℝ) := hn_gt.trans (by nlinarith)
  have harg_pos : 0 < 2 * Real.pi * (n : ℝ) := (sq_pos_of_pos hB_pos).trans harg_gt
  let s : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr harg_pos
  have hs_gt_B : B < s := (Real.lt_sqrt hB_pos.le).mpr harg_gt
  let x : ℝ := s⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hs_pos
  have hs_gt_r : 2 / r₀ < s := (le_max_right _ _).trans_lt hs_gt_B
  have hx_lt_r0 : x < r₀ := by
    have h1 : x < r₀ / 2 := by
      rw [show x = 1 / s from (one_div s).symm, div_lt_div_iff₀ hs_pos zero_lt_two]
      have h2 := (div_lt_iff₀ hr₀).mp hs_gt_r
      linarith
    linarith
  have hx_lt_r : x < r := hx_lt_r0.trans_le (min_le_left _ _)
  have hx_le_1 : x ≤ 1 := hx_lt_r0.le.trans (min_le_right _ _)
  have hx_sq_inv : (x ^ 2)⁻¹ = (n : ℝ) * (2 * Real.pi) := by
    dsimp [x, s]
    rw [inv_pow, inv_inv, Real.sq_sqrt harg_pos.le]
    ring
  have hsin0 : Real.sin ((x ^ 2)⁻¹) = 0 := by
    rw [hx_sq_inv]
    simpa using Real.sin_nat_mul_two_pi_sub 0 n
  have hcos1 : Real.cos ((x ^ 2)⁻¹) = 1 := by
    rw [hx_sq_inv]
    exact Real.cos_nat_mul_two_pi n
  have hval : oscDeriv3 x = 672 * x ^ 5 + 8 * s - 216 * x ^ 3 := by
    dsimp [oscDeriv3]
    rw [hsin0, hcos1]
    have hdiv : 8 / x = 8 * s := by dsimp [x]; field_simp [hs_pos.ne']
    rw [hdiv]
    ring
  have hx3_le : x ^ 3 ≤ 1 := pow_le_one₀ hx_pos.le hx_le_1
  have hx5_pos : 0 < x ^ 5 := pow_pos hx_pos 5
  have hs_gt_M : max M 0 + 217 < s := (le_max_left _ _).trans_lt hs_gt_B
  have hM_le : M ≤ max M 0 := le_max_left _ _
  refine ⟨x, hx_pos, hx_lt_r, hx_le_1, ?_⟩
  rw [hval]
  linarith

/-- Formal counterexample showing that literal Assumption 5 (`HasTwiceDiffPseudoGrad`) does not
imply `HasLocallyLipschitzGradPseudoGrad`, even under all standing Assumptions 1–4. -/
theorem not_hasLocallyLipschitzGradPseudoGrad_oscTwiceDiffCost :
    ¬ HasLocallyLipschitzGradPseudoGrad oscTwiceDiffCost := by
  intro hlip
  obtain ⟨K, s, hs_nhds, hK⟩ :=
    (hasLocallyLipschitzGradPseudoGrad_iff.mp hlip).2 (0 : JointAction 1 1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  obtain ⟨x, hx_pos, hx_lt_r, _, hx_big⟩ :=
    exists_oscPoint_lt_and_oscDeriv3_gt (M := (K : ℝ)) hr
  let p : JointAction 1 1 := ja11Equiv.symm x
  let e : JointAction 1 1 := ja11Equiv.symm 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hp_mem : p ∈ Metric.ball (0 : JointAction 1 1) r := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [p, abs_of_pos hx_pos] using hx_lt_r
  have hfd_eq := fderiv_costPseudoGradient_oneDim hasDerivAt_oscFun hasDerivAt_oscDeriv1
  have hlip_2 : ∀ y : ℝ, |y - x| < r - x → |oscDeriv2 y - oscDeriv2 x| ≤ (K : ℝ) * |y - x| := by
    intro y hy
    let q : JointAction 1 1 := ja11Equiv.symm y
    have hq_mem : q ∈ Metric.ball (0 : JointAction 1 1) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hqy : ‖q‖ = |y| := by simp [q]
      rw [hqy]
      have htri := abs_add_le x (y - x)
      rw [add_sub_cancel, abs_of_pos hx_pos] at htri
      linarith
    have hdist := hK.norm_sub_le (hball hq_mem) (hball hp_mem)
    have hqp_norm : ‖q - p‖ = |y - x| := by
      dsimp only [q, p]
      rw [← map_sub]
      exact (ja11Equiv.symm.norm_map (y - x)).trans (Real.norm_eq_abs _)
    rw [hqp_norm] at hdist
    have hpy : ja11Equiv p = x := ja11Equiv.apply_symm_apply x
    have hqy : ja11Equiv q = y := ja11Equiv.apply_symm_apply y
    have happ : ‖(fderiv ℝ (costPseudoGradient oscTwiceDiffCost) q -
        fderiv ℝ (costPseudoGradient oscTwiceDiffCost) p) e‖ = |oscDeriv2 y - oscDeriv2 x| := by
      rw [oscTwiceDiffCost_eq_oscFun, hfd_eq]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hpy, hqy]
      rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
    have hle := (fderiv ℝ (costPseudoGradient oscTwiceDiffCost) q -
      fderiv ℝ (costPseudoGradient oscTwiceDiffCost) p).le_opNorm e
    rw [happ, he_norm, mul_one] at hle
    exact hle.trans hdist
  have hsl : Tendsto (fun y : ℝ ↦ ‖slope oscDeriv2 x y‖) (𝓝[≠] x) (𝓝 ‖oscDeriv3 x‖) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_oscDeriv2 x)).norm
  have hev : ∀ᶠ y in 𝓝[≠] x, ‖slope oscDeriv2 x y‖ ≤ (K : ℝ) := by
    have hmem : Metric.ball x (r - x) ∈ 𝓝[≠] x :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by linarith))
    filter_upwards [hmem, self_mem_nhdsWithin] with y hy_ball hy_ne
    rw [Set.mem_compl_singleton_iff] at hy_ne
    rw [Metric.mem_ball, Real.dist_eq] at hy_ball
    rw [slope_def_field, Real.norm_eq_abs, abs_div]
    have hyx_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hy_ne)
    rw [div_le_iff₀ hyx_pos]
    exact hlip_2 y hy_ball
  have hle_K : ‖oscDeriv3 x‖ ≤ (K : ℝ) := le_of_tendsto hsl hev
  rw [Real.norm_eq_abs] at hle_K
  linarith [le_abs_self (oscDeriv3 x)]

private lemma oscDeriv1_quadratic_lower_on_ball {x r : ℝ}
    (hosc : 4 ≤ oscDeriv3 x)
    (hcont_r : ∀ y : ℝ, |y - x| ≤ r → |oscDeriv3 y - oscDeriv3 x| ≤ 1)
    {h : ℝ} (hh : |h| ≤ r) :
    (1 / 4 : ℝ) * oscDeriv3 x * h ^ 2 ≤
      oscDeriv1 (x + h) - oscDeriv1 x - oscDeriv2 x * h := by
  let R1 : ℝ → ℝ := fun y ↦ oscDeriv2 y - oscDeriv2 x - oscDeriv3 x * (y - x)
  let R0 : ℝ → ℝ := fun y ↦
    oscDeriv1 y - oscDeriv1 x - oscDeriv2 x * (y - x) - (1 / 2 : ℝ) * oscDeriv3 x * (y - x) ^ 2
  have hseg_sub : ∀ y ∈ segment ℝ x (x + h), |y - x| ≤ |h| := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    have hy : a • x + b • (x + h) - x = b * h := by
      simp only [smul_eq_mul]
      calc a * x + b * (x + h) - x = (a + b - 1) * x + b * h := by ring
        _ = b * h := by rw [hab]; ring
    rw [hy, abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (abs_nonneg h) (by linarith)
  have hR1_bound : ∀ y ∈ segment ℝ x (x + h), ‖R1 y‖ ≤ |h| := by
    intro y hy
    have hsub : segment ℝ x y ⊆ segment ℝ x (x + h) :=
      (convex_segment x (x + h)).segment_subset (left_mem_segment ℝ x (x + h)) hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (f := R1) (f' := fun w ↦ oscDeriv3 w - oscDeriv3 x)
      (s := segment ℝ x y)
      (fun w _ ↦ ((hasDerivAt_oscDeriv2 w).sub_const (oscDeriv2 x) |>.sub
        (((hasDerivAt_id w).sub_const x).const_mul (oscDeriv3 x)) |>.congr_deriv
        (by ring)).hasDerivWithinAt)
      (fun w hw ↦ by
        rw [Real.norm_eq_abs]
        exact hcont_r w ((hseg_sub w (hsub hw)).trans hh))
      (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have hR1x : R1 x = 0 := by simp [R1]
    rw [hR1x, sub_zero, one_mul, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (hseg_sub y hy)
  have hmvt0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := |h|)
    (f := R0) (f' := R1) (s := segment ℝ x (x + h))
    (fun w _ ↦ by
      have hd_sq : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * oscDeriv3 x * (u - x) ^ 2)
          (oscDeriv3 x * (w - x)) w :=
        ((((hasDerivAt_id w).sub_const x).pow 2).const_mul
          ((1 / 2 : ℝ) * oscDeriv3 x)).congr_deriv (by dsimp; ring)
      exact ((hasDerivAt_oscDeriv1 w).sub_const (oscDeriv1 x) |>.sub
        (((hasDerivAt_id w).sub_const x).const_mul (oscDeriv2 x)) |>.sub hd_sq
        |>.congr_deriv (by dsimp [R1]; ring)).hasDerivWithinAt)
    hR1_bound (convex_segment x (x + h)) (left_mem_segment ℝ x (x + h))
    (right_mem_segment ℝ x (x + h))
  have hR0x : R0 x = 0 := by simp [R0]
  rw [hR0x, sub_zero, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, ← sq, sq_abs]
    at hmvt0
  have hlow := (abs_le.mp hmvt0).1
  dsimp [R0] at hlow
  rw [add_sub_cancel_left] at hlow
  nlinarith

private lemma setIntegral_norm_sq_ball_two_ge_quarter :
    (1 / 4 : ℝ) ≤ ∫ z in {z : JointAction 1 1 | ‖z‖ ≤ 2}, ‖z‖ ^ 2
      ∂(stdGaussian (JointAction 1 1)) := by
  let E := JointAction 1 1
  let D : Set E := {z : E | ‖z‖ ≤ 2}
  have hD : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hint2 : Integrable (fun z : E ↦ ‖z‖ ^ 2) (stdGaussian E) := by
    have h0 := integrable_norm_pow_mul_exp_subGaussian_stdGaussian
      (E := E) le_rfl zero_le_one one_lt_two 2
    exact h0.congr (ae_of_all _ fun z ↦ by simp)
  have hint4 : Integrable (fun z : E ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) (stdGaussian E) := by
    have h0 := (integrable_norm_pow_mul_exp_subGaussian_stdGaussian
      (E := E) le_rfl zero_le_one one_lt_two 4).const_mul (1 / 4 : ℝ)
    exact h0.congr (ae_of_all _ fun z ↦ by simp)
  have htot :
      (∫ z in D, ‖z‖ ^ 2 ∂(stdGaussian E)) + (∫ z in Dᶜ, ‖z‖ ^ 2 ∂(stdGaussian E)) = 1 := by
    rw [integral_add_compl hD hint2, integral_norm_sq_stdGaussian, finrank_jointAction]
    norm_num
  have hcompl : ∫ z in Dᶜ, ‖z‖ ^ 2 ∂(stdGaussian E) ≤ 3 / 4 := by
    calc ∫ z in Dᶜ, ‖z‖ ^ 2 ∂(stdGaussian E)
        ≤ ∫ z in Dᶜ, (1 / 4 : ℝ) * ‖z‖ ^ 4 ∂(stdGaussian E) := by
          refine setIntegral_mono_on hint2.integrableOn hint4.integrableOn hD.compl fun z hz ↦ ?_
          simp only [D, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
          have hz2 : 4 ≤ ‖z‖ ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖z‖]
      _ ≤ ∫ z : E, (1 / 4 : ℝ) * ‖z‖ ^ 4 ∂(stdGaussian E) :=
          setIntegral_le_integral hint4 (ae_of_all _ fun _ ↦ by positivity)
      _ = (1 / 4 : ℝ) * ∫ z : E, ‖z‖ ^ 4 ∂(stdGaussian E) := integral_const_mul _ _
      _ = 3 / 4 := by
          rw [integral_norm_pow_four_stdGaussian, finrank_jointAction]
          norm_num
  linarith

private lemma abs_oscDeriv1_shift_le {x σ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (z : JointAction 1 1) :
    |oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x| ≤ 5000 * (1 + ‖z‖ ^ 7) := by
  have hosc_le : ∀ u : ℝ, |oscDeriv1 u| ≤ 100 * |u| + 24 * |u| ^ 7 + 2 * |u| ^ 5 := fun u ↦ by
    change |100 * u + 16 * u ^ 7 + 8 * u ^ 7 * Real.sin ((u ^ 2)⁻¹) -
      2 * u ^ 5 * Real.cos ((u ^ 2)⁻¹)| ≤ 100 * |u| + 24 * |u| ^ 7 + 2 * |u| ^ 5
    have h1 := (abs_sub (100 * u + 16 * u ^ 7 + 8 * u ^ 7 * Real.sin ((u ^ 2)⁻¹))
      (2 * u ^ 5 * Real.cos ((u ^ 2)⁻¹))).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have ha1 : |100 * u| = 100 * |u| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    have ha2 : |16 * u ^ 7| = 16 * |u| ^ 7 := by
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have ha3 : |8 * u ^ 7 * Real.sin ((u ^ 2)⁻¹)| ≤ 8 * |u| ^ 7 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have ha4 : |2 * u ^ 5 * Real.cos ((u ^ 2)⁻¹)| ≤ 2 * |u| ^ 5 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    linarith
  have hx_bound : |oscDeriv1 x| ≤ 126 := by
    have h := hosc_le x
    rw [abs_of_nonneg hx0] at h
    have hx7 : x ^ 7 ≤ 1 := pow_le_one₀ hx0 hx1
    have hx5 : x ^ 5 ≤ 1 := pow_le_one₀ hx0 hx1
    linarith
  have hu_le : |x + σ * z 0 0| ≤ 1 + ‖z‖ := by
    have hz_eq : |z 0 0| = ‖z‖ := by
      simpa only [ja11Equiv_apply, Real.norm_eq_abs] using ja11Equiv.norm_map z
    calc |x + σ * z 0 0|
        ≤ |x| + |σ * z 0 0| := abs_add_le _ _
      _ = x + σ * ‖z‖ := by rw [abs_of_nonneg hx0, abs_mul, abs_of_pos hσ0, hz_eq]
      _ ≤ 1 + 1 * ‖z‖ := add_le_add hx1 (mul_le_mul_of_nonneg_right hσ1 (norm_nonneg z))
      _ = 1 + ‖z‖ := by ring
  have hshift := hosc_le (x + σ * z 0 0)
  have htri :=
    (abs_sub (oscDeriv1 (x + σ * z 0 0)) (oscDeriv1 x)).trans (add_le_add hshift hx_bound)
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hu2 : |x + σ * z 0 0| ≤ 2 := by linarith
    have hp7 : |x + σ * z 0 0| ^ 7 ≤ 2 ^ 7 := pow_le_pow_left₀ (abs_nonneg _) hu2 7
    have hp5 : |x + σ * z 0 0| ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hu2 5
    have hz7 : 0 ≤ ‖z‖ ^ 7 := by positivity
    linarith
  · have hu2z : |x + σ * z 0 0| ≤ 2 * ‖z‖ := by linarith
    have hp7 : |x + σ * z 0 0| ^ 7 ≤ (2 * ‖z‖) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) hu2z 7
    have hp5 : |x + σ * z 0 0| ^ 5 ≤ (2 * ‖z‖) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hu2z 5
    have hz5_le : ‖z‖ ^ 5 ≤ ‖z‖ ^ 7 := pow_le_pow_right₀ hz1.le (by decide)
    have hz1_le : ‖z‖ ≤ ‖z‖ ^ 7 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hz1.le (by decide : 1 ≤ 7))
    nlinarith [pow_nonneg (norm_nonneg z) 7]

/-- Formal counterexample showing that literal Assumption 5 (`HasTwiceDiffPseudoGrad`), even
together with all standing Assumptions 1–4, fails the uniform `O(σ^2)` perturbation bound of
`exists_bound_norm_mixedPseudoGrad_sub_costPseudoGradient`. -/
theorem not_uniform_sq_bound_mixedPseudoGrad_oscTwiceDiffCost {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ¬ ∃ C > 0, ∀ μ ∈ piLpStrategySet unitIntervalActionSet, ∀ σ ∈ Set.Ioc 0 σ_max,
      ‖mixedPseudoGrad oscTwiceDiffCost σ μ - costPseudoGradient oscTwiceDiffCost μ‖ ≤
        C * (1 : ℝ) * (1 : ℝ) * σ ^ 2 := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨x, hx_pos, _, hx_le1, hx_big⟩ :=
    exists_oscPoint_lt_and_oscDeriv3_gt (r := 1) (M := max 4 (32 * C + 1)) zero_lt_one
  have hosc_ge4 : 4 ≤ oscDeriv3 x := (le_max_left _ _).trans hx_big.le
  have hosc_gt32 : 32 * C + 1 < oscDeriv3 x := (le_max_right _ _).trans_lt hx_big
  have hcont_osc3 : ContinuousAt oscDeriv3 x := by
    have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
    have hinv_cont : ContinuousAt (fun t : ℝ ↦ (t ^ 2)⁻¹) x :=
      (continuousAt_id.pow 2).inv₀ hx2_ne
    exact (((continuousAt_const.mul (continuousAt_id.pow 5)).add
      (((continuousAt_const.mul (continuousAt_id.pow 5)).sub
        (continuousAt_const.mul continuousAt_id)).mul
        (Real.continuous_sin.continuousAt.comp hinv_cont))).add
      (((continuousAt_const.div continuousAt_id hx_pos.ne').sub
        (continuousAt_const.mul (continuousAt_id.pow 3))).mul
        (Real.continuous_cos.continuousAt.comp hinv_cont)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_osc3 1 zero_lt_one
  let r : ℝ := min (x / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hcont_r : ∀ y : ℝ, |y - x| ≤ r → |oscDeriv3 y - oscDeriv3 x| ≤ 1 := fun y hy ↦ by
    have hlt : dist y x < δ := by
      rw [Real.dist_eq]
      exact hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    simpa [Real.dist_eq] using (hδ hlt).le
  let E := JointAction 1 1
  have hint3 : Integrable (fun z : E ↦ ‖z‖ ^ 3) (stdGaussian E) := by
    have h0 := integrable_norm_pow_mul_exp_subGaussian_stdGaussian
      (E := E) le_rfl zero_le_one one_lt_two 3
    exact h0.congr (ae_of_all _ fun z ↦ by simp)
  have hint10 : Integrable (fun z : E ↦ ‖z‖ ^ 10) (stdGaussian E) := by
    have h0 := integrable_norm_pow_mul_exp_subGaussian_stdGaussian
      (E := E) le_rfl zero_le_one one_lt_two 10
    exact h0.congr (ae_of_all _ fun z ↦ by simp)
  have hint_dom : Integrable (fun z : E ↦ ‖z‖ ^ 3 + ‖z‖ ^ 10) (stdGaussian E) := hint3.add hint10
  let I_dom : ℝ := ∫ z : E, (‖z‖ ^ 3 + ‖z‖ ^ 10) ∂(stdGaussian E)
  have hI_nn : 0 ≤ I_dom := integral_nonneg fun _ ↦ by positivity
  let σ : ℝ := min (min 1 σ_max)
    (min (r / 2) (oscDeriv3 x * r ^ 3 / (160000 * (I_dom + 1))))
  have hσ_pos : 0 < σ := by
    dsimp [σ]
    refine lt_min (lt_min zero_lt_one hσ_max) (lt_min (by positivity) ?_)
    have : 0 < oscDeriv3 x := by linarith
    positivity
  have hσ_le1 : σ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hσ_le_max : σ ≤ σ_max := (min_le_left _ _).trans (min_le_right _ _)
  have hσ_le_r2 : σ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_le_tail : σ ≤ oscDeriv3 x * r ^ 3 / (160000 * (I_dom + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let μ : E := ja11Equiv.symm x
  have hμ_mem : μ ∈ piLpStrategySet unitIntervalActionSet := by
    rw [mem_piLpStrategySet_iff]
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [mem_unitIntervalActionSet_iff, μ, ja11Equiv_symm_apply]
    exact ⟨by linarith, hx_le1⟩
  have hupper := hbound μ hμ_mem σ ⟨hσ_pos, hσ_le_max⟩
  have hcoord_diff : ∀ z : E,
      (costPseudoGradient oscTwiceDiffCost (μ + σ • z) -
        costPseudoGradient oscTwiceDiffCost μ) 0 0 =
        oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x := fun z ↦ by
    have hM := costPseudoGradient_oneDim_eq hasDerivAt_oscFun
    rw [PiLp.sub_apply, PiLp.sub_apply, oscTwiceDiffCost_eq_oscFun, hM, hM]
    rfl
  have hint_vec : Integrable (fun z : E ↦
      costPseudoGradient oscTwiceDiffCost (μ + σ • z) - costPseudoGradient oscTwiceDiffCost μ)
      (stdGaussian E) :=
    (integrable_costPseudoGradient_add_smul_stdGaussian
      isCompactConvexGame_oscTwiceDiff.isConvexGame
      hasSubGaussianExpGrowth_oscTwiceDiffCost σ μ).sub (integrable_const _)
  have hrepr : ja11Equiv (mixedPseudoGrad oscTwiceDiffCost σ μ -
      costPseudoGradient oscTwiceDiffCost μ) =
      ∫ z : E, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x) ∂(stdGaussian E) := by
    have h1 : mixedPseudoGrad oscTwiceDiffCost σ μ - costPseudoGradient oscTwiceDiffCost μ =
        ∫ z : E, (costPseudoGradient oscTwiceDiffCost (μ + σ • z) -
          costPseudoGradient oscTwiceDiffCost μ) ∂(stdGaussian E) := by
      rw [mixedPseudoGrad_eq_integral_stdGaussian isCompactConvexGame_oscTwiceDiff.isConvexGame
        hasSubGaussianExpGrowth_oscTwiceDiffCost hσ_pos μ,
        integral_sub (integrable_costPseudoGradient_add_smul_stdGaussian
          isCompactConvexGame_oscTwiceDiff.isConvexGame
          hasSubGaussianExpGrowth_oscTwiceDiffCost σ μ) (integrable_const _),
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [h1]
    change ja11Equiv.toContinuousLinearMap _ = _
    rw [← ja11Equiv.toContinuousLinearMap.integral_comp_comm hint_vec]
    exact integral_congr_ae (ae_of_all _ hcoord_diff)
  have hint_diff1 : Integrable (fun z : E ↦ oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x)
      (stdGaussian E) :=
    (ja11Equiv.toContinuousLinearMap.integrable_comp hint_vec).congr (ae_of_all _ hcoord_diff)
  let B : Set E := {z : E | ‖σ • z‖ ≤ r}
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_add_compl hB hint_diff1] at hrepr
  have hB_low : (1 / 16 : ℝ) * oscDeriv3 x * σ ^ 2 ≤
      ∫ z in B, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x) ∂(stdGaussian E) := by
    have hint_id : Integrable (fun z : E ↦ z) (stdGaussian E) := by
      have h0 := integrable_norm_pow_mul_exp_subGaussian_stdGaussian
        (E := E) le_rfl zero_le_one one_lt_two 1
      exact h0.mono' continuous_id.aestronglyMeasurable (ae_of_all _ fun z ↦ by simp)
    let L_lin : E →L[ℝ] ℝ := (oscDeriv2 x * σ) • ja11Equiv.toContinuousLinearMap
    have hL_apply : ∀ z : E, L_lin z = oscDeriv2 x * (σ * z 0 0) := fun z ↦ by
      simp only [L_lin, smul_apply, smul_eq_mul]
      change oscDeriv2 x * σ * z 0 0 = oscDeriv2 x * (σ * z 0 0)
      ring
    have hint_lin : Integrable (fun z : E ↦ oscDeriv2 x * (σ * z 0 0)) (stdGaussian E) :=
      (L_lin.integrable_comp hint_id).congr (ae_of_all _ hL_apply)
    have hlin_zero : ∫ z in B, (oscDeriv2 x * (σ * z 0 0)) ∂(stdGaussian E) = 0 := by
      have hB_eq : B = {z : E | ‖z‖ ≤ r / σ} := by
        ext z
        simp only [B, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
        rw [le_div_iff₀' hσ_pos]
      have hfun_eq : (fun z : E ↦ oscDeriv2 x * (σ * z 0 0)) = fun z ↦ L_lin.toLinearMap z :=
        funext fun z ↦ (hL_apply z).symm
      rw [hB_eq, hfun_eq, integral_indicator_norm_le_linear_eq_zero L_lin.toLinearMap (r / σ)]
    have hsub : (∫ z in B, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x) ∂(stdGaussian E)) =
        ∫ z in B, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x - oscDeriv2 x * (σ * z 0 0))
          ∂(stdGaussian E) := by
      rw [integral_sub hint_diff1.integrableOn hint_lin.integrableOn, hlin_zero, sub_zero]
    rw [hsub]
    let D2 : Set E := {z : E | ‖z‖ ≤ 2}
    have hD2_sub : D2 ⊆ B := fun z hz ↦ by
      simp only [D2, B, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos] at hz ⊢
      nlinarith
    have hint_q : Integrable (fun z : E ↦ ((1 / 4 : ℝ) * oscDeriv3 x * σ ^ 2) * ‖z‖ ^ 2)
        (stdGaussian E) := by
      have h0 := (integrable_norm_pow_mul_exp_subGaussian_stdGaussian
        (E := E) le_rfl zero_le_one one_lt_two 2).const_mul ((1 / 4 : ℝ) * oscDeriv3 x * σ ^ 2)
      exact h0.congr (ae_of_all _ fun z ↦ by simp)
    have hB_q : ∫ z in B, ((1 / 4 : ℝ) * oscDeriv3 x * σ ^ 2) * ‖z‖ ^ 2 ∂(stdGaussian E) ≤
        ∫ z in B, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x - oscDeriv2 x * (σ * z 0 0))
          ∂(stdGaussian E) := by
      refine setIntegral_mono_on hint_q.integrableOn
        (hint_diff1.sub hint_lin).integrableOn hB fun z hz ↦ ?_
      simp only [B, Set.mem_ofPred_eq] at hz
      have hz_abs : |σ * z 0 0| = ‖σ • z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        congr 1
        simpa only [ja11Equiv_apply, Real.norm_eq_abs] using ja11Equiv.norm_map z
      have hh : |σ * z 0 0| ≤ r := hz_abs.trans_le hz
      have hq := oscDeriv1_quadratic_lower_on_ball hosc_ge4 hcont_r hh
      have hsq : (σ * z 0 0) ^ 2 = σ ^ 2 * ‖z‖ ^ 2 := by
        rw [← sq_abs, hz_abs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hsq] at hq
      linarith
    have hD2_le : ∫ z in D2, ((1 / 4 : ℝ) * oscDeriv3 x * σ ^ 2) * ‖z‖ ^ 2 ∂(stdGaussian E) ≤
        ∫ z in B, ((1 / 4 : ℝ) * oscDeriv3 x * σ ^ 2) * ‖z‖ ^ 2 ∂(stdGaussian E) :=
      setIntegral_mono_set hint_q.integrableOn
        (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall hD2_sub)
    have hD2_val : (1 / 16 : ℝ) * oscDeriv3 x * σ ^ 2 ≤
        ∫ z in D2, ((1 / 4 : ℝ) * oscDeriv3 x * σ ^ 2) * ‖z‖ ^ 2 ∂(stdGaussian E) := by
      rw [integral_const_mul]
      have hge := setIntegral_norm_sq_ball_two_ge_quarter
      have hcoeff : 0 ≤ (1 / 4 : ℝ) * oscDeriv3 x * σ ^ 2 := by positivity
      nlinarith
    exact hD2_val.trans (hD2_le.trans hB_q)
  have hBc_abs : |∫ z in Bᶜ, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x) ∂(stdGaussian E)| ≤
      (1 / 32 : ℝ) * oscDeriv3 x * σ ^ 2 := by
    let coeff : ℝ := 5000 * σ ^ 3 / r ^ 3
    have hcoeff_nn : 0 ≤ coeff := by dsimp [coeff]; positivity
    have h1 : |∫ z in Bᶜ, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x) ∂(stdGaussian E)| ≤
        coeff * I_dom := by
      calc |∫ z in Bᶜ, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x) ∂(stdGaussian E)|
          = ‖∫ z in Bᶜ, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x) ∂(stdGaussian E)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in Bᶜ, ‖oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x‖ ∂(stdGaussian E) :=
            norm_integral_le_integral_norm _
        _ = ∫ z in Bᶜ, |oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x| ∂(stdGaussian E) :=
            setIntegral_congr_fun hB.compl fun _ _ ↦ Real.norm_eq_abs _
        _ ≤ ∫ z in Bᶜ, coeff * (‖z‖ ^ 3 + ‖z‖ ^ 10) ∂(stdGaussian E) := by
            refine setIntegral_mono_on hint_diff1.abs.integrableOn
              (hint_dom.const_mul coeff).integrableOn hB.compl fun z hz ↦ ?_
            simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, norm_smul,
              Real.norm_eq_abs, abs_of_pos hσ_pos] at hz
            have hr3 : r ^ 3 ≤ σ ^ 3 * ‖z‖ ^ 3 := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ hr_pos.le hz.le 3
            have h1_le : (1 : ℝ) ≤ (σ ^ 3 / r ^ 3) * ‖z‖ ^ 3 := by
              rw [div_mul_eq_mul_div, one_le_div (pow_pos hr_pos 3)]
              exact hr3
            have hb := abs_oscDeriv1_shift_le hx_pos.le hx_le1 hσ_pos hσ_le1 z
            calc |oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x|
                ≤ 5000 * (1 + ‖z‖ ^ 7) := hb
              _ = 5000 * (1 + ‖z‖ ^ 7) * 1 := by ring
              _ ≤ 5000 * (1 + ‖z‖ ^ 7) * ((σ ^ 3 / r ^ 3) * ‖z‖ ^ 3) :=
                  mul_le_mul_of_nonneg_left h1_le (by positivity)
              _ = coeff * (‖z‖ ^ 3 + ‖z‖ ^ 10) := by dsimp [coeff]; ring
        _ ≤ ∫ z : E, coeff * (‖z‖ ^ 3 + ‖z‖ ^ 10) ∂(stdGaussian E) :=
            setIntegral_le_integral (hint_dom.const_mul coeff) (ae_of_all _ fun _ ↦ by positivity)
        _ = coeff * I_dom := integral_const_mul _ _
    refine h1.trans ?_
    dsimp [coeff]
    have hdenom_pos : 0 < 160000 * (I_dom + 1) := by positivity
    have hσ_mul : σ * (160000 * (I_dom + 1)) ≤ oscDeriv3 x * r ^ 3 :=
      (le_div_iff₀ hdenom_pos).mp hσ_le_tail
    have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
    rw [div_mul_eq_mul_div, div_le_iff₀ hr3_pos]
    have hI_le : I_dom ≤ I_dom + 1 := by linarith
    calc 5000 * σ ^ 3 * I_dom
        ≤ 5000 * σ ^ 3 * (I_dom + 1) := by gcongr
      _ = (1 / 32 : ℝ) * σ ^ 2 * (σ * (160000 * (I_dom + 1))) := by ring
      _ ≤ (1 / 32 : ℝ) * σ ^ 2 * (oscDeriv3 x * r ^ 3) :=
          mul_le_mul_of_nonneg_left hσ_mul (by positivity)
      _ = (1 / 32 : ℝ) * oscDeriv3 x * σ ^ 2 * r ^ 3 := by ring
  have hBc_low : -((1 / 32 : ℝ) * oscDeriv3 x * σ ^ 2) ≤
      ∫ z in Bᶜ, (oscDeriv1 (x + σ * z 0 0) - oscDeriv1 x) ∂(stdGaussian E) :=
    (abs_le.mp hBc_abs).1
  have hnorm_eq : ‖mixedPseudoGrad oscTwiceDiffCost σ μ - costPseudoGradient oscTwiceDiffCost μ‖ =
      |ja11Equiv (mixedPseudoGrad oscTwiceDiffCost σ μ - costPseudoGradient oscTwiceDiffCost μ)| :=
    (ja11Equiv.norm_map _).symm.trans (Real.norm_eq_abs _)
  have hval_ge : (1 / 32 : ℝ) * oscDeriv3 x * σ ^ 2 ≤
      ja11Equiv (mixedPseudoGrad oscTwiceDiffCost σ μ - costPseudoGradient oscTwiceDiffCost μ) := by
    rw [hrepr]; linarith
  have hnorm_ge : (1 / 32 : ℝ) * oscDeriv3 x * σ ^ 2 ≤
      ‖mixedPseudoGrad oscTwiceDiffCost σ μ - costPseudoGradient oscTwiceDiffCost μ‖ := by
    rw [hnorm_eq]
    exact hval_ge.trans (le_abs_self _)
  have hgt_C : C * (1 : ℝ) * (1 : ℝ) * σ ^ 2 < (1 / 32 : ℝ) * oscDeriv3 x * σ ^ 2 := by
    have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
    nlinarith
  linarith

/-- **Packaged Assumption 5 counterexample**: there exists a 1-player
1-dimensional game `(A, J)` satisfying compactness and convexity (`IsCompactConvexGame`), global
`1`-strong variational stability at `0` (`IsStronglyVariationallyStableOn`), sub-Gaussian
exponential cost growth (`HasSubGaussianExpGrowth`), and literal Assumption 5
(`HasTwiceDiffPseudoGrad`), yet failing both `HasLocallyLipschitzGradPseudoGrad` and the uniform
`O(σ^2)` mixed-strategy perturbation bound on `piLpStrategySet A × (0, σ_max]`. -/
theorem exists_twiceDiff_game_not_locallyLipschitz_and_not_uniform_sq_bound
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ (A : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)))
      (J : Fin 1 → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsCompactConvexGame A J ∧
      IsStronglyVariationallyStableOn A J 1 0 ∧
      (∀ j, HasSubGaussianExpGrowth (fun x : JointAction 1 1 ↦ J j (WithLp.ofLp x))) ∧
      HasTwiceDiffPseudoGrad J ∧
      ¬ HasLocallyLipschitzGradPseudoGrad J ∧
      ¬ (∃ C > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max,
          ‖mixedPseudoGrad J σ μ - costPseudoGradient J μ‖ ≤
            C * (1 : ℝ) * (1 : ℝ) * σ ^ 2) :=
  ⟨unitIntervalActionSet, oscTwiceDiffCost, isCompactConvexGame_oscTwiceDiff,
    isStronglyVariationallyStableOn_oscTwiceDiff_zero, hasSubGaussianExpGrowth_oscTwiceDiffCost,
    hasTwiceDiffPseudoGrad_oscTwiceDiffCost, not_hasLocallyLipschitzGradPseudoGrad_oscTwiceDiffCost,
    not_uniform_sq_bound_mixedPseudoGrad_oscTwiceDiffCost hσ_max⟩

end Assumption5Counterexamples

end Papers.arxiv_2304_02355
