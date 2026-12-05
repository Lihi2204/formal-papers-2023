module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Khoroshikh, V. G. Kurbatov, "An
   approximation of matrix exponential by a truncated Laguerre series", arXiv:2312.07291,
   https://arxiv.org/abs/2312.07291. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2312_07291.ScalarCoefficients

import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Hilbert Basis of Scaled Generalized Laguerre Functions and Parseval Identity

Proves completeness of the scaled generalized Laguerre functions
$\{l_{n,\tau}^\alpha\}_{n=0}^\infty$ as a `HilbertBasis` of $L_2(0, \infty)$ for $\tau > 0$ and
$\alpha > -1$, and derives the Parseval tail representation
$\zeta(N, \tau, \alpha, \lambda) = \sum_{n=N+1}^\infty |s_{n,\tau,\alpha,\lambda}|^2$.

## Main declarations

- `Papers.arxiv_2312_07291.genLaguerreHilbertBasis`,
  `Papers.arxiv_2312_07291.coeFn_genLaguerreHilbertBasis`: Hilbert basis $\{l_{n,\tau}^\alpha\}$
  of $L_2(0, \infty)$.
- `Papers.arxiv_2312_07291.hasSum_scalarApproxErrorSq`,
  `Papers.arxiv_2312_07291.scalarApproxErrorSq_eq_tsum`,
  `Papers.arxiv_2312_07291.scalarApproxErrorSq_eq_sub_sum`: Parseval tail representation
  (`\eqref{e:zeta as a sum from N+1}`).

## Source correspondence

Corresponds to `\eqref{e:zeta as a sum from N+1}` (lines 372–385) of
`LO.tex` (`arXiv:2312.07291`).
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped Nat Polynomial

namespace Papers.arxiv_2312_07291

/-! ### Hilbert basis of scaled generalized Laguerre functions -/

private noncomputable def scaledGenLaguerrePoly (τ α : ℝ) (n : ℕ) : Polynomial ℝ :=
  (Polynomial.genLaguerre ℝ α n).comp (Polynomial.C τ * Polynomial.X)

private noncomputable def laguerreWeight (τ α t : ℝ) : ℝ :=
  τ ^ (α + 1) * t ^ α * Real.exp (-τ * t)

private noncomputable def laguerreNormConst (α : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ)

private lemma eval_scaledGenLaguerrePoly (τ α : ℝ) (n : ℕ) (t : ℝ) :
    (scaledGenLaguerrePoly τ α n).eval t = genLaguerrePoly n α (τ * t) := by
  rw [scaledGenLaguerrePoly, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.genLaguerre_def, genLaguerrePoly_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [add_comm α (n : ℝ)]
  ring

private lemma degree_scaledGenLaguerrePoly {τ : ℝ} (hτ : 0 < τ) (α : ℝ) (n : ℕ) :
    (scaledGenLaguerrePoly τ α n).degree = (n : WithBot ℕ) := by
  have hlin : (Polynomial.C τ * Polynomial.X).degree = 1 := by
    simpa using Polynomial.degree_C_mul_X_pow 1 hτ.ne'
  rw [scaledGenLaguerrePoly, Polynomial.degree_comp,
    Polynomial.degree_genLaguerre (K := ℝ) α n, hlin, mul_one]
  simp [hlin]

private lemma laguerreWeight_pos_ae {τ : ℝ} (hτ : 0 < τ) (α : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 < laguerreWeight τ α t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos ht0 _))
    (Real.exp_pos _)

private lemma aemeasurable_laguerreWeight (τ α : ℝ) :
    AEMeasurable (laguerreWeight τ α) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  ((measurable_const.mul (measurable_id.pow_const α)).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aemeasurable

private lemma laguerreNormConst_pos {α : ℝ} (hα : -1 < α) (n : ℕ) :
    0 < laguerreNormConst α n :=
  div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (Nat.cast_pos.mpr (Nat.factorial_pos n))

private lemma integral_scaledGenLaguerrePoly_mul {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (m n : ℕ) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
      (scaledGenLaguerrePoly τ α m).eval t * (scaledGenLaguerrePoly τ α n).eval t *
        laguerreWeight τ α t) =
      if m = n then laguerreNormConst α n else 0 := by
  have hcongr : (∫ t : ℝ in Set.Ioi (0 : ℝ),
      (scaledGenLaguerrePoly τ α m).eval t * (scaledGenLaguerrePoly τ α n).eval t *
        laguerreWeight τ α t) =
      τ * ∫ t : ℝ in Set.Ioi (0 : ℝ),
        (τ * t) ^ α * Real.exp (-(τ * t)) *
          genLaguerrePoly m α (τ * t) * genLaguerrePoly n α (τ * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    rw [eval_scaledGenLaguerrePoly, eval_scaledGenLaguerrePoly, laguerreWeight,
      Real.mul_rpow hτ.le ht0.le]
    have hτ_pow : τ ^ (α + 1) = τ * τ ^ α := by
      rw [Real.rpow_add hτ, Real.rpow_one, mul_comm]
    have hexp : Real.exp (-τ * t) = Real.exp (-(τ * t)) := by ring_nf
    rw [hτ_pow, hexp]
    ring
  have hscale : τ * ∫ t : ℝ in Set.Ioi (0 : ℝ),
      (τ * t) ^ α * Real.exp (-(τ * t)) *
        genLaguerrePoly m α (τ * t) * genLaguerrePoly n α (τ * t) =
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        u ^ α * Real.exp (-u) * genLaguerrePoly m α u * genLaguerrePoly n α u := by
    simpa [smul_eq_mul, mul_zero] using MeasureTheory.integral_comp_mul_left_Ioi'
      (fun u : ℝ ↦ u ^ α * Real.exp (-u) * genLaguerrePoly m α u * genLaguerrePoly n α u) 0 hτ
  rw [hcongr, hscale]
  by_cases hmn : m = n
  · subst hmn
    simp [integral_rpow_mul_exp_neg_mul_genLaguerrePoly_self hα m, laguerreNormConst]
  · simp [integral_rpow_mul_exp_neg_mul_genLaguerrePoly_of_ne hα hmn, hmn]

private lemma exists_integrable_exp_laguerreWeight {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun t : ℝ ↦ Real.exp (a * |t|))
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t ↦
        ENNReal.ofReal (laguerreWeight τ α t)) := by
  refine ⟨τ / 2, by linarith, ?_⟩
  have hmeas : Measurable fun t : ℝ ↦ ENNReal.ofReal (laguerreWeight τ α t) :=
    ((measurable_const.mul (measurable_id.pow_const α)).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).ennreal_ofReal
  rw [MeasureTheory.integrable_withDensity_iff hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hdom : IntegrableOn (fun t : ℝ ↦
      τ ^ (α + 1) * (t ^ ((α + 1) - 1) * Real.exp (-((τ / 2) * t)))) (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (by linarith)).const_mul _
  refine hdom.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have hw_nn : 0 ≤ laguerreWeight τ α t :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg ht0.le _))
      (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal hw_nn, abs_of_pos ht0, laguerreWeight, add_sub_cancel_right]
  have hexp : Real.exp (τ / 2 * t) * (τ ^ (α + 1) * t ^ α * Real.exp (-τ * t)) =
      τ ^ (α + 1) * (t ^ α * Real.exp (-(τ / 2 * t))) := by
    rw [mul_comm (Real.exp (τ / 2 * t)), mul_assoc (τ ^ (α + 1) * t ^ α), ← Real.exp_add]
    ring_nf
  exact hexp.symm

/-- The Hilbert basis `{l_{n,τ}^α}_{n=0}^∞` of `L₂(0, ∞)` for `0 < τ` and `-1 < α`. -/
noncomputable def genLaguerreHilbertBasis {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :=
  TauCeti.hilbertBasisOfOrthogonalSystem
    (fun n t ↦ (scaledGenLaguerrePoly τ α n).eval t)
    (laguerreWeight τ α)
    (laguerreNormConst α)
    (laguerreWeight_pos_ae hτ α)
    (aemeasurable_laguerreWeight τ α)
    (laguerreNormConst_pos hα)
    (integral_scaledGenLaguerrePoly_mul hτ hα)
    (fun n ↦ TauCeti.memLp_two_bareNormalized (exists_integrable_exp_laguerreWeight hτ hα)
      (scaledGenLaguerrePoly τ α) (laguerreNormConst α) n)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot
      (scaledGenLaguerrePoly τ α)
      (laguerreWeight τ α)
      (laguerreNormConst α)
      (degree_scaledGenLaguerrePoly hτ α)
      (laguerreNormConst_pos hα)
      (exists_integrable_exp_laguerreWeight hτ hα))

/-- Almost-everywhere representative of the `n`-th basis vector of `genLaguerreHilbertBasis`. -/
theorem coeFn_genLaguerreHilbertBasis {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) (n : ℕ) :
    ⇑(genLaguerreHilbertBasis hτ hα n) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ (genLaguerreFun n τ α t : ℂ) := by
  filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem
      (𝕜 := ℂ) (fun n t ↦ (scaledGenLaguerrePoly τ α n).eval t)
      (laguerreWeight τ α) (laguerreNormConst α)
      (laguerreWeight_pos_ae hτ α) (aemeasurable_laguerreWeight τ α)
      (laguerreNormConst_pos hα) (integral_scaledGenLaguerrePoly_mul hτ hα)
      (fun n ↦ TauCeti.memLp_two_bareNormalized (exists_integrable_exp_laguerreWeight hτ hα)
        (scaledGenLaguerrePoly τ α) (laguerreNormConst α) n)
      (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot
        (scaledGenLaguerrePoly τ α) (laguerreWeight τ α) (laguerreNormConst α)
        (degree_scaledGenLaguerrePoly hτ α) (laguerreNormConst_pos hα)
        (exists_integrable_exp_laguerreWeight hτ hα)) n,
    ae_restrict_mem measurableSet_Ioi] with t hcoe ht
  have ht0 : 0 < t := ht
  rw [genLaguerreFun_def, genLaguerreHilbertBasis, hcoe]
  simp only [RCLike.algebraMap_eq_ofReal]
  congr 1
  rw [eval_scaledGenLaguerrePoly, laguerreWeight, laguerreNormConst]
  have hgam : 0 < Real.Gamma ((n : ℝ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hfac : 0 < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsqrt_w : Real.sqrt (τ ^ (α + 1) * t ^ α * Real.exp (-τ * t)) =
      τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2) := by
    rw [Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg ht0.le _)),
      Real.sqrt_mul (Real.rpow_nonneg hτ.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le, ← Real.rpow_mul ht0.le, ← Real.exp_mul]
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  have hsqrt_c : (Real.sqrt (Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ)))⁻¹ =
      Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) := by
    rw [Real.sqrt_div hgam.le, inv_div, ← Real.sqrt_div hfac.le]
  rw [div_eq_mul_inv, hsqrt_w, hsqrt_c]
  change genLaguerrePoly n α (τ * t) *
      (τ ^ ((α + 1) / 2) * t ^ (α / 2) * Real.exp (-τ * t / 2)) *
      Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) =
    Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) * τ ^ ((α + 1) / 2) *
      t ^ (α / 2) * Real.exp (-τ * t / 2) * genLaguerrePoly n α (τ * t)
  ring

/-! ### Parseval tail representation (`\eqref{e:zeta as a sum from N+1}`) -/

private lemma memLp_expKernel {lam : ℂ} (hlam : lam.re < 0) :
    MemLp (expKernel lam) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hfun : expKernel lam = fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) :=
    funext (expKernel_def lam)
  have hmeas : AEStronglyMeasurable (expKernel lam) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [hfun]
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-((-2 * lam.re) * t)))
      (Set.Ioi (0 : ℝ)) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one (by linarith)
  refine hdom.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [sub_self, Real.rpow_zero, one_mul, expKernel_def, Complex.norm_exp, mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma repr_expKernelLp {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    {lam : ℂ} (hlam : lam.re < 0) (n : ℕ) :
    (genLaguerreHilbertBasis hτ hα).repr ((memLp_expKernel hlam).toLp (expKernel lam)) n =
      scalarLaguerreCoeff n τ α lam := by
  rw [HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def, scalarLaguerreCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_genLaguerreHilbertBasis hτ hα n,
    (memLp_expKernel hlam).coeFn_toLp] with t hbn hf
  rw [hbn, hf, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-- Parseval tail series (`\eqref{e:zeta as a sum from N+1}`): the squared `L₂(0, ∞)` error
`ζ(N, τ, α, λ)` is the sum of `‖s_{n,τ,α,λ}‖^2` over `n ≥ N + 1`. -/
theorem hasSum_scalarApproxErrorSq {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (N : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    HasSum (fun n : ℕ ↦ ‖scalarLaguerreCoeff (n + (N + 1)) τ α lam‖ ^ 2)
      (scalarApproxErrorSq N τ α lam) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let b := genLaguerreHilbertBasis hτ hα
  let f : Lp ℂ 2 μ := (memLp_expKernel hlam).toLp (expKernel lam)
  let r : Lp ℂ 2 μ := f - ∑ n ∈ Finset.range (N + 1), scalarLaguerreCoeff n τ α lam • b n
  have hr_norm : ‖r‖ ^ 2 = scalarApproxErrorSq N τ α lam := by
    have hre : ‖r‖ ^ 2 = (inner ℂ r r).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre, MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner r r), scalarApproxErrorSq_def]
    refine integral_congr_ae ?_
    have hsum_ae : ∀ᵐ t ∂μ,
        (∑ n ∈ Finset.range (N + 1), scalarLaguerreCoeff n τ α lam • b n) t =
          scalarExpApprox N τ α lam t := by
      have hall : ∀ n ∈ Finset.range (N + 1),
          ∀ᵐ t ∂μ, (scalarLaguerreCoeff n τ α lam • b n) t =
            scalarLaguerreCoeff n τ α lam * (genLaguerreFun n τ α t : ℂ) := by
        intro n _
        filter_upwards [Lp.coeFn_smul (scalarLaguerreCoeff n τ α lam) (b n),
          coeFn_genLaguerreHilbertBasis hτ hα n] with t hsmul hbn
        rw [hsmul, Pi.smul_apply, hbn, smul_eq_mul]
      have hall' := (ae_ball_iff (Finset.countable_toSet _)).mpr hall
      have hfin : ∀ᵐ t ∂μ,
          (∑ n ∈ Finset.range (N + 1), scalarLaguerreCoeff n τ α lam • b n) t =
            ∑ n ∈ Finset.range (N + 1), (scalarLaguerreCoeff n τ α lam • b n) t := by
        induction Finset.range (N + 1) using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht
          simp only [Finset.sum_empty]
          rw [ht]
          rfl
        | @insert a s ha ih =>
          filter_upwards [Lp.coeFn_add (scalarLaguerreCoeff a τ α lam • b a)
            (∑ n ∈ s, scalarLaguerreCoeff n τ α lam • b n), ih] with t hadd hs
          simp only [Finset.sum_insert ha, Pi.add_apply] at hadd ⊢
          rw [hadd, hs]
      filter_upwards [hall', hfin] with t hallt hfint
      rw [hfint, scalarExpApprox_def]
      exact Finset.sum_congr rfl fun n hn ↦ hallt n hn
    filter_upwards
      [Lp.coeFn_sub f (∑ n ∈ Finset.range (N + 1), scalarLaguerreCoeff n τ α lam • b n),
       (memLp_expKernel hlam).coeFn_toLp, hsum_ae] with t hsub hf hs
    rw [hsub, Pi.sub_apply, hf, hs, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj']
    norm_cast
  have hlp := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr r)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map, hr_norm] at hlp
  have hrepr_i : ∀ i : ℕ, b.repr r i =
      scalarLaguerreCoeff i τ α lam -
        ∑ n ∈ Finset.range (N + 1), if i = n then scalarLaguerreCoeff n τ α lam else 0 := by
    intro i
    rw [HilbertBasis.repr_apply_apply]
    simp only [r, inner_sub_right, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]
    rw [← HilbertBasis.repr_apply_apply, repr_expKernelLp hτ hα hlam i]
  have hzero : ∑ i ∈ Finset.range (N + 1), ‖b.repr r i‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hrepr_i i, Finset.sum_ite_eq (Finset.range (N + 1)) i
      (fun n ↦ scalarLaguerreCoeff n τ α lam)]
    simp [hi]
  have hlp' : HasSum (fun i : ℕ ↦ ‖b.repr r i‖ ^ 2)
      (scalarApproxErrorSq N τ α lam + ∑ i ∈ Finset.range (N + 1), ‖b.repr r i‖ ^ 2) := by
    simpa [hzero] using hlp
  have hshift := (hasSum_nat_add_iff (f := fun i : ℕ ↦ ‖b.repr r i‖ ^ 2) (N + 1)).mpr hlp'
  refine hshift.congr_fun fun n ↦ ?_
  have hn_not : n + (N + 1) ∉ Finset.range (N + 1) := Finset.mem_range.not.mpr (by omega)
  rw [hrepr_i (n + (N + 1)), Finset.sum_ite_eq (Finset.range (N + 1)) (n + (N + 1))
    (fun k ↦ scalarLaguerreCoeff k τ α lam)]
  simp [hn_not]

/-- Closed-series form of Parseval's tail identity (`\eqref{e:zeta as a sum from N+1}`):
`ζ(N, τ, α, λ) = ∑' n, ‖s_{n+N+1,τ,α,λ}‖^2`. -/
theorem scalarApproxErrorSq_eq_tsum {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (N : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    scalarApproxErrorSq N τ α lam =
      ∑' n : ℕ, ‖scalarLaguerreCoeff (n + (N + 1)) τ α lam‖ ^ 2 :=
  (hasSum_scalarApproxErrorSq hτ hα N hlam).tsum_eq.symm

/-- Finite-sum Parseval identity: `ζ(N, τ, α, λ) = (-2 Re λ)⁻¹ - ∑_{n=0}^N |s_{n,τ,α,λ}|^2`. -/
theorem scalarApproxErrorSq_eq_sub_sum {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α)
    (N : ℕ) {lam : ℂ} (hlam : lam.re < 0) :
    scalarApproxErrorSq N τ α lam =
      1 / (-2 * lam.re) - ∑ n ∈ Finset.range (N + 1), ‖scalarLaguerreCoeff n τ α lam‖ ^ 2 := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let b := genLaguerreHilbertBasis hτ hα
  let f : Lp ℂ 2 μ := (memLp_expKernel hlam).toLp (expKernel lam)
  have hf_norm : ‖f‖ ^ 2 = 1 / (-2 * lam.re) := by
    have hre : ‖f‖ ^ 2 = (inner ℂ f f).re := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre, MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f), ← norm_expKernel_sq_Ioi hlam]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_expKernel hlam).coeFn_toLp] with t hft
    rw [hft, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj']
    norm_cast
  have hfull : HasSum (fun n : ℕ ↦ ‖scalarLaguerreCoeff n τ α lam‖ ^ 2) (1 / (-2 * lam.re)) := by
    have hlp := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map, hf_norm] at hlp
    exact hlp.congr_fun fun n ↦ by rw [repr_expKernelLp hτ hα hlam n]
  have htail := (hasSum_nat_add_iff (f := fun n : ℕ ↦ ‖scalarLaguerreCoeff n τ α lam‖ ^ 2)
    (N + 1)).mp (hasSum_scalarApproxErrorSq hτ hα N hlam)
  have heq := htail.unique hfull
  linarith

end Papers.arxiv_2312_07291
