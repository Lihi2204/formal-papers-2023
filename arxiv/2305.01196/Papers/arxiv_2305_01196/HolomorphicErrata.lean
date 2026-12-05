/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Boris Shektman, "On
   simultaneous similarity of families of commuting operators", arXiv:2305.01196 (v1),
   https://arxiv.org/abs/2305.01196v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01196.HolomorphicSpace

import PaperLib.Analysis.Complex.WeightedHardy.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.PSeries

/-!
# Section 4 Sharpness Disproofs for Holomorphic Function Spaces

This module formalizes the two sharpness counterexamples documenting the omitted hypotheses in
Section 4 of Kouchekian and Shekhtman, *On simultaneous similarity of families of commuting
operators* (`arXiv:2305.01196v1`, `main.tex`, lines 328–350):

1. **Failure of algebraic invariance under coordinate multiplication**:
   `Papers.arxiv_2305_01196.exists_holomorphicFunctionSpace_not_invariant_coordMul` builds a
   weighted Hardy Banach space `Complex.WeightedHardySpace` on $\mathbb{D} \subset \mathbb{C}^1$
   with factorial weights $(n!)^2$ ($\sum |a_n|^2 (n!)^2 < \infty$), proves it satisfies
   `IsHolomorphicFunctionSpace (Metric.ball (0 : Fin 1 → ℂ) 1)` with continuous point evaluations,
   and shows it is not closed under $f \mapsto z_0 f$ (hence admits no bounded coordinate
   multiplication operator).
2. **Failure of boundedness under algebraic invariance without continuous point evaluations**:
   `Papers.arxiv_2305_01196.exists_holomorphicFunctionSpace_invariant_not_bounded_coordMul` pulls
   back the Hilbert-space norm on `Complex.PolydiscHardySpace 1` along a linear automorphism
   scaling $z_0^n \mapsto n!\, z_0^n$ on polynomials while fixing an algebraic complement,
   producing a Banach holomorphic function space on $\mathbb{D}$ that is algebraically invariant
   under $f \mapsto z_0 f$ yet admits no bounded coordinate multiplication operator.

See `Papers/arxiv_2305_01196/README.md` (`## Formalization Notes`) for full discussion and
`Papers/arxiv_2305_01196/Applications.lean` for the sharp repaired statements.
-/

public section

namespace Papers.arxiv_2305_01196

open scoped Topology
open _root_.Papers.arxiv_2305_01196.PolydiscHardy

section Errata1a

private def factorialWeight (n : ℕ) : ℝ := (n.factorial : ℝ) ^ 2

private instance instIsDiscWeightFactorialWeight :
    Complex.IsDiscWeight factorialWeight :=
  Complex.isDiscWeight_iff_eventually_pow_le.mpr
    ⟨fun n ↦ sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
     fun r hr ↦ Filter.Eventually.of_forall fun n ↦ by
       have hpow : r ^ n ≤ 1 := pow_le_one₀ hr.1 hr.2.le
       have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
         exact_mod_cast Nat.factorial_pos n
       have hsq : (1 : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by nlinarith
       exact hpow.trans hsq⟩

/-- Complex Hilbert space of entire functions on `ℂ¹` whose Taylor coefficients satisfy
`∑ |aₙ|² (n!)² < ∞`, modeled via `Complex.WeightedHardySpace factorialWeight` with evaluation
`f(z) = f.toWeighted (z 0)`. -/
@[ext]
private structure FactorialHardySpace where
  toWeighted : Complex.WeightedHardySpace factorialWeight

private noncomputable instance instNormedAddCommGroupFactorialHardySpace :
    NormedAddCommGroup FactorialHardySpace :=
  let _ : AddCommGroup FactorialHardySpace :=
    Equiv.addCommGroup
      ⟨FactorialHardySpace.toWeighted, FactorialHardySpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  NormedAddCommGroup.induced FactorialHardySpace
    (Complex.WeightedHardySpace factorialWeight)
    ({ toFun := FactorialHardySpace.toWeighted
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      FactorialHardySpace →+ Complex.WeightedHardySpace factorialWeight)
    (fun _ _ h ↦ FactorialHardySpace.ext h)

private noncomputable instance instNormedSpaceFactorialHardySpace :
    NormedSpace ℂ FactorialHardySpace where
  smul c f := ⟨c • f.toWeighted⟩
  one_smul _ := FactorialHardySpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := FactorialHardySpace.ext (mul_smul _ _ _)
  smul_zero _ := FactorialHardySpace.ext (smul_zero _)
  smul_add _ _ _ := FactorialHardySpace.ext (smul_add _ _ _)
  add_smul _ _ _ := FactorialHardySpace.ext (add_smul _ _ _)
  zero_smul _ := FactorialHardySpace.ext (zero_smul ℂ _)
  norm_smul_le c f := norm_smul_le c f.toWeighted

private noncomputable def factorialToWeightedEquiv :
    FactorialHardySpace ≃ₗᵢ[ℂ] Complex.WeightedHardySpace factorialWeight where
  toFun := FactorialHardySpace.toWeighted
  invFun := FactorialHardySpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private noncomputable instance instCompleteSpaceFactorialHardySpace :
    CompleteSpace FactorialHardySpace :=
  factorialToWeightedEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

private noncomputable instance instFunLikeFactorialHardySpace :
    FunLike FactorialHardySpace (Fin 1 → ℂ) ℂ where
  coe f z := f.toWeighted (z 0)
  coe_injective _ _ hfg := FactorialHardySpace.ext <|
    Complex.WeightedHardySpace.ext fun w _ ↦ congrFun hfg (fun _ ↦ w)

private theorem factorialHardySpace_add_apply (f g : FactorialHardySpace) (z : Fin 1 → ℂ) :
    (f + g) z = f z + g z :=
  Complex.WeightedHardySpace.add_apply f.toWeighted g.toWeighted (z 0)

private theorem factorialHardySpace_smul_apply (c : ℂ) (f : FactorialHardySpace)
    (z : Fin 1 → ℂ) : (c • f) z = c * f z :=
  Complex.WeightedHardySpace.smul_apply c f.toWeighted (z 0)

private theorem factorialHardySpace_sum_apply (s : Finset ℕ) (g : ℕ → FactorialHardySpace)
    (z : Fin 1 → ℂ) : (∑ n ∈ s, g n) z = ∑ n ∈ s, (g n) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Complex.WeightedHardySpace.zero_apply (β := factorialWeight) (z 0)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, factorialHardySpace_add_apply, ih]

private instance instIsHolomorphicFunctionSpaceFactorialHardySpace :
    IsHolomorphicFunctionSpace (Metric.ball (0 : Fin 1 → ℂ) 1) FactorialHardySpace where
  ext_on := fun {f g} hfg ↦ FactorialHardySpace.ext <|
    Complex.WeightedHardySpace.ext fun w hw ↦
      hfg (fun _ ↦ w) <| by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
        exact fun _ ↦ by simpa [Metric.mem_ball] using hw
  coe_add_on := fun f g {z} _ ↦ factorialHardySpace_add_apply f g z
  coe_smul_on := fun c f {z} _ ↦ factorialHardySpace_smul_apply c f z
  differentiableOn := fun f ↦ by
    have hproj : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ z 0)
        (Metric.ball (0 : Fin 1 → ℂ) 1) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ)
        (0 : Fin 1)).differentiable.differentiableOn
    exact f.toWeighted.differentiableOn.comp hproj fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      exact (norm_le_pi_norm z 0).trans_lt hz
  exists_poly := fun p ↦ by
    set q : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) p
    refine ⟨∑ n ∈ q.support,
      (⟨q.coeff n • Complex.WeightedHardySpace.monomial factorialWeight n⟩ :
        FactorialHardySpace), fun z hz ↦ ?_⟩
    have hz0 : z 0 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      exact (norm_le_pi_norm z 0).trans_lt hz
    rw [factorialHardySpace_sum_apply]
    have heq : (Polynomial.evalRingHom (z 0)).comp
        (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingHom = MvPolynomial.eval z :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ by
        fin_cases i; simp [MvPolynomial.uniqueAlgEquiv_apply])
    have hpq : MvPolynomial.eval z p = Polynomial.eval (z 0) q := by
      simpa [q] using (RingHom.congr_fun heq p).symm
    rw [hpq, Polynomial.eval_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (q.coeff n • Complex.WeightedHardySpace.monomial factorialWeight n) (z 0) = _
    rw [Complex.WeightedHardySpace.smul_apply,
      Complex.WeightedHardySpace.monomial_apply_of_mem factorialWeight n hz0]
  dense_poly := by
    let P : Submodule ℂ FactorialHardySpace :=
      { carrier := {f | ∃ p : MvPolynomial (Fin 1) ℂ,
          ∀ z ∈ Metric.ball (0 : Fin 1 → ℂ) 1, f z = MvPolynomial.eval z p}
        add_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p + q, fun z hz ↦ by
          rw [factorialHardySpace_add_apply, hp z hz, hq z hz, map_add]⟩
        zero_mem' := ⟨0, fun z _ ↦ by
          change (0 : Complex.WeightedHardySpace factorialWeight) (z 0) = _
          rw [Complex.WeightedHardySpace.zero_apply, map_zero]⟩
        smul_mem' := fun c f ⟨p, hp⟩ ↦ ⟨c • p, fun z hz ↦ by
          rw [factorialHardySpace_smul_apply, hp z hz, MvPolynomial.smul_eq_C_mul,
            map_mul, MvPolynomial.eval_C]⟩ }
    let S : Submodule ℂ (Complex.WeightedHardySpace factorialWeight) :=
      Submodule.span ℂ (Set.range (Complex.WeightedHardySpace.monomial factorialWeight))
    have hleS : S ≤ P.comap factorialToWeightedEquiv.symm.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      refine ⟨MvPolynomial.X 0 ^ n, fun z hz ↦ ?_⟩
      have hz0 : z 0 ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hz ⊢
        exact (norm_le_pi_norm z 0).trans_lt hz
      change (Complex.WeightedHardySpace.monomial factorialWeight n) (z 0) = _
      rw [Complex.WeightedHardySpace.monomial_apply_of_mem factorialWeight n hz0,
        map_pow, MvPolynomial.eval_X]
    have hle : (factorialToWeightedEquiv ⁻¹' (S : Set _)) ⊆ (P : Set FactorialHardySpace) :=
      fun f hf ↦ by simpa using hleS hf
    exact (dense_preimage_of_linearIsometryEquiv factorialToWeightedEquiv
      (Complex.WeightedHardySpace.dense_span_monomial factorialWeight)).mono hle

private theorem continuous_eval_factorialHardySpace {z : Fin 1 → ℂ}
    (hz : z ∈ Metric.ball (0 : Fin 1 → ℂ) 1) :
    Continuous fun f : FactorialHardySpace ↦ f z := by
  have hz' : z 0 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    exact (norm_le_pi_norm z 0).trans_lt hz
  have heq : (fun f : FactorialHardySpace ↦ f z) =
      fun f ↦ (Complex.WeightedHardySpace.evalCLM factorialWeight hz')
        (factorialToWeightedEquiv f) := by
    funext f
    rw [Complex.WeightedHardySpace.evalCLM_apply]
    rfl
  rw [heq]
  exact (Complex.WeightedHardySpace.evalCLM factorialWeight hz').continuous.comp
    factorialToWeightedEquiv.continuous

/-- There exists a complex Banach space `X` satisfying
`IsHolomorphicFunctionSpace (Metric.ball (0 : Fin 1 → ℂ) 1) X` with continuous point evaluations on
the unit disk, yet `X` is not even algebraically invariant under coordinate multiplication
`f ↦ z₀ f` (hence admits no bounded coordinate-multiplication operator). -/
theorem exists_holomorphicFunctionSpace_not_invariant_coordMul :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (_ : FunLike X (Fin 1 → ℂ) ℂ)
      (_ : IsHolomorphicFunctionSpace (Metric.ball (0 : Fin 1 → ℂ) 1) X),
      (∀ z ∈ Metric.ball (0 : Fin 1 → ℂ) 1, Continuous fun f : X ↦ f z) ∧
      (∃ f : X, ¬ ∃ g : X, ∀ z ∈ Metric.ball (0 : Fin 1 → ℂ) 1, g z = z 0 * f z) ∧
      (¬ ∃ M : X →L[ℂ] X, ∀ (f : X) (z : Fin 1 → ℂ),
        z ∈ Metric.ball (0 : Fin 1 → ℂ) 1 → (M f) z = z 0 * f z) := by
  refine ⟨FactorialHardySpace, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun _ hz ↦ continuous_eval_factorialHardySpace hz, ?_⟩
  let a : ℕ → ℂ := fun n ↦ ((n + 1 : ℂ) * (n.factorial : ℂ))⁻¹
  have ha_mem : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * factorialWeight n) := by
    have hshift : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ :=
      (Real.summable_nat_pow_inv.mpr (by norm_num)).comp_injective Nat.succ_injective
    refine hshift.congr fun n ↦ ?_
    have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [a, factorialWeight, norm_inv, norm_mul, Complex.norm_natCast, hn1, mul_pow,
      inv_pow, inv_mul_eq_div]
    rw [Nat.cast_add, Nat.cast_one, inv_eq_one_div, eq_div_iff (by positivity), ← mul_assoc,
      one_div_mul_cancel (by positivity), one_mul]
  let f₀ : FactorialHardySpace := ⟨Complex.WeightedHardySpace.ofCoeff a ha_mem⟩
  have hnot_inv : ¬ ∃ g : FactorialHardySpace,
      ∀ z ∈ Metric.ball (0 : Fin 1 → ℂ) 1, g z = z 0 * f₀ z := by
    rintro ⟨g, hg⟩
    let b : ℕ → ℂ
      | 0 => 0
      | n + 1 => ((n + 1).factorial : ℂ)⁻¹
    let s : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ b
    have hrad : (1 : ENNReal) ≤ s.radius := by
      have h := s.le_radius_of_bound 1 (r := 1) fun k ↦ by
        rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
        cases k with
        | zero => simp [b]
        | succ n =>
          simp only [b, norm_inv, Complex.norm_natCast]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (n + 1))
      simpa using h
    have hps_b : HasFPowerSeriesOnBall s.sum s 0 1 :=
      (s.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
    have hsum_b : ∀ w ∈ Metric.ball (0 : ℂ) 1, s.sum w = w * f₀.toWeighted w := fun w hw ↦ by
      rw [FormalMultilinearSeries.sum, Complex.WeightedHardySpace.apply_of_mem _ hw,
        ← tsum_mul_left]
      have hsumm_rhs : Summable fun n : ℕ ↦
          w * (f₀.toWeighted.coeff n * w ^ n) :=
        (Complex.IsDiscWeight.summable_mul_pow f₀.toWeighted.summable_norm_sq_mul hw).mul_left w
      have hterm : ∀ n : ℕ, s (n + 1) (fun _ ↦ w) =
          w * (f₀.toWeighted.coeff n * w ^ n) := fun n ↦ by
        simp only [s, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, b, f₀,
          Complex.WeightedHardySpace.coeff_ofCoeff, a]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, pow_succ']
        ring
      have h0 : s 0 (fun _ ↦ w) = 0 := by simp [s, b]
      have hshift : HasSum (fun k ↦ s k (fun _ ↦ w))
          (∑' n : ℕ, w * (f₀.toWeighted.coeff n * w ^ n)) := by
        rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, sub_zero]
        exact hsumm_rhs.hasSum.congr_fun fun n ↦ hterm n
      exact hshift.tsum_eq
    have hev : (g.toWeighted : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] s.sum :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball (0 : ℂ) 1, Metric.ball_mem_nhds 0 zero_lt_one, fun w hw ↦ by
          rw [hsum_b w hw]
          exact hg (fun _ ↦ w) <| by
            rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
            exact fun _ ↦ by simpa [Metric.mem_ball] using hw⟩
    have hser :=
      g.toWeighted.hasFPowerSeriesOnBall.hasFPowerSeriesAt.eq_formalMultilinearSeries
        (hps_b.hasFPowerSeriesAt.congr hev.symm)
    have hg_coeff : ∀ n : ℕ, g.toWeighted.coeff (n + 1) = ((n + 1).factorial : ℂ)⁻¹ :=
      fun n ↦ by
        have hn := congrArg (fun t : FormalMultilinearSeries ℂ ℂ ℂ ↦ t (n + 1) (fun _ ↦ 1)) hser
        simpa [s, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
          b] using hn
    have htend0 :
        Filter.Tendsto (fun n : ℕ ↦ ‖g.toWeighted.coeff (n + 1)‖ ^ 2 * factorialWeight (n + 1))
          Filter.atTop (𝓝 0) :=
      g.toWeighted.summable_norm_sq_mul.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have htend1 :
        Filter.Tendsto (fun n : ℕ ↦ ‖g.toWeighted.coeff (n + 1)‖ ^ 2 * factorialWeight (n + 1))
          Filter.atTop (𝓝 1) := by
      have hconst :
          (fun n : ℕ ↦ ‖g.toWeighted.coeff (n + 1)‖ ^ 2 * factorialWeight (n + 1)) =
            fun _ ↦ (1 : ℝ) := by
        funext n
        have hfac_ne : ((n + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
        simp only [hg_coeff n, factorialWeight, norm_inv, Complex.norm_natCast, inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hfac_ne)
      rw [hconst]
      exact tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend0 htend1
    norm_num at h01
  exact ⟨⟨f₀, hnot_inv⟩, fun ⟨M, hM⟩ ↦ hnot_inv ⟨M f₀, fun z hz ↦ hM f₀ z hz⟩⟩

end Errata1a

section Errata1b

private noncomputable def scalePoly (w : ℕ → ℂ) (q : Polynomial ℂ) : Polynomial ℂ :=
  ∑ n ∈ q.support, Polynomial.monomial n (w n * q.coeff n)

private theorem coeff_scalePoly (w : ℕ → ℂ) (q : Polynomial ℂ) (k : ℕ) :
    (scalePoly w q).coeff k = w k * q.coeff k := by
  rw [scalePoly, ← Polynomial.lcoeff_apply (R := ℂ) k, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hk : k ∈ q.support
  · rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hk h)]
    simp
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
    exact Finset.sum_eq_zero fun n hn ↦ by
      have hnk : n ≠ k := fun h ↦ hk (h ▸ hn)
      simp [hnk]

private noncomputable def scalePolyEquiv : Polynomial ℂ ≃ₗ[ℂ] Polynomial ℂ where
  toFun := scalePoly (fun n ↦ (n.factorial : ℂ))
  invFun := scalePoly (fun n ↦ ((n.factorial : ℂ))⁻¹)
  map_add' p q := by ext k; simp [coeff_scalePoly, mul_add]
  map_smul' c p := by
    ext k
    simp only [coeff_scalePoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv p := by
    ext k
    rw [coeff_scalePoly, coeff_scalePoly, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  right_inv p := by
    ext k
    rw [coeff_scalePoly, coeff_scalePoly, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

private theorem scalePolyEquiv_X_pow (n : ℕ) :
    scalePolyEquiv (Polynomial.X ^ n) = (n.factorial : ℂ) • (Polynomial.X ^ n) := by
  ext k
  change (scalePoly (fun m ↦ (m.factorial : ℂ)) (Polynomial.X ^ n)).coeff k = _
  rw [coeff_scalePoly, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

private noncomputable def polySubmodule1 : Submodule ℂ (Complex.PolydiscHardySpace 1) :=
  LinearMap.range (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1))

private noncomputable def polySubmodule1Equiv : polySubmodule1 ≃ₗ[ℂ] Polynomial ℂ :=
  (LinearEquiv.ofInjective (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1))
    (polyInSpace_injective (isOpen_unitPolydisc 1) ⟨0, zero_mem_unitPolydisc 1⟩)).symm.trans
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toLinearEquiv

private noncomputable def exoticTwist :
    Complex.PolydiscHardySpace 1 ≃ₗ[ℂ] Complex.PolydiscHardySpace 1 :=
  let hW := Submodule.exists_isCompl polySubmodule1
  let eSplit : (polySubmodule1 × hW.choose) ≃ₗ[ℂ] Complex.PolydiscHardySpace 1 :=
    Submodule.prodEquivOfIsCompl polySubmodule1 hW.choose hW.choose_spec
  let twistP : polySubmodule1 ≃ₗ[ℂ] polySubmodule1 :=
    polySubmodule1Equiv.trans (scalePolyEquiv.trans polySubmodule1Equiv.symm)
  eSplit.symm.trans ((LinearEquiv.prodCongr twistP (LinearEquiv.refl ℂ hW.choose)).trans eSplit)

private theorem exoticTwist_poly (p : MvPolynomial (Fin 1) ℂ) :
    exoticTwist (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1) p) =
      ((polySubmodule1Equiv.symm
        (scalePolyEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) p))) :
          Complex.PolydiscHardySpace 1) := by
  let hW := Submodule.exists_isCompl polySubmodule1
  let eSplit : (polySubmodule1 × hW.choose) ≃ₗ[ℂ] Complex.PolydiscHardySpace 1 :=
    Submodule.prodEquivOfIsCompl polySubmodule1 hW.choose hW.choose_spec
  let x : polySubmodule1 :=
    ⟨polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1) p, ⟨p, rfl⟩⟩
  have hsymm_x : eSplit.symm (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1) p) =
      (x, 0) := by
    have hsplit_x :
        eSplit (x, 0) = polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1) p := by
      change (x : Complex.PolydiscHardySpace 1) + 0 = _
      simp [x]
    rw [← hsplit_x, LinearEquiv.symm_apply_apply]
  have heP_x : polySubmodule1Equiv x = MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) p := by
    have hinv :
        (LinearEquiv.ofInjective (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1))
          (polyInSpace_injective (isOpen_unitPolydisc 1)
            ⟨0, zero_mem_unitPolydisc 1⟩)).symm x = p :=
      (LinearEquiv.ofInjective _ _).symm_apply_eq.mpr rfl
    change MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
      ((LinearEquiv.ofInjective _ _).symm x) = _
    rw [hinv]
  change eSplit ((polySubmodule1Equiv.symm
    (scalePolyEquiv (polySubmodule1Equiv (eSplit.symm
      (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1) p)).1))),
    (eSplit.symm (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1) p)).2) = _
  rw [hsymm_x, heP_x]
  change _ + (0 : Complex.PolydiscHardySpace 1) = _
  exact add_zero _

private theorem exoticTwist_X_pow (n : ℕ) :
    exoticTwist (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1)
      (MvPolynomial.X 0 ^ n)) =
      (n.factorial : ℂ) • polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1)
        (MvPolynomial.X 0 ^ n) := by
  rw [exoticTwist_poly]
  have huniq : MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (MvPolynomial.X 0 ^ n) =
      Polynomial.X ^ n := by
    simp [map_pow, MvPolynomial.uniqueAlgEquiv_apply]
  rw [huniq, scalePolyEquiv_X_pow, map_smul, ← huniq, Submodule.coe_smul]
  congr 1
  change (LinearEquiv.ofInjective (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1))
      (polyInSpace_injective (isOpen_unitPolydisc 1) ⟨0, zero_mem_unitPolydisc 1⟩)
      ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
        (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (MvPolynomial.X 0 ^ n))) :
      Complex.PolydiscHardySpace 1) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

private theorem exoticTwist_mem_polySubmodule1_iff (f : Complex.PolydiscHardySpace 1) :
    exoticTwist f ∈ polySubmodule1 ↔ f ∈ polySubmodule1 := by
  let hW := Submodule.exists_isCompl polySubmodule1
  let eSplit : (polySubmodule1 × hW.choose) ≃ₗ[ℂ] Complex.PolydiscHardySpace 1 :=
    Submodule.prodEquivOfIsCompl polySubmodule1 hW.choose hW.choose_spec
  let twistP : polySubmodule1 ≃ₗ[ℂ] polySubmodule1 :=
    polySubmodule1Equiv.trans (scalePolyEquiv.trans polySubmodule1Equiv.symm)
  obtain ⟨⟨x, y⟩, rfl⟩ := eSplit.surjective f
  have hmem_split : ∀ (u : polySubmodule1) (v : hW.choose),
      eSplit (u, v) ∈ polySubmodule1 ↔ v = 0 := fun u v ↦ by
    have heq : eSplit (u, v) = (u : Complex.PolydiscHardySpace 1) + v := rfl
    rw [heq, Submodule.add_mem_iff_right _ u.2]
    refine ⟨fun hv ↦ Subtype.ext ?_, fun hv ↦ by simp [hv]⟩
    have hbot : (v : Complex.PolydiscHardySpace 1) ∈ polySubmodule1 ⊓ hW.choose := ⟨hv, v.2⟩
    rwa [hW.choose_spec.inf_eq_bot, Submodule.mem_bot] at hbot
  have htwist_app : exoticTwist (eSplit (x, y)) = eSplit (twistP x, y) := by
    change eSplit (LinearEquiv.prodCongr twistP (LinearEquiv.refl ℂ hW.choose)
      (eSplit.symm (eSplit (x, y)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [htwist_app, hmem_split, hmem_split]

/-- Type synonym of `Complex.PolydiscHardySpace 1` keeping the same holomorphic function
evaluation and vector-space operations, while pulling back the Hilbert-space norm along the
factorial-scaling linear automorphism `exoticTwist`. -/
@[ext]
private structure ExoticHardySpace where
  toPolydisc : Complex.PolydiscHardySpace 1

private noncomputable instance instNormedAddCommGroupExoticHardySpace :
    NormedAddCommGroup ExoticHardySpace :=
  let _ : AddCommGroup ExoticHardySpace :=
    Equiv.addCommGroup
      ⟨ExoticHardySpace.toPolydisc, ExoticHardySpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  NormedAddCommGroup.induced ExoticHardySpace (Complex.PolydiscHardySpace 1)
    ({ toFun := fun f ↦ exoticTwist f.toPolydisc
       map_zero' := map_zero exoticTwist
       map_add' := fun f g ↦ map_add exoticTwist f.toPolydisc g.toPolydisc } :
      ExoticHardySpace →+ Complex.PolydiscHardySpace 1)
    (fun _ _ h ↦ ExoticHardySpace.ext (exoticTwist.injective h))

private noncomputable instance instNormedSpaceExoticHardySpace :
    NormedSpace ℂ ExoticHardySpace where
  smul c f := ⟨c • f.toPolydisc⟩
  one_smul _ := ExoticHardySpace.ext (one_smul ℂ _)
  mul_smul _ _ _ := ExoticHardySpace.ext (mul_smul _ _ _)
  smul_zero _ := ExoticHardySpace.ext (smul_zero _)
  smul_add _ _ _ := ExoticHardySpace.ext (smul_add _ _ _)
  add_smul _ _ _ := ExoticHardySpace.ext (add_smul _ _ _)
  zero_smul _ := ExoticHardySpace.ext (zero_smul ℂ _)
  norm_smul_le c f := by
    change ‖exoticTwist (c • f.toPolydisc)‖ ≤ ‖c‖ * ‖exoticTwist f.toPolydisc‖
    rw [map_smul]
    exact norm_smul_le c _

private noncomputable def exoticToPolydiscEquiv :
    ExoticHardySpace ≃ₗᵢ[ℂ] Complex.PolydiscHardySpace 1 where
  toFun f := exoticTwist f.toPolydisc
  invFun g := ⟨exoticTwist.symm g⟩
  left_inv f := ExoticHardySpace.ext (exoticTwist.symm_apply_apply f.toPolydisc)
  right_inv g := exoticTwist.apply_symm_apply g
  map_add' f g := map_add exoticTwist f.toPolydisc g.toPolydisc
  map_smul' c f := map_smul exoticTwist c f.toPolydisc
  norm_map' _ := rfl

private noncomputable instance instCompleteSpaceExoticHardySpace :
    CompleteSpace ExoticHardySpace :=
  exoticToPolydiscEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

private noncomputable instance instFunLikeExoticHardySpace :
    FunLike ExoticHardySpace (Fin 1 → ℂ) ℂ where
  coe f z := f.toPolydisc z
  coe_injective _ _ hfg := ExoticHardySpace.ext (DFunLike.coe_injective hfg)

private instance instIsHolomorphicFunctionSpaceExoticHardySpace :
    IsHolomorphicFunctionSpace (unitPolydisc 1) ExoticHardySpace where
  ext_on := fun {f g} hfg ↦
    ExoticHardySpace.ext (IsHolomorphicFunctionSpace.ext_on (Ω := unitPolydisc 1) hfg)
  coe_add_on := fun f g {z} hz ↦
    IsHolomorphicFunctionSpace.coe_add_on (Ω := unitPolydisc 1) f.toPolydisc g.toPolydisc hz
  coe_smul_on := fun c f {z} hz ↦
    IsHolomorphicFunctionSpace.coe_smul_on (Ω := unitPolydisc 1) c f.toPolydisc hz
  differentiableOn := fun f ↦
    IsHolomorphicFunctionSpace.differentiableOn (Ω := unitPolydisc 1) f.toPolydisc
  exists_poly := fun p ↦
    ⟨⟨polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1) p⟩,
      fun z hz ↦ polyInSpace_apply_of_mem (Ω := unitPolydisc 1)
        (X := Complex.PolydiscHardySpace 1) p hz⟩
  dense_poly := by
    have hset : {f : ExoticHardySpace | ∃ p : MvPolynomial (Fin 1) ℂ,
        ∀ z ∈ unitPolydisc 1, f z = MvPolynomial.eval z p} =
        exoticToPolydiscEquiv ⁻¹' (polySubmodule1 : Set (Complex.PolydiscHardySpace 1)) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
      change (∃ p : MvPolynomial (Fin 1) ℂ,
          ∀ z ∈ unitPolydisc 1, f.toPolydisc z = MvPolynomial.eval z p) ↔
        exoticTwist f.toPolydisc ∈ polySubmodule1
      rw [exoticTwist_mem_polySubmodule1_iff]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, IsHolomorphicFunctionSpace.ext_on (Ω := unitPolydisc 1)
          fun z hz ↦ by rw [polyInSpace_apply_of_mem p hz, hp z hz]⟩,
        fun ⟨p, hp⟩ ↦ ⟨p, fun z hz ↦ by rw [← hp, polyInSpace_apply_of_mem p hz]⟩⟩
    rw [hset]
    have hdense : Dense (polySubmodule1 : Set (Complex.PolydiscHardySpace 1)) :=
      denseRange_polyInSpace (Ω := unitPolydisc 1) (X := Complex.PolydiscHardySpace 1)
    exact dense_preimage_of_linearIsometryEquiv exoticToPolydiscEquiv hdense

private instance instIsHolomorphicFunctionSpaceBallExoticHardySpace :
    IsHolomorphicFunctionSpace (Metric.ball (0 : Fin 1 → ℂ) 1) ExoticHardySpace := by
  rw [← unitPolydisc_eq_ball 1]
  exact instIsHolomorphicFunctionSpaceExoticHardySpace

/-- There exists a complex Banach space `X` satisfying
`IsHolomorphicFunctionSpace (Metric.ball (0 : Fin 1 → ℂ) 1) X` that is algebraically invariant
under coordinate multiplication `f ↦ z₀ f`, yet admits no bounded linear coordinate-multiplication
operator `M : X →L[ℂ] X`. -/
theorem exists_holomorphicFunctionSpace_invariant_not_bounded_coordMul :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (_ : FunLike X (Fin 1 → ℂ) ℂ)
      (_ : IsHolomorphicFunctionSpace (Metric.ball (0 : Fin 1 → ℂ) 1) X),
      (∀ f : X, ∃ g : X, ∀ z ∈ Metric.ball (0 : Fin 1 → ℂ) 1, g z = z 0 * f z) ∧
      (¬ ∃ M : X →L[ℂ] X, ∀ (f : X) (z : Fin 1 → ℂ),
        z ∈ Metric.ball (0 : Fin 1 → ℂ) 1 → (M f) z = z 0 * f z) := by
  refine ⟨ExoticHardySpace, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun f ↦ ⟨⟨PolydiscHardy.coordMul 1 0 f.toPolydisc⟩,
      fun z hz ↦ PolydiscHardy.coordMul_apply_of_mem_ball 1 0 f.toPolydisc hz⟩, ?_⟩
  rintro ⟨M, hM⟩
  let mVec : ℕ → ExoticHardySpace := fun n ↦
    ⟨polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1) (MvPolynomial.X 0 ^ n)⟩
  have hM_step : ∀ n : ℕ, M (mVec n) = mVec (n + 1) := fun n ↦
    IsHolomorphicFunctionSpace.ext_on (Ω := unitPolydisc 1) fun z hz ↦ by
      have hz' : z ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := (unitPolydisc_eq_ball 1).symm ▸ hz
      rw [hM (mVec n) z hz']
      change z 0 * (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1)
        (MvPolynomial.X 0 ^ n)) z =
        (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1)
          (MvPolynomial.X 0 ^ (n + 1))) z
      rw [polyInSpace_apply_of_mem _ hz, polyInSpace_apply_of_mem _ hz, map_pow, map_pow,
        MvPolynomial.eval_X, pow_succ']
  have hnorm_poly : ∀ n : ℕ,
      ‖polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1)
        (MvPolynomial.X 0 ^ n)‖ = 1 := fun n ↦ by
    have heq : polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1)
          (MvPolynomial.X 0 ^ n) =
        Complex.PolydiscHardySpace.monomialBasis 1 (fun _ ↦ n) :=
      Complex.PolydiscHardySpace.ext fun z hz ↦ by
        rw [polyInSpace_apply_of_mem _ hz, map_pow, MvPolynomial.eval_X,
          Complex.PolydiscHardySpace.monomialBasis_apply_of_mem 1 (fun _ ↦ n) hz,
          Fin.prod_univ_one]
    rw [heq, ← (Complex.PolydiscHardySpace.toHardyMultidiskEquiv 1).norm_map,
      toHardyMultidiskEquiv_monomialBasis, HardyMultidisk.norm_monomialVec, norm_one]
  have hnorm_mVec : ∀ n : ℕ, ‖mVec n‖ = (n.factorial : ℝ) := fun n ↦ by
    change ‖exoticTwist (polyInSpace (unitPolydisc 1) (Complex.PolydiscHardySpace 1)
      (MvPolynomial.X 0 ^ n))‖ = (n.factorial : ℝ)
    rw [exoticTwist_X_pow, norm_smul, Complex.norm_natCast, hnorm_poly n, mul_one]
  have hbound : ∀ n : ℕ, (n + 1 : ℝ) ≤ ‖M‖ := fun n ↦ by
    have hle := M.le_opNorm (mVec n)
    rw [hM_step n, hnorm_mVec (n + 1), hnorm_mVec n, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one] at hle
    exact le_of_mul_le_mul_right hle (Nat.cast_pos.mpr (Nat.factorial_pos n))
  obtain ⟨n, hn⟩ := exists_nat_gt ‖M‖
  linarith [hbound n]

end Errata1b

end Papers.arxiv_2305_01196
