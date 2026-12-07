module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Rastogi, "Extremal Growth of Multiple
   Toeplitz Operators and Applications to Numerical Stability of Approximation Schemes",
   arXiv:2309.01759, https://arxiv.org/abs/2309.01759v3. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01759.BackwardShiftFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

/-!
# Conjugated Backward Shift Family: Resolvent Formula, Golden-Ratio Constant, and Theorem 3.1

This module completes the formalization of Section 4 (Lemma 4.2 and Propositions 4.6–4.8) and
Section 3 (Theorem 3.1 and Corollary 3.1) of Yash Rastogi, *Extremal Growth of Multiple Toeplitz
Operators and Applications to Numerical Stability of Approximation Schemes* (`arXiv:2309.01759v3`).
All results are proved under standard Lean axioms.

## Main declarations

* `invSubConjCoordSymbol`, `norm_invSubConjCoordSymbol`, `resolvent_toeplitz_conjCoordSymbol`,
  `resolvent_conjShiftOp_eq`: explicit rank-one perturbation formula
  `(z I - A)⁻¹ = T_{(z - z̄)⁻¹} + (β / z²) k_{-β̄} k_{z⁻¹}^*` for `‖β‖ < 1` and `1 < ‖z‖`.
* `goldenGrowthConst`, `goldenGrowthConst_pos`, `goldenGrowthConst_lt_one`,
  `ratio_le_goldenGrowthConst`, `ratio_goldenRatio_eq_goldenGrowthConst`: the golden-ratio extremal
  constant `c₀ = √2 (√5 - 1) / (1 + √5)^(3/2)` maximizing `(r - 1) / (r √(r² - 1))` on `(1, ∞)`.
* `kreissResolventBound_conjShiftOp_le`, `one_le_kreissResolventBound_conjShiftOp`,
  `le_kreissResolventBound_conjShiftOp`: sharp upper and lower bounds for `P(conjShiftOp β)`.
* `theorem_3_1_powerBound`, `theorem_3_1_kreissResolventBound`, `corollary_3_1_asymptotic_growth`:
  two-sided bounds for `M(conjShiftOp β)` and `P(conjShiftOp β)` and `(1 - ‖β‖)^(-1/2)` growth as
  `‖β‖ → 1⁻`.

## Source correspondence

* Section 3, Theorem 3.1: `theorem_3_1_powerBound`, `theorem_3_1_kreissResolventBound`.
* Section 3, Corollary 3.1: `corollary_3_1_asymptotic_growth`.
* Section 4.3, Lemma 4.2 & Proposition 4.6: `invSubConjCoordSymbol`,
  `resolvent_toeplitz_conjCoordSymbol`, `resolvent_conjShiftOp_eq`, `goldenGrowthConst`,
  `kreissResolventBound_conjShiftOp_le`.
* Section 4.4, Propositions 4.7 & 4.8: `one_le_kreissResolventBound_conjShiftOp`,
  `le_kreissResolventBound_conjShiftOp`.

## Formalization Notes

* **Proposition 4.7**: Its proof states that `A` is a contraction, whereas `1 < ‖A‖` for
  `0 < ‖β‖ < 1` (`one_lt_norm_conjShiftOp`); the bound `1 ≤ P(A)` follows unconditionally from
  spectral radius estimates (`one_le_kreissResolventBound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2309_01759

attribute [local instance] nontrivial_hardySpace

/-! ### Section 4.3 (continued): Lemma 4.2, Golden-Ratio Constant, and Proposition 4.6 -/

section Lemma42AndResolventUpper

/-- The geometric series `∑_{k ≥ 0} z⁻¹^(k + 1) z̄^k` in `L∞` of the unit circle, representing
`(z - z̄)⁻¹` for `1 < ‖z‖`. -/
def invSubConjCoordSymbol (z : ℂ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ∑' k : ℕ, z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))

theorem invSubConjCoordSymbol_def (z : ℂ) :
    invSubConjCoordSymbol z = ∑' k : ℕ, z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ)) := rfl

private theorem summable_invSubConjCoordSymbol {z : ℂ} (hz : 1 < ‖z‖) :
    Summable fun k : ℕ ↦ z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ)) := by
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hzinv).mul_left ‖z⁻¹‖) fun k ↦ ?_
  rw [norm_smul, norm_pow, pow_succ', norm_fourierLp_top, mul_one]

private theorem sub_conjCoordSymbol_mul_invSubConjCoordSymbol {z : ℂ} (hz : 1 < ‖z‖) :
    (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) z - conjCoordSymbol) *
      invSubConjCoordSymbol z = 1 := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hsum := summable_invSubConjCoordSymbol hz
  have hsum₀ : Summable fun k : ℕ ↦ z⁻¹ ^ k • fourierLp (T := 1) ∞ (-(k : ℤ)) := by
    have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hzinv) fun k ↦ ?_
    rw [norm_smul, norm_pow, norm_fourierLp_top, mul_one]
  have hz_mul :
      z • invSubConjCoordSymbol z = ∑' k : ℕ, z⁻¹ ^ k • fourierLp (T := 1) ∞ (-(k : ℤ)) := by
    rw [invSubConjCoordSymbol, ← (hsum.hasSum.const_smul z).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz₀, one_mul]
  have hconj_term (k : ℕ) :
      conjCoordSymbol * (z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))) =
        z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-((k + 1 : ℕ) : ℤ)) := by
    rw [mul_smul_comm]
    congr 1
    rw [conjCoordSymbol_def]
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) (fourierLp (T := 1) ∞ (-(k : ℤ))),
      coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) ∞ (-(k : ℤ)),
      coeFn_fourierLp (T := 1) ∞ (-((k + 1 : ℕ) : ℤ))] with t hmul h1 hk hsucc
    rw [hmul, Pi.mul_apply, h1, hk, hsucc, ← fourier_add]
    congr 1
    push_cast
    ring_nf
  have hconj_mul :
      conjCoordSymbol * invSubConjCoordSymbol z =
        ∑' k : ℕ, z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-((k + 1 : ℕ) : ℤ)) := by
    rw [invSubConjCoordSymbol, ← (hsum.hasSum.mul_left conjCoordSymbol).tsum_eq]
    simp_rw [hconj_term]
  have h0 : fourierLp (T := 1) ∞ 0 = 1 := by
    apply Lp.ext
    filter_upwards [coeFn_fourierLp (T := 1) ∞ 0,
      Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t h0 h1
    rw [h0, h1, Pi.one_apply, fourier_zero]
  have hsplit :
      (∑' k : ℕ, z⁻¹ ^ k • fourierLp (T := 1) ∞ (-(k : ℤ))) =
        1 + ∑' k : ℕ, z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-((k + 1 : ℕ) : ℤ)) := by
    convert hsum₀.tsum_eq_zero_add using 2
    rw [pow_zero, one_smul, Nat.cast_zero, neg_zero, h0]
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hz_mul, hconj_mul, hsplit]
  abel

private theorem toeplitz_comp_of_star_mem_hardyMultiplierAlgebra
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : star a ∈ TauCeti.hardyMultiplierAlgebra) :
    TauCeti.toeplitz a * TauCeti.toeplitz b = TauCeti.toeplitz (a * b) := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    TauCeti.adjoint_toeplitz, TauCeti.adjoint_toeplitz, TauCeti.adjoint_toeplitz,
    TauCeti.toeplitz_comp_of_analytic (star b) (star a)
      ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp ha)]
  exact congrArg TauCeti.toeplitz (star_mul a b).symm

private theorem norm_continuousMap_toLp_top' (f : C(UnitAddCircle, ℂ)) :
    ‖ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f‖ = ‖f‖ := by
  rw [ContinuousMap.toLp_def, BoundedContinuousFunction.toLp_top_eq_toLpTop,
    BoundedContinuousFunction.norm_toLpTop]
  rfl

private theorem continuousMap_toLp_top_one' :
    ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ 1 = 1 :=
  Lp.ext ((ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle 1).trans
    Lp.coeFn_one.symm)

private theorem continuousMap_toLp_top_mul' (f g : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (f * g) =
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f *
        ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ g := by
  apply Lp.ext
  filter_upwards
    [ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle (f * g),
      Lp.coeFn_mul (ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ f)
        (ContinuousMap.toLp (E := ℂ) ∞ AddCircle.haarAddCircle ℂ g),
      ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle f,
      ContinuousMap.coeFn_toLp (E := ℂ) (p := ∞) (𝕜 := ℂ) AddCircle.haarAddCircle g]
    with t hfg hmul hf hg
  simp only [hfg, hmul, Pi.mul_apply, ContinuousMap.mul_apply, hf, hg]

/-- The `L∞` norm of `(z - z̄)⁻¹` on the unit circle is `(‖z‖ - 1)⁻¹` for `1 < ‖z‖`. -/
theorem norm_invSubConjCoordSymbol {z : ℂ} (hz : 1 < ‖z‖) :
    ‖invSubConjCoordSymbol z‖ = (‖z‖ - 1)⁻¹ := by
  have hz₀ : 0 < ‖z‖ := zero_lt_one.trans hz
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  refine le_antisymm ?_ ?_
  · have hnorm_sum : Summable fun k : ℕ ↦ ‖z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))‖ := by
      simp_rw [norm_smul, norm_pow, norm_fourierLp_top, mul_one, pow_succ']
      exact (summable_geometric_of_lt_one (norm_nonneg _) hzinv).mul_left ‖z⁻¹‖
    calc ‖invSubConjCoordSymbol z‖
        ≤ ∑' k : ℕ, ‖z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ = ‖z‖⁻¹ * ∑' k : ℕ, ‖z‖⁻¹ ^ k := by
          simp_rw [norm_smul, norm_pow, norm_inv, norm_fourierLp_top, mul_one, pow_succ']
          rw [tsum_mul_left]
      _ = ‖z‖⁻¹ * (1 - ‖z‖⁻¹)⁻¹ := by
          rw [tsum_geometric_of_lt_one (inv_nonneg.mpr hz₀.le) (by simpa using hzinv)]
      _ = (‖z‖ - 1)⁻¹ := by
          have hsub1 : (‖z‖ - 1 : ℝ) ≠ 0 := (sub_pos.mpr hz).ne'
          have hsub2 : (1 - ‖z‖⁻¹ : ℝ) ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hz)).ne'
          field_simp
  · have hnz : ∀ t : UnitAddCircle, z - fourier (T := 1) (-1) t ≠ 0 := fun t ht ↦ by
      have h1 : ‖fourier (T := 1) (-1) t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      have h2 := norm_sub_norm_le z (fourier (T := 1) (-1) t)
      rw [ht, norm_zero, h1] at h2
      linarith
    let gInv : C(UnitAddCircle, ℂ) :=
      { toFun := fun t ↦ (z - fourier (T := 1) (-1) t)⁻¹
        continuous_toFun :=
          (continuous_const.sub (fourier (T := 1) (-1)).continuous).inv₀ hnz }
    let gSub : C(UnitAddCircle, ℂ) := algebraMap ℂ _ z - fourier (T := 1) (-1)
    have hprod_cont : gSub * gInv = 1 := by
      ext t
      simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, gSub, gInv,
        ContinuousMap.sub_apply, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
        smul_eq_mul, mul_one]
      exact mul_inv_cancel₀ (hnz t)
    have hprod_Lp :
        (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) z - conjCoordSymbol) *
          ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gInv = 1 := by
      have hsub :
          algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) z - conjCoordSymbol =
            ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gSub := by
        simp only [conjCoordSymbol_def, gSub, map_sub, Algebra.algebraMap_eq_smul_one, map_smul,
          continuousMap_toLp_top_one']
      rw [hsub, ← continuousMap_toLp_top_mul', hprod_cont, continuousMap_toLp_top_one']
    have hinv_eq :
        invSubConjCoordSymbol z =
          ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gInv := by
      calc invSubConjCoordSymbol z = invSubConjCoordSymbol z * 1 := (mul_one _).symm
        _ = (invSubConjCoordSymbol z *
              (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) z - conjCoordSymbol)) *
              ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gInv := by
              rw [mul_assoc, hprod_Lp]
        _ = ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ gInv := by
              rw [mul_comm (invSubConjCoordSymbol z),
                sub_conjCoordSymbol_mul_invSubConjCoordSymbol hz, one_mul]
    rw [hinv_eq, norm_continuousMap_toLp_top']
    let w : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
    have hw : ‖w‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hz₀.le, div_self hz₀.ne']
    let u : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
    obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective u
    have hf1 : fourier (T := 1) 1 t = w := by
      rw [fourier_one]
      simpa only [AddCircle.homeomorphCircle_apply] using congrArg (fun c : Circle ↦ (c : ℂ)) ht
    have hfm1 : fourier (T := 1) (-1) t = z / (‖z‖ : ℂ) := by
      have hmul := TauCeti.fourier_neg_mul_fourier (T := 1) 1 t
      rw [hf1] at hmul
      have heq : fourier (T := 1) (-1) t = w⁻¹ := eq_inv_of_mul_eq_one_left hmul
      rw [heq]
      dsimp [w]
      rw [inv_div]
      have hnz_r : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀.ne'
      have hnz_c : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).mpr (norm_pos_iff.mp hz₀)
      rw [div_eq_div_iff hnz_c hnz_r, ← Complex.ofReal_mul, ← sq, Complex.mul_conj']
      push_cast
      rfl
    have hgt : ‖gInv t‖ = (‖z‖ - 1)⁻¹ := by
      change ‖(z - fourier (T := 1) (-1) t)⁻¹‖ = (‖z‖ - 1)⁻¹
      rw [hfm1, norm_inv]
      congr 1
      have hsub_eq : z - z / (‖z‖ : ℂ) = (((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z) := by
        push_cast
        ring
      have h1 : 0 ≤ 1 - ‖z‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hz.le)
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1, sub_mul,
        one_mul, inv_mul_cancel₀ hz₀.ne']
    calc (‖z‖ - 1)⁻¹ = ‖gInv t‖ := hgt.symm
      _ ≤ ‖gInv‖ := ContinuousMap.norm_coe_le_norm gInv t

private theorem star_invSubConjCoordSymbol_mem_hardyMultiplierAlgebra {z : ℂ} (hz : 1 < ‖z‖) :
    star (invSubConjCoordSymbol z) ∈ TauCeti.hardyMultiplierAlgebra := by
  have hstar_tsum :
      star (invSubConjCoordSymbol z) =
        ∑' k : ℕ, star (z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))) :=
    (summable_invSubConjCoordSymbol hz).hasSum.star.tsum_eq.symm
  have htendsto :
      Filter.Tendsto
        (fun s : Finset ℕ ↦
          ∑ k ∈ s, star (z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))))
        Filter.atTop (nhds (star (invSubConjCoordSymbol z))) := by
    rw [hstar_tsum]
    exact (summable_invSubConjCoordSymbol hz).star.hasSum
  refine TauCeti.isClosed_hardyMultiplierAlgebra.mem_of_tendsto htendsto ?_
  filter_upwards with s
  refine TauCeti.hardyMultiplierAlgebra.sum_mem fun k _ ↦ ?_
  rw [star_smul, TauCeti.star_fourierLp, neg_neg]
  exact TauCeti.hardyMultiplierAlgebra.smul_mem
    ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (k : ℤ)).mpr (Int.natCast_nonneg k)) _

/-- For `1 < ‖z‖`, the resolvent of `T_{z̄}` is `T_{(z - z̄)⁻¹}`. -/
theorem resolvent_toeplitz_conjCoordSymbol {z : ℂ} (hz : 1 < ‖z‖) :
    resolvent (TauCeti.toeplitz conjCoordSymbol) z =
      TauCeti.toeplitz (invSubConjCoordSymbol z) := by
  have hstar :
      star (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) z - conjCoordSymbol) ∈
        TauCeti.hardyMultiplierAlgebra := by
    rw [star_sub, star_conjCoordSymbol, ← algebraMap_star_comm]
    exact sub_mem (TauCeti.hardyMultiplierAlgebra.algebraMap_mem _)
      coordSymbol_mem_hardyMultiplierAlgebra
  have htop1 :
      TauCeti.toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 1 := by
    simpa only [map_one, one_smul, ContinuousLinearMap.one_def] using
      TauCeti.toeplitz_algebraMap (1 : ℂ)
  have htop_sub :
      TauCeti.toeplitz (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) z -
        conjCoordSymbol) =
      z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) -
        TauCeti.toeplitz conjCoordSymbol := by
    rw [Algebra.algebraMap_eq_smul_one (R := ℂ) (A := Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      map_sub, map_smul, htop1]
  have hmul₁ :
      (z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) -
        TauCeti.toeplitz conjCoordSymbol) * TauCeti.toeplitz (invSubConjCoordSymbol z) = 1 := by
    rw [← htop_sub, toeplitz_comp_of_star_mem_hardyMultiplierAlgebra hstar,
      sub_conjCoordSymbol_mul_invSubConjCoordSymbol hz, htop1]
  have hmul₂ :
      TauCeti.toeplitz (invSubConjCoordSymbol z) *
        (z • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) -
          TauCeti.toeplitz conjCoordSymbol) = 1 := by
    rw [← htop_sub]
    apply ContinuousLinearMap.adjoint.injective
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      TauCeti.adjoint_toeplitz, TauCeti.adjoint_toeplitz,
      TauCeti.toeplitz_comp_of_analytic
        (star (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) z - conjCoordSymbol))
        (star (invSubConjCoordSymbol z))
        ((TauCeti.mem_hardyMultiplierAlgebra_iff
          (star (invSubConjCoordSymbol z))).mp
          (star_invSubConjCoordSymbol_mem_hardyMultiplierAlgebra hz)),
      ← star_mul (invSubConjCoordSymbol z)
        (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) z - conjCoordSymbol),
      mul_comm (invSubConjCoordSymbol z),
      sub_conjCoordSymbol_mul_invSubConjCoordSymbol hz, star_one, htop1,
      ContinuousLinearMap.adjoint_one]
  let u : (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ :=
    ⟨z • 1 - TauCeti.toeplitz conjCoordSymbol,
      TauCeti.toeplitz (invSubConjCoordSymbol z), hmul₁, hmul₂⟩
  change Ring.inverse (u : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) =
    TauCeti.toeplitz (invSubConjCoordSymbol z)
  rw [Ring.inverse_unit]
  rfl

private def adLeftOp (L : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) →L[ℂ]
      (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :=
  LinearMap.mkContinuous
    { toFun := fun (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ↦ ⁅T, L⁆
      map_add' := fun (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ↦ by
        ext h : 1
        change (S (L h) + T (L h)) - L (S h + T h) =
          (S (L h) - L (S h)) + (T (L h) - L (T h))
        rw [map_add]
        abel
      map_smul' := fun (c : ℂ) (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ↦ by
        ext h : 1
        change c • T (L h) - L (c • T h) = c • (T (L h) - L (T h))
        rw [map_smul, smul_sub] }
    (2 * ‖L‖) fun (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Ring.lie_def, sub_eq_add_neg]
      calc ‖T * L + -(L * T)‖
          ≤ ‖T * L‖ + ‖-(L * T)‖ := ContinuousLinearMap.opNorm_add_le _ _
        _ = ‖T * L‖ + ‖L * T‖ := by rw [ContinuousLinearMap.opNorm_neg]
        _ ≤ ‖T‖ * ‖L‖ + ‖L‖ * ‖T‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le T L)
              (ContinuousLinearMap.opNorm_comp_le L T)
        _ = 2 * ‖L‖ * ‖T‖ := by ring

private theorem adLeftOp_apply (L T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    adLeftOp L T = ⁅T, L⁆ := rfl

private theorem smul_lie_op (c : ℂ) (X L : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ⁅c • X, L⁆ = c • ⁅X, L⁆ := by
  ext h : 1
  change c • X (L h) - L (c • X h) = c • (X (L h) - L (X h))
  rw [map_smul, smul_sub]

private theorem mul_smul_op_clm (a : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (c : ℂ) (b : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    a * (c • b) = c • (a * b) := by
  ext h : 1
  exact map_smul a c (b h)

private theorem lie_add_smul_one_op
    (X Y : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (β : ℂ) :
    ⁅X, (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) + β • Y⁆ = β • ⁅X, Y⁆ := by
  ext h : 1
  change X (h + β • Y h) - (X h + β • Y (X h)) = β • (X (Y h) - Y (X h))
  rw [map_add, map_smul, smul_sub]
  abel

private theorem opNorm_smul_clm (c : ℂ) (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ‖c • T‖ = ‖c‖ * ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T x) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      rw [norm_zero, zero_mul]
      exact norm_nonneg ((0 : ℂ) • T)
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hc_pos]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀' hc_pos]
      calc ‖c‖ * ‖T x‖ = ‖(c • T) x‖ := (norm_smul c (T x)).symm
        _ ≤ ‖c • T‖ * ‖x‖ := ContinuousLinearMap.le_opNorm (c • T) x

private theorem opNorm_pow_le_clm (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (n : ℕ) :
    ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le (T ^ n) T).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg T))

private theorem toeplitz_invPow_neg_fourierLp (z : ℂ) (k : ℕ) :
    TauCeti.toeplitz (z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))) =
      (z⁻¹ ^ (k + 1)) • (TauCeti.toeplitz conjCoordSymbol ^ k) := by
  rw [map_smul, toeplitz_conjCoordSymbol_pow]

private theorem norm_lie_conjCoordSymbol_pow_le (k : ℕ) :
    ‖⁅TauCeti.toeplitz conjCoordSymbol ^ k, TauCeti.toeplitz coordSymbol⁆‖ ≤ 2 := by
  rw [Ring.lie_def, sub_eq_add_neg]
  set X := TauCeti.toeplitz conjCoordSymbol ^ k
  set Y := TauCeti.toeplitz coordSymbol
  calc ‖X * Y + -(Y * X)‖
      ≤ ‖X * Y‖ + ‖-(Y * X)‖ := ContinuousLinearMap.opNorm_add_le _ _
    _ = ‖X * Y‖ + ‖Y * X‖ := by rw [ContinuousLinearMap.opNorm_neg]
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le X Y)
          (ContinuousLinearMap.opNorm_comp_le Y X)
    _ ≤ 1 * 1 + 1 * 1 := by
        have h1 : ‖X‖ ≤ 1 :=
          (opNorm_pow_le_clm (TauCeti.toeplitz conjCoordSymbol) k).trans (by
            rw [TauCeti.norm_toeplitz, norm_conjCoordSymbol, one_pow])
        have h2 : ‖Y‖ = 1 := by
          rw [TauCeti.norm_toeplitz, norm_coordSymbol]
        rw [h2]
        exact add_le_add (mul_le_mul_of_nonneg_right h1 zero_le_one)
          (mul_le_mul_of_nonneg_left h1 zero_le_one)
    _ = 2 := by norm_num

private theorem summable_op_of_norm_le_geom
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {f : ℕ → (X →L[ℂ] X)} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ k : ℕ, ‖f k‖ ≤ C * r ^ k) :
    Summable f :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C) hf

private theorem summable_invPow_conjCoordSymbol {z : ℂ} (hz : 1 < ‖z‖) :
    Summable fun k : ℕ ↦ (z⁻¹ ^ (k + 1)) • (TauCeti.toeplitz conjCoordSymbol ^ k) := by
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  refine summable_op_of_norm_le_geom (C := ‖z⁻¹‖) (norm_nonneg _) hzinv fun k ↦ ?_
  calc ‖(z⁻¹ ^ (k + 1)) • (TauCeti.toeplitz conjCoordSymbol ^ k)‖
      = ‖z⁻¹ ^ (k + 1)‖ * ‖TauCeti.toeplitz conjCoordSymbol ^ k‖ := opNorm_smul_clm _ _
    _ ≤ ‖z⁻¹ ^ (k + 1)‖ * 1 :=
        mul_le_mul_of_nonneg_left
          ((opNorm_pow_le_clm (TauCeti.toeplitz conjCoordSymbol) k).trans (by
            rw [TauCeti.norm_toeplitz, norm_conjCoordSymbol, one_pow]))
          (norm_nonneg _)
    _ = ‖z⁻¹‖ * ‖z⁻¹‖ ^ k := by rw [norm_pow, pow_succ', mul_one]

private theorem summable_lie_conjCoordSymbol_pow {β z : ℂ} (hz : 1 < ‖z‖) :
    Summable fun k : ℕ ↦ (z⁻¹ ^ (k + 1) * β) •
      ⁅TauCeti.toeplitz conjCoordSymbol ^ k, TauCeti.toeplitz coordSymbol⁆ := by
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  refine summable_op_of_norm_le_geom (C := ‖z⁻¹‖ * ‖β‖ * 2) (norm_nonneg _) hzinv fun k ↦ ?_
  have hc : ‖z⁻¹ ^ (k + 1) * β‖ = ‖z⁻¹‖ * ‖β‖ * ‖z⁻¹‖ ^ k := by
    rw [norm_mul, norm_pow, pow_succ']
    ring
  calc ‖(z⁻¹ ^ (k + 1) * β) •
          ⁅TauCeti.toeplitz conjCoordSymbol ^ k, TauCeti.toeplitz coordSymbol⁆‖
      = ‖z⁻¹ ^ (k + 1) * β‖ *
          ‖⁅TauCeti.toeplitz conjCoordSymbol ^ k, TauCeti.toeplitz coordSymbol⁆‖ :=
        opNorm_smul_clm _ _
    _ ≤ ‖z⁻¹ ^ (k + 1) * β‖ * 2 :=
        mul_le_mul_of_nonneg_left (norm_lie_conjCoordSymbol_pow_le k) (norm_nonneg _)
    _ = (‖z⁻¹‖ * ‖β‖ * 2) * ‖z⁻¹‖ ^ k := by rw [hc]; ring

private theorem op_tsum_eq_zero_add
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ℕ → (X →L[ℂ] X)} (hf : Summable f) :
    ∑' k : ℕ, f k = f 0 + ∑' m : ℕ, f (m + 1) :=
  hf.tsum_eq_zero_add

private theorem toeplitz_invSubConjCoordSymbol_eq {z : ℂ} (hz : 1 < ‖z‖) :
    TauCeti.toeplitz (invSubConjCoordSymbol z) =
      ∑' k : ℕ, (z⁻¹ ^ (k + 1)) • (TauCeti.toeplitz conjCoordSymbol ^ k) := by
  rw [invSubConjCoordSymbol, TauCeti.toeplitz.map_tsum (summable_invSubConjCoordSymbol hz)]
  exact tsum_congr (toeplitz_invPow_neg_fourierLp z)

private theorem lie_tsum_left_clm
    {f : ℕ → (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)}
    (hf : Summable f) (L : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ⁅∑' k : ℕ, f k, L⁆ = ∑' k : ℕ, ⁅f k, L⁆ :=
  (adLeftOp L).map_tsum hf

private theorem lie_invSubConjCoordSymbol_linearSymbol {β z : ℂ} (hz : 1 < ‖z‖) :
    ⁅TauCeti.toeplitz (invSubConjCoordSymbol z), TauCeti.toeplitz (linearSymbol β)⁆ =
      ∑' m : ℕ, (z⁻¹ ^ (m + 2) * β) •
        rankOneOp (TauCeti.hardyBasis 0) (TauCeti.hardyBasis m) := by
  have htop1 :
      TauCeti.toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 1 := by
    simpa only [map_one, one_smul, ContinuousLinearMap.one_def] using
      TauCeti.toeplitz_algebraMap (1 : ℂ)
  have hlin :
      TauCeti.toeplitz (linearSymbol β) = 1 + β • TauCeti.toeplitz coordSymbol := by
    rw [linearSymbol_def, map_add, map_smul, htop1]
  have hterm (k : ℕ) :
      ⁅(z⁻¹ ^ (k + 1)) • (TauCeti.toeplitz conjCoordSymbol ^ k),
        TauCeti.toeplitz (linearSymbol β)⁆ =
        (z⁻¹ ^ (k + 1) * β) •
          ⁅TauCeti.toeplitz conjCoordSymbol ^ k, TauCeti.toeplitz coordSymbol⁆ := by
    rw [smul_lie_op, hlin, lie_add_smul_one_op, smul_smul]
  rw [toeplitz_invSubConjCoordSymbol_eq hz,
    lie_tsum_left_clm (summable_invPow_conjCoordSymbol hz) (TauCeti.toeplitz (linearSymbol β)),
    tsum_congr hterm, op_tsum_eq_zero_add (summable_lie_conjCoordSymbol_pow hz),
    lie_adjoint_shift_pow_shift_zero, smul_zero, zero_add]
  refine tsum_congr fun m ↦ ?_
  rw [lie_adjoint_shift_pow_shift (Nat.succ_pos m)]
  rfl

/-- **Lemma 4.2.** For `‖β‖ < 1` and `1 < ‖z‖`,
`(z I - conjShiftOp β)⁻¹ = T_{(z - z̄)⁻¹} + (β / z²) k_{-β̄} k_{z⁻¹}^*`. -/
theorem resolvent_conjShiftOp_eq {β : ℂ} (hβ : ‖β‖ < 1) {z : ℂ} (hz : 1 < ‖z‖) :
    resolvent (conjShiftOp β) z =
      TauCeti.toeplitz (invSubConjCoordSymbol z) +
        (β / z ^ 2) • rankOneOp
          (TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩)
          (TauCeti.HardySpace.reproducingKernel
            ⟨z⁻¹, by simpa [norm_inv] using inv_lt_one_of_one_lt₀ hz⟩) := by
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  let wz : Metric.ball (0 : ℂ) 1 := ⟨z⁻¹, by simpa using hzinv⟩
  have hres := resolvent_conj_eq_add_commutator (linearSymbolUnit hβ)
    (TauCeti.toeplitz conjCoordSymbol) z
  change resolvent (TauCeti.toeplitz (invLinearSymbol β) *
    TauCeti.toeplitz conjCoordSymbol * TauCeti.toeplitz (linearSymbol β)) z = _ at hres
  rw [← conjShiftOp_eq_of_norm_lt_one hβ, resolvent_toeplitz_conjCoordSymbol hz] at hres
  have hlie_shift :
      ⁅TauCeti.toeplitz (invSubConjCoordSymbol z), TauCeti.toeplitz (linearSymbol β)⁆ =
        ∑' m : ℕ, (z⁻¹ ^ (m + 2) * β) •
          rankOneOp (TauCeti.hardyBasis 0) (TauCeti.hardyBasis m) :=
    lie_invSubConjCoordSymbol_linearSymbol hz
  let R₀ : TauCeti.HardySpace →L[ℝ] (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ rankOneOp (TauCeti.hardyBasis 0) v
        map_add' := fun u v ↦ by
          ext h : 1
          simp [rankOneOp_apply, inner_add_left (𝕜 := ℂ), add_smul]
        map_smul' := fun r v ↦ by
          ext h : 1
          change ⟪r • v, h⟫_ℂ • TauCeti.hardyBasis 0 = r • (⟪v, h⟫_ℂ • TauCeti.hardyBasis 0)
          have hrv : (r : ℂ) • v = r • v := Complex.coe_smul r v
          have h1 : ⟪r • v, h⟫_ℂ = (r : ℂ) * ⟪v, h⟫_ℂ := by
            rw [← hrv, inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
              Complex.conj_ofReal]
          rw [h1, mul_smul]
          rfl }
      1 fun v ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, norm_rankOneOp,
          TauCeti.hardyBasis.orthonormal.norm_eq_one 0, one_mul]
  have hkwz_sum :
      HasSum (fun m : ℕ ↦ (starRingEnd ℂ z⁻¹) ^ m • TauCeti.hardyBasis m)
        (TauCeti.HardySpace.reproducingKernel wz) := by
    simpa [wz] using TauCeti.hardyBasis.hasSum_repr (TauCeti.HardySpace.reproducingKernel wz)
  have hrank_sum :
      rankOneOp (TauCeti.hardyBasis 0) (TauCeti.HardySpace.reproducingKernel wz) =
        ∑' m : ℕ, z⁻¹ ^ m • rankOneOp (TauCeti.hardyBasis 0) (TauCeti.hardyBasis m) := by
    change R₀ (TauCeti.HardySpace.reproducingKernel wz) = _
    rw [← (R₀.hasSum hkwz_sum).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    change rankOneOp (TauCeti.hardyBasis 0)
      ((starRingEnd ℂ z⁻¹) ^ m • TauCeti.hardyBasis m) = _
    rw [rankOneOp_smul, map_pow, starRingEnd_self_apply]
  have hsum_rk :
      Summable fun m : ℕ ↦ z⁻¹ ^ m • rankOneOp (TauCeti.hardyBasis 0) (TauCeti.hardyBasis m) := by
    refine summable_op_of_norm_le_geom (C := 1) (norm_nonneg _) hzinv fun m ↦ ?_
    rw [opNorm_smul_clm, norm_pow, norm_rankOneOp,
      TauCeti.hardyBasis.orthonormal.norm_eq_one 0,
      TauCeti.hardyBasis.orthonormal.norm_eq_one m, mul_one, mul_one, one_mul]
  have hlie_rk :
      ⁅TauCeti.toeplitz (invSubConjCoordSymbol z), TauCeti.toeplitz (linearSymbol β)⁆ =
        (β / z ^ 2) •
          rankOneOp (TauCeti.hardyBasis 0) (TauCeti.HardySpace.reproducingKernel wz) := by
    rw [hlie_shift, hrank_sum, ← (hsum_rk.hasSum.const_smul (β / z ^ 2)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [smul_smul]
    congr 1
    rw [div_eq_mul_inv, inv_pow, pow_add]
    ring
  change resolvent (conjShiftOp β) z =
    TauCeti.toeplitz (invSubConjCoordSymbol z) +
      TauCeti.toeplitz (invLinearSymbol β) *
        ⁅TauCeti.toeplitz (invSubConjCoordSymbol z), TauCeti.toeplitz (linearSymbol β)⁆ at hres
  rw [hres, hlie_rk]
  change TauCeti.toeplitz (invSubConjCoordSymbol z) +
    TauCeti.toeplitz (invLinearSymbol β) * ((β / z ^ 2) • rankOneOp _ _) = _
  rw [mul_smul_op_clm]
  congr 2
  change TauCeti.toeplitz (invLinearSymbol β) ∘L
    rankOneOp (TauCeti.hardyBasis 0) (TauCeti.HardySpace.reproducingKernel wz) = _
  rw [comp_rankOneOp, toeplitz_invLinearSymbol_hardyBasis_zero hβ]

/-- The golden-ratio extremal constant `c₀ = √2 (√5 - 1) / (1 + √5)^(3/2)`. -/
def goldenGrowthConst : ℝ :=
  Real.sqrt 2 * (Real.sqrt 5 - 1) / (1 + Real.sqrt 5) ^ ((3 : ℝ) / 2)

theorem goldenGrowthConst_def :
    goldenGrowthConst = Real.sqrt 2 * (Real.sqrt 5 - 1) / (1 + Real.sqrt 5) ^ ((3 : ℝ) / 2) :=
  rfl

private theorem sqrt_five_gt_one : (1 : ℝ) < Real.sqrt 5 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private theorem sqrt_five_lt_three : Real.sqrt 5 < (3 : ℝ) :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

theorem goldenGrowthConst_pos : 0 < goldenGrowthConst := by
  have h1 : 0 < Real.sqrt 5 - 1 := sub_pos.mpr sqrt_five_gt_one
  have h2 : 0 < 1 + Real.sqrt 5 := by linarith [sqrt_five_gt_one]
  unfold goldenGrowthConst
  positivity

theorem goldenGrowthConst_sq : goldenGrowthConst ^ 2 = (5 * Real.sqrt 5 - 11) / 2 := by
  have h2 : 0 < 1 + Real.sqrt 5 := by linarith [sqrt_five_gt_one]
  have hrpow :
      (1 + Real.sqrt 5) ^ ((3 : ℝ) / 2) = (1 + Real.sqrt 5) * Real.sqrt (1 + Real.sqrt 5) := by
    have h32 : (3 : ℝ) / 2 = (1 : ℝ) + (1 : ℝ) / 2 := by norm_num
    rw [h32, Real.rpow_add h2, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [goldenGrowthConst, hrpow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    mul_pow, Real.sq_sqrt h2.le]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hden : ((1 + Real.sqrt 5) ^ 2 * (1 + Real.sqrt 5)) ≠ 0 := by positivity
  rw [div_eq_div_iff hden (by norm_num)]
  nlinarith [h5, sqrt_five_gt_one]

theorem goldenGrowthConst_lt_one : goldenGrowthConst < 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hsq : goldenGrowthConst ^ 2 < 1 ^ 2 := by
    rw [goldenGrowthConst_sq, one_pow]
    nlinarith [h5, sqrt_five_lt_three]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

/-- Equality at the golden ratio `r₀ = (1 + √5) / 2`. -/
theorem ratio_goldenRatio_eq_goldenGrowthConst :
    let r₀ := (1 + Real.sqrt 5) / 2
    (r₀ - 1) / (r₀ * Real.sqrt (r₀ ^ 2 - 1)) = goldenGrowthConst := by
  dsimp only
  set r₀ := (1 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hr₀_sub : r₀ - 1 = (Real.sqrt 5 - 1) / 2 := by dsimp [r₀]; ring
  have hr₀_sq_sub : r₀ ^ 2 - 1 = (1 + Real.sqrt 5) / 2 := by
    dsimp [r₀]
    nlinarith [h5]
  have h2 : 0 < 1 + Real.sqrt 5 := by linarith [sqrt_five_gt_one]
  have hrpow :
      (1 + Real.sqrt 5) ^ ((3 : ℝ) / 2) = (1 + Real.sqrt 5) * Real.sqrt (1 + Real.sqrt 5) := by
    have h32 : (3 : ℝ) / 2 = (1 : ℝ) + (1 : ℝ) / 2 := by norm_num
    rw [h32, Real.rpow_add h2, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hr₀_sub, hr₀_sq_sub, Real.sqrt_div h2.le, goldenGrowthConst, hrpow]
  have hden1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hden2 : Real.sqrt (1 + Real.sqrt 5) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hden3 : 1 + Real.sqrt 5 ≠ 0 := h2.ne'
  dsimp [r₀]
  field_simp

/-- Sharp upper bound `(r - 1) / (r √(r² - 1)) ≤ goldenGrowthConst` for all `r > 1`. -/
theorem ratio_le_goldenGrowthConst {r : ℝ} (hr : 1 < r) :
    (r - 1) / (r * Real.sqrt (r ^ 2 - 1)) ≤ goldenGrowthConst := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have hlhs_nonneg : 0 ≤ (r - 1) / (r * Real.sqrt (r ^ 2 - 1)) := by positivity
  refine le_of_sq_le_sq ?_ goldenGrowthConst_pos.le
  set r₀ := (1 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hr₀_sq : r₀ ^ 2 = r₀ + 1 := by dsimp [r₀]; nlinarith [h5]
  have hr₀_pow5 : r₀ ^ 5 = 5 * r₀ + 3 := by
    calc r₀ ^ 5 = (r₀ ^ 2) ^ 2 * r₀ := by ring
      _ = (r₀ + 1) ^ 2 * r₀ := by rw [hr₀_sq]
      _ = (r₀ ^ 2 + 2 * r₀ + 1) * r₀ := by ring
      _ = (3 * r₀ + 2) * r₀ := by rw [hr₀_sq]; ring
      _ = 3 * r₀ ^ 2 + 2 * r₀ := by ring
      _ = 5 * r₀ + 3 := by rw [hr₀_sq]; ring
  have hr₀_pow : r₀ ^ 5 * goldenGrowthConst ^ 2 = 1 := by
    rw [goldenGrowthConst_sq, hr₀_pow5]
    dsimp [r₀]
    nlinarith [h5]
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [sqrt_five_gt_one]
  have hpoly : r ^ 2 * (r + 1) - r₀ ^ 5 * (r - 1) = (r - r₀) ^ 2 * (r + 2 * r₀ + 1) := by
    rw [hr₀_pow5]
    dsimp [r₀]
    nlinarith [h5]
  have hpoly_nonneg : 0 ≤ r ^ 2 * (r + 1) - r₀ ^ 5 * (r - 1) := by
    rw [hpoly]
    positivity
  have hsq_lhs :
      ((r - 1) / (r * Real.sqrt (r ^ 2 - 1))) ^ 2 = (r - 1) / (r ^ 2 * (r + 1)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hr2.le]
    have hfactor : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [hfactor]
    have hrm1 : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
    have hrp1 : r + 1 ≠ 0 := by linarith
    field_simp
  rw [hsq_lhs, div_le_iff₀ (by positivity)]
  calc r - 1 = (r - 1) * (r₀ ^ 5 * goldenGrowthConst ^ 2) := by rw [hr₀_pow, mul_one]
    _ = goldenGrowthConst ^ 2 * (r₀ ^ 5 * (r - 1)) := by ring
    _ ≤ goldenGrowthConst ^ 2 * (r ^ 2 * (r + 1)) :=
        mul_le_mul_of_nonneg_left (sub_nonneg.mp hpoly_nonneg) (sq_nonneg goldenGrowthConst)

private theorem infDist_closedBall_zero_one {z : ℂ} (hz : 1 < ‖z‖) :
    Metric.infDist z (Metric.closedBall 0 1) = ‖z‖ - 1 := by
  have hz₀ : 0 < ‖z‖ := zero_lt_one.trans hz
  refine le_antisymm ?_ (sub_one_le_infDist_of_subset_closedBall ⟨0, by simp⟩ subset_rfl z)
  let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
  have hw_mem : w ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, w, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hz₀.le), inv_mul_cancel₀ hz₀.ne', le_rfl]
  calc Metric.infDist z (Metric.closedBall 0 1) ≤ dist z w :=
        Metric.infDist_le_dist_of_mem hw_mem
    _ = ‖((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z‖ := by
        rw [dist_eq_norm]
        dsimp [w]
        congr 1
        push_cast
        ring
    _ = ‖z‖ - 1 := by
        have h1 : 0 ≤ 1 - ‖z‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hz.le)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1, sub_mul, one_mul,
          inv_mul_cancel₀ hz₀.ne']

/-- **Proposition 4.6.** For `‖β‖ < 1`,
`P(conjShiftOp β) ≤ 1 + goldenGrowthConst * ‖β‖ / √(1 - ‖β‖²)`. -/
theorem kreissResolventBound_conjShiftOp_le {β : ℂ} (hβ : ‖β‖ < 1) :
    kreissResolventBound (conjShiftOp β) ≤
      ENNReal.ofReal (1 + goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) := by
  refine kreissResolventBound_le_iff.mpr fun z hz ↦ ?_
  have hz₀ : 0 < ‖z‖ := zero_lt_one.trans hz
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  let wβ : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
  let wz : Metric.ball (0 : ℂ) 1 := ⟨z⁻¹, by simpa using hzinv⟩
  have hkβ : ‖TauCeti.HardySpace.reproducingKernel wβ‖ = (Real.sqrt (1 - ‖β‖ ^ 2))⁻¹ := by
    rw [TauCeti.HardySpace.norm_reproducingKernel]
    simp [wβ]
  have hkz : ‖TauCeti.HardySpace.reproducingKernel wz‖ = ‖z‖ / Real.sqrt (‖z‖ ^ 2 - 1) := by
    rw [TauCeti.HardySpace.norm_reproducingKernel]
    have h1 : 1 - ‖(wz : ℂ)‖ ^ 2 = (‖z‖ ^ 2 - 1) / ‖z‖ ^ 2 := by
      simp only [wz, norm_inv, inv_pow]
      field_simp
    rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hz₀.le, inv_div]
  have hres_norm :
      ‖resolvent (conjShiftOp β) z‖ ≤
        (‖z‖ - 1)⁻¹ +
          (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) / (‖z‖ * Real.sqrt (‖z‖ ^ 2 - 1)) := by
    rw [resolvent_conjShiftOp_eq hβ hz]
    calc ‖TauCeti.toeplitz (invSubConjCoordSymbol z) +
            (β / z ^ 2) • rankOneOp (TauCeti.HardySpace.reproducingKernel wβ)
              (TauCeti.HardySpace.reproducingKernel wz)‖
        ≤ ‖TauCeti.toeplitz (invSubConjCoordSymbol z)‖ +
            ‖(β / z ^ 2) • rankOneOp (TauCeti.HardySpace.reproducingKernel wβ)
              (TauCeti.HardySpace.reproducingKernel wz)‖ :=
          norm_add_le (TauCeti.toeplitz (invSubConjCoordSymbol z)) _
      _ = (‖z‖ - 1)⁻¹ +
            (‖β‖ / ‖z‖ ^ 2) *
              ((Real.sqrt (1 - ‖β‖ ^ 2))⁻¹ * (‖z‖ / Real.sqrt (‖z‖ ^ 2 - 1))) := by
          rw [TauCeti.norm_toeplitz, norm_invSubConjCoordSymbol hz, norm_smul, norm_div,
            norm_pow, norm_rankOneOp, hkβ, hkz]
      _ = (‖z‖ - 1)⁻¹ +
            (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) / (‖z‖ * Real.sqrt (‖z‖ ^ 2 - 1)) := by
          have hz_ne : ‖z‖ ≠ 0 := hz₀.ne'
          field_simp
  have hmul_le :
      Metric.infDist z (spectrum ℂ (conjShiftOp β)) * ‖resolvent (conjShiftOp β) z‖ ≤
        1 + goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by
    rw [spectrum_conjShiftOp hβ, infDist_closedBall_zero_one hz]
    have hzm1 : 0 < ‖z‖ - 1 := sub_pos.mpr hz
    calc (‖z‖ - 1) * ‖resolvent (conjShiftOp β) z‖
        ≤ (‖z‖ - 1) *
            ((‖z‖ - 1)⁻¹ +
              (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) / (‖z‖ * Real.sqrt (‖z‖ ^ 2 - 1))) :=
          mul_le_mul_of_nonneg_left hres_norm hzm1.le
      _ = 1 + ((‖z‖ - 1) / (‖z‖ * Real.sqrt (‖z‖ ^ 2 - 1))) *
            (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) := by
          rw [mul_add, mul_inv_cancel₀ hzm1.ne']
          ring
      _ ≤ 1 + goldenGrowthConst * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) := by
          gcongr
          exact ratio_le_goldenGrowthConst hz
      _ = 1 + goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by ring
  rw [← ofReal_norm, ← ENNReal.ofReal_mul Metric.infDist_nonneg]
  exact ENNReal.ofReal_le_ofReal hmul_le

end Lemma42AndResolventUpper

/-! ### Section 4.4: Lower Bounds for the Resolvent Condition -/

section ResolventLowerBounds

/-- **Proposition 4.7.** For `‖β‖ < 1`, `1 ≤ P(conjShiftOp β)`. -/
theorem one_le_kreissResolventBound_conjShiftOp {β : ℂ} (hβ : ‖β‖ < 1) :
    1 ≤ kreissResolventBound (conjShiftOp β) :=
  one_le_kreissResolventBound (conjShiftOp β) (spectrum_conjShiftOp hβ).subset

private theorem inner_invSubConjCoordSymbol_reproducingKernel
    {z : ℂ} (hz : 1 < ‖z‖) (wβ wz : Metric.ball (0 : ℂ) 1)
    (hwz : (wz : ℂ) = z⁻¹) :
    ⟪TauCeti.HardySpace.reproducingKernel wβ,
      TauCeti.toeplitz (invSubConjCoordSymbol z) (TauCeti.HardySpace.reproducingKernel wz)⟫_ℂ =
      (z - (starRingEnd ℂ z)⁻¹)⁻¹ * (1 - starRingEnd ℂ z⁻¹ * (wβ : ℂ))⁻¹ := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hzinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hstar_tsum :
      star (invSubConjCoordSymbol z) =
        ∑' k : ℕ, star (z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))) :=
    (summable_invSubConjCoordSymbol hz).hasSum.star.tsum_eq.symm
  have hstar_mem : star (invSubConjCoordSymbol z) ∈ TauCeti.hardyMultiplierAlgebra := by
    have htendsto :
        Filter.Tendsto
          (fun s : Finset ℕ ↦
            ∑ k ∈ s, star (z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ))))
          Filter.atTop (nhds (star (invSubConjCoordSymbol z))) := by
      rw [hstar_tsum]
      exact (summable_invSubConjCoordSymbol hz).star.hasSum
    refine TauCeti.isClosed_hardyMultiplierAlgebra.mem_of_tendsto htendsto ?_
    filter_upwards with s
    refine TauCeti.hardyMultiplierAlgebra.sum_mem fun k _ ↦ ?_
    rw [star_smul, TauCeti.star_fourierLp, neg_neg]
    exact TauCeti.hardyMultiplierAlgebra.smul_mem
      ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff (k : ℤ)).mpr (Int.natCast_nonneg k)) _
  have htop_adj :
      TauCeti.toeplitz (invSubConjCoordSymbol z) =
        (TauCeti.toeplitz (star (invSubConjCoordSymbol z))).adjoint := by
    rw [TauCeti.adjoint_toeplitz, star_star]
  have hdisk0 :
      (TauCeti.toeplitz (star (invSubConjCoordSymbol z)) (TauCeti.hardyBasis 0)).diskFunction wz =
        (starRingEnd ℂ z)⁻¹ * (1 - (starRingEnd ℂ z)⁻¹ * z⁻¹)⁻¹ := by
    have hsum_star := (summable_invSubConjCoordSymbol hz).star
    have hsum_op :
        Summable fun k : ℕ ↦
          TauCeti.toeplitz (star (z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ)))) :=
      TauCeti.toeplitz.summable hsum_star
    have hsum_val :
        Summable fun k : ℕ ↦
          (TauCeti.toeplitz (star (z⁻¹ ^ (k + 1) • fourierLp (T := 1) ∞ (-(k : ℤ)))))
            (TauCeti.hardyBasis 0) :=
      (ContinuousLinearMap.apply ℂ TauCeti.HardySpace (TauCeti.hardyBasis 0)).summable hsum_op
    have hseries :
        (TauCeti.toeplitz (star (invSubConjCoordSymbol z)) (TauCeti.hardyBasis 0)).diskFunction wz =
          ∑' k : ℕ, ((starRingEnd ℂ z)⁻¹ * z⁻¹) ^ k * (starRingEnd ℂ z)⁻¹ := by
      rw [← TauCeti.HardySpace.diskEvaluation_apply wz, hstar_tsum,
        TauCeti.toeplitz.map_tsum hsum_star,
        ← ContinuousLinearMap.apply_apply (𝕜 := ℂ) (TauCeti.hardyBasis 0),
        (ContinuousLinearMap.apply ℂ TauCeti.HardySpace (TauCeti.hardyBasis 0)).map_tsum hsum_op]
      simp_rw [ContinuousLinearMap.apply_apply]
      rw [(TauCeti.HardySpace.diskEvaluation wz).map_tsum hsum_val]
      refine tsum_congr fun k ↦ ?_
      rw [star_smul, TauCeti.star_fourierLp, neg_neg, map_smul, smul_apply,
        TauCeti.toeplitz_fourierLp_natCast_hardyBasis, add_zero,
        map_smul, smul_eq_mul, TauCeti.HardySpace.diskEvaluation_apply wz,
        TauCeti.HardySpace.diskFunction_hardyBasis, hwz, star_pow, star_inv₀,
        Complex.star_def, mul_pow, pow_succ]
      ring
    have hnorm_prod : ‖(starRingEnd ℂ z)⁻¹ * z⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, norm_inv, Complex.norm_conj]
      have hinv1 : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
      have hinv0 : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hz).le
      calc ‖z‖⁻¹ * ‖z‖⁻¹ ≤ ‖z‖⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hinv1.le hinv0
        _ = ‖z‖⁻¹ := mul_one _
        _ < 1 := hinv1
    rw [hseries, tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm_prod, mul_comm]
  have hstar_disk :
      starRingEnd ℂ
          ((TauCeti.toeplitz (star (invSubConjCoordSymbol z))
            (TauCeti.hardyBasis 0)).diskFunction wz) =
        (z - (starRingEnd ℂ z)⁻¹)⁻¹ := by
    rw [hdisk0, map_mul, map_inv₀, map_inv₀, starRingEnd_self_apply, map_sub, map_one,
      map_mul, map_inv₀, map_inv₀, starRingEnd_self_apply]
    have h1 : z - (starRingEnd ℂ z)⁻¹ ≠ 0 := by
      intro h0
      have heq : z = (starRingEnd ℂ z)⁻¹ := sub_eq_zero.mp h0
      have hn : ‖z‖ = ‖(starRingEnd ℂ z)⁻¹‖ := congrArg norm heq
      rw [norm_inv, Complex.norm_conj] at hn
      have hpos_inv : 0 < ‖z‖⁻¹ := inv_pos.mpr (zero_lt_one.trans hz)
      have hlt_inv : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
      linarith
    have h2 : 1 - z⁻¹ * (starRingEnd ℂ z)⁻¹ ≠ 0 := by
      intro h0
      have heq : z⁻¹ * (starRingEnd ℂ z)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq
      rw [norm_one, norm_mul, norm_inv, norm_inv, Complex.norm_conj] at hn
      have hpos_inv : 0 < ‖z‖⁻¹ := inv_pos.mpr (zero_lt_one.trans hz)
      have hlt_inv : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
      nlinarith [hpos_inv]
    field_simp
  rw [htop_adj, adjoint_toeplitz_reproducingKernel hstar_mem wz,
    inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
    TauCeti.HardySpace.inner_reproducingKernel, TauCeti.HardySpace.diskFunction_reproducingKernel,
    hstar_disk, hwz]
  simpa only [Metric.mem_ball, dist_zero_right] using wβ.property

/-- **Proposition 4.8.** For `‖β‖ < 1`,
`goldenGrowthConst * ‖β‖ / √(1 - ‖β‖²) ≤ P(conjShiftOp β)`. -/
theorem le_kreissResolventBound_conjShiftOp {β : ℂ} (hβ : ‖β‖ < 1) :
    ENNReal.ofReal (goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) ≤
      kreissResolventBound (conjShiftOp β) := by
  by_cases hβ₀ : β = 0
  · subst hβ₀
    simp
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ₀
  have h1β : 0 < 1 - ‖β‖ ^ 2 := by nlinarith
  set r₀ : ℝ := (1 + Real.sqrt 5) / 2
  have hr₀ : 1 < r₀ := by dsimp [r₀]; linarith [sqrt_five_gt_one]
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hr₀_sq : 0 < r₀ ^ 2 - 1 := by nlinarith
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  let lam : UnitAddCircle → ℂ := fun x ↦ (r₀ : ℂ) * fourier (T := 1) 1 x
  have hlam_norm (x : UnitAddCircle) : ‖lam x‖ = r₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, fourier_apply,
      Circle.norm_coe, mul_one]
  have hlam_gt (x : UnitAddCircle) : 1 < ‖lam x‖ := by rwa [hlam_norm]
  let wβ : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
  let wlam : UnitAddCircle → Metric.ball (0 : ℂ) 1 := fun x ↦
    ⟨(lam x)⁻¹, by simpa [norm_inv, hlam_norm] using inv_lt_one_of_one_lt₀ hr₀⟩
  let u : UnitAddCircle → TauCeti.HardySpace := fun x ↦
    (lam x ^ 2) • TauCeti.HardySpace.reproducingKernel (wlam x)
  let v : TauCeti.HardySpace := β • TauCeti.HardySpace.reproducingKernel wβ
  have hu_norm (x : UnitAddCircle) : ‖u x‖ = r₀ ^ 3 / Real.sqrt (r₀ ^ 2 - 1) := by
    rw [norm_smul, norm_pow, hlam_norm, TauCeti.HardySpace.norm_reproducingKernel]
    have h1 : 1 - ‖(wlam x : ℂ)‖ ^ 2 = (r₀ ^ 2 - 1) / r₀ ^ 2 := by
      simp only [wlam, norm_inv, hlam_norm, inv_pow]
      field_simp
    rw [h1, Real.sqrt_div hr₀_sq.le, Real.sqrt_sq hr₀_pos.le, inv_div]
    ring
  have hv_norm : ‖v‖ = ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by
    rw [norm_smul, TauCeti.HardySpace.norm_reproducingKernel]
    simp [wβ, div_eq_mul_inv]
  have hu_pos (x : UnitAddCircle) : 0 < ‖u x‖ := by rw [hu_norm]; positivity
  have hv_pos : 0 < ‖v‖ := by rw [hv_norm]; positivity
  let Q : UnitAddCircle → ℂ := fun x ↦
    ⟪v, resolvent (conjShiftOp β) (lam x) (u x)⟫_ℂ / ((‖u x‖ * ‖v‖ : ℝ) : ℂ)
  have hP_lt : kreissResolventBound (conjShiftOp β) < ⊤ :=
    (kreissResolventBound_conjShiftOp_le hβ).trans_lt ENNReal.ofReal_lt_top
  let M : ℝ := (kreissResolventBound (conjShiftOp β)).toReal / (r₀ - 1)
  have hQ_bound (x : UnitAddCircle) : ‖Q x‖ ≤ M := by
    have hnorm_Q : ‖Q x‖ ≤ ‖resolvent (conjShiftOp β) (lam x)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (hu_pos x) hv_pos), div_le_iff₀ (mul_pos (hu_pos x) hv_pos)]
      calc ‖⟪v, resolvent (conjShiftOp β) (lam x) (u x)⟫_ℂ‖
          ≤ ‖v‖ * ‖resolvent (conjShiftOp β) (lam x) (u x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖resolvent (conjShiftOp β) (lam x)‖ * ‖u x‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖resolvent (conjShiftOp β) (lam x)‖ * (‖u x‖ * ‖v‖) := by ring
    have hres_le := norm_resolvent_le_of_kreissResolventBound_lt_top hP_lt
      (spectrum_conjShiftOp hβ).subset (hlam_gt x)
    rw [spectrum_conjShiftOp hβ, infDist_closedBall_zero_one (hlam_gt x), hlam_norm] at hres_le
    exact hnorm_Q.trans hres_le
  let F₂ : ℝ := (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) / (r₀ * Real.sqrt (r₀ ^ 2 - 1))
  let q : ℂ := starRingEnd ℂ β / (r₀ : ℂ)
  let C₁ : ℂ :=
    (starRingEnd ℂ β * (r₀ : ℂ) ^ 2 / (((r₀ ^ 2 - 1) / r₀ : ℝ) : ℂ)) /
      (((r₀ ^ 3 / Real.sqrt (r₀ ^ 2 - 1)) * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) : ℝ) : ℂ)
  have hQ_formula (x : UnitAddCircle) :
      Q x = C₁ * fourier (T := 1) 1 x * (1 + q * fourier (T := 1) 1 x)⁻¹ + (F₂ : ℂ) := by
    have hinner1 := inner_invSubConjCoordSymbol_reproducingKernel (hlam_gt x) wβ (wlam x) rfl
    have hf1_conj : starRingEnd ℂ (fourier (T := 1) 1 x) = (fourier (T := 1) 1 x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [Complex.mul_conj', fourier_apply, Circle.norm_coe]
      norm_num
    have hlam_conj_inv : (starRingEnd ℂ (lam x))⁻¹ = (r₀⁻¹ : ℂ) * fourier (T := 1) 1 x := by
      calc (starRingEnd ℂ (lam x))⁻¹
          = (starRingEnd ℂ ((r₀ : ℂ) * fourier (T := 1) 1 x))⁻¹ := rfl
        _ = ((r₀ : ℂ) * starRingEnd ℂ (fourier (T := 1) 1 x))⁻¹ := by
              rw [map_mul, Complex.conj_ofReal]
        _ = ((r₀ : ℂ) * (fourier (T := 1) 1 x)⁻¹)⁻¹ := by rw [hf1_conj]
        _ = (r₀⁻¹ : ℂ) * fourier (T := 1) 1 x := by
              rw [mul_inv, inv_inv, mul_comm]
    have hsub_lam :
        lam x - (starRingEnd ℂ (lam x))⁻¹ =
          (((r₀ ^ 2 - 1) / r₀ : ℝ) : ℂ) * fourier (T := 1) 1 x := by
      rw [hlam_conj_inv]
      dsimp [lam]
      have hr₀_c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      push_cast
      field_simp
    have hden_q :
        1 - starRingEnd ℂ (lam x)⁻¹ * (wβ : ℂ) = 1 + q * fourier (T := 1) 1 x := by
      rw [map_inv₀, hlam_conj_inv]
      dsimp [wβ, q]
      ring
    have hlam_sq_div :
        (lam x ^ 2) / fourier (T := 1) 1 x = (r₀ : ℂ) ^ 2 * fourier (T := 1) 1 x := by
      have hf1_ne : fourier (T := 1) 1 x ≠ 0 := TauCeti.fourier_apply_ne_zero 1 x
      dsimp [lam]
      field_simp
    have hterm1 :
        ⟪v, TauCeti.toeplitz (invSubConjCoordSymbol (lam x)) (u x)⟫_ℂ /
            ((‖u x‖ * ‖v‖ : ℝ) : ℂ) =
          C₁ * fourier (T := 1) 1 x * (1 + q * fourier (T := 1) 1 x)⁻¹ := by
      have hinner_u :
          ⟪v, TauCeti.toeplitz (invSubConjCoordSymbol (lam x)) (u x)⟫_ℂ =
            starRingEnd ℂ β * lam x ^ 2 *
              ⟪TauCeti.HardySpace.reproducingKernel wβ,
                TauCeti.toeplitz (invSubConjCoordSymbol (lam x))
                  (TauCeti.HardySpace.reproducingKernel (wlam x))⟫_ℂ := by
        dsimp only [v, u]
        rw [map_smul, inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace)]
        ring
      rw [hinner_u, hinner1, hsub_lam, hden_q, hu_norm, hv_norm]
      have hnum :
          starRingEnd ℂ β * lam x ^ 2 / fourier (T := 1) 1 x =
            starRingEnd ℂ β * ((r₀ : ℂ) ^ 2 * fourier (T := 1) 1 x) := by
        rw [mul_div_assoc, hlam_sq_div]
      calc starRingEnd ℂ β * lam x ^ 2 *
              (((((r₀ ^ 2 - 1) / r₀ : ℝ) : ℂ) * fourier (T := 1) 1 x)⁻¹ *
                (1 + q * fourier (T := 1) 1 x)⁻¹) /
              (((r₀ ^ 3 / Real.sqrt (r₀ ^ 2 - 1)) * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) : ℝ) : ℂ)
          = ((starRingEnd ℂ β * lam x ^ 2 / fourier (T := 1) 1 x) /
              (((r₀ ^ 2 - 1) / r₀ : ℝ) : ℂ) /
              (((r₀ ^ 3 / Real.sqrt (r₀ ^ 2 - 1)) * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) : ℝ) : ℂ)) *
              (1 + q * fourier (T := 1) 1 x)⁻¹ := by
              rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
              ring
        _ = ((starRingEnd ℂ β * ((r₀ : ℂ) ^ 2 * fourier (T := 1) 1 x)) /
              (((r₀ ^ 2 - 1) / r₀ : ℝ) : ℂ) /
              (((r₀ ^ 3 / Real.sqrt (r₀ ^ 2 - 1)) * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) : ℝ) : ℂ)) *
              (1 + q * fourier (T := 1) 1 x)⁻¹ := by
              rw [hnum]
        _ = C₁ * fourier (T := 1) 1 x * (1 + q * fourier (T := 1) 1 x)⁻¹ := by
              dsimp [C₁]
              ring
    have hterm2 :
        ⟪v, ((β / lam x ^ 2) • rankOneOp (TauCeti.HardySpace.reproducingKernel wβ)
              (TauCeti.HardySpace.reproducingKernel (wlam x))) (u x)⟫_ℂ /
            ((‖u x‖ * ‖v‖ : ℝ) : ℂ) = (F₂ : ℂ) := by
      have hlam_ne : lam x ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam_norm]; exact hr₀_pos.ne')
      have hinner2 :
          ⟪v, ((β / lam x ^ 2) • rankOneOp (TauCeti.HardySpace.reproducingKernel wβ)
                (TauCeti.HardySpace.reproducingKernel (wlam x))) (u x)⟫_ℂ =
            ((‖β‖ ^ 2 * ((1 - ‖β‖ ^ 2)⁻¹ * (r₀ ^ 2 / (r₀ ^ 2 - 1))) : ℝ) : ℂ) := by
        dsimp only [v, u]
        rw [smul_apply, rankOneOp_apply,
          inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
          TauCeti.HardySpace.norm_reproducingKernel_sq,
          TauCeti.HardySpace.norm_reproducingKernel_sq]
        have h1 : 1 - ‖(wlam x : ℂ)‖ ^ 2 = (r₀ ^ 2 - 1) / r₀ ^ 2 := by
          simp only [wlam, norm_inv, hlam_norm, inv_pow]
          field_simp
        have h2 : 1 - ‖(wβ : ℂ)‖ ^ 2 = 1 - ‖β‖ ^ 2 := by simp [wβ]
        rw [h1, h2, inv_div]
        have hconj : starRingEnd ℂ β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow]
        have hcancel : (β / lam x ^ 2) * lam x ^ 2 = β := div_mul_cancel₀ _ (pow_ne_zero 2 hlam_ne)
        calc (β / lam x ^ 2) * (starRingEnd ℂ β * (lam x ^ 2 *
              (((r₀ ^ 2 / (r₀ ^ 2 - 1) : ℝ) : ℂ)) * (((1 - ‖β‖ ^ 2)⁻¹ : ℝ) : ℂ)))
            = (starRingEnd ℂ β * ((β / lam x ^ 2) * lam x ^ 2)) *
                (((r₀ ^ 2 / (r₀ ^ 2 - 1) : ℝ) : ℂ) * (((1 - ‖β‖ ^ 2)⁻¹ : ℝ) : ℂ)) := by ring
          _ = ((‖β‖ ^ 2 * ((1 - ‖β‖ ^ 2)⁻¹ * (r₀ ^ 2 / (r₀ ^ 2 - 1))) : ℝ) : ℂ) := by
                rw [hcancel, hconj]
                push_cast
                ring
      rw [hinner2, hu_norm, hv_norm, ← Complex.ofReal_div]
      congr 1
      have hsqrt1 : Real.sqrt (1 - ‖β‖ ^ 2) ^ 2 = 1 - ‖β‖ ^ 2 := Real.sq_sqrt h1β.le
      have hsqrt2 : Real.sqrt (r₀ ^ 2 - 1) ^ 2 = r₀ ^ 2 - 1 := Real.sq_sqrt hr₀_sq.le
      dsimp [F₂]
      have hnz1 : Real.sqrt (1 - ‖β‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1β).ne'
      have hnz2 : Real.sqrt (r₀ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hr₀_sq).ne'
      have hnz3 : ‖β‖ ≠ 0 := hβ_pos.ne'
      have hnz4 : r₀ ≠ 0 := hr₀_pos.ne'
      calc ‖β‖ ^ 2 * ((1 - ‖β‖ ^ 2)⁻¹ * (r₀ ^ 2 / (r₀ ^ 2 - 1))) /
              (r₀ ^ 3 / Real.sqrt (r₀ ^ 2 - 1) * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)))
          = ‖β‖ ^ 2 * ((Real.sqrt (1 - ‖β‖ ^ 2) ^ 2)⁻¹ *
              (r₀ ^ 2 / Real.sqrt (r₀ ^ 2 - 1) ^ 2)) /
              (r₀ ^ 3 / Real.sqrt (r₀ ^ 2 - 1) * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2))) := by
              rw [hsqrt1, hsqrt2]
        _ = (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) / (r₀ * Real.sqrt (r₀ ^ 2 - 1)) := by
              field_simp
    have hQ_def :
        Q x = ⟪v, resolvent (conjShiftOp β) (lam x) (u x)⟫_ℂ / ((‖u x‖ * ‖v‖ : ℝ) : ℂ) := rfl
    rw [hQ_def, resolvent_conjShiftOp_eq hβ (hlam_gt x), add_apply, inner_add_right (𝕜 := ℂ),
      add_div, hterm1, hterm2]
  have hq_norm : ‖q‖ < 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
      div_lt_one hr₀_pos]
    linarith
  have hden_nz : ∀ x : UnitAddCircle, 1 + q * fourier (T := 1) 1 x ≠ 0 := fun x hx ↦ by
    have h1 : ‖q * fourier (T := 1) 1 x‖ = ‖q‖ := by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have h2 := norm_sub_norm_le (1 : ℂ) (-(q * fourier (T := 1) 1 x))
    rw [sub_neg_eq_add, hx, norm_zero, norm_one, norm_neg, h1] at h2
    linarith
  let gCont : C(UnitAddCircle, ℂ) :=
    { toFun := fun x ↦ C₁ * fourier (T := 1) 1 x * (1 + q * fourier (T := 1) 1 x)⁻¹
      continuous_toFun :=
        (continuous_const.mul (fourier (T := 1) 1).continuous).mul
          ((continuous_const.add (continuous_const.mul (fourier (T := 1) 1).continuous)).inv₀
            hden_nz) }
  let qCont : C(UnitAddCircle, ℂ) := gCont + (F₂ : ℂ) • 1
  let gL2 : Lp ℂ 2 μ := ContinuousMap.toLp (E := ℂ) 2 μ ℂ gCont
  let qL2 : Lp ℂ 2 μ := ContinuousMap.toLp (E := ℂ) 2 μ ℂ qCont
  have hsum_gL2 :
      Summable fun k : ℕ ↦ (C₁ * (-q) ^ k) • fourierBasis (T := 1) ((k + 1 : ℕ) : ℤ) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hq_norm).mul_left ‖C₁‖) fun k ↦ ?_
    rw [norm_smul, norm_mul, norm_pow, norm_neg, (fourierBasis (T := 1)).orthonormal.norm_eq_one,
      mul_one]
  have hgL2_eq :
      gL2 = ∑' k : ℕ, (C₁ * (-q) ^ k) • fourierBasis (T := 1) ((k + 1 : ℕ) : ℤ) := by
    let linOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
      Lp.multiplicationOperator (E := ℂ) (1 + q • fourierLp (T := 1) ∞ 1)
    have hlin_gL2 : linOp gL2 = C₁ • fourierBasis (T := 1) 1 := by
      simp_rw [coe_fourierBasis]
      apply Lp.ext
      filter_upwards
        [Lp.multiplicationOperator_ae (1 + q • fourierLp (T := 1) ∞ 1) gL2,
          Lp.coeFn_add (1 : Lp ℂ ∞ μ) (q • fourierLp (T := 1) ∞ 1),
          Lp.coeFn_one (E := ℂ) (μ := μ),
          Lp.coeFn_smul q (fourierLp (T := 1) ∞ 1),
          coeFn_fourierLp (T := 1) ∞ 1,
          ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ gCont,
          Lp.coeFn_smul C₁ (fourierLp (T := 1) 2 1),
          coeFn_fourierLp (T := 1) 2 1]
        with x hmul hadd h1 hsmul hf1 hg hsC hfb1
      rw [hmul, hadd, Pi.add_apply, h1, Pi.one_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf1, hg,
        hsC, Pi.smul_apply, smul_eq_mul, hfb1]
      dsimp [gCont]
      calc (1 + q * fourier (T := 1) 1 x) *
              (C₁ * fourier (T := 1) 1 x * (1 + q * fourier (T := 1) 1 x)⁻¹)
          = (C₁ * fourier (T := 1) 1 x) *
              ((1 + q * fourier (T := 1) 1 x) * (1 + q * fourier (T := 1) 1 x)⁻¹) := by ring
        _ = C₁ * fourier (T := 1) 1 x := by rw [mul_inv_cancel₀ (hden_nz x), mul_one]
    have hlin_apply (f : Lp ℂ 2 μ) :
        linOp f = f + q • Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) f := by
      apply Lp.ext
      filter_upwards
        [Lp.multiplicationOperator_ae (1 + q • fourierLp (T := 1) ∞ 1) f,
          Lp.coeFn_add (1 : Lp ℂ ∞ μ) (q • fourierLp (T := 1) ∞ 1),
          Lp.coeFn_one (E := ℂ) (μ := μ),
          Lp.coeFn_smul q (fourierLp (T := 1) ∞ 1),
          Lp.coeFn_add f (q • Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) f),
          Lp.coeFn_smul q (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) f),
          Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1) f]
        with x hmul hadd hone hsmul hadd2 hsmul2 hmul2
      rw [hmul, hadd, Pi.add_apply, hone, Pi.one_apply, hsmul, Pi.smul_apply, smul_eq_mul,
        hadd2, Pi.add_apply, hsmul2, Pi.smul_apply, smul_eq_mul, hmul2, smul_eq_mul, smul_eq_mul]
      ring
    have hlin_sum :
        linOp (∑' k : ℕ, (C₁ * (-q) ^ k) • fourierBasis (T := 1) ((k + 1 : ℕ) : ℤ)) =
          C₁ • fourierBasis (T := 1) 1 := by
      rw [linOp.map_tsum hsum_gL2]
      have hterm (k : ℕ) :
          linOp ((C₁ * (-q) ^ k) • fourierBasis (T := 1) ((k + 1 : ℕ) : ℤ)) =
            (C₁ * (-q) ^ k) • fourierBasis (T := 1) ((k + 1 : ℕ) : ℤ) -
              (C₁ * (-q) ^ (k + 1)) • fourierBasis (T := 1) ((k + 2 : ℕ) : ℤ) := by
        rw [map_smul]
        rw [hlin_apply, Lp.multiplicationOperator_apply, TauCeti.fourierLp_smul_fourierBasis]
        have hidx : (1 : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) := by omega
        rw [hidx, pow_succ, smul_add, smul_smul, sub_eq_add_neg, ← neg_smul]
        congr 2
        ring
      simp_rw [hterm]
      have hsum_shift :
          Summable fun k : ℕ ↦ (C₁ * (-q) ^ k) • fourierBasis (T := 1) ((k + 1 : ℕ) : ℤ) :=
        hsum_gL2
      have hsum_shift' :
          Summable fun k : ℕ ↦ (C₁ * (-q) ^ (k + 1)) • fourierBasis (T := 1) ((k + 2 : ℕ) : ℤ) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one (norm_nonneg _) hq_norm).mul_left (‖C₁‖ * ‖q‖)) fun k ↦ ?_
        rw [norm_smul, norm_mul, pow_succ, norm_mul, norm_pow, norm_neg,
          (fourierBasis (T := 1)).orthonormal.norm_eq_one, mul_one]
        exact (by ring : ‖C₁‖ * (‖q‖ ^ k * ‖q‖) = ‖C₁‖ * ‖q‖ * ‖q‖ ^ k).le
      have hidx2 : ∀ b : ℕ, ((b + 1 + 1 : ℕ) : ℤ) = ((b + 2 : ℕ) : ℤ) := fun _ ↦ rfl
      rw [Summable.tsum_sub hsum_shift hsum_shift', hsum_shift.tsum_eq_zero_add]
      simp_rw [hidx2]
      rw [pow_zero, mul_one, Nat.zero_add, Nat.cast_one, add_sub_cancel_right]
    have heq_mul := hlin_gL2.trans hlin_sum.symm
    apply Lp.ext
    filter_upwards
      [Lp.ext_iff.mp heq_mul,
        Lp.multiplicationOperator_ae (1 + q • fourierLp (T := 1) ∞ 1) gL2,
        Lp.multiplicationOperator_ae (1 + q • fourierLp (T := 1) ∞ 1)
          (∑' k : ℕ, (C₁ * (-q) ^ k) • fourierBasis (T := 1) ((k + 1 : ℕ) : ℤ)),
        Lp.coeFn_add (1 : Lp ℂ ∞ μ) (q • fourierLp (T := 1) ∞ 1),
        Lp.coeFn_one (E := ℂ) (μ := μ),
        Lp.coeFn_smul q (fourierLp (T := 1) ∞ 1),
        coeFn_fourierLp (T := 1) ∞ 1]
      with x hptx h1 h2 hadd hone hsmul hf1
    rw [h1, h2, hadd, Pi.add_apply, hone, Pi.one_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf1]
      at hptx
    exact mul_left_cancel₀ (hden_nz x) hptx
  have horth : ⟪(F₂ : ℂ) • fourierBasis (T := 1) 0, gL2⟫_ℂ = 0 := by
    rw [inner_smul_left, hgL2_eq, ← innerSL_apply_apply ℂ,
      (innerSL ℂ (fourierBasis (T := 1) 0)).map_tsum hsum_gL2]
    have hzero :
        (∑' k : ℕ, (innerSL ℂ (fourierBasis (T := 1) 0))
          ((C₁ * (-q) ^ k) • fourierBasis (T := 1) ((k + 1 : ℕ) : ℤ))) = 0 := by
      simp_rw [innerSL_apply_apply, inner_smul_right,
        (fourierBasis (T := 1)).orthonormal.inner_eq_zero
          (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)).symm, mul_zero]
      exact tsum_zero
    rw [hzero, mul_zero]
  have hqL2_eq : qL2 = gL2 + (F₂ : ℂ) • fourierBasis (T := 1) 0 := by
    simp_rw [coe_fourierBasis]
    apply Lp.ext
    filter_upwards
      [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ qCont,
        Lp.coeFn_add gL2 ((F₂ : ℂ) • fourierLp (T := 1) 2 0),
        ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ gCont,
        Lp.coeFn_smul (F₂ : ℂ) (fourierLp (T := 1) 2 0),
        coeFn_fourierLp (T := 1) 2 0]
      with x hq hadd hg hs0 hfb0
    rw [hq, hadd, Pi.add_apply, hg, hs0, Pi.smul_apply, smul_eq_mul, hfb0, fourier_zero, mul_one]
    dsimp [qCont]
    simp
  have hF₂_nonneg : 0 ≤ F₂ := by
    dsimp [F₂]
    exact div_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hr₀_pos.le (Real.sqrt_nonneg _))
  have hpyth : F₂ ^ 2 ≤ ‖qL2‖ ^ 2 := by
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      ((F₂ : ℂ) • fourierBasis (T := 1) 0) gL2 horth
    rw [add_comm, ← hqL2_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hF₂_nonneg, (fourierBasis (T := 1)).orthonormal.norm_eq_one, mul_one] at h1
    nlinarith [sq_nonneg ‖gL2‖]
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hr₀.le)
  have hqL2_le : ‖qL2‖ ≤ M := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal hM_nonneg ?_
    have hae : ∀ᵐ x ∂μ, ‖(qL2 : UnitAddCircle → ℂ) x‖ ≤ M := by
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ qCont] with x hx
      rw [hx]
      have hqx : qCont x = Q x := by
        calc qCont x = gCont x + (F₂ : ℂ) * 1 := rfl
          _ = C₁ * fourier (T := 1) 1 x * (1 + q * fourier (T := 1) 1 x)⁻¹ + (F₂ : ℂ) := by
                rw [mul_one]
                rfl
          _ = Q x := (hQ_formula x).symm
      rw [hqx]
      exact hQ_bound x
    have hbound := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) (Lp.aestronglyMeasurable qL2) hae
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hbound
  have hF₂_le_M : F₂ ≤ M := by
    have hsq : F₂ ^ 2 ≤ M ^ 2 := hpyth.trans (pow_le_pow_left₀ (norm_nonneg _) hqL2_le 2)
    exact le_of_sq_le_sq hsq hM_nonneg
  have hreal_le :
      goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) ≤
        (kreissResolventBound (conjShiftOp β)).toReal := by
    have hmul := (le_div_iff₀ (sub_pos.mpr hr₀)).mp hF₂_le_M
    have hgold : (r₀ - 1) / (r₀ * Real.sqrt (r₀ ^ 2 - 1)) = goldenGrowthConst :=
      ratio_goldenRatio_eq_goldenGrowthConst
    have hprod : F₂ * (r₀ - 1) = goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by
      dsimp [F₂]
      rw [← hgold]
      ring
    rwa [hprod] at hmul
  calc ENNReal.ofReal (goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2))
      ≤ ENNReal.ofReal (kreissResolventBound (conjShiftOp β)).toReal :=
        ENNReal.ofReal_le_ofReal hreal_le
    _ = kreissResolventBound (conjShiftOp β) := ENNReal.ofReal_toReal hP_lt.ne

end ResolventLowerBounds

/-! ### Section 3: Theorem 3.1 and Corollary 3.1 -/

section MainTheorem31

/-- **Theorem 3.1 (Power bound).** For `‖β‖ < 1`,
`max 1 (‖β‖ / √(1 - ‖β‖²)) ≤ M(conjShiftOp β) ≤ 1 + ‖β‖ / √(1 - ‖β‖²)`. -/
theorem theorem_3_1_powerBound {β : ℂ} (hβ : ‖β‖ < 1) :
    max 1 (ENNReal.ofReal (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2))) ≤ powerBound (conjShiftOp β) ∧
      powerBound (conjShiftOp β) ≤ ENNReal.ofReal (1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) :=
  ⟨max_le (one_le_powerBound_conjShiftOp β) (le_powerBound_conjShiftOp hβ),
    powerBound_conjShiftOp_le hβ⟩

/-- **Theorem 3.1 (Kreiss-Ritt resolvent bound).** For `‖β‖ < 1`,
`max 1 (c₀ ‖β‖ / √(1 - ‖β‖²)) ≤ P(conjShiftOp β) ≤
min M(conjShiftOp β) (1 + c₀ ‖β‖ / √(1 - ‖β‖²))`. -/
theorem theorem_3_1_kreissResolventBound {β : ℂ} (hβ : ‖β‖ < 1) :
    max 1 (ENNReal.ofReal (goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2))) ≤
        kreissResolventBound (conjShiftOp β) ∧
      kreissResolventBound (conjShiftOp β) ≤
        min (powerBound (conjShiftOp β))
          (ENNReal.ofReal (1 + goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2))) :=
  ⟨max_le (one_le_kreissResolventBound_conjShiftOp hβ) (le_kreissResolventBound_conjShiftOp hβ),
    le_min (kreissResolventBound_conjShiftOp_le_powerBound hβ)
      (kreissResolventBound_conjShiftOp_le hβ)⟩

/-- **Corollary 3.1.** As `‖β‖ → 1⁻` (quantified uniformly on `1/2 ≤ ‖β‖ < 1`), both
`M(conjShiftOp β)` and `P(conjShiftOp β)` grow in proportion to `(1 - ‖β‖)^(-1/2)`. -/
theorem corollary_3_1_asymptotic_growth {β : ℂ} (hβ₀ : (1 : ℝ) / 2 ≤ ‖β‖) (hβ : ‖β‖ < 1) :
    ENNReal.ofReal ((1 / (2 * Real.sqrt 2)) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) ≤
        powerBound (conjShiftOp β) ∧
      powerBound (conjShiftOp β) ≤
        ENNReal.ofReal (2 * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) ∧
      ENNReal.ofReal ((goldenGrowthConst / (2 * Real.sqrt 2)) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) ≤
        kreissResolventBound (conjShiftOp β) ∧
      kreissResolventBound (conjShiftOp β) ≤
        ENNReal.ofReal ((1 + goldenGrowthConst) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) := by
  have h1m : 0 < 1 - ‖β‖ := sub_pos.mpr hβ
  have h1m_le_one : 1 - ‖β‖ ≤ 1 ^ 2 := by nlinarith [norm_nonneg β]
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖β‖) := Real.sqrt_pos.mpr h1m
  have hsqrt_le_one : Real.sqrt (1 - ‖β‖) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, h1m_le_one⟩
  have hrpow : (1 - ‖β‖) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - ‖β‖))⁻¹ := by
    have hneg : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
    rw [hneg, Real.rpow_neg h1m.le, ← Real.sqrt_eq_rpow]
  have hone_le_rpow : 1 ≤ (1 - ‖β‖) ^ (-(1 : ℝ) / 2) := by
    rw [hrpow]
    exact one_le_inv₀ hsqrt_pos |>.mpr hsqrt_le_one
  have hsq_ge : 1 - ‖β‖ ≤ 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have hsq_le : 1 - ‖β‖ ^ 2 ≤ 2 * (1 - ‖β‖) := by nlinarith [norm_nonneg β]
  have hsqrt_ge : Real.sqrt (1 - ‖β‖) ≤ Real.sqrt (1 - ‖β‖ ^ 2) := Real.sqrt_le_sqrt hsq_ge
  have hsqrt_le : Real.sqrt (1 - ‖β‖ ^ 2) ≤ Real.sqrt 2 * Real.sqrt (1 - ‖β‖) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hsq_le
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq_pos : 0 < Real.sqrt (1 - ‖β‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [norm_nonneg β])
  have hratio_lower :
      (1 / (2 * Real.sqrt 2)) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2) ≤
        ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by
    rw [hrpow, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hsqrt_sq_pos]
    calc (Real.sqrt (1 - ‖β‖))⁻¹ * Real.sqrt (1 - ‖β‖ ^ 2)
        ≤ (Real.sqrt (1 - ‖β‖))⁻¹ * (Real.sqrt 2 * Real.sqrt (1 - ‖β‖)) := by gcongr
      _ = Real.sqrt 2 := by
          rw [mul_comm (Real.sqrt 2), ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
      _ = 1 * Real.sqrt 2 := (one_mul _).symm
      _ ≤ (2 * ‖β‖) * Real.sqrt 2 := by
          have : 1 ≤ 2 * ‖β‖ := by linarith
          gcongr
      _ = ‖β‖ * (2 * Real.sqrt 2) := by ring
  have hratio_upper :
      ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) ≤ (1 - ‖β‖) ^ (-(1 : ℝ) / 2) := by
    rw [hrpow, div_le_iff₀ hsqrt_sq_pos, inv_mul_eq_div, le_div_iff₀ hsqrt_pos]
    calc ‖β‖ * Real.sqrt (1 - ‖β‖) ≤ 1 * Real.sqrt (1 - ‖β‖ ^ 2) := by gcongr
      _ = Real.sqrt (1 - ‖β‖ ^ 2) := one_mul _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal hratio_lower).trans (le_powerBound_conjShiftOp hβ)
  · refine (powerBound_conjShiftOp_le hβ).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  · have hg :
        (goldenGrowthConst / (2 * Real.sqrt 2)) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2) ≤
          goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hratio_lower goldenGrowthConst_pos.le
      calc (goldenGrowthConst / (2 * Real.sqrt 2)) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)
          = goldenGrowthConst *
              ((1 / (2 * Real.sqrt 2)) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) := by ring
        _ ≤ goldenGrowthConst * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) := hm
        _ = goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by ring
    exact (ENNReal.ofReal_le_ofReal hg).trans (le_kreissResolventBound_conjShiftOp hβ)
  · refine (kreissResolventBound_conjShiftOp_le hβ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm := mul_le_mul_of_nonneg_left hratio_upper goldenGrowthConst_pos.le
    calc 1 + goldenGrowthConst * ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)
        = 1 + goldenGrowthConst * (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) := by ring
      _ ≤ (1 - ‖β‖) ^ (-(1 : ℝ) / 2) + goldenGrowthConst * (1 - ‖β‖) ^ (-(1 : ℝ) / 2) := by
          linarith
      _ = (1 + goldenGrowthConst) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2) := by ring

end MainTheorem31

end Papers.arxiv_2309_01759
