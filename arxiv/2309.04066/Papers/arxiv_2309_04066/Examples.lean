module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Athaide, Emma Cardwell, Christina
   Thompson, "Class Number Formulas for Certain Biquadratic Fields", arXiv:2309.04066,
   https://arxiv.org/abs/2309.04066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2309_04066.MainTheorems
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.NumberTheory.Multiquadratic.Three.ClassNumber

/-!
# Worked Examples for $F = \mathbb{Q}(\sqrt{3})$ and $p = 7$ (Examples 1, 2, and Section 5)

Formalization of Examples 1 and 2 (Section 1) and the $F = \mathbb{Q}(\sqrt{3})$, $p = 7$
instantiation (plus general-$p$ specializations) in Section 5 of Elizabeth Athaide, Emma
Cardwell, and Christina Thompson, *Class Number Formulas for Certain Biquadratic Fields*
(arXiv:2309.04066v1).

## Main declarations

- `SqrtThreeField`, `squarefree_three`, `θ₃`, `ι₃`, `BiquadThreeSeven`, `yBiquad`: concrete
  number fields $F = \mathbb{Q}(\sqrt{3})$ and $K = F(\sqrt{-7})$, real embedding
  $\iota_3 : F \to \mathbb{R}$, class number $h_F = 1$, and absence of units of norm $-1$.
- `fundUnitThree`, `fundPosUnit_sqrtThree_eq`, `fundPosUnitCoordS_sqrtThree`,
  `fundPosUnitCoordT_sqrtThree`, `trFundPosUnit_sqrtThree`, `quadFormF_sqrtThree`: proof that
  $\varepsilon_F = 2 + \sqrt{3}$, $(s, t) = (2, 1)$, trace $4$, and
  $Q_F(Y_1, Y_2) = 4Y_1^2 + 4Y_1 Y_2 + 4Y_2^2$.
- `isMulGenQuotSpanP_six_one_seven`, `coeffC_six_one_sqrtThree`, `coeffD_six_one_sqrtThree`,
  `initial_coeffs_genSeriesX_six_one`, `initial_coeffs_genSeriesY_six_one`: verification of
  generator $\rho = 6 + \sqrt{3}$, $C = 33$, $D = 12$, and the first four coefficients of
  $X_{F,7}(z), Y_{F,7}(z)$.
- `classNumber_eq_alternatingSum_sqrtThree`, `classNumber_eq_two_of_sqrt_neg_seven`,
  `classNumber_biquadThreeSeven`: **Example 1** (Theorem 1.1) and explicit 48-term evaluation
  yielding $h_{\mathbb{Q}(\sqrt{3},\sqrt{-7})} = 2$.
- `epsModOrder_sqrtThree_seven`, `invPBasePeriod_sqrtThree_seven`, `shintaniRepsSeven`,
  `isShintaniCycleReps_shintaniRepsSeven`, `classNumber_eq_cyclePeriodSum_example2`,
  `classNumber_biquadThreeSeven_example2`: **Example 2** (Theorem 1.2) verifying $\ell_{F,7} = 8$,
  the $1 + 6 = 7$ Shintani cycle representatives, the 6 orbit sums $-\tfrac{220}{7},
  \tfrac{228}{7}, -\tfrac{188}{7}, \tfrac{212}{7}, -\tfrac{180}{7}, \tfrac{204}{7}$, and
  $h_K = 2$.

## Source correspondence

- Example 1 (lines 107–128), Example 2 (lines 157–171), and Section 5 (`example_section`,
  lines 900–990) of `ATHAIDE_CARDWELL_THOMPSON.tex`.

## Formalization Notes

- Example 1 line 108 prints $D_{F,7} = -12$ and denominator $33z^2 + 12z + 1$, whereas Eq. (4)
  (line 83) and Table 1 (line 930) give $D_{F,7} = 2 \cdot 6 = 12$ and $33z^2 - 12z + 1$
  (`coeffD_six_one_sqrtThree`).
- Example 1 Table on line 119 prints $y_1(2) = -4$, whereas $y(2) = 12$ gives
  $y_1(2) = 7(2 \cdot \mathrm{fract}(12/7) - 1) = 3$, consistent with the $+76$ term on line 126
  and line 916 (`subSeq_six_one_table`).
-/

public section

namespace Papers.arxiv_2309_04066

open Polynomial NumberField Module
open scoped NumberField

/-- `Fact (Nat.Prime 7)`. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `3 : ℤ` is not a square. -/
scoped instance instFactNotIsSquareThree : Fact (¬ IsSquare (3 : ℤ)) :=
  ⟨Int.prime_three.not_isSquare⟩

/-! ### 1. Concrete real quadratic base `F = ℚ(√3)` and biquadratic field `K = F(√(-7))` -/

section ConcreteFields

/-- Concrete model `F = ℚ(√3)` as `QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0`. -/
abbrev SqrtThreeField : Type := QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0

/-- `1 < (3 : ℤ)`. -/
theorem one_lt_three : (1 : ℤ) < 3 := by norm_num

/-- `(3 : ℤ)` is squarefree. -/
theorem squarefree_three : Squarefree (3 : ℤ) := Int.prime_three.squarefree

/-- Canonical integral generator `θ₃ = √3 ∈ 𝓞 SqrtThreeField`. -/
noncomputable def θ₃ : 𝓞 SqrtThreeField :=
  NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 3))

/-- Coercion of `θ₃` to `SqrtThreeField` equals `QuadraticAlgebra.omega`. -/
@[simp]
theorem coe_θ₃ : (θ₃ : SqrtThreeField) = QuadraticAlgebra.omega := by
  rw [θ₃, RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]

/-- `(θ₃ : SqrtThreeField) ^ 2 = 3`. -/
theorem θ₃_sq : (θ₃ : SqrtThreeField) ^ 2 = (3 : SqrtThreeField) := by
  have h := QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 3)
  simpa [coe_θ₃] using h

/-- `θ₃` generates `SqrtThreeField` over `ℚ`. -/
theorem adjoin_θ₃_eq_top : Algebra.adjoin ℚ {(θ₃ : SqrtThreeField)} = ⊤ :=
  QuadraticAlgebra.adjoin_integralSqrt_omega (d := 3)

private lemma minpoly_θ₃ : minpoly ℤ θ₃ = X ^ 2 - C (3 : ℤ) :=
  QuadraticAlgebra.minpoly_integralSqrt_omega (d := 3)

/-- Class number of `ℚ(√3)` equals `1`. -/
theorem classNumber_sqrtThree : NumberField.classNumber SqrtThreeField = 1 :=
  TauCeti.NumberField.classNumber_eq_one_of_minpoly_eq_X_sq_sub_three minpoly_θ₃ adjoin_θ₃_eq_top

/-- `𝓞 SqrtThreeField` has no unit of norm `-1`. -/
theorem not_exists_norm_neg_one_sqrtThree :
    ¬ ∃ u : (𝓞 SqrtThreeField)ˣ, Algebra.norm ℤ (u : 𝓞 SqrtThreeField) = -1 := by
  rintro ⟨u, hu⟩
  have hq : Algebra.norm ℚ ((u : 𝓞 SqrtThreeField) : SqrtThreeField) = -1 := by
    rw [← Algebra.coe_norm_int, hu]; norm_num
  exact TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd minpoly_θ₃
    adjoin_θ₃_eq_top squarefree_three (p := 3) (by decide) dvd_rfl (u : 𝓞 SqrtThreeField) hq

/-- Positive real embedding `ι₃ : ℚ(√3) →+* ℝ` sending `√3 ↦ Real.sqrt 3`. -/
noncomputable def ι₃ : SqrtThreeField →+* ℝ :=
  (QuadraticAlgebra.lift (⟨Real.sqrt 3, by
    simp [Algebra.smul_def, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩ :
    {u : ℝ // u * u = ((3 : ℤ) : ℚ) • 1 + (0 : ℚ) • u})).toRingHom

/-- Explicit evaluation of `ι₃` on `SqrtThreeField`. -/
@[simp]
theorem ι₃_apply (x : SqrtThreeField) :
    ι₃ x = (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 3 := by
  rw [ι₃, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, QuadraticAlgebra.lift_apply_apply]
  simp [Algebra.smul_def, eq_ratCast]

/-- `ι₃ (θ₃ : SqrtThreeField) = Real.sqrt 3`. -/
theorem ι₃_coe_θ₃ : ι₃ (θ₃ : SqrtThreeField) = Real.sqrt 3 := by
  simp [coe_θ₃]

/-- `0 < ι₃ (θ₃ : SqrtThreeField)`. -/
theorem ι₃_θ₃_pos : 0 < ι₃ (θ₃ : SqrtThreeField) := by
  rw [ι₃_coe_θ₃]; exact Real.sqrt_pos.mpr (by norm_num)

/-- Evaluation of the conjugate real embedding `conjRealEmb` on `SqrtThreeField`. -/
theorem conjRealEmb_sqrtThree_apply (x : SqrtThreeField) :
    conjRealEmb one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ x =
      (x.re : ℝ) - (x.im : ℝ) * Real.sqrt 3 := by
  have hx : x = algebraMap ℚ SqrtThreeField x.re +
      algebraMap ℚ SqrtThreeField x.im * (θ₃ : SqrtThreeField) := by
    ext <;> simp [coe_θ₃]
  conv_lhs => rw [hx]
  simp only [map_add, map_mul, eq_ratCast, map_ratCast, conjRealEmb_gen, ι₃_coe_θ₃]
  ring

/-- `X ^ 2 + p` is irreducible over `ℚ(√3)` for every positive natural `p`. -/
theorem irreducible_X_sq_add_nat_sqrtThree {p : ℕ} (hp : 0 < p) :
    Irreducible (X ^ 2 + C (p : SqrtThreeField)) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · have hdeg : (X ^ 2 + C (p : SqrtThreeField) : SqrtThreeField[X]).natDegree = 2 := by
      compute_degree!
    rw [hdeg]
    decide
  · rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hx
    have h1 := congrArg ι₃ hx
    simp only [map_add, map_pow, map_natCast, map_zero] at h1
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    nlinarith [sq_nonneg (ι₃ x)]

/-- `X ^ 2 + 7` is irreducible over `ℚ(√3)`. -/
theorem irreducible_X_sq_add_seven_sqrtThree :
    Irreducible (X ^ 2 + C (7 : SqrtThreeField)) :=
  irreducible_X_sq_add_nat_sqrtThree (by norm_num)

/-- `Fact` wrapper for irreducibility of `X ^ 2 + 7` over `ℚ(√3)`. -/
scoped instance instFactIrreducibleBiquadThreeSeven :
    Fact (Irreducible (X ^ 2 + C (7 : SqrtThreeField))) :=
  ⟨irreducible_X_sq_add_seven_sqrtThree⟩

/-- Concrete biquadratic field `K = ℚ(√3, √(-7))`. -/
abbrev BiquadThreeSeven : Type := AdjoinRoot (X ^ 2 + C (7 : SqrtThreeField))

/-- `BiquadThreeSeven` is a number field. -/
scoped instance instNumberFieldBiquadThreeSeven : NumberField BiquadThreeSeven :=
  have _ : Module.Finite SqrtThreeField BiquadThreeSeven :=
    (AdjoinRoot.powerBasis irreducible_X_sq_add_seven_sqrtThree.ne_zero).finite
  have _ : Module.Finite ℚ BiquadThreeSeven := Module.Finite.trans SqrtThreeField BiquadThreeSeven
  NumberField.of_module_finite ℚ BiquadThreeSeven

/-- Canonical square root `√(-7)` in `BiquadThreeSeven`. -/
noncomputable def yBiquad : BiquadThreeSeven :=
  AdjoinRoot.root (X ^ 2 + C (7 : SqrtThreeField))

/-- `yBiquad ^ 2 = -7` in `BiquadThreeSeven`. -/
theorem yBiquad_sq : yBiquad ^ 2 = -(7 : BiquadThreeSeven) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + C (7 : SqrtThreeField))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  have hc : AdjoinRoot.of (X ^ 2 + C (7 : SqrtThreeField)) (7 : SqrtThreeField) =
      (7 : BiquadThreeSeven) := by
    change algebraMap SqrtThreeField BiquadThreeSeven 7 = 7
    rw [map_ofNat]
  rw [hc] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `yBiquad` generates `BiquadThreeSeven` over `SqrtThreeField`. -/
theorem adjoin_yBiquad_eq_top : Algebra.adjoin SqrtThreeField {yBiquad} = ⊤ := by
  have h := (AdjoinRoot.powerBasis
    irreducible_X_sq_add_seven_sqrtThree.ne_zero).adjoin_gen_eq_top
  simpa [yBiquad] using h

end ConcreteFields

/-! ### 2. Fundamental unit `ε_F = 2 + √3`, `Q_F`, and `ker(π)` -/

section FundamentalUnitThree

private lemma three_mod_four_ne_one : (3 : ℤ) % 4 ≠ 1 := by decide

private noncomputable def e₃ : 𝓞 SqrtThreeField ≃ₐ[ℤ] QuadraticAlgebra ℤ 3 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv squarefree_three three_mod_four_ne_one

/-- The explicit unit `2 + √3 ∈ (𝓞 SqrtThreeField)ˣ`. -/
noncomputable def fundUnitThree : (𝓞 SqrtThreeField)ˣ :=
  Units.map e₃.symm.toMonoidHom
    ⟨⟨2, 1⟩, ⟨2, -1⟩, by ext <;> norm_num, by ext <;> norm_num⟩

/-- Coercion of `fundUnitThree` to `SqrtThreeField` is `⟨2, 1⟩ = 2 + √3`. -/
@[simp]
theorem coe_fundUnitThree : ((fundUnitThree : 𝓞 SqrtThreeField) : SqrtThreeField) = ⟨2, 1⟩ := by
  change (e₃.symm ⟨2, 1⟩ : SqrtThreeField) = ⟨2, 1⟩
  simp [e₃]

/-- `fundPosUnit` of `ℚ(√3)` equals `2 + √3`. -/
theorem fundPosUnit_sqrtThree_eq :
    fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ = fundUnitThree := by
  let ε := fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_lt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpos_u :
      NumberField.IsTotallyPositive ((fundUnitThree : 𝓞 SqrtThreeField) : SqrtThreeField) := by
    rw [isTotallyPositive_iff_pos_and_pos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃,
      coe_fundUnitThree, ι₃_apply, conjRealEmb_sqrtThree_apply]
    constructor <;> dsimp only <;> norm_num <;> linarith
  have hmem : fundUnitThree ∈ Subgroup.zpowers ε := by
    rw [zpowers_fundPosUnit_eq one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃,
      mem_posUnitsSubgroup]
    exact hpos_u
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hε_gt1 : 1 < ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField) :=
    one_lt_emb_fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
  have hpowR : (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ k = 2 + Real.sqrt 3 := by
    have hz : algebraMap (𝓞 SqrtThreeField) SqrtThreeField (ε ^ k : (𝓞 SqrtThreeField)ˣ) =
        ((ε : 𝓞 SqrtThreeField) : SqrtThreeField) ^ k := by
      change ((Units.map (algebraMap (𝓞 SqrtThreeField) SqrtThreeField).toMonoidHom
        (ε ^ k) : SqrtThreeFieldˣ) : SqrtThreeField) = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]; rfl
    have h1 := congrArg (fun u : (𝓞 SqrtThreeField)ˣ ↦
      ι₃ (algebraMap (𝓞 SqrtThreeField) SqrtThreeField (u : 𝓞 SqrtThreeField))) hk
    rw [hz, map_zpow₀, ← RingOfIntegers.coe_eq_algebraMap, coe_fundUnitThree, ι₃_apply] at h1
    simpa using h1
  have hk_pos : 0 < k := by
    by_contra! hle
    have hle1 : (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ k ≤ 1 := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · have hgt : (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ k <
            (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ (0 : ℤ) :=
          zpow_lt_zpow_right₀ hε_gt1 hlt
        simpa using hgt.le
    linarith
  have hk_lt2 : k < 2 := by
    by_contra! hge
    have h2_le : (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ (2 : ℤ) ≤
        (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ k :=
      zpow_le_zpow_right₀ hε_gt1.le hge
    have hsq_lt4 : (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ 2 < 4 := by
      have h2eq : (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ (2 : ℤ) =
          (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField)) ^ 2 := by norm_cast
      rw [h2eq] at h2_le
      linarith
    have hlt2 : ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField) < 2 :=
      (sq_lt_sq₀ (by linarith) (by norm_num)).mp
        (by rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; exact hsq_lt4)
    have hinv_lt1 : (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ hε_gt1
    have htr_eq : ((Algebra.trace ℤ (𝓞 SqrtThreeField) (ε : 𝓞 SqrtThreeField) : ℤ) : ℝ) =
        ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField) +
          (ι₃ ((ε : 𝓞 SqrtThreeField) : SqrtThreeField))⁻¹ := by
      have hq : ((Algebra.trace ℤ (𝓞 SqrtThreeField) (ε : 𝓞 SqrtThreeField) : ℤ) : ℚ) =
          Algebra.trace ℚ SqrtThreeField ((ε : 𝓞 SqrtThreeField) : SqrtThreeField) :=
        Algebra.coe_trace_int _
      have hr : ((Algebra.trace ℤ (𝓞 SqrtThreeField) (ε : 𝓞 SqrtThreeField) : ℤ) : ℝ) =
          ((Algebra.trace ℚ SqrtThreeField
            ((ε : 𝓞 SqrtThreeField) : SqrtThreeField) : ℚ) : ℝ) := by
        exact_mod_cast hq
      rw [hr, trace_eq_add_conjRealEmb one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃,
        conjRealEmb_fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃]
    have htr_lt3 : Algebra.trace ℤ (𝓞 SqrtThreeField) (ε : 𝓞 SqrtThreeField) < 3 := by
      exact_mod_cast (by linarith :
        ((Algebra.trace ℤ (𝓞 SqrtThreeField) (ε : 𝓞 SqrtThreeField) : ℤ) : ℝ) < 3)
    have htr_gt2 :=
      two_lt_trFundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
    dsimp only [ε] at htr_lt3
    omega
  have hk1 : k = 1 := by omega
  rw [← hk, hk1, zpow_one]

/-- `ι₃ (ε_F) = 2 + √3` for `F = ℚ(√3)`. -/
theorem emb_fundPosUnit_sqrtThree :
    ι₃ ((fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ :
      𝓞 SqrtThreeField) : SqrtThreeField) = 2 + Real.sqrt 3 := by
  rw [fundPosUnit_sqrtThree_eq, coe_fundUnitThree, ι₃_apply]
  norm_num

/-- `thetaF` for `ℚ(√3)` equals `θ₃`. -/
@[simp]
theorem thetaF_sqrtThree : thetaF one_lt_three squarefree_three θ₃_sq = θ₃ :=
  thetaF_eq_gen one_lt_three squarefree_three θ₃_sq three_mod_four_ne_one

/-- `trThetaF` for `ℚ(√3)` equals `0`. -/
@[simp]
theorem trThetaF_sqrtThree : trThetaF one_lt_three squarefree_three θ₃_sq = 0 := by
  rw [trThetaF_eq one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top,
    ite_eq_right_iff.mpr (fun h ↦ absurd h three_mod_four_ne_one)]

/-- `normThetaF` for `ℚ(√3)` equals `-3`. -/
@[simp]
theorem normThetaF_sqrtThree : normThetaF one_lt_three squarefree_three θ₃_sq = -3 := by
  rw [normThetaF_eq one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top,
    ite_eq_right_iff.mpr (fun h ↦ absurd h three_mod_four_ne_one)]

private lemma fundPosUnit_coords_sqrtThree :
    fundPosUnitCoordS one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ = 2 ∧
      fundPosUnitCoordT one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ = 1 := by
  have heq := congrArg (algebraMap (𝓞 SqrtThreeField) SqrtThreeField)
    (fundPosUnit_eq_coords one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃)
  rw [fundPosUnit_sqrtThree_eq, ← RingOfIntegers.coe_eq_algebraMap, coe_fundUnitThree,
    map_add, map_mul, map_intCast, map_intCast, ← RingOfIntegers.coe_eq_algebraMap,
    thetaF_sqrtThree] at heq
  have h21 : (⟨2, 1⟩ : SqrtThreeField) =
      algebraMap ℚ SqrtThreeField 2 + algebraMap ℚ SqrtThreeField 1 * (θ₃ : SqrtThreeField) := by
    rw [coe_θ₃]
    ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  have hq : algebraMap ℚ SqrtThreeField
        ((fundPosUnitCoordS one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ : ℤ) : ℚ) +
      algebraMap ℚ SqrtThreeField
        ((fundPosUnitCoordT one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ : ℤ) : ℚ) *
        (thetaF one_lt_three squarefree_three θ₃_sq : SqrtThreeField) =
      algebraMap ℚ SqrtThreeField 2 +
        algebraMap ℚ SqrtThreeField 1 *
          (thetaF one_lt_three squarefree_three θ₃_sq : SqrtThreeField) := by
    rw [thetaF_sqrtThree, ← h21]
    simpa [eq_ratCast] using heq.symm
  obtain ⟨hs, ht⟩ := eq_of_thetaF_rat_coords_eq one_lt_three squarefree_three θ₃_sq
    adjoin_θ₃_eq_top ι₃ hq
  exact ⟨by exact_mod_cast hs, by exact_mod_cast ht⟩

/-- `s = 2` for `ℚ(√3)`. -/
@[simp]
theorem fundPosUnitCoordS_sqrtThree :
    fundPosUnitCoordS one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ = 2 :=
  fundPosUnit_coords_sqrtThree.1

/-- `t = 1` for `ℚ(√3)`. -/
@[simp]
theorem fundPosUnitCoordT_sqrtThree :
    fundPosUnitCoordT one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ = 1 :=
  fundPosUnit_coords_sqrtThree.2

/-- Integer trace `Tr(ε_F) = 4` for `ℚ(√3)`. -/
@[simp]
theorem trFundPosUnit_sqrtThree :
    Algebra.trace ℤ (𝓞 SqrtThreeField)
      (fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ : 𝓞 SqrtThreeField) =
      4 := by
  rw [trFundPosUnit_eq one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃,
    fundPosUnitCoordS_sqrtThree, fundPosUnitCoordT_sqrtThree, trThetaF_sqrtThree]
  norm_num

/-- Rational trace `Tr_{F/ℚ}(ε_F) = 4` for `ℚ(√3)`. -/
theorem trRatFundPosUnit_sqrtThree :
    Algebra.trace ℚ SqrtThreeField
      ((fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ :
        𝓞 SqrtThreeField) : SqrtThreeField) = 4 := by
  rw [← Algebra.coe_trace_int, trFundPosUnit_sqrtThree]; norm_num

/-- Explicit formula `Q_F(Y₁, Y₂) = 4 * Y₁ ^ 2 + 4 * Y₁ * Y₂ + 4 * Y₂ ^ 2` for `F = ℚ(√3)`. -/
theorem quadFormF_sqrtThree (Y₁ Y₂ : ℚ) :
    quadFormF SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ Y₁ Y₂ =
      4 * Y₁ ^ 2 + 4 * Y₁ * Y₂ + 4 * Y₂ ^ 2 := by
  rw [quadFormF_def, trRatFundPosUnit_sqrtThree]

/-- Cardinality `|R_{F,p}| = p ^ 2` for `F = ℚ(√3)`. -/
theorem card_shintaniSet_sqrtThree (p : ℕ) :
    Fintype.card
      (shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p) =
      p ^ 2 := by
  rw [card_shintaniSet, fundPosUnitCoordT_sqrtThree]; norm_num

/-- For `F = ℚ(√3)` and `p ≠ 0`, `|ker(π)| = 1`. -/
theorem card_ker_shintaniProj_sqrtThree (p : ℕ) [NeZero p] :
    Nat.card (LinearMap.ker
      (shintaniProj one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p)) = 1 := by
  rw [card_ker_shintaniProj _ _ _ _ _ ι₃_θ₃_pos, fundPosUnitCoordT_sqrtThree]; rfl

/-- For `F = ℚ(√3)` and `p ≠ 0`, `ker(π) = {0}` (i.e., `r = 1` in `F`). -/
theorem mem_ker_shintaniProj_sqrtThree_iff (p : ℕ) [NeZero p]
    (r : shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p) :
    r ∈ LinearMap.ker
        (shintaniProj one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p) ↔
      r = 0 := by
  have _ : Subsingleton (LinearMap.ker
      (shintaniProj one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p)) :=
    (Nat.card_eq_one_iff_unique.mp (card_ker_shintaniProj_sqrtThree p)).1
  exact ⟨fun hr ↦ congrArg Subtype.val (Subsingleton.elim ⟨r, hr⟩ 0),
    fun hr ↦ hr ▸ Submodule.zero_mem _⟩

end FundamentalUnitThree

/-! ### 3. Inert prime `p = 7`, generator `ρ = 6 + √3`, and series `X_{F,7}, Y_{F,7}` -/

section InertPrimeSeven

/-- Legendre symbol `(3 / 7) = -1`. -/
theorem legendreSym_seven_three : legendreSym 7 (3 : ℤ) = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  revert x
  decide

private noncomputable def modSevenHom :
    𝓞 SqrtThreeField →+* QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0 :=
  ((QuadraticAlgebra.lift (⟨(⟨0, 1⟩ : QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0), by
    decide⟩ : { u : QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0 //
      u * u = (3 : ℤ) • 1 + (0 : ℤ) • u })).toRingHom).comp e₃.toRingHom

private noncomputable def quotSpanSevenToModSeven :
    (𝓞 SqrtThreeField ⧸ Ideal.span {(7 : 𝓞 SqrtThreeField)}) →+*
      QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0 :=
  Ideal.Quotient.lift (Ideal.span {(7 : 𝓞 SqrtThreeField)}) modSevenHom (fun z hz ↦ by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul]
    have h7 : modSevenHom (7 : 𝓞 SqrtThreeField) = 0 := by
      rw [show (7 : 𝓞 SqrtThreeField) = ((7 : ℤ) : 𝓞 SqrtThreeField) by norm_num, map_intCast]
      decide
    rw [h7, zero_mul])

private lemma quotSpanSevenToModSeven_injective :
    Function.Injective quotSpanSevenToModSeven := by
  have _ := isMaximal_span_p one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top (p := 7)
    (by norm_num) legendreSym_seven_three
  let _ : Field (𝓞 SqrtThreeField ⧸ Ideal.span {(7 : 𝓞 SqrtThreeField)}) :=
    Ideal.Quotient.field _
  exact RingHom.injective quotSpanSevenToModSeven

private lemma quotSpanSevenToModSeven_mk_coords (a b : ℤ) :
    quotSpanSevenToModSeven
        (Ideal.Quotient.mk (Ideal.span {(7 : 𝓞 SqrtThreeField)})
          ((a : 𝓞 SqrtThreeField) + (b : 𝓞 SqrtThreeField) * θ₃)) =
      ⟨(a : ZMod 7), (b : ZMod 7)⟩ := by
  have hsymm : e₃.symm ⟨a, b⟩ = (a : 𝓞 SqrtThreeField) + (b : 𝓞 SqrtThreeField) * θ₃ := by
    apply RingOfIntegers.coe_injective
    rw [e₃, ← RingOfIntegers.coe_eq_algebraMap,
      QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe, ← RingOfIntegers.coe_eq_algebraMap]
    ext <;> simp [coe_θ₃, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  have he3_eq : e₃ ((a : 𝓞 SqrtThreeField) + (b : 𝓞 SqrtThreeField) * θ₃) = ⟨a, b⟩ := by
    rw [← hsymm, AlgEquiv.apply_symm_apply]
  change (QuadraticAlgebra.lift _).toRingHom
      (e₃ ((a : 𝓞 SqrtThreeField) + (b : 𝓞 SqrtThreeField) * θ₃)) = _
  rw [he3_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, QuadraticAlgebra.lift_apply_apply]
  ext <;> simp

private def rhoMod7 : QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0 := ⟨6, 1⟩

private def fastPowMod7Aux : ℕ → QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0 → ℕ →
    QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0
  | 0, _, _ => 1
  | fuel + 1, a, n =>
    if n = 0 then 1
    else
      let h := fastPowMod7Aux fuel a (n / 2)
      if n % 2 = 0 then h * h else a * (h * h)

private lemma fastPowMod7Aux_eq (fuel : ℕ) (a : QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0)
    (n : ℕ) (hn : n < 2 ^ fuel) : fastPowMod7Aux fuel a n = a ^ n := by
  induction fuel generalizing n with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hn; subst hn; rfl
  | succ fuel ih =>
    rw [fastPowMod7Aux]
    split_ifs with h0 hmod
    · subst h0; simp
    · have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      rw [ih (n / 2) hlt, ← pow_add, show n / 2 + n / 2 = n by omega]
    · have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      rw [ih (n / 2) hlt]
      dsimp only
      rw [← pow_add, ← pow_succ', show n / 2 + n / 2 + 1 = n by omega]

private lemma quotSpanSevenToModSeven_mk_rhoPow (m : ℕ) :
    quotSpanSevenToModSeven
        (Ideal.Quotient.mk (Ideal.span {(7 : 𝓞 SqrtThreeField)})
          ((rhoElem one_lt_three squarefree_three θ₃_sq 6 1) ^ m)) =
      rhoMod7 ^ m := by
  rw [map_pow, map_pow, rhoElem_def, thetaF_sqrtThree, rhoMod7]
  exact congrArg (· ^ m) (by simpa using quotSpanSevenToModSeven_mk_coords 6 1)

/-- `ρ = 6 + √3` generates `(𝓞 SqrtThreeField ⧸ 7 𝓞 SqrtThreeField)ˣ`. -/
theorem isMulGenQuotSpanP_six_one_seven :
    IsMulGenQuotSpanP one_lt_three squarefree_three θ₃_sq 7 6 1 := by
  refine isMulGenQuotSpanP_of_orderOf_eq one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top
    (by norm_num) legendreSym_seven_three ?_
  let q := Ideal.Quotient.mk (Ideal.span {(7 : 𝓞 SqrtThreeField)})
    (rhoElem one_lt_three squarefree_three θ₃_sq 6 1)
  have hq : quotSpanSevenToModSeven q = rhoMod7 := by
    simpa [q] using quotSpanSevenToModSeven_mk_rhoPow 1
  have h48 : q ^ 48 = 1 := quotSpanSevenToModSeven_injective (by
    rw [map_pow, hq, map_one, ← fastPowMod7Aux_eq 6 rhoMod7 48 (by decide)]; decide)
  have h24 : q ^ 24 ≠ 1 := fun h ↦ by
    have h' := congrArg quotSpanSevenToModSeven h
    rw [map_pow, hq, map_one, ← fastPowMod7Aux_eq 6 rhoMod7 24 (by decide)] at h'
    exact absurd h' (by decide)
  have h16 : q ^ 16 ≠ 1 := fun h ↦ by
    have h' := congrArg quotSpanSevenToModSeven h
    rw [map_pow, hq, map_one, ← fastPowMod7Aux_eq 6 rhoMod7 16 (by decide)] at h'
    exact absurd h' (by decide)
  have hdvd : orderOf q ∣ 48 := orderOf_dvd_of_pow_eq_one h48
  have hmem : orderOf q ∈ Finset.Icc 1 48 :=
    Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (by decide), Nat.le_of_dvd (by decide) hdvd⟩
  have hdiv_mem : ∀ d ∈ Finset.Icc 1 48, d ∣ 48 → d = 48 ∨ d ∣ 24 ∨ d ∣ 16 := by decide
  rw [show 7 ^ 2 - 1 = 48 by norm_num]
  rcases hdiv_mem (orderOf q) hmem hdvd with heq | h_or
  · exact heq
  · exfalso
    rcases h_or with hd24 | hd16
    · exact h24 (orderOf_dvd_iff_pow_eq_one.mp hd24)
    · exact h16 (orderOf_dvd_iff_pow_eq_one.mp hd16)

/-- `C_{F,7} = 33` for `ρ = 6 + √3` over `ℚ(√3)`. -/
@[simp]
theorem coeffC_six_one_sqrtThree :
    coeffC one_lt_three squarefree_three θ₃_sq 6 1 = 33 := by
  rw [coeffC_def, trThetaF_sqrtThree, normThetaF_sqrtThree]
  norm_num

/-- `D_{F,7} = 12` for `ρ = 6 + √3` over `ℚ(√3)` (cf. Table 1; line 108 has typo `-12`). -/
@[simp]
theorem coeffD_six_one_sqrtThree :
    coeffD one_lt_three squarefree_three θ₃_sq 6 1 = 12 := by
  rw [coeffD_def, trThetaF_sqrtThree]
  norm_num

/-- Explicit denominator `(33 * X^2 - 12 * X + 1)` of `X_{F,7}` and `Y_{F,7}` for `ρ = 6 + √3`. -/
theorem genSeriesDenom_six_one_sqrtThree :
    genSeriesDenom one_lt_three squarefree_three θ₃_sq 6 1 =
      PowerSeries.C 33 * PowerSeries.X ^ 2 - PowerSeries.C 12 * PowerSeries.X + 1 := by
  rw [genSeriesDenom_def, coeffC_six_one_sqrtThree, coeffD_six_one_sqrtThree]
  norm_num

/-- Initial four coefficients `6, 39, 270, 1953` of `X_{F,7}(z)` for `ρ = 6 + √3`. -/
theorem initial_coeffs_genSeriesX_six_one :
    PowerSeries.coeff 1 (genSeriesX one_lt_three squarefree_three θ₃_sq 6 1) = 6 ∧
      PowerSeries.coeff 2 (genSeriesX one_lt_three squarefree_three θ₃_sq 6 1) = 39 ∧
      PowerSeries.coeff 3 (genSeriesX one_lt_three squarefree_three θ₃_sq 6 1) = 270 ∧
      PowerSeries.coeff 4 (genSeriesX one_lt_three squarefree_three θ₃_sq 6 1) = 1953 := by
  simp only [coeff_genSeriesX]
  have hx1 : seqX one_lt_three squarefree_three θ₃_sq 6 1 1 = 6 := seqX_one _ _ _ 6 1
  have hy1 : seqY one_lt_three squarefree_three θ₃_sq 6 1 1 = 1 := seqY_one _ _ _ 6 1
  have hx2 : seqX one_lt_three squarefree_three θ₃_sq 6 1 2 = 39 := by
    rw [seqX_succ _ _ _ 6 1 (by norm_num : 1 ≤ 1), normThetaF_sqrtThree, hx1, hy1]; norm_num
  have hy2 : seqY one_lt_three squarefree_three θ₃_sq 6 1 2 = 12 := by
    rw [seqY_succ _ _ _ 6 1 (by norm_num : 1 ≤ 1), trThetaF_sqrtThree, hx1, hy1]; norm_num
  have hx3 : seqX one_lt_three squarefree_three θ₃_sq 6 1 3 = 270 := by
    rw [seqX_succ _ _ _ 6 1 (by norm_num : 1 ≤ 2), normThetaF_sqrtThree, hx2, hy2]; norm_num
  have hy3 : seqY one_lt_three squarefree_three θ₃_sq 6 1 3 = 111 := by
    rw [seqY_succ _ _ _ 6 1 (by norm_num : 1 ≤ 2), trThetaF_sqrtThree, hx2, hy2]; norm_num
  have hx4 : seqX one_lt_three squarefree_three θ₃_sq 6 1 4 = 1953 := by
    rw [seqX_succ _ _ _ 6 1 (by norm_num : 1 ≤ 3), normThetaF_sqrtThree, hx3, hy3]; norm_num
  norm_num [hx1, hx2, hx3, hx4]

/-- Initial four coefficients `1, 12, 111, 936` of `Y_{F,7}(z)` for `ρ = 6 + √3`. -/
theorem initial_coeffs_genSeriesY_six_one :
    PowerSeries.coeff 1 (genSeriesY one_lt_three squarefree_three θ₃_sq 6 1) = 1 ∧
      PowerSeries.coeff 2 (genSeriesY one_lt_three squarefree_three θ₃_sq 6 1) = 12 ∧
      PowerSeries.coeff 3 (genSeriesY one_lt_three squarefree_three θ₃_sq 6 1) = 111 ∧
      PowerSeries.coeff 4 (genSeriesY one_lt_three squarefree_three θ₃_sq 6 1) = 936 := by
  simp only [coeff_genSeriesY]
  have hx1 : seqX one_lt_three squarefree_three θ₃_sq 6 1 1 = 6 := seqX_one _ _ _ 6 1
  have hy1 : seqY one_lt_three squarefree_three θ₃_sq 6 1 1 = 1 := seqY_one _ _ _ 6 1
  have hx2 : seqX one_lt_three squarefree_three θ₃_sq 6 1 2 = 39 := by
    rw [seqX_succ _ _ _ 6 1 (by norm_num : 1 ≤ 1), normThetaF_sqrtThree, hx1, hy1]; norm_num
  have hy2 : seqY one_lt_three squarefree_three θ₃_sq 6 1 2 = 12 := by
    rw [seqY_succ _ _ _ 6 1 (by norm_num : 1 ≤ 1), trThetaF_sqrtThree, hx1, hy1]; norm_num
  have hx3 : seqX one_lt_three squarefree_three θ₃_sq 6 1 3 = 270 := by
    rw [seqX_succ _ _ _ 6 1 (by norm_num : 1 ≤ 2), normThetaF_sqrtThree, hx2, hy2]; norm_num
  have hy3 : seqY one_lt_three squarefree_three θ₃_sq 6 1 3 = 111 := by
    rw [seqY_succ _ _ _ 6 1 (by norm_num : 1 ≤ 2), trThetaF_sqrtThree, hx2, hy2]; norm_num
  have hy4 : seqY one_lt_three squarefree_three θ₃_sq 6 1 4 = 936 := by
    rw [seqY_succ _ _ _ 6 1 (by norm_num : 1 ≤ 3), trThetaF_sqrtThree, hx3, hy3]; norm_num
  norm_num [hy1, hy2, hy3, hy4]

end InertPrimeSeven

/-! ### 4. Section 5.1 formula and Example 1 (`h_{ℚ(√3, √(-7))} = 2`) -/

section ExampleOne

/-- **Section 5 (Proposition 2.4 for `F = ℚ(√3)`)**: Shintani class number sum for
`K = F(√(-p))` (`7 ≤ p`, `p ≡ 3 (mod 4)`, `(3/p) = -1`). -/
theorem classNumber_eq_shintaniSum_sqrtThree (K : Type) [Field K] [NumberField K]
    [Algebra SqrtThreeField K] {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p 3 = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin SqrtThreeField {yK} = ⊤) :
    (NumberField.classNumber K : ℂ) =
      (1 / 2 : ℂ) * ∑ r : shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq
          adjoin_θ₃_eq_top ι₃ p,
        heckeCharKF SqrtThreeField K one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top
            (Fact.out : p.Prime).pos hyK hFK
            (Ideal.span {shintaniMulP (Fact.out : p.Prime).pos r}) *
          (bernoulliShintaniTerm SqrtThreeField one_lt_three squarefree_three θ₃_sq
            adjoin_θ₃_eq_top ι₃ (shintaniCoord₁ r) (shintaniCoord₂ r) : ℂ) :=
  classNumber_eq_shintaniSum SqrtThreeField K one_lt_three squarefree_three θ₃_sq
    adjoin_θ₃_eq_top ι₃ classNumber_sqrtThree not_exists_norm_neg_one_sqrtThree hp7 hp3 hpinert
    hyK hFK

/-- **Section 5.1 (Theorem 1.1 for `F = ℚ(√3)`)**: explicit class number formula for any inert
prime `p ≥ 7` with `p ≡ 3 (mod 4)`. -/
theorem classNumber_eq_alternatingSum_sqrtThree (K : Type) [Field K] [NumberField K]
    [Algebra SqrtThreeField K] {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p 3 = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin SqrtThreeField {yK} = ⊤) {a b : ℤ}
    (hgen : IsMulGenQuotSpanP one_lt_three squarefree_three θ₃_sq p a b) :
    (NumberField.classNumber K : ℚ) =
      (1 / (16 * (p : ℚ) ^ 2)) * ∑ m ∈ Finset.Icc 1 (p ^ 2 - 1),
        (-1 : ℚ) ^ m *
          (4 * subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p a b 1 m ^ 2 +
            4 * subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p a b 1 m *
              subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p a b 1 m +
            4 * subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p a b 1 m ^ 2) := by
  have h := classNumber_eq_alternatingSum SqrtThreeField K one_lt_three squarefree_three θ₃_sq
    adjoin_θ₃_eq_top ι₃ ι₃_θ₃_pos classNumber_sqrtThree not_exists_norm_neg_one_sqrtThree hp7 hp3
    hpinert hyK hFK hgen
  simpa [fundPosUnitCoordT_sqrtThree, quadFormF_sqrtThree] using h

private def stepMod37 (q : ℕ × ℕ) : ℕ × ℕ :=
  ((6 * q.1 + 3 * q.2) % 7, (q.1 + 6 * q.2) % 7)

private def modSeq37 : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => stepMod37^[k] (6, 1)

private lemma seq_mod_seven_37 (m : ℕ) :
    seqX one_lt_three squarefree_three θ₃_sq 6 1 m % 7 = ((modSeq37 m).1 : ℤ) ∧
      seqY one_lt_three squarefree_three θ₃_sq 6 1 m % 7 = ((modSeq37 m).2 : ℤ) := by
  induction m with
  | zero => simp [modSeq37]
  | succ m ih =>
    cases m with
    | zero => simp [modSeq37]
    | succ k =>
      have hx := seqX_succ one_lt_three squarefree_three θ₃_sq 6 1 (m := k + 1) (Nat.succ_pos k)
      have hy := seqY_succ one_lt_three squarefree_three θ₃_sq 6 1 (m := k + 1) (Nat.succ_pos k)
      rw [hx, hy, trThetaF_sqrtThree, normThetaF_sqrtThree]
      obtain ⟨ih1, ih2⟩ := ih
      dsimp only [modSeq37] at ih1 ih2 ⊢
      rw [Function.iterate_succ_apply']
      dsimp only [stepMod37]
      push_cast
      constructor <;> omega

private lemma fractIoc_div_seven (A : ℤ) :
    fractIoc ((A : ℚ) / 7) = (((A - 1) % 7 + 1 : ℤ) : ℚ) / 7 := by
  rw [fractIoc_eq_iff]
  have h1 : 0 ≤ (A - 1) % 7 := Int.emod_nonneg _ (by norm_num)
  have h2 : (A - 1) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨⟨div_pos (by exact_mod_cast (by omega : 0 < (A - 1) % 7 + 1)) (by norm_num),
      (div_le_one (by norm_num)).mpr (by exact_mod_cast (by omega : (A - 1) % 7 + 1 ≤ 7))⟩,
    (A - 1) / 7, ?_⟩
  have hdivQ : (((A - 1) % 7 + 1 : ℤ) : ℚ) + 7 * (((A - 1) / 7 : ℤ) : ℚ) = (A : ℚ) := by
    exact_mod_cast (by linarith [Int.emod_add_mul_ediv (A - 1) 7] :
      (A - 1) % 7 + 1 + 7 * ((A - 1) / 7) = A)
  linarith

private lemma fract_div_seven (B : ℤ) :
    Int.fract ((B : ℚ) / 7) = ((B % 7 : ℤ) : ℚ) / 7 := by
  rw [Int.fract_eq_iff]
  have h1 : 0 ≤ B % 7 := Int.emod_nonneg _ (by norm_num)
  have h2 : B % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨div_nonneg (by exact_mod_cast h1) (by norm_num),
    (div_lt_one (by norm_num)).mpr (by exact_mod_cast h2), B / 7, ?_⟩
  have hdivQ : ((B % 7 : ℤ) : ℚ) + 7 * ((B / 7 : ℤ) : ℚ) = (B : ℚ) := by
    exact_mod_cast Int.emod_add_mul_ediv B 7
  linarith

private lemma subSeq_eq_modSeq37 (m : ℕ) :
    subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m =
      ((2 * ((((modSeq37 m).1 : ℤ) - 2 * (modSeq37 m).2 - 1) % 7 + 1) - 7 : ℤ) : ℚ) ∧
    subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m =
      ((2 * (((modSeq37 m).2 : ℤ) % 7) - 7 : ℤ) : ℚ) := by
  rw [subSeqX_def, subSeqY_def, tildeSubX_def, tildeSubY_def,
    fundPosUnitCoordS_sqrtThree, fundPosUnitCoordT_sqrtThree]
  have hfr2 : Int.fract (2 : ℚ) = 0 := by norm_num
  simp only [Nat.cast_one, Int.cast_one, one_mul, mul_one, Int.cast_ofNat, Nat.cast_ofNat,
    div_one]
  rw [hfr2,
    show (seqX one_lt_three squarefree_three θ₃_sq 6 1 m : ℚ) / 7 -
        2 * (seqY one_lt_three squarefree_three θ₃_sq 6 1 m : ℚ) / 7 + 1 - 0 =
      ((seqX one_lt_three squarefree_three θ₃_sq 6 1 m -
          2 * seqY one_lt_three squarefree_three θ₃_sq 6 1 m : ℤ) : ℚ) / 7 + ((1 : ℤ) : ℚ) by
    push_cast; ring,
    fractIoc_add_intCast, fractIoc_div_seven,
    show (seqY one_lt_three squarefree_three θ₃_sq 6 1 m : ℚ) / 7 + 1 =
      ((seqY one_lt_three squarefree_three θ₃_sq 6 1 m : ℤ) : ℚ) / 7 + ((1 : ℤ) : ℚ) by
    push_cast; ring,
    Int.fract_add_intCast, fract_div_seven]
  obtain ⟨hm1, hm2⟩ := seq_mod_seven_37 m
  have hmod1 : (seqX one_lt_three squarefree_three θ₃_sq 6 1 m -
      2 * seqY one_lt_three squarefree_three θ₃_sq 6 1 m - 1) % 7 =
      (((modSeq37 m).1 : ℤ) - 2 * (modSeq37 m).2 - 1) % 7 := by omega
  have hmod2 : seqY one_lt_three squarefree_three θ₃_sq 6 1 m % 7 =
      ((modSeq37 m).2 : ℤ) % 7 := by omega
  rw [hmod1, hmod2]
  constructor <;> · push_cast; ring

/-- Values of `(x₁(m), y₁(m))` at `m = 1, 2, 48` (recording `y₁(2) = 3` vs line 119 typo `-4`). -/
theorem subSeq_six_one_table :
    (subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 1 = 1 ∧
      subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 1 = -5) ∧
    (subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 2 = -5 ∧
      subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 2 = 3) ∧
    (subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 48 = -5 ∧
      subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 48 = -7) := by
  have hm1 : modSeq37 1 = (6, 1) := by decide
  have hm2 : modSeq37 2 = (4, 5) := by decide
  have hm48 : modSeq37 48 = (1, 0) := by decide
  simp only [(subSeq_eq_modSeq37 1).1, (subSeq_eq_modSeq37 1).2,
    (subSeq_eq_modSeq37 2).1, (subSeq_eq_modSeq37 2).2,
    (subSeq_eq_modSeq37 48).1, (subSeq_eq_modSeq37 48).2, hm1, hm2, hm48]
  norm_num

private def evalAltSum37Loop : ℕ → ℕ × ℕ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | n + 1, q, sgn, acc =>
      let xm : ℤ := 2 * (((q.1 : ℤ) - 2 * q.2 - 1) % 7 + 1) - 7
      let ym : ℤ := 2 * ((q.2 : ℤ) % 7) - 7
      let term : ℤ := sgn * (4 * xm ^ 2 + 4 * xm * ym + 4 * ym ^ 2)
      evalAltSum37Loop n (stepMod37 q) (-sgn) (acc + term)

private lemma evalAltSum37Loop_eq (n k : ℕ) (acc : ℤ) :
    evalAltSum37Loop n (modSeq37 (k + 1)) ((-1 : ℤ) ^ (k + 1)) acc =
      acc + ∑ i ∈ Finset.range n,
        let q := modSeq37 (k + 1 + i)
        let xm : ℤ := 2 * (((q.1 : ℤ) - 2 * q.2 - 1) % 7 + 1) - 7
        let ym : ℤ := 2 * ((q.2 : ℤ) % 7) - 7
        (-1 : ℤ) ^ (k + 1 + i) * (4 * xm ^ 2 + 4 * xm * ym + 4 * ym ^ 2) := by
  induction n generalizing k acc with
  | zero => simp [evalAltSum37Loop]
  | succ n ih =>
    rw [evalAltSum37Loop]
    have hstep : stepMod37 (modSeq37 (k + 1)) = modSeq37 (k + 1 + 1) := by
      simp [modSeq37, Function.iterate_succ_apply']
    have hsgn : -((-1 : ℤ) ^ (k + 1)) = (-1 : ℤ) ^ (k + 1 + 1) := by
      rw [pow_succ]; ring
    rw [hstep, hsgn, ih (k + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero, show ∀ i : ℕ, k + 1 + 1 + i = k + 1 + (i + 1) by intro i; omega]
    ring

/-- Explicit 48-term alternating sum in Example 1 evaluates to `1568` (`= 2 * 784`). -/
theorem altSum37_eq :
    ∑ m ∈ Finset.Icc 1 (7 ^ 2 - 1),
      (-1 : ℚ) ^ m *
        (4 * subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m ^ 2 +
          4 * subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m *
            subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m +
          4 * subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m ^ 2) =
      1568 := by
  rw [show (7 ^ 2 - 1 : ℕ) = 48 by norm_num]
  have hterm : ∀ m : ℕ,
      (-1 : ℚ) ^ m *
        (4 * subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m ^ 2 +
          4 * subSeqX one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m *
            subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m +
          4 * subSeqY one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 6 1 1 m ^ 2) =
      ((let q := modSeq37 m
        let xm : ℤ := 2 * (((q.1 : ℤ) - 2 * q.2 - 1) % 7 + 1) - 7
        let ym : ℤ := 2 * ((q.2 : ℤ) % 7) - 7
        (-1 : ℤ) ^ m * (4 * xm ^ 2 + 4 * xm * ym + 4 * ym ^ 2) : ℤ) : ℚ) := fun m ↦ by
    rw [(subSeq_eq_modSeq37 m).1, (subSeq_eq_modSeq37 m).2]
    push_cast
    ring
  simp_rw [hterm, ← Int.cast_sum]
  have hIcc : ∑ m ∈ Finset.Icc 1 48,
      (let q := modSeq37 m
        let xm : ℤ := 2 * (((q.1 : ℤ) - 2 * q.2 - 1) % 7 + 1) - 7
        let ym : ℤ := 2 * ((q.2 : ℤ) % 7) - 7
        (-1 : ℤ) ^ m * (4 * xm ^ 2 + 4 * xm * ym + 4 * ym ^ 2)) =
      ∑ i ∈ Finset.range 48,
        (let q := modSeq37 (0 + 1 + i)
        let xm : ℤ := 2 * (((q.1 : ℤ) - 2 * q.2 - 1) % 7 + 1) - 7
        let ym : ℤ := 2 * ((q.2 : ℤ) % 7) - 7
        (-1 : ℤ) ^ (0 + 1 + i) * (4 * xm ^ 2 + 4 * xm * ym + 4 * ym ^ 2)) := by
    rw [show Finset.Icc 1 48 = Finset.Ico 1 49 by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
  have heval : evalAltSum37Loop 48 (modSeq37 (0 + 1)) ((-1 : ℤ) ^ (0 + 1)) 0 = 1568 := by decide
  rw [evalAltSum37Loop_eq, zero_add, ← hIcc] at heval
  exact_mod_cast heval

/-- **Example 1 (Theorem 1.1, any presentation `K = ℚ(√3)(√(-7))`)**: `h_K = 2`. -/
theorem classNumber_eq_two_of_sqrt_neg_seven (K : Type) [Field K] [NumberField K]
    [Algebra SqrtThreeField K] {yK : K} (hyK : yK ^ 2 = -(7 : K))
    (hFK : Algebra.adjoin SqrtThreeField {yK} = ⊤) :
    NumberField.classNumber K = 2 := by
  have h := classNumber_eq_alternatingSum_sqrtThree K (p := 7) (by norm_num) (by decide)
    legendreSym_seven_three hyK hFK isMulGenQuotSpanP_six_one_seven
  rw [altSum37_eq] at h
  have hq : (NumberField.classNumber K : ℚ) = 2 := by rw [h]; norm_num
  exact_mod_cast hq

/-- **Example 1 (`BiquadThreeSeven`)**: `NumberField.classNumber ℚ(√3, √(-7)) = 2` via
Theorem 1.1. -/
theorem classNumber_biquadThreeSeven : NumberField.classNumber BiquadThreeSeven = 2 :=
  classNumber_eq_two_of_sqrt_neg_seven BiquadThreeSeven yBiquad_sq adjoin_yBiquad_eq_top

end ExampleOne

/-! ### 5. Section 5.2 period formula and Example 2 (`ℓ_{F,7} = 8` and 6 Shintani orbits) -/

section ExampleTwo

/-- **Section 5.2 (`ℓ_{F,p} = M`)**: for `F = ℚ(√3)` (`t = 1`), the base-`ε_F` period of `1/p`
equals the multiplicative order of `ε_F` modulo `p 𝒪_F`. -/
theorem invPBasePeriod_eq_epsModOrder_sqrtThree {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p 3 = -1) :
    invPBasePeriod one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p =
      epsModOrder one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p :=
  (minimalBasePeriod_eq_epsModOrder_of_coordT_natAbs_eq_one one_lt_three squarefree_three θ₃_sq
    adjoin_θ₃_eq_top ι₃ hp7 hpinert (by rw [fundPosUnitCoordT_sqrtThree]; rfl)
    (shintaniInvP_notMem_ker one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
      (by omega))).2

/-- **Section 5.2 (Theorem 1.2 for `F = ℚ(√3)`)**: cycle-period class number formula for any inert
prime `p ≥ 7` with `p ≡ 3 (mod 4)`. -/
theorem classNumber_eq_cyclePeriodSum_sqrtThree (K : Type) [Field K] [NumberField K]
    [Algebra SqrtThreeField K] {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (hp3 : p % 4 = 3)
    (hpinert : legendreSym p 3 = -1) {yK : K} (hyK : yK ^ 2 = -(p : K))
    (hFK : Algebra.adjoin SqrtThreeField {yK} = ⊤)
    {L : Finset
      (shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p)}
    (hL : IsShintaniCycleReps one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p L) :
    (NumberField.classNumber K : ℂ) =
      (1 / 4 : ℂ) * ∑ i ∈ Finset.Icc 1
          (invPBasePeriod one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ p),
        ∑ r ∈ L,
          heckeCharKF SqrtThreeField K one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top
              (Fact.out : p.Prime).pos hyK hFK
              (Ideal.span {shintaniMulP (Fact.out : p.Prime).pos r}) *
            (quadFormShintani one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
              ((fundPosUnitPos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ ^ i) •
                r) : ℂ) :=
  classNumber_eq_cyclePeriodSum_of_coordT_eq_one SqrtThreeField K one_lt_three squarefree_three
    θ₃_sq adjoin_θ₃_eq_top ι₃ classNumber_sqrtThree not_exists_norm_neg_one_sqrtThree hp7 hp3
    hpinert hyK hFK fundPosUnitCoordT_sqrtThree hL

/-- Initial base-`ε_F` digits `0, 0, 1, 3` of `1 / 7` (`0.01\overline{32202230}`) for
`F = ℚ(√3)`. -/
theorem greedyDigits_fundPosUnit_sqrtThree_one_div_seven :
    PisotExpansion.greedyDigitAt (ι₃ ((fundPosUnit one_lt_three squarefree_three θ₃_sq
        adjoin_θ₃_eq_top ι₃ : 𝓞 SqrtThreeField) : SqrtThreeField)) (1 / 7) 0 = 0 ∧
      PisotExpansion.greedyDigitAt (ι₃ ((fundPosUnit one_lt_three squarefree_three θ₃_sq
        adjoin_θ₃_eq_top ι₃ : 𝓞 SqrtThreeField) : SqrtThreeField)) (1 / 7) (-1) = 0 ∧
      PisotExpansion.greedyDigitAt (ι₃ ((fundPosUnit one_lt_three squarefree_three θ₃_sq
        adjoin_θ₃_eq_top ι₃ : 𝓞 SqrtThreeField) : SqrtThreeField)) (1 / 7) (-2) = 1 ∧
      PisotExpansion.greedyDigitAt (ι₃ ((fundPosUnit one_lt_three squarefree_three θ₃_sq
        adjoin_θ₃_eq_top ι₃ : 𝓞 SqrtThreeField) : SqrtThreeField)) (1 / 7) (-3) = 3 := by
  rw [emb_fundPosUnit_sqrtThree]
  exact PisotExpansion.greedyDigits_twoAddSqrtThree_one_div_seven

private def epsMod7 : QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0 := ⟨2, 1⟩

/-- Order of `ε_F = 2 + √3` modulo `7 𝒪_F` is `8`. -/
theorem epsModOrder_sqrtThree_seven :
    epsModOrder one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 = 8 := by
  rw [epsModOrder_def]
  let q := Ideal.Quotient.mk (Ideal.span {(7 : 𝓞 SqrtThreeField)})
    (fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ : 𝓞 SqrtThreeField)
  have hcoe_eps : (fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ :
      𝓞 SqrtThreeField) = (2 : 𝓞 SqrtThreeField) + (1 : 𝓞 SqrtThreeField) * θ₃ := by
    apply RingOfIntegers.coe_injective
    rw [← RingOfIntegers.coe_eq_algebraMap, fundPosUnit_sqrtThree_eq, coe_fundUnitThree,
      map_add, map_mul, map_ofNat, map_one, ← RingOfIntegers.coe_eq_algebraMap, coe_θ₃]
    ext <;> simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  have hq : quotSpanSevenToModSeven q = epsMod7 := by
    change quotSpanSevenToModSeven (Ideal.Quotient.mk _ _) = _
    rw [hcoe_eps,
      show (2 : 𝓞 SqrtThreeField) + (1 : 𝓞 SqrtThreeField) * θ₃ =
        ((2 : ℤ) : 𝓞 SqrtThreeField) + ((1 : ℤ) : 𝓞 SqrtThreeField) * θ₃ by norm_num,
      quotSpanSevenToModSeven_mk_coords]
    rfl
  have h8 : q ^ 8 = 1 := quotSpanSevenToModSeven_injective (by
    rw [map_pow, hq, map_one, ← fastPowMod7Aux_eq 6 epsMod7 8 (by decide)]; decide)
  have h4 : q ^ 4 ≠ 1 := fun h ↦ by
    have h' := congrArg quotSpanSevenToModSeven h
    rw [map_pow, hq, map_one, ← fastPowMod7Aux_eq 6 epsMod7 4 (by decide)] at h'
    exact absurd h' (by decide)
  have hdvd : orderOf q ∣ 8 := orderOf_dvd_of_pow_eq_one h8
  have hmem : orderOf q ∈ Finset.Icc 1 8 :=
    Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (by decide), Nat.le_of_dvd (by decide) hdvd⟩
  have hdiv_mem : ∀ d ∈ Finset.Icc 1 8, d ∣ 8 → d = 8 ∨ d ∣ 4 := by decide
  rcases hdiv_mem (orderOf q) hmem hdvd with heq | hd4
  · exact heq
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mp hd4) h4

/-- Period length `ℓ_{F,7} = 8` of the base-`(2 + √3)` expansion of `1 / 7`. -/
theorem invPBasePeriod_sqrtThree_seven :
    invPBasePeriod one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 = 8 :=
  (invPBasePeriod_eq_epsModOrder_sqrtThree (by norm_num) legendreSym_seven_three).trans
    epsModOrder_sqrtThree_seven

/-- Explicit `(a, b) : Fin 7 × Fin 7` coordinate map `((a + 1)/7, b/7)` into `R_{F,7}`. -/
noncomputable def rCoord37 (x : Fin 7 × Fin 7) :
    shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 :=
  let q₁ : ℚ := ((x.1 : ℕ) + 1 : ℚ) / 7
  let q₂ : ℚ := ((x.2 : ℕ) : ℚ) / 7
  let r : SqrtThreeField := algebraMap ℚ SqrtThreeField q₁ +
    algebraMap ℚ SqrtThreeField q₂ *
      ((fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ :
        𝓞 SqrtThreeField) : SqrtThreeField)
  have hr : r ∈ shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq
      adjoin_θ₃_eq_top ι₃ 7 := by
    rw [mem_shintaniSet_iff_natCoords one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
      ι₃_θ₃_pos (by norm_num)]
    refine ⟨(x.1 : ℤ) + 1, (x.2 : ℤ), Set.mem_Ioc.mpr ⟨by omega, ?_⟩,
      Set.mem_Ico.mpr ⟨by omega, ?_⟩, ?_, ?_⟩
    · rw [fundPosUnitCoordT_sqrtThree]; have := x.1.isLt; omega
    · rw [fundPosUnitCoordT_sqrtThree]; have := x.2.isLt; omega
    · rw [fundPosUnitCoordT_sqrtThree]; exact one_dvd _
    · rw [fundPosUnitCoordT_sqrtThree]
      simp [r, q₁, q₂]
  ⟨r, hr⟩

private lemma coe_rCoord37 (x : Fin 7 × Fin 7) :
    (rCoord37 x : SqrtThreeField) =
      algebraMap ℚ SqrtThreeField (((x.1 : ℕ) + 1 : ℚ) / 7) +
        algebraMap ℚ SqrtThreeField (((x.2 : ℕ) : ℚ) / 7) *
          ((fundPosUnit one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ :
            𝓞 SqrtThreeField) : SqrtThreeField) := rfl

@[simp]
theorem shintaniCoord₁_rCoord37 (x : Fin 7 × Fin 7) :
    shintaniCoord₁ (rCoord37 x) = ((x.1 : ℕ) + 1 : ℚ) / 7 :=
  (shintaniCoords_unique (rCoord37 x) rfl).1.symm

@[simp]
theorem shintaniCoord₂_rCoord37 (x : Fin 7 × Fin 7) :
    shintaniCoord₂ (rCoord37 x) = ((x.2 : ℕ) : ℚ) / 7 :=
  (shintaniCoords_unique (rCoord37 x) rfl).2.symm

private lemma rCoord37_injective : Function.Injective rCoord37 := by
  intro x y hxy
  have h1 : (((x.1 : ℕ) + 1 : ℚ) / 7) = (((y.1 : ℕ) + 1 : ℚ) / 7) := by
    simpa only [shintaniCoord₁_rCoord37] using congrArg shintaniCoord₁ hxy
  have h2 : (((x.2 : ℕ) : ℚ) / 7) = (((y.2 : ℕ) : ℚ) / 7) := by
    simpa only [shintaniCoord₂_rCoord37] using congrArg shintaniCoord₂ hxy
  have hx1 : (x.1 : ℕ) = (y.1 : ℕ) := by exact_mod_cast (by linarith : ((x.1 : ℕ) : ℚ) = y.1)
  have hx2 : (x.2 : ℕ) = (y.2 : ℕ) := by exact_mod_cast (by linarith : ((x.2 : ℕ) : ℚ) = y.2)
  exact Prod.ext (Fin.ext hx1) (Fin.ext hx2)

private lemma rCoord37_surjective : Function.Surjective rCoord37 := by
  intro r
  obtain ⟨A, B, hA, hB, -, hr⟩ := (mem_shintaniSet_iff_natCoords one_lt_three squarefree_three
    θ₃_sq adjoin_θ₃_eq_top ι₃ ι₃_θ₃_pos (by norm_num) (r : SqrtThreeField)).mp r.2
  rw [fundPosUnitCoordT_sqrtThree] at hA hB hr
  have hA1 : 0 < A := hA.1
  have hA2 : A ≤ 7 := by have := hA.2; norm_num at this; exact this
  have hB1 : 0 ≤ B := hB.1
  have hB2 : B < 7 := by have := hB.2; norm_num at this; exact this
  let x : Fin 7 × Fin 7 := (⟨(A - 1).toNat, by omega⟩, ⟨B.toNat, by omega⟩)
  refine ⟨x, Subtype.ext ?_⟩
  rw [hr, coe_rCoord37]
  have hAq : (A : ℚ) = ((x.1 : ℕ) : ℚ) + 1 := by
    exact_mod_cast (by dsimp [x]; omega : A = ((x.1 : ℕ) : ℤ) + 1)
  have hBq : (B : ℚ) = ((x.2 : ℕ) : ℚ) := by
    exact_mod_cast (by dsimp [x]; omega : B = ((x.2 : ℕ) : ℤ))
  have hAeq : (((x.1 : ℕ) + 1 : ℚ) / 7) = (A : ℚ) / ((1 : ℤ) * (7 : ℕ)) := by
    rw [hAq]; norm_num
  have hBeq : (((x.2 : ℕ) : ℚ) / 7) = (B : ℚ) / ((1 : ℤ) * (7 : ℕ)) := by
    rw [hBq]; norm_num
  rw [hAeq, hBeq]

private lemma rCoord37_six_zero_eq_zero : rCoord37 (6, 0) = 0 := by
  rw [eq_zero_iff_coe_eq_one, coe_rCoord37]
  simp
  norm_num

private def stepCoord37 (x : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  (⟨6 - x.2.1, by have := x.2.isLt; omega⟩,
   ⟨(x.1.1 + 1 + 4 * x.2.1) % 7, Nat.mod_lt _ (by decide)⟩)

private lemma smul_rCoord37 (x : Fin 7 × Fin 7) :
    fundPosUnitPos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ • rCoord37 x =
      rCoord37 (stepCoord37 x) := by
  apply ext_of_coords_eq
  · rw [shintaniCoord₁_fundPosUnitPos_smul, shintaniCoord₂_rCoord37, shintaniCoord₁_rCoord37]
    dsimp [stepCoord37]
    have hlt : (x.2 : ℕ) < 7 := x.2.isLt
    have hsub : ((6 - (x.2 : ℕ) : ℕ) : ℚ) = 6 - (x.2 : ℚ) := by
      exact_mod_cast (by omega : ((6 - (x.2 : ℕ) : ℕ) : ℤ) = 6 - (x.2 : ℤ))
    rw [hsub]; ring
  · rw [shintaniCoord₂_fundPosUnitPos_smul, shintaniCoord₁_rCoord37, shintaniCoord₂_rCoord37,
      shintaniCoord₂_rCoord37, trRatFundPosUnit_sqrtThree]
    have hsum : (((x.1 : ℕ) + 1 : ℚ) / 7 + ((x.2 : ℕ) : ℚ) / 7 * 4) =
        (((x.1 : ℕ) + 1 + 4 * (x.2 : ℕ) : ℤ) : ℚ) / 7 := by
      push_cast; ring
    rw [hsum, fract_div_seven]
    dsimp [stepCoord37]
    rw [show (((x.1 : ℕ) + 1 + 4 * (x.2 : ℕ) : ℤ) % 7 : ℤ) =
      (((x.1.1 + 1 + 4 * x.2.1) % 7 : ℕ) : ℤ) by omega]
    push_cast; rfl

private lemma pow_smul_rCoord37 (n : ℕ) (x : Fin 7 × Fin 7) :
    (fundPosUnitPos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ ^ n) • rCoord37 x =
      rCoord37 (stepCoord37^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, Function.iterate_succ_apply', ← smul_rCoord37, ih]

private lemma stepCoord37_eight (x : Fin 7 × Fin 7) : stepCoord37^[8] x = x := by
  revert x; decide

private lemma mem_shintaniCycleFinset_rCoord37_iff (x y : Fin 7 × Fin 7) :
    rCoord37 y ∈ shintaniCycleFinset one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7
        (rCoord37 x) ↔
      ∃ i : Fin 8, y = stepCoord37^[i.1] x := by
  rw [mem_shintaniCycleFinset, mem_shintaniCycle_iff_zpow]
  let g := fundPosUnitPos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
  have hg8 : ∀ r : shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq
      adjoin_θ₃_eq_top ι₃ 7, (g ^ 8) • r = r := fun r ↦ by
    obtain ⟨z, rfl⟩ := rCoord37_surjective r
    rw [pow_smul_rCoord37, stepCoord37_eight]
  constructor
  · rintro ⟨k, hk⟩
    have hmul : (g ^ ((8 : ℤ) * (k / 8))) • rCoord37 x = rCoord37 x := by
      have hnat : ∀ n : ℕ, ((g ^ 8) ^ n) • rCoord37 x = rCoord37 x := fun n ↦ by
        induction n with | zero => simp | succ n ih => rw [pow_succ', mul_smul, ih, hg8]
      have hinv : (g ^ 8)⁻¹ • rCoord37 x = rCoord37 x := by
        calc (g ^ 8)⁻¹ • rCoord37 x = (g ^ 8)⁻¹ • ((g ^ 8) • rCoord37 x) := by rw [hg8]
          _ = rCoord37 x := inv_smul_smul (g ^ 8) (rCoord37 x)
      have hnat_inv : ∀ n : ℕ, (((g ^ 8)⁻¹) ^ n) • rCoord37 x = rCoord37 x := fun n ↦ by
        induction n with | zero => simp | succ n ih => rw [pow_succ', mul_smul, ih, hinv]
      rw [show (8 : ℤ) * (k / 8) = ((8 : ℕ) : ℤ) * (k / 8) by rfl, zpow_mul, zpow_natCast]
      rcases le_or_gt 0 (k / 8) with hq | hq
      · lift k / 8 to ℕ using hq with q hq'; rw [zpow_natCast]; exact hnat q
      · have hneg : 0 ≤ -(k / 8) := by omega
        lift -(k / 8) to ℕ using hneg with n hn
        rw [show k / 8 = -(n : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
        exact hnat_inv n
    have hrem_nn : 0 ≤ k % 8 := Int.emod_nonneg k (by decide)
    have hrem_lt : (k % 8).toNat < 8 := by
      have := Int.emod_lt_of_pos k (b := 8) (by decide)
      omega
    have hk' : (g ^ k) • rCoord37 x = rCoord37 y := hk
    have hpow_eq : (g ^ (k % 8).toNat) • rCoord37 x = rCoord37 y := by
      rw [← hk', ← zpow_natCast, show ((k % 8).toNat : ℤ) = k % 8 by omega]
      conv_rhs => rw [← Int.emod_add_mul_ediv k 8, zpow_add, mul_smul, hmul]
    rw [pow_smul_rCoord37] at hpow_eq
    exact ⟨⟨(k % 8).toNat, hrem_lt⟩, (rCoord37_injective hpow_eq).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(i.1 : ℤ), by rw [zpow_natCast, pow_smul_rCoord37]⟩

/-- The `6` nontrivial Shintani cycle representatives `{1/7 + 1/7 ε_F, 1/7, 1/7 + 4/7 ε_F,
1/7 + 5/7 ε_F, 2/7 + 2/7 ε_F, 3/7}` of Example 2. -/
noncomputable def shintaniNontrivialRepsSeven :
    Finset (shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7) :=
  {rCoord37 (0, 1), rCoord37 (0, 0), rCoord37 (0, 4), rCoord37 (0, 5), rCoord37 (1, 2),
    rCoord37 (2, 0)}

/-- The complete `7`-element set `{1} ∪ ℒ` of Shintani cycle representatives in `R_{F,7}`. -/
noncomputable def shintaniRepsSeven :
    Finset (shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7) :=
  insert (rCoord37 (6, 0)) shintaniNontrivialRepsSeven

private lemma shintaniNontrivialRepsSeven_eq_image :
    shintaniNontrivialRepsSeven =
      ({(0, 1), (0, 0), (0, 4), (0, 5), (1, 2), (2, 0)} : Finset (Fin 7 × Fin 7)).image
        rCoord37 := by
  simp only [shintaniNontrivialRepsSeven, Finset.image_insert, Finset.image_singleton]

private lemma mem_shintaniRepsSeven_iff (r : shintaniSet SqrtThreeField one_lt_three
    squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7) :
    r ∈ shintaniRepsSeven ↔ ∃ c ∈ ([(6, 0), (0, 1), (0, 0), (0, 4), (0, 5), (1, 2), (2, 0)] :
      List (Fin 7 × Fin 7)), r = rCoord37 c := by
  simp [shintaniRepsSeven, shintaniNontrivialRepsSeven]

/-- **Example 2 (cycle representatives)**: `shintaniRepsSeven` is a complete reduced set of
Shintani cycle representatives for `R_{F,7}` (`1` trivial cycle `{1}` and `6` nontrivial cycles
of length `8`). -/
theorem isShintaniCycleReps_shintaniRepsSeven :
    IsShintaniCycleReps one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7
      shintaniRepsSeven := by
  rw [isShintaniCycleReps_def]
  constructor
  · intro a ha b hb hab
    rw [Finset.mem_coe, mem_shintaniRepsSeven_iff] at ha hb
    obtain ⟨ca, hca, rfl⟩ := ha
    obtain ⟨cb, hcb, rfl⟩ := hb
    have hne : ca ≠ cb := fun h ↦ hab (congrArg rCoord37 h)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hra hrb
    obtain ⟨z, rfl⟩ := rCoord37_surjective r
    rw [mem_shintaniCycleFinset_rCoord37_iff] at hra hrb
    obtain ⟨i, hi⟩ := hra
    obtain ⟨j, hj⟩ := hrb
    have hdisj : ∀ x ∈ ([(6, 0), (0, 1), (0, 0), (0, 4), (0, 5), (1, 2), (2, 0)] :
          List (Fin 7 × Fin 7)),
        ∀ y ∈ ([(6, 0), (0, 1), (0, 0), (0, 4), (0, 5), (1, 2), (2, 0)] :
          List (Fin 7 × Fin 7)),
        x ≠ y → ∀ u v : Fin 8, stepCoord37^[u.1] x ≠ stepCoord37^[v.1] y := by decide
    exact hdisj ca hca cb hcb hne i j (hi.symm.trans hj)
  · intro x
    obtain ⟨z, rfl⟩ := rCoord37_surjective x
    have hcov : ∀ u : Fin 7 × Fin 7,
        ∃ c ∈ ([(6, 0), (0, 1), (0, 0), (0, 4), (0, 5), (1, 2), (2, 0)] :
          List (Fin 7 × Fin 7)),
        ∃ i : Fin 8, u = stepCoord37^[i.1] c := by decide
    obtain ⟨c, hc, i, hi⟩ := hcov z
    exact ⟨rCoord37 c, (mem_shintaniRepsSeven_iff _).mpr ⟨c, hc, rfl⟩,
      (mem_shintaniCycleFinset_rCoord37_iff c z).mpr ⟨i, hi⟩⟩

private lemma shintaniMulP_rCoord37 (c : Fin 7 × Fin 7) :
    shintaniMulP (p := 7) (by norm_num) (rCoord37 c) =
      (((c.1 : ℤ) + 1 + 2 * (c.2 : ℤ) : ℤ) : 𝓞 SqrtThreeField) +
        ((c.2 : ℤ) : 𝓞 SqrtThreeField) * θ₃ := by
  apply RingOfIntegers.coe_injective
  rw [← RingOfIntegers.coe_eq_algebraMap, coe_shintaniMulP (by norm_num) (rCoord37 c),
    coe_rCoord37, fundPosUnit_sqrtThree_eq, coe_fundUnitThree,
    show ((7 : ℕ) : SqrtThreeField) = algebraMap ℚ SqrtThreeField 7 by norm_num,
    mul_add, ← map_mul, ← mul_assoc, ← map_mul,
    show (7 : ℚ) * (((c.1 : ℕ) + 1 : ℚ) / 7) = (c.1 : ℚ) + 1 by ring,
    show (7 : ℚ) * ((c.2 : ℕ) / 7) = (c.2 : ℚ) by ring]
  simp only [map_add, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap, coe_θ₃]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  ring

private lemma heckeChar_and_notMem_ker_rCoord37 (K : Type) [Field K] [NumberField K]
    [Algebra SqrtThreeField K] {yK : K} (hyK : yK ^ 2 = -(7 : K))
    (hFK : Algebra.adjoin SqrtThreeField {yK} = ⊤) (c : Fin 7 × Fin 7) (m : ℕ)
    (hmod : (⟨(((c.1 : ℤ) + 1 + 2 * (c.2 : ℤ) : ℤ) : ZMod 7), ((c.2 : ℤ) : ZMod 7)⟩ :
      QuadraticAlgebra (ZMod 7) (3 : ZMod 7) 0) = rhoMod7 ^ m)
    (hne0 : rhoMod7 ^ m ≠ 0) :
    heckeCharKF SqrtThreeField K one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top
        (by norm_num) hyK hFK (Ideal.span {shintaniMulP (by norm_num) (rCoord37 c)}) =
      (-1 : ℂ) ^ m ∧
    rCoord37 c ∉ LinearMap.ker
      (shintaniProj one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7) := by
  have hmk : Ideal.Quotient.mk (Ideal.span {(7 : 𝓞 SqrtThreeField)})
        (shintaniMulP (by norm_num) (rCoord37 c)) =
      Ideal.Quotient.mk (Ideal.span {(7 : 𝓞 SqrtThreeField)})
        ((rhoElem one_lt_three squarefree_three θ₃_sq 6 1) ^ m) := by
    apply quotSpanSevenToModSeven_injective
    rw [shintaniMulP_rCoord37, quotSpanSevenToModSeven_mk_coords,
      quotSpanSevenToModSeven_mk_rhoPow, hmod]
  refine ⟨heckeCharKF_span_eq_neg_one_pow SqrtThreeField K one_lt_three squarefree_three θ₃_sq
      adjoin_θ₃_eq_top (by norm_num) (by decide) legendreSym_seven_three hyK hFK
      isMulGenQuotSpanP_six_one_seven (isTotallyPositive_shintaniMulP (by norm_num) (rCoord37 c))
      hmk,
    fun hker ↦ ?_⟩
  rw [LinearMap.mem_ker, shintaniProj_eq_mk_shintaniMulP] at hker
  rw [show ((7 : ℕ) : 𝓞 SqrtThreeField) = 7 by norm_num] at hker
  rw [hmk] at hker
  have h0 := congrArg quotSpanSevenToModSeven hker
  rw [quotSpanSevenToModSeven_mk_rhoPow, map_zero] at h0
  exact hne0 h0

/-- The nontrivial representatives filter `shintaniRepsSeven \ ker(π)` equals the `6`-element set
`shintaniNontrivialRepsSeven`. -/
theorem filter_notMem_ker_shintaniRepsSeven :
    have _ : DecidablePred (fun r : shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq
        adjoin_θ₃_eq_top ι₃ 7 ↦
      r ∉ LinearMap.ker
        (shintaniProj one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7)) :=
      Classical.decPred _
    shintaniRepsSeven.filter (fun r ↦ r ∉ LinearMap.ker
        (shintaniProj one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7)) =
      shintaniNontrivialRepsSeven := by
  intro _
  ext r
  rw [Finset.mem_filter, shintaniRepsSeven, Finset.mem_insert]
  have hnot_ker : ∀ c ∈ ([(0, 1), (0, 0), (0, 4), (0, 5), (1, 2), (2, 0)] :
      List (Fin 7 × Fin 7)),
      rCoord37 c ∉ LinearMap.ker
        (shintaniProj one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7) := by
    intro c hc hker
    rw [mem_ker_shintaniProj_sqrtThree_iff, ← rCoord37_six_zero_eq_zero] at hker
    have heq := rCoord37_injective hker
    clear hker
    revert c hc heq
    decide
  constructor
  · rintro ⟨rfl | hr, hker⟩
    · exact absurd (rCoord37_six_zero_eq_zero.symm ▸ Submodule.zero_mem _) hker
    · exact hr
  · intro hr
    refine ⟨Or.inr hr, ?_⟩
    rcases show r ∈ shintaniNontrivialRepsSeven from hr with h
    simp only [shintaniNontrivialRepsSeven, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hnot_ker _ (by simp)

/-- `shintaniNontrivialRepsSeven` has cardinality `6` (`48 / 8 = 6` nontrivial orbits). -/
theorem card_shintaniNontrivialRepsSeven : shintaniNontrivialRepsSeven.card = 6 := by
  rw [shintaniNontrivialRepsSeven_eq_image, Finset.card_image_of_injective _ rCoord37_injective]
  decide

private def orbitQuadSum7 (c : Fin 7 × Fin 7) : ℤ :=
  ∑ i ∈ Finset.Icc 1 8,
    let y := stepCoord37^[i] c
    4 * ((y.1 : ℤ) + 1) ^ 2 + 4 * ((y.1 : ℤ) + 1) * (y.2 : ℤ) + 4 * (y.2 : ℤ) ^ 2

private lemma sum_quadFormShintani_rCoord37 (c : Fin 7 × Fin 7) :
    ∑ i ∈ Finset.Icc 1 8,
      quadFormShintani one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
        ((fundPosUnitPos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ ^ i) •
          rCoord37 c) =
      (orbitQuadSum7 c : ℚ) / 49 := by
  have hterm : ∀ i : ℕ,
      quadFormShintani one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
        ((fundPosUnitPos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ ^ i) •
          rCoord37 c) =
      ((4 * (((stepCoord37^[i] c).1 : ℤ) + 1) ^ 2 +
          4 * (((stepCoord37^[i] c).1 : ℤ) + 1) * ((stepCoord37^[i] c).2 : ℤ) +
          4 * ((stepCoord37^[i] c).2 : ℤ) ^ 2 : ℤ) : ℚ) / 49 := fun i ↦ by
    rw [pow_smul_rCoord37, quadFormShintani_def, quadFormF_sqrtThree, shintaniCoord₁_rCoord37,
      shintaniCoord₂_rCoord37]
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, orbitQuadSum7]

/-- Exact values of the 6 nontrivial Shintani orbit sums in Example 2:
`-220/7, 228/7, -188/7, 212/7, -180/7, 204/7`. -/
theorem orbitSums_example2 (K : Type) [Field K] [NumberField K] [Algebra SqrtThreeField K]
    {yK : K} (hyK : yK ^ 2 = -(7 : K)) (hFK : Algebra.adjoin SqrtThreeField {yK} = ⊤) :
    let χ : shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ 7 →
        ℂ :=
      fun r ↦ heckeCharKF SqrtThreeField K one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top
        (by norm_num) hyK hFK (Ideal.span {shintaniMulP (by norm_num) r})
    let Qsum : shintaniSet SqrtThreeField one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
        7 → ℂ :=
      fun r ↦ ∑ i ∈ Finset.Icc 1 8,
        (quadFormShintani one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
          ((fundPosUnitPos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ ^ i) • r) : ℂ)
    χ (rCoord37 (0, 1)) * Qsum (rCoord37 (0, 1)) = -220 / 7 ∧
      χ (rCoord37 (0, 0)) * Qsum (rCoord37 (0, 0)) = 228 / 7 ∧
      χ (rCoord37 (0, 4)) * Qsum (rCoord37 (0, 4)) = -188 / 7 ∧
      χ (rCoord37 (0, 5)) * Qsum (rCoord37 (0, 5)) = 212 / 7 ∧
      χ (rCoord37 (1, 2)) * Qsum (rCoord37 (1, 2)) = -180 / 7 ∧
      χ (rCoord37 (2, 0)) * Qsum (rCoord37 (2, 0)) = 204 / 7 := by
  intro χ Qsum
  have hQ : ∀ c : Fin 7 × Fin 7, Qsum (rCoord37 c) = ((orbitQuadSum7 c : ℚ) / 49 : ℂ) := fun c ↦ by
    dsimp only [Qsum]
    rw [← Rat.cast_sum, sum_quadFormShintani_rCoord37, Rat.cast_div, Rat.cast_intCast]
    norm_num
  have hc1 := (heckeChar_and_notMem_ker_rCoord37 K hyK hFK (0, 1) 27
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 27 (by decide)]; decide)
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 27 (by decide)]; decide)).1
  have hc2 := (heckeChar_and_notMem_ker_rCoord37 K hyK hFK (0, 0) 48
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 48 (by decide)]; decide)
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 48 (by decide)]; decide)).1
  have hc3 := (heckeChar_and_notMem_ker_rCoord37 K hyK hFK (0, 4) 37
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 37 (by decide)]; decide)
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 37 (by decide)]; decide)).1
  have hc4 := (heckeChar_and_notMem_ker_rCoord37 K hyK hFK (0, 5) 2
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 2 (by decide)]; decide)
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 2 (by decide)]; decide)).1
  have hc5 := (heckeChar_and_notMem_ker_rCoord37 K hyK hFK (1, 2) 11
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 11 (by decide)]; decide)
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 11 (by decide)]; decide)).1
  have hc6 := (heckeChar_and_notMem_ker_rCoord37 K hyK hFK (2, 0) 40
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 40 (by decide)]; decide)
    (by rw [← fastPowMod7Aux_eq 6 rhoMod7 40 (by decide)]; decide)).1
  have hs1 : orbitQuadSum7 (0, 1) = 1540 := by decide
  have hs2 : orbitQuadSum7 (0, 0) = 1596 := by decide
  have hs3 : orbitQuadSum7 (0, 4) = 1316 := by decide
  have hs4 : orbitQuadSum7 (0, 5) = 1484 := by decide
  have hs5 : orbitQuadSum7 (1, 2) = 1260 := by decide
  have hs6 : orbitQuadSum7 (2, 0) = 1428 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show χ (rCoord37 (0, 1)) = (-1 : ℂ) ^ 27 from hc1, hQ, hs1]; norm_num
  · rw [show χ (rCoord37 (0, 0)) = (-1 : ℂ) ^ 48 from hc2, hQ, hs2]; norm_num
  · rw [show χ (rCoord37 (0, 4)) = (-1 : ℂ) ^ 37 from hc3, hQ, hs3]; norm_num
  · rw [show χ (rCoord37 (0, 5)) = (-1 : ℂ) ^ 2 from hc4, hQ, hs4]; norm_num
  · rw [show χ (rCoord37 (1, 2)) = (-1 : ℂ) ^ 11 from hc5, hQ, hs5]; norm_num
  · rw [show χ (rCoord37 (2, 0)) = (-1 : ℂ) ^ 40 from hc6, hQ, hs6]; norm_num

/-- **Example 2 (Theorem 1.2 evaluation)**:
`h_K = (1 / 4) * (-220/7 + 228/7 - 188/7 + 212/7 - 180/7 + 204/7) = 2`. -/
theorem classNumber_eq_cyclePeriodSum_example2 (K : Type) [Field K] [NumberField K]
    [Algebra SqrtThreeField K] {yK : K} (hyK : yK ^ 2 = -(7 : K))
    (hFK : Algebra.adjoin SqrtThreeField {yK} = ⊤) :
    (NumberField.classNumber K : ℂ) =
      (1 / 4 : ℂ) * (-220 / 7 + 228 / 7 - 188 / 7 + 212 / 7 - 180 / 7 + 204 / 7) := by
  have h := classNumber_eq_cyclePeriodSum_sqrtThree K (p := 7) (by norm_num) (by decide)
    legendreSym_seven_three hyK hFK isShintaniCycleReps_shintaniRepsSeven
  rw [invPBasePeriod_sqrtThree_seven, Finset.sum_comm] at h
  have hsum_eq : ∑ r ∈ shintaniRepsSeven, ∑ i ∈ Finset.Icc 1 8,
      heckeCharKF SqrtThreeField K one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top
          (by norm_num) hyK hFK (Ideal.span {shintaniMulP (by norm_num) r}) *
        (quadFormShintani one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃
          ((fundPosUnitPos one_lt_three squarefree_three θ₃_sq adjoin_θ₃_eq_top ι₃ ^ i) • r) :
          ℂ) =
      -220 / 7 + 228 / 7 - 188 / 7 + 212 / 7 - 180 / 7 + 204 / 7 := by
    have h0_mem : rCoord37 (6, 0) ∉ shintaniNontrivialRepsSeven := by
      rw [shintaniNontrivialRepsSeven_eq_image, Finset.mem_image]
      rintro ⟨c, hc, hce⟩
      have h' := rCoord37_injective hce
      clear hce
      revert c hc h'
      decide
    have hker0 : heckeCharKF SqrtThreeField K one_lt_three squarefree_three θ₃_sq
        adjoin_θ₃_eq_top (by norm_num) hyK hFK
        (Ideal.span {shintaniMulP (by norm_num) (rCoord37 (6, 0))}) = 0 :=
      heckeCharKF_shintaniMulP_eq_zero_of_mem_ker SqrtThreeField K one_lt_three squarefree_three
        θ₃_sq adjoin_θ₃_eq_top ι₃ (by norm_num) (by decide) legendreSym_seven_three hyK hFK
        ((mem_ker_shintaniProj_sqrtThree_iff 7 _).mpr rCoord37_six_zero_eq_zero)
    simp_rw [← Finset.mul_sum]
    rw [shintaniRepsSeven, Finset.sum_insert h0_mem, hker0, zero_mul, zero_add,
      shintaniNontrivialRepsSeven_eq_image,
      Finset.sum_image (fun x _ y _ h' ↦ rCoord37_injective h'),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := orbitSums_example2 K hyK hFK
    rw [o1, o2, o3, o4, o5, o6]
    ring
  rw [h, hsum_eq]

/-- **Example 2 (`BiquadThreeSeven`)**: `NumberField.classNumber ℚ(√3, √(-7)) = 2` via
Theorem 1.2. -/
theorem classNumber_biquadThreeSeven_example2 : NumberField.classNumber BiquadThreeSeven = 2 := by
  have h := classNumber_eq_cyclePeriodSum_example2 BiquadThreeSeven yBiquad_sq adjoin_yBiquad_eq_top
  have hc : (NumberField.classNumber BiquadThreeSeven : ℂ) = 2 := by rw [h]; norm_num
  exact_mod_cast hc

end ExampleTwo

end Papers.arxiv_2309_04066
