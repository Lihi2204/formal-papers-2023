module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Residue Analysis for the Deformed Heat-Conduction Approximation

This module formalizes the normalized ODE residue function `R(y, q, C, ε)` governing sub- and
super-solutions of the one-dimensional radiative heat-conduction boundary value problem, together
with its algebraic and differential identities at `(1, 1, 1, 1)`, the exact polynomial reduction
and sign bounds along the deformed parameter curves `ε̃_-(s)` and `ε̃_+(s)`, global minorant residue
nonnegativity at `ε = 3/4`, and partial minorant/majorant residue bounds on the boundary-layer
regime `t ∈ (0, 2/3)`.

## Main declarations

* `Papers.arxiv_2311_04065.residueFunc`: normalized residue `R(y, q, C, ε)`.
* `Papers.arxiv_2311_04065.residueFunc_one_one`,
  `Papers.arxiv_2311_04065.residueFunc_one_one_one_eq_zero_iff`,
  `Papers.arxiv_2311_04065.hasDerivAt_residueFunc_C_at_one`,
  `Papers.arxiv_2311_04065.hasDerivAt_residueFunc_eps_at_one`,
  `Papers.arxiv_2311_04065.residueFunc_anti_q`,
  `Papers.arxiv_2311_04065.residueFunc_sq`: algebraic, root, derivative, monotonicity, and
  square-substitution identities for `residueFunc`.
* `Papers.arxiv_2311_04065.epsTildeMinus`, `Papers.arxiv_2311_04065.epsTildePlus`,
  `Papers.arxiv_2311_04065.resMinusPoly`, `Papers.arxiv_2311_04065.resPlusPoly`: auxiliary
  deformation polynomials and exact polynomial representations in `u = √s`.
* `Papers.arxiv_2311_04065.lemma_es_lower`, `Papers.arxiv_2311_04065.lemma_es_upper`,
  `Papers.arxiv_2311_04065.exists_root_residueFunc_mem_Ioo`: uniform lower/upper residue bounds
  and intermediate-root existence on `(epsTildeMinus s, epsTildePlus s)`.
* `Papers.arxiv_2311_04065.residueFunc_global_min_nonneg`: nonnegativity `0 ≤ R(y, q, C, 3/4)`
  for all `y ≥ 1`, `0 ≤ q ≤ 11/10`, and `0 ≤ C ≤ 4/3`.
* `Papers.arxiv_2311_04065.existsUnique_epsPartialPlus`,
  `Papers.arxiv_2311_04065.epsPartialPlus`,
  `Papers.arxiv_2311_04065.residueFunc_partial_min_nonneg`: partial majorant root `ε_+` and
  partial minorant residue nonnegativity on `[√(t⁻¹), t⁻¹]` for `t ∈ (0, 2/3)`.

## Source correspondence

* `sssct:sign-res`: `residueFunc`, `residueFunc_one_one_one_one`, `residueFunc_one_one`,
  `residueFunc_one_one_one_eq_zero_iff`, `hasDerivAt_residueFunc_C_at_one`,
  `hasDerivAt_residueFunc_eps_at_one`.
* `lm:es`: `epsTildeMinus`, `epsTildePlus`, `resMinusPoly`, `resPlusPoly`,
  `residueFunc_inv_epsTildeMinus_eq`, `residueFunc_inv_epsTildePlus_eq`,
  `continuousOn_resMinusPoly_sqrt`, `continuousOn_resPlusPoly_sqrt`,
  `tendsto_residueFunc_epsTildeMinus_zero`, `tendsto_residueFunc_epsTildePlus_zero`,
  `two_le_resMinusPoly`, `resPlusPoly_le_neg_two_thirds`, `lemma_es_lower`, `lemma_es_upper`,
  `exists_root_residueFunc_mem_Ioo`.
* `sssct:global-min` (`prop:global-min`): `residueFunc_global_min_nonneg`.
* `sssct:part-min` (`prop:partial-`): `epsTildeMinus_bounds`, `epsTildePlus_bounds`,
  `residueFunc_partial_min_nonneg`.
* `sssct:part-max`: `residueFunc_partialPlus_lower_pos`, `residueFunc_partialPlus_upper_neg`,
  `strictAntiOn_residueFunc_partialPlus`, `existsUnique_epsPartialPlus`, `epsPartialPlus`,
  `epsPartialPlus_mem_Ioo`, `residueFunc_epsPartialPlus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_04065

open Set Filter Topology

/-! ### Normalized residue function and basic properties -/

/-- Normalized residue function
`R(y, q, C, ε) = (1 - q²(1+ε)²/4)·5y⁴ + 7(1-ε)Cy^{5/2} - 2(4ε-1-ε²)C²y
- ε(1-ε)C³y^{-1/2} - ε²C⁴y^{-2} + 5q²(1+ε)²/4` associated with the deformed boundary value
problem. -/
@[expose] noncomputable def residueFunc (y q C ε : ℝ) : ℝ :=
  (1 - q ^ 2 * (1 + ε) ^ 2 / 4) * 5 * y ^ 4
    + 7 * (1 - ε) * C * y ^ ((5 : ℝ) / 2)
    - 2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * y
    - ε * (1 - ε) * C ^ 3 * y ^ (-(1 : ℝ) / 2)
    - ε ^ 2 * C ^ 4 * y ^ (-2 : ℝ)
    + 5 * q ^ 2 * (1 + ε) ^ 2 / 4

/-- Unfolding identity for `residueFunc`. -/
theorem residueFunc_def (y q C ε : ℝ) :
    residueFunc y q C ε =
      (1 - q ^ 2 * (1 + ε) ^ 2 / 4) * 5 * y ^ 4
        + 7 * (1 - ε) * C * y ^ ((5 : ℝ) / 2)
        - 2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * y
        - ε * (1 - ε) * C ^ 3 * y ^ (-(1 : ℝ) / 2)
        - ε ^ 2 * C ^ 4 * y ^ (-2 : ℝ)
        + 5 * q ^ 2 * (1 + ε) ^ 2 / 4 := rfl

/-- At the undeformed base point `(1, 1, 1, 1)`, the normalized residue vanishes. -/
@[simp]
theorem residueFunc_one_one_one_one : residueFunc 1 1 1 1 = 0 := by
  unfold residueFunc; simp; norm_num

/-- At `y = 1` and `q = 1`, `residueFunc 1 1 C ε` simplifies to a quadratic polynomial in `ε` with
polynomial coefficients in `C`. -/
theorem residueFunc_one_one (C ε : ℝ) :
    residueFunc 1 1 C ε =
      C ^ 2 * (2 + C - C ^ 2) * ε ^ 2 - C * (7 + 8 * C + C ^ 2) * ε + 5 + 7 * C + 2 * C ^ 2 := by
  unfold residueFunc; simp only [Real.one_rpow, one_pow]; ring

/-- The quadratic equation `residueFunc 1 1 1 ε = 0` has exact roots `ε = 1` and `ε = 7`. -/
theorem residueFunc_one_one_one_eq_zero_iff {ε : ℝ} :
    residueFunc 1 1 1 ε = 0 ↔ ε = 1 ∨ ε = 7 := by
  have hfac : residueFunc 1 1 1 ε = 2 * (ε - 1) * (ε - 7) := by rw [residueFunc_one_one]; ring
  rw [hfac]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h7
    · rcases mul_eq_zero.mp h1 with h2 | h1'
      · norm_num at h2
      · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (sub_eq_zero.mp h7)
  · rintro (rfl | rfl) <;> norm_num

/-- Partial derivative of `C ↦ residueFunc 1 1 C 1` at `C = 1` equals `-12`. -/
theorem hasDerivAt_residueFunc_C_at_one :
    HasDerivAt (fun C ↦ residueFunc 1 1 C 1) (-12) 1 := by
  have hd := (((hasDerivAt_const (1 : ℝ) (5 : ℝ)).sub
    ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 4)).sub (hasDerivAt_pow 4 (1 : ℝ)))
  convert hd.congr_of_eventuallyEq (Eventually.of_forall fun C ↦ ?_) using 1
  · norm_num
  · dsimp only [Pi.sub_apply]; rw [residueFunc_one_one]; ring

/-- Partial derivative of `ε ↦ residueFunc 1 1 1 ε` at `ε = 1` equals `-12`. -/
theorem hasDerivAt_residueFunc_eps_at_one :
    HasDerivAt (fun ε ↦ residueFunc 1 1 1 ε) (-12) 1 := by
  have hd := ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul 2).sub
    ((hasDerivAt_id (1 : ℝ)).const_mul 16)).add (hasDerivAt_const (1 : ℝ) (14 : ℝ)))
  convert hd.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_) using 1
  · norm_num
  · dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]; rw [residueFunc_one_one]; ring

/-- For `y ≥ 1`, `residueFunc y q C ε` is antitone with respect to nonnegative `q`. -/
theorem residueFunc_anti_q {y q₁ q₂ : ℝ} (hy : 1 ≤ y) (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) (C ε : ℝ) :
    residueFunc y q₂ C ε ≤ residueFunc y q₁ C ε := by
  have hy4 : 0 ≤ y ^ 4 - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hq_diff : 0 ≤ q₂ - q₁ := sub_nonneg.mpr hq
  have hq_sum : 0 ≤ q₂ + q₁ := by linarith
  have hdiff : residueFunc y q₁ C ε - residueFunc y q₂ C ε =
      (5 / 4) * (1 + ε) ^ 2 * (y ^ 4 - 1) * (q₂ - q₁) * (q₂ + q₁) := by unfold residueFunc; ring
  linarith [show 0 ≤ 5 / 4 * (1 + ε) ^ 2 * (y ^ 4 - 1) * (q₂ - q₁) * (q₂ + q₁) by positivity]

/-- Substituting `y = u²` (`u > 0`) eliminates all fractional exponents in `residueFunc`. -/
theorem residueFunc_sq {u : ℝ} (hu : 0 < u) (q C ε : ℝ) :
    residueFunc (u ^ 2) q C ε =
      (1 - q ^ 2 * (1 + ε) ^ 2 / 4) * 5 * u ^ 8 + 7 * (1 - ε) * C * u ^ 5
        - 2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * u ^ 2
        - ε * (1 - ε) * C ^ 3 / u
        - ε ^ 2 * C ^ 4 / u ^ 4
        + 5 * q ^ 2 * (1 + ε) ^ 2 / 4 := by
  have hp5 : (u ^ 2) ^ ((5 : ℝ) / 2) = u ^ 5 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hu.le]; norm_num
  have hpm1 : (u ^ 2) ^ (-(1 : ℝ) / 2) = u⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hu.le,
      show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hpm4 : (u ^ 2) ^ (-2 : ℝ) = (u ^ 4)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hu.le,
      show (2 : ℝ) * (-2 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg hu.le]; norm_num
  unfold residueFunc; rw [hp5, hpm1, hpm4]; ring

/-! ### Auxiliary parameter curves `ε̃_-(s)` and `ε̃_+(s)` and exact polynomial bounds -/

/-- Lower deformation polynomial `ε̃_-(s) = 1 - (4/5)s³ + (3/5)s⁴`. -/
@[expose] noncomputable def epsTildeMinus (s : ℝ) : ℝ :=
  1 - (4 / 5) * s ^ 3 + 3 / 5 * s ^ 4

/-- Upper deformation polynomial `ε̃_+(s) = 1 - (4/5)s³ + ((8 - 3s)/5)s⁴`. -/
@[expose] noncomputable def epsTildePlus (s : ℝ) : ℝ :=
  1 - (4 / 5) * s ^ 3 + (8 - 3 * s) / 5 * s ^ 4

/-- Exact degree-20 polynomial `P_-(u)` satisfying `R(s⁻¹, 1, 1, ε̃_-(s)) = P_-(√s)` for `s > 0`. -/
@[expose] noncomputable def resMinusPoly (u : ℝ) : ℝ :=
  2 + 28 / 5 * u - (21 / 5) * u ^ 3 + 7 / 5 * u ^ 4 - (26 / 5) * u ^ 6
    - (4 / 5) * u ^ 7 + 51 / 20 * u ^ 8 + 3 / 5 * u ^ 9 + 72 / 25 * u ^ 10
    - (58 / 25) * u ^ 12 + 16 / 25 * u ^ 13 - (12 / 25) * u ^ 14 - (24 / 25) * u ^ 15
    - (19 / 100) * u ^ 16 + 9 / 25 * u ^ 17 + 24 / 25 * u ^ 18 - (9 / 25) * u ^ 20

/-- Exact degree-24 polynomial `P_+(u)` satisfying `R(s⁻¹, 1, 1, ε̃_+(s)) = P_+(√s)` for `s > 0`. -/
@[expose] noncomputable def resPlusPoly (u : ℝ) : ℝ :=
  -3 + 28 / 5 * u + 3 * u ^ 2 - (56 / 5) * u ^ 3 + 7 / 5 * u ^ 4 + 21 / 5 * u ^ 5
    - (36 / 5) * u ^ 6 - (4 / 5) * u ^ 7 + 6 * u ^ 8 + 8 / 5 * u ^ 9 + 57 / 25 * u ^ 10
    - (3 / 5) * u ^ 11 - (797 / 100) * u ^ 12 + 16 / 25 * u ^ 13 + 126 / 25 * u ^ 14
    - (64 / 25) * u ^ 15 - (2 / 25) * u ^ 16 + 88 / 25 * u ^ 17 + 22 / 25 * u ^ 18
    - (48 / 25) * u ^ 19 - (307 / 100) * u ^ 20 + 9 / 25 * u ^ 21 + 48 / 25 * u ^ 22
    - (9 / 25) * u ^ 24

/-- For `s ∈ (0, 1]`, `R(s⁻¹, 1, 1, ε̃_-(s))` equals `resMinusPoly (√s)` with all singular powers
of `s` cancelling identically. -/
theorem residueFunc_inv_epsTildeMinus_eq {s : ℝ} (hs : s ∈ Ioc 0 1) :
    residueFunc s⁻¹ 1 1 (epsTildeMinus s) = resMinusPoly (Real.sqrt s) := by
  set u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.mpr hs.1
  have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs.1.le).symm
  have hsinv : s⁻¹ = (u⁻¹) ^ 2 := by rw [hs_eq, inv_pow]
  rw [hsinv, residueFunc_sq (inv_pos.mpr hu), hs_eq]
  unfold epsTildeMinus resMinusPoly
  have hne : u ≠ 0 := hu.ne'
  field_simp; ring

/-- For `s ∈ (0, 1]`, `R(s⁻¹, 1, 1, ε̃_+(s))` equals `resPlusPoly (√s)` with all singular powers
of `s` cancelling identically. -/
theorem residueFunc_inv_epsTildePlus_eq {s : ℝ} (hs : s ∈ Ioc 0 1) :
    residueFunc s⁻¹ 1 1 (epsTildePlus s) = resPlusPoly (Real.sqrt s) := by
  set u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.mpr hs.1
  have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs.1.le).symm
  have hsinv : s⁻¹ = (u⁻¹) ^ 2 := by rw [hs_eq, inv_pow]
  rw [hsinv, residueFunc_sq (inv_pos.mpr hu), hs_eq]
  unfold epsTildePlus resPlusPoly
  have hne : u ≠ 0 := hu.ne'
  field_simp; ring

private lemma continuous_resMinusPoly : Continuous resMinusPoly := by unfold resMinusPoly; fun_prop

private lemma continuous_resPlusPoly : Continuous resPlusPoly := by unfold resPlusPoly; fun_prop

/-- The continuous extension `s ↦ resMinusPoly (√s)` of `R(s⁻¹, 1, 1, ε̃_-(s))` is continuous on
`[0, 1]`. -/
theorem continuousOn_resMinusPoly_sqrt :
    ContinuousOn (fun s ↦ resMinusPoly (Real.sqrt s)) (Icc 0 1) :=
  (continuous_resMinusPoly.comp Real.continuous_sqrt).continuousOn

/-- The continuous extension `s ↦ resPlusPoly (√s)` of `R(s⁻¹, 1, 1, ε̃_+(s))` is continuous on
`[0, 1]`. -/
theorem continuousOn_resPlusPoly_sqrt :
    ContinuousOn (fun s ↦ resPlusPoly (Real.sqrt s)) (Icc 0 1) :=
  (continuous_resPlusPoly.comp Real.continuous_sqrt).continuousOn

/-- Right-hand limit of `R(s⁻¹, 1, 1, ε̃_-(s))` as `s → 0⁺` equals `2`. -/
theorem tendsto_residueFunc_epsTildeMinus_zero :
    Tendsto (fun s ↦ residueFunc s⁻¹ 1 1 (epsTildeMinus s)) (𝓝[>] 0) (𝓝 2) := by
  have hcont : Continuous (fun s ↦ resMinusPoly (Real.sqrt s)) :=
    continuous_resMinusPoly.comp Real.continuous_sqrt
  have h0 : resMinusPoly (Real.sqrt 0) = 2 := by unfold resMinusPoly; simp
  have htend : Tendsto (fun s ↦ resMinusPoly (Real.sqrt s)) (𝓝[>] 0) (𝓝 2) := by
    rw [← h0]; exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact (residueFunc_inv_epsTildeMinus_eq ⟨hs.1, hs.2.le⟩).symm

/-- Right-hand limit of `R(s⁻¹, 1, 1, ε̃_+(s))` as `s → 0⁺` equals `-3`. -/
theorem tendsto_residueFunc_epsTildePlus_zero :
    Tendsto (fun s ↦ residueFunc s⁻¹ 1 1 (epsTildePlus s)) (𝓝[>] 0) (𝓝 (-3)) := by
  have hcont : Continuous (fun s ↦ resPlusPoly (Real.sqrt s)) :=
    continuous_resPlusPoly.comp Real.continuous_sqrt
  have h0 : resPlusPoly (Real.sqrt 0) = -3 := by unfold resPlusPoly; simp
  have htend : Tendsto (fun s ↦ resPlusPoly (Real.sqrt s)) (𝓝[>] 0) (𝓝 (-3)) := by
    rw [← h0]; exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact (residueFunc_inv_epsTildePlus_eq ⟨hs.1, hs.2.le⟩).symm

/-- On `[0, 1]`, `resMinusPoly u` is bounded below by `2`. -/
theorem two_le_resMinusPoly {u : ℝ} (hu : u ∈ Icc 0 1) : 2 ≤ resMinusPoly u := by
  let v := 1 - u
  have hu0 : 0 ≤ u := hu.1
  have hv0 : 0 ≤ v := sub_nonneg.mpr hu.2
  have hnonneg : 0 ≤ resMinusPoly u - 2 := calc
    (0 : ℝ) ≤ 28 / 5 * u * v ^ 19 + 532 / 5 * u ^ 2 * v ^ 18 + 4767 / 5 * u ^ 3 * v ^ 17
        + 26782 / 5 * u ^ 4 * v ^ 16 + 105784 / 5 * u ^ 5 * v ^ 15 + 312118 / 5 * u ^ 6 * v ^ 14
        + 713268 / 5 * u ^ 7 * v ^ 13 + 5165003 / 20 * u ^ 8 * v ^ 12 + 1877356 / 5 * u ^ 9 * v ^ 11
        + 22079509 / 50 * u ^ 10 * v ^ 10 + 2104356 / 5 * u ^ 11 * v ^ 9
        + 32401853 / 100 * u ^ 12 * v ^ 8 + 4995832 / 25 * u ^ 13 * v ^ 7
        + 2434001 / 25 * u ^ 14 * v ^ 6 + 917616 / 25 * u ^ 15 * v ^ 5
        + 519663 / 50 * u ^ 16 * v ^ 4 + 52782 / 25 * u ^ 17 * v ^ 3 + 7057 / 25 * u ^ 18 * v ^ 2
        + 517 / 25 * u ^ 19 * v + 12 / 25 * u ^ 20 := by positivity
    _ = resMinusPoly u - 2 := by unfold resMinusPoly; ring
  linarith

/-- On `[0, 1]`, `resPlusPoly u` is bounded above by `-2/3`. -/
theorem resPlusPoly_le_neg_two_thirds {u : ℝ} (hu : u ∈ Icc 0 1) :
    resPlusPoly u ≤ -(2 / 3) := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ 24 * (-(2 / 3) - resPlusPoly u) := by
    rcases le_total u (1 / 2) with hle | hge
    · let v := 1 / 2 - u
      have hu0 : 0 ≤ u := hu.1
      have hv0 : 0 ≤ v := sub_nonneg.mpr hle
      calc (0 : ℝ) ≤ 7 / 3 * v ^ 24 + 266 / 5 * u * v ^ 23 + 11577 / 20 * u ^ 2 * v ^ 22
          + 23995 / 6 * u ^ 3 * v ^ 21 + 1575301 / 80 * u ^ 4 * v ^ 20
          + 11763059 / 160 * u ^ 5 * v ^ 19 + 103774501 / 480 * u ^ 6 * v ^ 18
          + 41074619 / 80 * u ^ 7 * v ^ 17 + 641058833 / 640 * u ^ 8 * v ^ 16
          + 1559281933 / 960 * u ^ 9 * v ^ 15 + 56487026263 / 25600 * u ^ 10 * v ^ 14
          + 129197742899 / 51200 * u ^ 11 * v ^ 13 + 598387134467 / 245760 * u ^ 12 * v ^ 12
          + 202975181571 / 102400 * u ^ 13 * v ^ 11 + 139084961063 / 102400 * u ^ 14 * v ^ 10
          + 119755875643 / 153600 * u ^ 15 * v ^ 9 + 60962140623 / 163840 * u ^ 16 * v ^ 8
          + 11962927757 / 81920 * u ^ 17 * v ^ 7 + 456337000439 / 9830400 * u ^ 18 * v ^ 6
          + 766921729 / 65536 * u ^ 19 * v ^ 5 + 238147659027 / 104857600 * u ^ 20 * v ^ 4
          + 51133148887 / 157286400 * u ^ 21 * v ^ 3 + 33696963 / 1048576 * u ^ 22 * v ^ 2
          + 20533311 / 10485760 * u ^ 23 * v + 2841343 / 50331648 * u ^ 24 := by positivity
        _ = (1 / 2 : ℝ) ^ 24 * (-(2 / 3) - resPlusPoly u) := by unfold resPlusPoly; ring
    · let a := u - 1 / 2
      let v := 1 - u
      have ha0 : 0 ≤ a := sub_nonneg.mpr hge
      have hv0 : 0 ≤ v := sub_nonneg.mpr hu.2
      calc (0 : ℝ) ≤ 2841343 / 50331648 * v ^ 24 + 7880119 / 10485760 * a * v ^ 23
          + 22973107 / 5242880 * a ^ 2 * v ^ 22 + 3343101733 / 157286400 * a ^ 3 * v ^ 21
          + 17263059511 / 104857600 * a ^ 4 * v ^ 20 + 3464028349 / 2621440 * a ^ 5 * v ^ 19
          + 304034271551 / 39321600 * a ^ 6 * v ^ 18 + 53657745389 / 1638400 * a ^ 7 * v ^ 17
          + 687225094463 / 6553600 * a ^ 8 * v ^ 16 + 161575509877 / 614400 * a ^ 9 * v ^ 15
          + 108437923641 / 204800 * a ^ 10 * v ^ 14 + 44554806451 / 51200 * a ^ 11 * v ^ 13
          + 290045712221 / 245760 * a ^ 12 * v ^ 12 + 34032693019 / 25600 * a ^ 13 * v ^ 11
          + 63864776991 / 51200 * a ^ 14 * v ^ 10 + 18712648091 / 19200 * a ^ 15 * v ^ 9
          + 3235545537 / 5120 * a ^ 16 * v ^ 8 + 135070007 / 400 * a ^ 17 * v ^ 7
          + 705798937 / 4800 * a ^ 18 * v ^ 6 + 20524317 / 400 * a ^ 19 * v ^ 5
          + 11196199 / 800 * a ^ 20 * v ^ 4 + 1723441 / 600 * a ^ 21 * v ^ 3
          + 20847 / 50 * a ^ 22 * v ^ 2 + 1907 / 50 * a ^ 23 * v + 124 / 75 * a ^ 24
          := by positivity
        _ = (1 / 2 : ℝ) ^ 24 * (-(2 / 3) - resPlusPoly u) := by unfold resPlusPoly; ring
  linarith [(mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 2) ^ 24)).mp hnonneg]

/-- For every `s ∈ (0, 1]`, `R(s⁻¹, 1, 1, ε̃_-(s)) ≥ 2`. -/
theorem lemma_es_lower {s : ℝ} (hs : s ∈ Ioc 0 1) :
    2 ≤ residueFunc s⁻¹ 1 1 (epsTildeMinus s) := by
  rw [residueFunc_inv_epsTildeMinus_eq hs]
  exact two_le_resMinusPoly ⟨Real.sqrt_nonneg s, Real.sqrt_le_one.mpr hs.2⟩

/-- For every `s ∈ (0, 1]`, `R(s⁻¹, 1, 1, ε̃_+(s)) ≤ -2/3`. -/
theorem lemma_es_upper {s : ℝ} (hs : s ∈ Ioc 0 1) :
    residueFunc s⁻¹ 1 1 (epsTildePlus s) ≤ -(2 / 3) := by
  rw [residueFunc_inv_epsTildePlus_eq hs]
  exact resPlusPoly_le_neg_two_thirds ⟨Real.sqrt_nonneg s, Real.sqrt_le_one.mpr hs.2⟩

/-- For every `s ∈ (0, 1]` and target residue `r ∈ [-1/2, 1/2]`, there exists a deformation
parameter `ε ∈ (ε̃_-(s), ε̃_+(s))` solving `R(s⁻¹, 1, 1, ε) = r`. -/
theorem exists_root_residueFunc_mem_Ioo {s r : ℝ} (hs : s ∈ Ioc 0 1)
    (hr : r ∈ Icc (-(1 / 2)) (1 / 2)) :
    ∃ ε ∈ Ioo (epsTildeMinus s) (epsTildePlus s), residueFunc s⁻¹ 1 1 ε = r := by
  have hs0 : 0 < s := hs.1
  have hs5 : 0 < 5 - 3 * s := by linarith [hs.2]
  have hlt : epsTildeMinus s < epsTildePlus s := by
    have hdiff : epsTildePlus s - epsTildeMinus s = (5 - 3 * s) / 5 * s ^ 4 := by
      unfold epsTildeMinus epsTildePlus; ring
    linarith [show 0 < (5 - 3 * s) / 5 * s ^ 4 by positivity]
  have hcont : Continuous (residueFunc s⁻¹ 1 1) := by unfold residueFunc; fun_prop
  have hlow := lemma_es_lower hs
  have hupp := lemma_es_upper hs
  have hr_mem : r ∈ Icc (residueFunc s⁻¹ 1 1 (epsTildePlus s))
      (residueFunc s⁻¹ 1 1 (epsTildeMinus s)) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨ε, hε_mem, hε_eq⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn hr_mem
  refine ⟨ε, ⟨lt_of_le_of_ne hε_mem.1 ?_, lt_of_le_of_ne hε_mem.2 ?_⟩, hε_eq⟩
  · rintro rfl; linarith [hr.2]
  · rintro rfl; linarith [hr.1]

/-! ### Concavity in `C` and global minorant residue nonnegativity -/

private lemma residueFunc_ge_convex_comb_C {y C ε : ℝ} (q : ℝ) (hy : 0 < y)
    (hε : ε ∈ Icc (3 / 4) 1) (hC₀ : 0 ≤ C) (hC : C ≤ ε⁻¹) :
    (1 - ε * C) * residueFunc y q 0 ε + (ε * C) * residueFunc y q ε⁻¹ ε ≤
      residueFunc y q C ε := by
  have hε_pos : 0 < ε := by linarith [hε.1]
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  set z := ε * C
  have hz0 : 0 ≤ z := mul_nonneg hε_pos.le hC₀
  have hz1 : 0 ≤ 1 - z := by
    have hle : ε * C ≤ ε * ε⁻¹ := mul_le_mul_of_nonneg_left hC hε_pos.le
    rw [mul_inv_cancel₀ hε_ne] at hle
    exact sub_nonneg.mpr hle
  have h1mε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hquad : 0 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε.1, hε.2]
  have hym1 : 0 ≤ y ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hy.le _
  have hym2 : 0 ≤ y ^ (-2 : ℝ) := Real.rpow_nonneg hy.le _
  have hC_eq : C = z * ε⁻¹ := by dsimp [z]; field_simp
  have hid : residueFunc y q C ε - ((1 - z) * residueFunc y q 0 ε + z * residueFunc y q ε⁻¹ ε) =
      2 * (4 * ε - 1 - ε ^ 2) * (ε⁻¹) ^ 2 * y * z * (1 - z)
        + ε * (1 - ε) * (ε⁻¹) ^ 3 * y ^ (-(1 : ℝ) / 2) * z * (1 - z) * (1 + z)
        + ε ^ 2 * (ε⁻¹) ^ 4 * y ^ (-2 : ℝ) * z * (1 - z) * (1 + z + z ^ 2) := by
    rw [hC_eq]; unfold residueFunc; ring
  linarith [show 0 ≤
      2 * (4 * ε - 1 - ε ^ 2) * (ε⁻¹) ^ 2 * y * z * (1 - z)
        + ε * (1 - ε) * (ε⁻¹) ^ 3 * y ^ (-(1 : ℝ) / 2) * z * (1 - z) * (1 + z)
        + ε ^ 2 * (ε⁻¹) ^ 4 * y ^ (-2 : ℝ) * z * (1 - z) * (1 + z + z ^ 2) by positivity]

/-- Global minorant residue positivity: `0 ≤ R(y, q, C, 3/4)` for all `y ≥ 1`, `0 ≤ q ≤ 11/10`,
and `0 ≤ C ≤ 4/3`. -/
theorem residueFunc_global_min_nonneg {y q C : ℝ} (hy : 1 ≤ y) (hq₀ : 0 ≤ q) (hq : q ≤ 11 / 10)
    (hC₀ : 0 ≤ C) (hC : C ≤ 4 / 3) :
    0 ≤ residueFunc y q C (3 / 4) := by
  refine le_trans ?_ (residueFunc_anti_q hy hq₀ hq C (3 / 4))
  have hy_pos : 0 < y := by linarith
  have hC_inv : C ≤ ((3 / 4 : ℝ))⁻¹ := by norm_num; exact hC
  have hconv := residueFunc_ge_convex_comb_C (11 / 10) hy_pos ⟨le_rfl, by norm_num⟩ hC₀ hC_inv
  set z := (3 / 4 : ℝ) * C
  have hz0 : 0 ≤ z := by positivity
  have hz1 : 0 ≤ 1 - z := by dsimp [z]; linarith
  have hr0 : 0 ≤ residueFunc y (11 / 10) 0 (3 / 4) := by
    have h0eq : residueFunc y (11 / 10) 0 (3 / 4) = (471 / 1280) * y ^ 4 + 5929 / 1280 := by
      unfold residueFunc; ring
    rw [h0eq]; positivity
  have hr1 : 0 ≤ residueFunc y (11 / 10) ((3 / 4 : ℝ)⁻¹) (3 / 4) := by
    set u := Real.sqrt y
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hy_pos
    have hy_eq : y = u ^ 2 := (Real.sq_sqrt hy_pos.le).symm
    let v := u - 1
    have hv0 : 0 ≤ v := sub_nonneg.mpr (Real.one_le_sqrt.mpr hy)
    have hprod : 0 ≤ u ^ 4 * residueFunc y (11 / 10) ((3 / 4 : ℝ)⁻¹) (3 / 4) := calc
      (0 : ℝ) ≤ 1911 / 160 * v + 3717 / 64 * v ^ 2 + 92551 / 480 * v ^ 3 + 775891 / 1920 * v ^ 4
          + 266287 / 480 * v ^ 5 + 1528969 / 2880 * v ^ 6 + 60069 / 160 * v ^ 7
          + 52005 / 256 * v ^ 8 + 15991 / 192 * v ^ 9 + 15543 / 640 * v ^ 10 + 1413 / 320 * v ^ 11
          + 471 / 1280 * v ^ 12 := by positivity
      _ = u ^ 4 * residueFunc y (11 / 10) ((3 / 4 : ℝ)⁻¹) (3 / 4) := by
        rw [hy_eq, residueFunc_sq hu_pos]; have hne : u ≠ 0 := hu_pos.ne'; field_simp; ring
    exact (mul_nonneg_iff_of_pos_left (pow_pos hu_pos 4)).mp hprod
  exact le_trans (by positivity) hconv

/-! ### Partial envelope parameter bounds and majorant root `ε_+` -/

/-- On the boundary-layer parameter range `t ∈ (0, 2/3)`, `ε̃_-(t)` satisfies
`4/5 < ε̃_-(t) < 1`. -/
theorem epsTildeMinus_bounds {t : ℝ} (ht : t ∈ Ioo 0 (2 / 3)) :
    4 / 5 < epsTildeMinus t ∧ epsTildeMinus t < 1 := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 4 - 3 * t := by linarith [ht.2]
  have ht2 : 0 < 1 - t := by linarith [ht.2]
  have ht3 : 0 < 1 + t + t ^ 2 - 3 * t ^ 3 := by
    nlinarith only [ht0, pow_lt_pow_left₀ ht.2 ht0.le (by norm_num : 3 ≠ 0)]
  refine ⟨?_, ?_⟩
  · have hfac : epsTildeMinus t - 4 / 5 = (1 - t) * (1 + t + t ^ 2 - 3 * t ^ 3) / 5 := by
      unfold epsTildeMinus; ring
    linarith [show 0 < (1 - t) * (1 + t + t ^ 2 - 3 * t ^ 3) / 5 by positivity]
  · have hfac : 1 - epsTildeMinus t = t ^ 3 * (4 - 3 * t) / 5 := by unfold epsTildeMinus; ring
    linarith [show 0 < t ^ 3 * (4 - 3 * t) / 5 by positivity]

/-- On `t ∈ (0, 2/3)`, `ε̃_+(t)` strictly dominates `ε̃_-(t)` and satisfies `ε̃_+(t) < 1`. -/
theorem epsTildePlus_bounds {t : ℝ} (ht : t ∈ Ioo 0 (2 / 3)) :
    epsTildeMinus t < epsTildePlus t ∧ epsTildePlus t < 1 := by
  have ht0 : 0 < t := ht.1
  have h1 : 0 < 5 - 3 * t := by linarith [ht.2]
  have h2 : 0 < 2 - t := by linarith [ht.2]
  have h3 : 0 < 2 - 3 * t := by linarith [ht.2]
  refine ⟨?_, ?_⟩
  · have hdiff : epsTildePlus t - epsTildeMinus t = (5 - 3 * t) / 5 * t ^ 4 := by
      unfold epsTildeMinus epsTildePlus; ring
    linarith [show 0 < (5 - 3 * t) / 5 * t ^ 4 by positivity]
  · have hfac : 1 - epsTildePlus t = t ^ 3 * (2 - t) * (2 - 3 * t) / 5 := by
      unfold epsTildePlus; ring
    linarith [show 0 < t ^ 3 * (2 - t) * (2 - 3 * t) / 5 by positivity]

private lemma residueFunc_partialPlus_anti_C {t C₁ C₂ ε : ℝ} (ht : t ∈ Ioo 0 (2 / 3))
    (hC₁ : 24 / 25 ≤ C₁) (hC : C₁ ≤ C₂)
    (hε : ε ∈ Icc (1 + (2 / 5) * t ^ 3) (1 + (13 / 20) * t ^ 3)) :
    residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C₂ ε ≤
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C₁ ε := by
  have ht0 : 0 < t := ht.1
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht0
  have hdC : 0 ≤ C₂ - C₁ := sub_nonneg.mpr hC
  have hε1 : 0 ≤ ε - 1 := by linarith [hε.1, show (0 : ℝ) ≤ (2 / 5) * t ^ 3 by positivity]
  have hε_gt1 : 1 ≤ ε := by linarith
  have hε_lt2 : ε ≤ 2 := by linarith [hε.2, pow_lt_pow_left₀ ht.2 ht0.le (by norm_num : 3 ≠ 0)]
  have hquad : 0 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε_gt1, hε_lt2]
  have hp52 : 0 ≤ (t⁻¹) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg ht_inv_pos.le _
  have ht_rpow_eq : (t⁻¹) ^ (-2 : ℝ) = t ^ 2 := by
    rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]; norm_num
  set w := (t⁻¹) ^ (-(1 : ℝ) / 2)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos ht_inv_pos _
  have hw_sq : w ^ 2 = t := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_inv_pos.le,
      show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  have hw_lt1 : w < 1 := by nlinarith only [ht.2, hw_pos, hw_sq]
  have he1 : (ε - 1) * w ≤ (13 / 20) * t ^ 2 := by
    have h_t3 : t ^ 3 = w ^ 6 := by rw [← hw_sq]; ring
    have h_t2 : t ^ 2 = w ^ 4 := by rw [← hw_sq]; ring
    have hw7_le : w ^ 7 ≤ w ^ 4 := pow_le_pow_of_le_one hw_pos.le hw_lt1.le (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hε.2 hw_pos.le
    rw [h_t3] at hm; rw [h_t2]; linarith
  have hC_bound : C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2 ≤ (25 / 32) * ((C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)) := by
    have h1 : C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2 ≤ (3 / 2) * (C₂ ^ 2 + C₁ ^ 2) := by
      nlinarith only [sq_nonneg (C₂ - C₁)]
    linarith [mul_le_mul_of_nonneg_right (by linarith : (3 / 2 : ℝ) ≤ (25 / 32) * (C₂ + C₁))
      (by positivity : 0 ≤ C₂ ^ 2 + C₁ ^ 2)]
  have hC1_0 : 0 ≤ C₁ := by linarith
  have hC2_0 : 0 ≤ C₂ := by linarith
  have htail_le : ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2) ≤
      ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2) := calc
    ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2)
      = ε * (((ε - 1) * w) * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2)) := by ring
    _ ≤ ε * (((13 / 20) * t ^ 2) * ((25 / 32) * ((C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he1 hC_bound (by positivity) (by positivity))
          (by linarith)
    _ = ((65 / 128) * ε) * (t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)) := by ring
    _ ≤ (ε * ε) * (t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hε_gt1]) (by positivity)
    _ = ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2) := by ring
  have htail : 0 ≤ ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)
      - ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2) := sub_nonneg.mpr htail_le
  have hid : residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C₁ ε -
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C₂ ε =
      (C₂ - C₁) * (7 * (ε - 1) * (t⁻¹) ^ ((5 : ℝ) / 2) + 2 * (4 * ε - 1 - ε ^ 2) * (C₂ + C₁) * t⁻¹
        + (ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)
          - ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2))) := by
    unfold residueFunc; dsimp [w]; rw [ht_rpow_eq]; ring
  linarith [show 0 ≤ (C₂ - C₁) * (7 * (ε - 1) * (t⁻¹) ^ ((5 : ℝ) / 2)
      + 2 * (4 * ε - 1 - ε ^ 2) * (C₂ + C₁) * t⁻¹
      + (ε ^ 2 * t ^ 2 * (C₂ + C₁) * (C₂ ^ 2 + C₁ ^ 2)
        - ε * (ε - 1) * w * (C₂ ^ 2 + C₂ * C₁ + C₁ ^ 2))) by positivity]

/-- At `ε = 1 + (2/5)t³`, the partial majorant residue `R(t⁻¹, 1 - (3/5)t³, C, ε)` is strictly
positive for all `t ∈ (0, 2/3)` and `C ∈ [24/25, 1]`. -/
theorem residueFunc_partialPlus_lower_pos {t C : ℝ} (ht : t ∈ Ioo 0 (2 / 3))
    (hC : C ∈ Icc (24 / 25) 1) :
    0 < residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C (1 + (2 / 5) * t ^ 3) := by
  have ht0 : 0 < t := ht.1
  have hε_mem : 1 + (2 / 5) * t ^ 3 ∈ Icc (1 + (2 / 5) * t ^ 3) (1 + (13 / 20) * t ^ 3) :=
    ⟨le_rfl, by linarith [show (0 : ℝ) < t ^ 3 by positivity]⟩
  refine lt_of_lt_of_le ?_ (residueFunc_partialPlus_anti_C ht hC.1 hC.2 hε_mem)
  set w := Real.sqrt t
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
  have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
  have hw_lt : w < 5 / 6 := by nlinarith only [ht.2, ht_eq, hw_pos]
  have htinv : t⁻¹ = (w⁻¹) ^ 2 := by rw [ht_eq, inv_pow]
  have hpoly : residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) 1 (1 + (2 / 5) * t ^ 3) =
      (5 - (14 / 5) * w - (11 / 5) * t ^ 2 - 4 * t ^ 3 - (24 / 25) * t ^ 5
          - (2 / 5) * t ^ 6 - (29 / 125) * t ^ 8)
        + ((2 / 5) * w ^ 7 + (4 / 25) * w ^ 13 + (12 / 25) * w ^ 18 + (9 / 125) * w ^ 24) := by
    rw [htinv, residueFunc_sq (inv_pos.mpr hw_pos), ht_eq]
    have hne : w ≠ 0 := hw_pos.ne'
    field_simp; ring
  rw [hpoly]
  have ht2 : t ^ 2 < (2 / 3) ^ 2 := pow_lt_pow_left₀ ht.2 ht0.le (by norm_num)
  have ht3 : t ^ 3 < (2 / 3) ^ 3 := pow_lt_pow_left₀ ht.2 ht0.le (by norm_num)
  have ht5 : t ^ 5 < (2 / 3) ^ 5 := pow_lt_pow_left₀ ht.2 ht0.le (by norm_num)
  have ht6 : t ^ 6 < (2 / 3) ^ 6 := pow_lt_pow_left₀ ht.2 ht0.le (by norm_num)
  have ht8 : t ^ 8 < (2 / 3) ^ 8 := pow_lt_pow_left₀ ht.2 ht0.le (by norm_num)
  linarith [show 0 < (2 / 5) * w ^ 7 + (4 / 25) * w ^ 13 + (12 / 25) * w ^ 18
      + (9 / 125) * w ^ 24 by positivity]

/-- At `ε = 1 + (13/20)t³`, the partial majorant residue `R(t⁻¹, 1 - (3/5)t³, C, ε)` is strictly
negative for all `t ∈ (0, 2/3)` and `C ∈ [24/25, 1]`. -/
theorem residueFunc_partialPlus_upper_neg {t C : ℝ} (ht : t ∈ Ioo 0 (2 / 3))
    (hC : C ∈ Icc (24 / 25) 1) :
    residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C (1 + 13 / 20 * t ^ 3) < 0 := by
  have ht0 : 0 < t := ht.1
  have hε_mem : 1 + 13 / 20 * t ^ 3 ∈ Icc (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) :=
    ⟨by linarith [show (0 : ℝ) < t ^ 3 by positivity], le_rfl⟩
  refine lt_of_le_of_lt (residueFunc_partialPlus_anti_C ht le_rfl hC.1 hε_mem) ?_
  set w := Real.sqrt t
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
  have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
  have hw_lt1 : w < 1 := by nlinarith only [ht.2, ht_eq, hw_pos]
  have htinv : t⁻¹ = (w⁻¹) ^ 2 := by rw [ht_eq, inv_pow]
  have hq6_pos : 0 < (2341 / 2500 : ℝ) - 5 * w ^ 2 + 546 / 125 * w ^ 3 + 3 / 2 * w ^ 6 := by
    have hp : 0 < (1 / 2 : ℝ) ^ 6 *
        ((2341 / 2500) - 5 * w ^ 2 + 546 / 125 * w ^ 3 + 3 / 2 * w ^ 6) := by
      rcases le_total w (1 / 2) with hle | hge
      · let v := 1 / 2 - w
        have hv0 : 0 ≤ v := sub_nonneg.mpr hle
        calc (0 : ℝ) < 2341 / 2500 * v ^ 6 + 7023 / 1250 * w * v ^ 5 + 3199 / 250 * w ^ 2 * v ^ 4
            + 7137 / 500 * w ^ 3 * v ^ 3 + 1023 / 125 * w ^ 4 * v ^ 2 + 5641 / 2500 * w ^ 5 * v
            + 20467 / 80000 * w ^ 6 := by positivity
          _ = _ := by ring
      · let a := w - 1 / 2
        let v := 1 - w
        have ha0 : 0 ≤ a := sub_nonneg.mpr hge
        have hv0 : 0 < v := sub_pos.mpr hw_lt1
        calc (0 : ℝ) < 20467 / 80000 * v ^ 6 + 16273 / 20000 * a * v ^ 5
            + 3881 / 4000 * a ^ 2 * v ^ 4 + 469 / 250 * a ^ 3 * v ^ 3 + 4457 / 1000 * a ^ 4 * v ^ 2
            + 2984 / 625 * a ^ 5 * v + 4511 / 2500 * a ^ 6 := by positivity
          _ = _ := by ring
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 2) ^ 6)).mp hp
  have hw6_lt1 : w ^ 6 < 1 := pow_lt_one₀ hw_pos.le hw_lt1 (by norm_num)
  have hw12_lt1 : w ^ 12 < 1 := pow_lt_one₀ hw_pos.le hw_lt1 (by norm_num)
  have hr1 : 0 < 11 / 4 - (44928 / 78125) * w := by linarith
  have hr2 : 0 < 503 / 320 - (146016 / 390625) * w - (429 / 800) * w ^ 6
      - (1521 / 8000) * w ^ 12 := by linarith
  have hneg_prod : 0 < -(w ^ 2 *
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) (24 / 25) (1 + 13 / 20 * t ^ 3)) := calc
    (0 : ℝ) < ((2341 / 2500) - 5 * w ^ 2 + 546 / 125 * w ^ 3 + 3 / 2 * w ^ 6)
        + 4340789 / 25000000 * w ^ 6 + w ^ 8 * (11 / 4 - (44928 / 78125) * w)
        + 53853033 / 62500000 * w ^ 12 + 343108701 / 625000000 * w ^ 18
        + w ^ 14 * (503 / 320 - (146016 / 390625) * w - (429 / 800) * w ^ 6
          - (1521 / 8000) * w ^ 12) := by positivity
    _ = -(w ^ 2 * residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) (24 / 25) (1 + 13 / 20 * t ^ 3)) := by
      rw [htinv, residueFunc_sq (inv_pos.mpr hw_pos), ht_eq]
      have hne : w ≠ 0 := hw_pos.ne'
      field_simp; ring
  have hpos_prod : 0 < w ^ 2 *
      (-residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) (24 / 25) (1 + 13 / 20 * t ^ 3)) := by linarith
  linarith [(mul_pos_iff_of_pos_left (sq_pos_of_pos hw_pos)).mp hpos_prod]

/-- On `[1 + (2/5)t³, 1 + (13/20)t³]`, `ε ↦ R(t⁻¹, 1 - (3/5)t³, C, ε)` is strictly decreasing
for all `t ∈ (0, 2/3)` and `C ∈ [24/25, 1]`. -/
theorem strictAntiOn_residueFunc_partialPlus {t C : ℝ} (ht : t ∈ Ioo 0 (2 / 3))
    (hC : C ∈ Icc (24 / 25) 1) :
    StrictAntiOn (residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C)
      (Icc (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3)) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have ht0 : 0 < t := ht.1
  have ht_inv_gt1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr (by linarith [ht.2])
  have ht_inv_pos : 0 < t⁻¹ := by linarith
  have hq0_pos : 0 < 1 - (3 / 5) * t ^ 3 := by
    linarith [pow_lt_pow_left₀ ht.2 ht0.le (by norm_num : 3 ≠ 0)]
  have hdε : 0 < ε₂ - ε₁ := sub_pos.mpr hlt
  have hε1_ge1 : 1 ≤ ε₁ := by linarith [hε₁.1, show (0 : ℝ) ≤ 2 / 5 * t ^ 3 by positivity]
  have hε2_lt2 : ε₂ < 2 := by linarith [hε₂.2, pow_lt_pow_left₀ ht.2 ht0.le (by norm_num : 3 ≠ 0)]
  have h4m : 0 ≤ 4 - ε₁ - ε₂ := by linarith
  have hC_pos : 0 < C := by linarith [hC.1]
  have hC2_le1 : C ^ 2 ≤ 1 := by nlinarith only [hC.1, hC.2]
  have hp52_gt1 : 1 ≤ (t⁻¹) ^ ((5 : ℝ) / 2) := Real.one_le_rpow ht_inv_gt1.le (by norm_num)
  have hpm12_le1 : (t⁻¹) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht_inv_gt1.le (by norm_num)
  have hpm12_nonneg : 0 ≤ (t⁻¹) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg ht_inv_pos.le _
  have hpm2_nonneg : 0 ≤ (t⁻¹) ^ (-2 : ℝ) := Real.rpow_nonneg ht_inv_pos.le _
  have hy4_gt1 : 0 < (t⁻¹) ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ ht_inv_gt1 (by norm_num))
  have hdom : 0 < 7 * (t⁻¹) ^ ((5 : ℝ) / 2) - (ε₁ + ε₂ - 1) * C ^ 2 * (t⁻¹) ^ (-(1 : ℝ) / 2) := by
    have hm1 := mul_le_mul (by linarith : ε₁ + ε₂ - 1 ≤ 3) hC2_le1 (sq_nonneg C) (by norm_num)
    linarith [mul_le_mul hm1 hpm12_le1 hpm12_nonneg (by norm_num)]
  set G := (5 / 4) * (1 - (3 / 5) * t ^ 3) ^ 2 * ((t⁻¹) ^ 4 - 1) * (2 + ε₁ + ε₂)
    + C * (7 * (t⁻¹) ^ ((5 : ℝ) / 2) - (ε₁ + ε₂ - 1) * C ^ 2 * (t⁻¹) ^ (-(1 : ℝ) / 2))
    + 2 * (4 - ε₁ - ε₂) * C ^ 2 * t⁻¹ + (ε₁ + ε₂) * C ^ 4 * (t⁻¹) ^ (-2 : ℝ)
  have hid : residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C ε₁ -
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C ε₂ = (ε₂ - ε₁) * G := by
    dsimp [G]; unfold residueFunc; ring
  have hsum1 : 0 < 2 + ε₁ + ε₂ := by linarith
  have hsum2 : 0 ≤ ε₁ + ε₂ := by linarith
  linarith [show 0 < (ε₂ - ε₁) * G by dsimp [G]; positivity]

/-- For `t ∈ (0, 2/3)` and `C ∈ [24/25, 1]`, there exists a unique `ε` in
`(1 + (2/5)t³, 1 + (13/20)t³)` solving `R(t⁻¹, 1 - (3/5)t³, C, ε) = 0`. -/
theorem existsUnique_epsPartialPlus {t C : ℝ} (ht : t ∈ Ioo 0 (2 / 3))
    (hC : C ∈ Icc (24 / 25) 1) :
    ∃! ε, ε ∈ Ioo (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) ∧
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C ε = 0 := by
  set a := 1 + 2 / 5 * t ^ 3; set b := 1 + 13 / 20 * t ^ 3
  set f := residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C
  have ht0 : 0 < t := ht.1
  have hab : a < b := by dsimp [a, b]; linarith [show (0 : ℝ) < t ^ 3 by positivity]
  have hfa : 0 < f a := residueFunc_partialPlus_lower_pos ht hC
  have hfb : f b < 0 := residueFunc_partialPlus_upper_neg ht hC
  have hcont : Continuous f := by dsimp [f]; unfold residueFunc; fun_prop
  obtain ⟨ε₀, hε₀_mem, hε₀_eq⟩ :=
    intermediate_value_Icc' hab.le hcont.continuousOn ⟨hfb.le, hfa.le⟩
  have hε₀_ioo : ε₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hε₀_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hε₀_mem.2 (by rintro rfl; linarith)⟩
  have hanti := strictAntiOn_residueFunc_partialPlus ht hC
  refine ⟨ε₀, ⟨hε₀_ioo, hε₀_eq⟩, fun ε' ⟨hε'_ioo, hε'_eq⟩ ↦ ?_⟩
  exact hanti.injOn (Ioo_subset_Icc_self hε'_ioo) (Ioo_subset_Icc_self hε₀_ioo)
    (hε'_eq.trans hε₀_eq.symm)

/-- The unique deformation parameter `ε_+(t, C)` in `(1 + (2/5)t³, 1 + (13/20)t³)` at which
`R(t⁻¹, 1 - (3/5)t³, C, ε) = 0`. -/
@[expose] noncomputable def epsPartialPlus (t C : ℝ) : ℝ :=
  sInf {ε ∈ Ioo (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) |
    residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C ε = 0}

private lemma epsPartialPlus_spec {t C : ℝ} (ht : t ∈ Ioo 0 (2 / 3))
    (hC : C ∈ Icc (24 / 25) 1) :
    epsPartialPlus t C ∈ Ioo (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) ∧
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C (epsPartialPlus t C) = 0 := by
  obtain ⟨ε₀, hε₀, huniq⟩ := existsUnique_epsPartialPlus ht hC
  have hset : {ε ∈ Ioo (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) |
      residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C ε = 0} = {ε₀} := by
    ext ε; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ huniq ε h, fun h ↦ h ▸ hε₀⟩
  unfold epsPartialPlus; rw [hset, csInf_singleton]; exact hε₀

/-- For `t ∈ (0, 2/3)` and `C ∈ [24/25, 1]`, `epsPartialPlus t C` lies in
`(1 + (2/5)t³, 1 + (13/20)t³)`. -/
theorem epsPartialPlus_mem_Ioo {t C : ℝ} (ht : t ∈ Ioo 0 (2 / 3)) (hC : C ∈ Icc (24 / 25) 1) :
    epsPartialPlus t C ∈ Ioo (1 + 2 / 5 * t ^ 3) (1 + 13 / 20 * t ^ 3) :=
  (epsPartialPlus_spec ht hC).1

/-- For `t ∈ (0, 2/3)` and `C ∈ [24/25, 1]`, `epsPartialPlus t C` solves
`R(t⁻¹, 1 - (3/5)t³, C, epsPartialPlus t C) = 0`. -/
@[simp]
theorem residueFunc_epsPartialPlus {t C : ℝ} (ht : t ∈ Ioo 0 (2 / 3)) (hC : C ∈ Icc (24 / 25) 1) :
    residueFunc t⁻¹ (1 - (3 / 5) * t ^ 3) C (epsPartialPlus t C) = 0 :=
  (epsPartialPlus_spec ht hC).2

/-! ### Partial minorant residue nonnegativity on `[√(t⁻¹), t⁻¹]` -/

private lemma epsTildePlus_gt_49_50 {t : ℝ} (ht : t ∈ Ioo 0 (2 / 3)) :
    49 / 50 < epsTildePlus t := by
  rcases le_total t (9 / 20) with hle | hge
  · let v := 9 / 20 - t; have ht0 : 0 < t := ht.1; have hv0 : 0 ≤ v := sub_nonneg.mpr hle
    have hp : 0 < (9 / 20 : ℝ) ^ 5 * (epsTildePlus t - 49 / 50) := calc
      (0 : ℝ) < 1 / 50 * v ^ 5 + 1 / 10 * t * v ^ 4 + 1 / 5 * t ^ 2 * v ^ 3
          + 1271 / 10000 * t ^ 3 * v ^ 2 + 1981 / 100000 * t ^ 4 * v
          + 26213 / 16000000 * t ^ 5 := by positivity
      _ = _ := by unfold epsTildePlus; ring
    linarith [(mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < (9 / 20) ^ 5)).mp hp]
  · let a := t - 9 / 20; let v := 2 / 3 - t
    have ha0 : 0 ≤ a := sub_nonneg.mpr hge; have hv0 : 0 < v := sub_pos.mpr ht.2
    have hp : 0 < (13 / 60 : ℝ) ^ 5 * (epsTildePlus t - 49 / 50) := calc
      (0 : ℝ) < 26213 / 16000000 * v ^ 5 + 1039 / 400000 * a * v ^ 4 + 89 / 10000 * a ^ 2 * v ^ 3
          + 49 / 1350 * a ^ 3 * v ^ 2 + 197 / 4050 * a ^ 4 * v + 1 / 50 * a ^ 5 := by positivity
      _ = _ := by unfold epsTildePlus; ring
    linarith [(mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < (13 / 60) ^ 5)).mp hp]

private lemma partial_min_aux_bounds {t : ℝ} (ht : t ∈ Ioo 0 (2 / 3)) :
    (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ ≤ 9 / 10 * t ^ 3 * (1 - (3 / 2) * t) ∧
      1 + 3 / 4 * t ^ 3 ≤ epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 := by
  have ht0 : 0 < t := ht.1; have ht_ne : t ≠ 0 := ht0.ne'
  let v := 2 / 3 - t; have hv0 : 0 < v := sub_pos.mpr ht.2
  have hem_pos : 0 < epsTildeMinus t := by linarith [(epsTildeMinus_bounds ht).1]
  have hem_ne : epsTildeMinus t ≠ 0 := hem_pos.ne'
  refine ⟨?_, ?_⟩
  · set D₁ := (9 / 10) * (1 - (3 / 2) * t) * epsTildeMinus t - (4 - 8 * t + 3 * t ^ 2) / 5
    have hp' : 0 ≤ (2 / 3 : ℝ) ^ 5 * D₁ := calc
      (0 : ℝ) ≤ 1 / 10 * v ^ 5 + 2 / 3 * t * v ^ 4 + 7 / 5 * t ^ 2 * v ^ 3 + 74 / 75 * t ^ 3 * v ^ 2
          + 13 / 50 * t ^ 4 * v := by positivity
      _ = _ := by dsimp [D₁]; unfold epsTildeMinus; ring
    have hp := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (2 / 3) ^ 5)).mp hp'
    have hdiff : (9 / 10) * t ^ 3 * (1 - (3 / 2) * t) -
        (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ = t ^ 3 * ((epsTildeMinus t)⁻¹ * D₁) := by
      dsimp [D₁]; unfold epsTildePlus; field_simp; ring
    linarith [show 0 ≤ t ^ 3 * ((epsTildeMinus t)⁻¹ * D₁) by positivity]
  · set D₂ := (epsTildePlus t - epsTildeMinus t ^ 2 * (1 + 3 / 4 * t ^ 3)) / t ^ 3
    have hp' : 0 ≤ (2 / 3 : ℝ) ^ 8 * D₂ := calc
      (0 : ℝ) ≤ 1 / 20 * v ^ 8 + 2 / 3 * t * v ^ 7 + 3 * t ^ 2 * v ^ 6 + 4702 / 675 * t ^ 3 * v ^ 5
          + 13061 / 1350 * t ^ 4 * v ^ 4 + 1142 / 135 * t ^ 5 * v ^ 3 + 27617 / 6075 * t ^ 6 * v ^ 2
          + 8258 / 6075 * t ^ 7 * v + 4127 / 24300 * t ^ 8 := by positivity
      _ = _ := by dsimp [D₂]; unfold epsTildeMinus epsTildePlus; field_simp; ring
    have hp := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (2 / 3) ^ 8)).mp hp'
    have hdiff : epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 - (1 + 3 / 4 * t ^ 3) =
        t ^ 3 * (epsTildeMinus t)⁻¹ ^ 2 * D₂ := by dsimp [D₂]; field_simp
    linarith [show 0 ≤ t ^ 3 * (epsTildeMinus t)⁻¹ ^ 2 * D₂ by positivity]

private lemma partial_min_w_polys_pos {w : ℝ} (hw0 : 0 < w) (hw_lt : w < 5 / 6) :
    let den := 1 - 5 * w ^ 4 + 4 * w ^ 5
    let num := 1 + 9 / 20 * (w + w ^ 2) * w ^ 6 * (1 - (3 / 2) * w ^ 2)
      - w ^ 3 * (1 + 3 / 4 * w ^ 6)
    0 < den - num ^ 2 ∧
      (200 / 49) * w ^ 3 * den ≤ 20 * (den - num ^ 2) ∧
      0 ≤ 5 * (den - num ^ 2) + 5 * num ^ 2 * w ^ 4 - (200 / 49) * w ^ 3 * den
        - (1 / 96) * (1 + w) * w ^ 4 * den - (25 / 24) * w ^ 6 * den := by
  intro den num
  have hw_ne : w ≠ 0 := hw0.ne'
  have hw3_pos : 0 < w ^ 3 := pow_pos hw0 3
  set P_sp := (20 * (den - num ^ 2) - (200 / 49) * w ^ 3 * den) / w ^ 3
  set P_Rp := (5 * (den - num ^ 2) + 5 * num ^ 2 * w ^ 4 - (200 / 49) * w ^ 3 * den
    - (1 / 96) * (1 + w) * w ^ 4 * den - (25 / 24) * w ^ 6 * den) / w ^ 3
  have hdq : 0 < (den - num ^ 2) / w ^ 3 := by
    let v := 5 / 6 - w
    have hv0 : 0 < v := sub_pos.mpr hw_lt
    have hp : 0 < (5 / 6 : ℝ) ^ 17 * ((den - num ^ 2) / w ^ 3) := calc
      (0 : ℝ) < 2 * v ^ 17 + 179 / 6 * w * v ^ 16 + 1873 / 9 * w ^ 2 * v ^ 15
          + 194635 / 216 * w ^ 3 * v ^ 14 + 2341265 / 864 * w ^ 4 * v ^ 13
          + 10364353 / 1728 * w ^ 5 * v ^ 12 + 628038191 / 62208 * w ^ 6 * v ^ 11
          + 1636672711 / 124416 * w ^ 7 * v ^ 10 + 4989067385 / 373248 * w ^ 8 * v ^ 9
          + 142184154485 / 13436928 * w ^ 9 * v ^ 8 + 174147805601 / 26873856 * w ^ 10 * v ^ 7
          + 654574027721 / 214990848 * w ^ 11 * v ^ 6 + 79109699591 / 71663616 * w ^ 12 * v ^ 5
          + 315454347535 / 967458816 * w ^ 13 * v ^ 4 + 1017139352995 / 11609505792 * w ^ 14 * v ^ 3
          + 72266571507487 / 3343537668096 * w ^ 15 * v ^ 2
          + 12700858740989 / 3343537668096 * w ^ 16 * v + 2895834845443 / 13374150672384 * w ^ 17
          := by positivity
      _ = _ := by dsimp [den, num]; field_simp; ring
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < (5 / 6) ^ 17)).mp hp
  have hsp : 0 ≤ P_sp := by
    rcases le_total w (1 / 2) with hle | hge
    · let v := 1 / 2 - w; have hv0 : 0 ≤ v := sub_nonneg.mpr hle
      have hp : 0 ≤ (1 / 2 : ℝ) ^ 17 * P_sp := calc
        (0 : ℝ) ≤ 1760 / 49 * v ^ 17 + 27470 / 49 * w * v ^ 16 + 201140 / 49 * w ^ 2 * v ^ 15
            + 1834755 / 98 * w ^ 3 * v ^ 14 + 23343939 / 392 * w ^ 4 * v ^ 13
            + 15695259 / 112 * w ^ 5 * v ^ 12 + 791888521 / 3136 * w ^ 6 * v ^ 11
            + 2230826867 / 6272 * w ^ 7 * v ^ 10 + 2484933161 / 6272 * w ^ 8 * v ^ 9
            + 8798211655 / 25088 * w ^ 9 * v ^ 8 + 12363708101 / 50176 * w ^ 10 * v ^ 7
            + 273907192631 / 2007040 * w ^ 11 * v ^ 6 + 16848843351 / 286720 * w ^ 12 * v ^ 5
            + 2411920377 / 125440 * w ^ 13 * v ^ 4 + 18502436097 / 4014080 * w ^ 14 * v ^ 3
            + 13982334493 / 18350080 * w ^ 15 * v ^ 2 + 284646209 / 3670016 * w ^ 16 * v
            + 377176235 / 102760448 * w ^ 17 := by positivity
        _ = _ := by dsimp [P_sp, den, num]; field_simp; ring
      exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 2) ^ 17)).mp hp
    · let a := w - 1 / 2; let v := 5 / 6 - w
      have ha0 : 0 ≤ a := sub_nonneg.mpr hge; have hv0 : 0 ≤ v := sub_nonneg.mpr hw_lt.le
      have hp : 0 ≤ (1 / 3 : ℝ) ^ 17 * P_sp := calc
        (0 : ℝ) ≤ 377176235 / 102760448 * v ^ 17 + 16119792271 / 308281344 * a * v ^ 16
            + 200242797077 / 578027520 * a ^ 2 * v ^ 15
            + 2462774936609 / 1734082560 * a ^ 3 * v ^ 14
            + 42200471687153 / 10404495360 * a ^ 4 * v ^ 13
            + 270205017385309 / 31213486080 * a ^ 5 * v ^ 12
            + 32498557214423 / 2229534720 * a ^ 6 * v ^ 11
            + 21158101155505 / 1040449536 * a ^ 7 * v ^ 10
            + 916782369319385 / 37456183296 * a ^ 8 * v ^ 9
            + 8724175909049327 / 337105649664 * a ^ 9 * v ^ 8
            + 1999402645640191 / 84276412416 * a ^ 10 * v ^ 7
            + 1533520126848161 / 84276412416 * a ^ 11 * v ^ 6
            + 16968347132386901 / 1516975423488 * a ^ 12 * v ^ 5
            + 1142401258677613 / 216710774784 * a ^ 13 * v ^ 4
            + 1372713564910385 / 758487711744 * a ^ 14 * v ^ 3
            + 8620544012238805 / 20479168217088 * a ^ 15 * v ^ 2
            + 9554529177703345 / 163833345736704 * a ^ 16 * v
            + 82607017644905 / 23404763676672 * a ^ 17 := by positivity
        _ = _ := by dsimp [P_sp, den, num]; field_simp; ring
      exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 3) ^ 17)).mp hp
  have hRp : 0 ≤ P_Rp := by
    rcases le_total w (1 / 2) with hle | hge
    · let v := 1 / 2 - w; have hv0 : 0 ≤ v := sub_nonneg.mpr hle
      have hp : 0 ≤ (1 / 2 : ℝ) ^ 21 * P_Rp := calc
        (0 : ℝ) ≤ 290 / 49 * v ^ 21 + 153593 / 1344 * w * v ^ 20 + 2816353 / 2688 * w ^ 2 * v ^ 19
            + 16301737 / 2688 * w ^ 3 * v ^ 18 + 155901983 / 6272 * w ^ 4 * v ^ 17
            + 11544019517 / 150528 * w ^ 5 * v ^ 16 + 55643351657 / 301056 * w ^ 6 * v ^ 15
            + 107284726715 / 301056 * w ^ 7 * v ^ 14 + 24015004187 / 43008 * w ^ 8 * v ^ 13
            + 2206430161 / 3072 * w ^ 9 * v ^ 12 + 4686692443 / 6144 * w ^ 10 * v ^ 11
            + 5382132262411 / 8028160 * w ^ 11 * v ^ 10 + 11730352633723 / 24084480 * w ^ 12 * v ^ 9
            + 2337866333211 / 8028160 * w ^ 13 * v ^ 8 + 48902302055 / 344064 * w ^ 14 * v ^ 7
            + 12312514849483 / 220200960 * w ^ 15 * v ^ 6 + 766420582763 / 44040192 * w ^ 16 * v ^ 5
            + 3673070918827 / 880803840 * w ^ 17 * v ^ 4
            + 1138615561177 / 1541406720 * w ^ 18 * v ^ 3
            + 149055461929 / 1644167168 * w ^ 19 * v ^ 2 + 33809770763 / 4932501504 * w ^ 20 * v
            + 4741225999 / 19730006016 * w ^ 21 := by positivity
        _ = _ := by dsimp [P_Rp, den, num]; field_simp; ring
      exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 2) ^ 21)).mp hp
    · let a := w - 1 / 2; let v := 5 / 6 - w
      have ha0 : 0 ≤ a := sub_nonneg.mpr hge; have hv0 : 0 ≤ v := sub_nonneg.mpr hw_lt.le
      have hp : 0 ≤ (1 / 3 : ℝ) ^ 21 * P_Rp := calc
        (0 : ℝ) ≤ 4741225999 / 19730006016 * v ^ 21 + 227350563791 / 59190018048 * a * v ^ 20
            + 2499141028471 / 88785027072 * a ^ 2 * v ^ 19
            + 18487835075407 / 147975045120 * a ^ 3 * v ^ 18
            + 3005691130102699 / 7990652436480 * a ^ 4 * v ^ 17
            + 4000367459038375 / 4794391461888 * a ^ 5 * v ^ 16
            + 13954307453368997 / 8989483991040 * a ^ 6 * v ^ 15
            + 5393281490485495 / 1797896798208 * a ^ 7 * v ^ 14
            + 2148151321195281179 / 323621423677440 * a ^ 8 * v ^ 13
            + 4658017385103032729 / 323621423677440 * a ^ 9 * v ^ 12
            + 4254161237177645977 / 161810711838720 * a ^ 10 * v ^ 11
            + 413805432026723449 / 10787380789248 * a ^ 11 * v ^ 10
            + 25803815667533745251 / 582518562619392 * a ^ 12 * v ^ 9
            + 70781302013335380139 / 1747555687858176 * a ^ 13 * v ^ 8
            + 12796793091144284315 / 436888921964544 * a ^ 14 * v ^ 7
            + 21819835188712324279 / 1310666765893632 * a ^ 15 * v ^ 6
            + 25643237522268186913 / 3495111375716352 * a ^ 16 * v ^ 5
            + 77047009327416195587 / 31456002381447168 * a ^ 17 * v ^ 4
            + 84387754209563760709 / 141552010716512256 * a ^ 18 * v ^ 3
            + 42122595124971632273 / 424656032149536768 * a ^ 19 * v ^ 2
            + 8495128888650686987 / 849312064299073536 * a ^ 20 * v
            + 55301124846428215 / 121330294899867648 * a ^ 21 := by positivity
        _ = _ := by dsimp [P_Rp, den, num]; field_simp; ring
      exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 / 3) ^ 21)).mp hp
  refine ⟨?_, ?_, ?_⟩
  · have heq : den - num ^ 2 = w ^ 3 * ((den - num ^ 2) / w ^ 3) := by field_simp
    rw [heq]; positivity
  · have heq : 20 * (den - num ^ 2) - (200 / 49) * w ^ 3 * den = w ^ 3 * P_sp := by
      dsimp [P_sp]; field_simp
    linarith [show 0 ≤ w ^ 3 * P_sp by positivity]
  · have heq : 5 * (den - num ^ 2) + 5 * num ^ 2 * w ^ 4 - (200 / 49) * w ^ 3 * den
        - (1 / 96) * (1 + w) * w ^ 4 * den - (25 / 24) * w ^ 6 * den = w ^ 3 * P_Rp := by
      dsimp [P_Rp]; field_simp
    rw [heq]; positivity

/-- Partial minorant residue nonnegativity: on the boundary-layer interval
`y ∈ [√(t⁻¹), t⁻¹]` for `t ∈ (0, 2/3)`, with `0 ≤ C ≤ ε̃_+(t)⁻¹` and `q > 0` satisfying the
boundary-layer slope upper bound at `√(t⁻¹)`, the residue `R(y, q, C, ε̃_+(t))` is nonnegative. -/
theorem residueFunc_partial_min_nonneg {t y C q : ℝ}
    (ht : t ∈ Ioo 0 (2 / 3)) (hy : y ∈ Icc (Real.sqrt t⁻¹) t⁻¹)
    (hC₀ : 0 ≤ C) (hC : C ≤ (epsTildePlus t)⁻¹) (hq₀ : 0 < q)
    (hq : q * (1 + epsTildePlus t) / 2 ≤
      (1 + (1 - epsTildePlus t) * (epsTildeMinus t)⁻¹ * t ^ ((3 : ℝ) / 4)
        - epsTildePlus t * (epsTildeMinus t)⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2)) /
        Real.sqrt (1 - 5 * t ^ 2 + 4 * t ^ ((5 : ℝ) / 2))) :
    0 ≤ residueFunc y q C (epsTildePlus t) := by
  have ht0 : 0 < t := ht.1
  set ep := epsTildePlus t; set em := epsTildeMinus t
  have hep_gt : 49 / 50 < ep := epsTildePlus_gt_49_50 ht
  have hep_lt1 : ep < 1 := (epsTildePlus_bounds ht).2
  have hep_pos : 0 < ep := by linarith
  set w := Real.sqrt t; set r := Real.sqrt w
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
  have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  have hw_eq : w = r ^ 2 := (Real.sq_sqrt hw_pos.le).symm
  have hw_lt : w < 5 / 6 := by nlinarith only [ht.2, ht_eq, hw_pos]
  have hy0_eq : Real.sqrt t⁻¹ = w⁻¹ := by
    rw [ht_eq, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hw_pos.le)]
  have hy_gt1 : 1 < y := lt_of_lt_of_le (hy0_eq ▸ (one_lt_inv₀ hw_pos).mpr (by linarith)) hy.1
  have hy_pos : 0 < y := by linarith
  have hconv := residueFunc_ge_convex_comb_C q hy_pos ⟨by linarith, hep_lt1.le⟩ hC₀ hC
  have hz0 : 0 ≤ ep * C := mul_nonneg hep_pos.le hC₀
  have hz1 : 0 ≤ 1 - ep * C := by
    have hle := mul_le_mul_of_nonneg_left hC hep_pos.le
    rw [mul_inv_cancel₀ hep_pos.ne'] at hle; exact sub_nonneg.mpr hle
  have ht_r4 : t = r ^ 4 := by rw [ht_eq, hw_eq]; ring
  have ht_34 : t ^ ((3 : ℝ) / 4) = r ^ 3 := by
    rw [ht_r4, show (r ^ 4 : ℝ) = r ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hr_pos.le]; norm_num
  have ht_32 : t ^ ((3 : ℝ) / 2) = w ^ 3 := by
    rw [ht_eq, ← Real.rpow_two, ← Real.rpow_mul hw_pos.le]; norm_num
  have ht_52 : t ^ ((5 : ℝ) / 2) = w ^ 5 := by
    rw [ht_eq, ← Real.rpow_two, ← Real.rpow_mul hw_pos.le]; norm_num
  have hden_eq : 1 - 5 * t ^ 2 + 4 * t ^ ((5 : ℝ) / 2) = 1 - 5 * w ^ 4 + 4 * w ^ 5 := by
    rw [ht_52, ht_eq]; ring
  set den := 1 - 5 * w ^ 4 + 4 * w ^ 5
  have hden_pos : 0 < den := by
    have hfac : den = (1 - w) ^ 2 * (1 + 2 * w + 3 * w ^ 2 + 4 * w ^ 3) := by dsimp [den]; ring
    rw [hfac]; have h1mw : 0 < 1 - w := by linarith
    positivity
  set num_w := 1 + 9 / 20 * (w + w ^ 2) * w ^ 6 * (1 - (3 / 2) * w ^ 2)
    - w ^ 3 * (1 + 3 / 4 * w ^ 6)
  obtain ⟨hdq_pos, hsp_le, hRp_nonneg⟩ := partial_min_w_polys_pos hw_pos hw_lt
  obtain ⟨hub_em, hlb_ep⟩ := partial_min_aux_bounds ht
  have hr3_le : r ^ 3 ≤ (w + w ^ 2) / 2 := by
    nlinarith only [show 0 ≤ r * (r ^ 2 - r) ^ 2 by positivity, hw_eq]
  have hnum_le :
      1 + (1 - ep) * em⁻¹ * t ^ ((3 : ℝ) / 4) - ep * em⁻¹ ^ 2 * t ^ ((3 : ℝ) / 2) ≤ num_w := by
    rw [ht_34, ht_32]; have h1mt : 0 < 1 - (3 / 2) * t := by linarith [ht.2]
    have hm1 := mul_le_mul hub_em hr3_le (pow_nonneg hr_pos.le 3) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hlb_ep (pow_nonneg hw_pos.le 3)
    have heq1 : ((9 / 10) * t ^ 3 * (1 - (3 / 2) * t)) * ((w + w ^ 2) / 2) =
        (9 / 20) * (w + w ^ 2) * w ^ 6 * (1 - (3 / 2) * w ^ 2) := by rw [ht_eq]; ring
    have heq2 : (1 + 3 / 4 * t ^ 3) * w ^ 3 = w ^ 3 * (1 + 3 / 4 * w ^ 6) := by rw [ht_eq]; ring
    dsimp only [ep, em, num_w]; linarith
  set Q := q * (1 + ep) / 2
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hQ_le : Q ≤ num_w / Real.sqrt den :=
    le_trans hq (hden_eq ▸ div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _))
  have hQ2_le : Q ^ 2 ≤ num_w ^ 2 / den := calc
    Q ^ 2 = Q * Q := sq Q
    _ ≤ (num_w / Real.sqrt den) * (num_w / Real.sqrt den) := mul_self_le_mul_self hQ_pos.le hQ_le
    _ = num_w ^ 2 / (Real.sqrt den * Real.sqrt den) := by ring
    _ = num_w ^ 2 / den := by rw [Real.mul_self_sqrt hden_pos.le]
  have hQ2_lt1 : Q ^ 2 < 1 := lt_of_le_of_lt hQ2_le
    ((div_lt_one hden_pos).mpr (by dsimp only [den, num_w]; linarith [hdq_pos]))
  have hr0 : 0 ≤ residueFunc y q 0 ep := by
    have heq : residueFunc y q 0 ep = (1 - Q ^ 2) * 5 * y ^ 4 + 5 * Q ^ 2 := by
      unfold residueFunc; dsimp [Q]; ring
    rw [heq]; have h1mQ : 0 < 1 - Q ^ 2 := sub_pos.mpr hQ2_lt1
    positivity
  have hr1 : 0 ≤ residueFunc y q ep⁻¹ ep := by
    set u_ep := ep⁻¹
    have huep_gt1 : 1 < u_ep := (one_lt_inv₀ hep_pos).mpr hep_lt1
    have huep_lt : u_ep < 50 / 49 := by
      dsimp [u_ep]; rw [inv_lt_comm₀ hep_pos (by norm_num)]; linarith
    have hA_le : 2 * (4 * ep - 1 - ep ^ 2) * u_ep ^ 2 ≤ 200 / 49 := by
      have hidA : (4 * ep - 1 - ep ^ 2) * u_ep ^ 2 = 3 - (2 - u_ep) ^ 2 := by
        dsimp [u_ep]; field_simp; ring
      nlinarith only [hidA, huep_gt1, huep_lt]
    have hB_le : ep * (1 - ep) * u_ep ^ 3 ≤ 1 / 48 := by
      have hidB : ep * (1 - ep) * u_ep ^ 3 = u_ep * (u_ep - 1) := by dsimp [u_ep]; field_simp
      nlinarith only [hidB, huep_gt1, huep_lt]
    have hD_le : ep ^ 2 * u_ep ^ 4 ≤ 25 / 24 := by
      have hidD : ep ^ 2 * u_ep ^ 4 = u_ep ^ 2 := by dsimp [u_ep]; field_simp
      nlinarith only [hidD, huep_gt1, huep_lt]
    set y₀ := w⁻¹
    have hy0_pos : 0 < y₀ := inv_pos.mpr hw_pos
    have hy_ge : y₀ ≤ y := by simpa [hy0_eq, y₀] using hy.1
    have hym12_le : y ^ (-(1 : ℝ) / 2) ≤ (1 + w) / 2 := by
      have h1 := Real.rpow_le_rpow_of_nonpos hy0_pos hy_ge (by norm_num : -(1 : ℝ) / 2 ≤ 0)
      have h2 : y₀ ^ (-(1 : ℝ) / 2) = r := by
        dsimp [y₀]; rw [hw_eq, ← inv_pow, ← Real.rpow_two,
          ← Real.rpow_mul (inv_nonneg.mpr hr_pos.le),
          show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
      linarith [show r ≤ (1 + w) / 2 by nlinarith only [sq_nonneg (r - 1), hw_eq]]
    have hym2_le : y ^ (-2 : ℝ) ≤ w ^ 2 := by
      have h1 := Real.rpow_le_rpow_of_nonpos hy0_pos hy_ge (by norm_num : (-2 : ℝ) ≤ 0)
      have h2 : y₀ ^ (-2 : ℝ) = w ^ 2 := by
        dsimp [y₀]; rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le]; norm_num
      linarith
    set Q2_ub := num_w ^ 2 / den
    have h1mQ_ub : 0 < 1 - Q2_ub := by
      dsimp [Q2_ub]; rw [one_sub_div hden_pos.ne']; exact div_pos hdq_pos hden_pos
    have hne_den : den ≠ 0 := hden_pos.ne'; have hne_w : w ≠ 0 := hw_pos.ne'
    have hslope_y0 : 200 / 49 ≤ 20 * (1 - Q2_ub) * y₀ ^ 3 := by
      dsimp [Q2_ub, y₀]
      have hdiff : 20 * (1 - num_w ^ 2 / den) * (w⁻¹) ^ 3 - 200 / 49 =
          (20 * (den - num_w ^ 2) - (200 / 49) * w ^ 3 * den) / (den * w ^ 3) := by field_simp
      linarith [show 0 ≤ (20 * (den - num_w ^ 2) - (200 / 49) * w ^ 3 * den) / (den * w ^ 3) from
        div_nonneg (sub_nonneg.mpr hsp_le) (by positivity)]
    have hy4_mono : 5 * (1 - Q2_ub) * y₀ ^ 4 - (200 / 49) * y₀ ≤
        5 * (1 - Q2_ub) * y ^ 4 - (200 / 49) * y := by
      have hsum_y : 4 * y₀ ^ 3 ≤ y ^ 3 + y ^ 2 * y₀ + y * y₀ ^ 2 + y₀ ^ 3 := by
        nlinarith only [hy_ge, pow_le_pow_left₀ hy0_pos.le hy_ge 2,
          pow_le_pow_left₀ hy0_pos.le hy_ge 3, hy0_pos]
      have hfac : (5 * (1 - Q2_ub) * y ^ 4 - (200 / 49) * y) -
          (5 * (1 - Q2_ub) * y₀ ^ 4 - (200 / 49) * y₀) =
          (y - y₀) * (5 * (1 - Q2_ub) * (y ^ 3 + y ^ 2 * y₀ + y * y₀ ^ 2 + y₀ ^ 3)
            - 200 / 49) := by ring
      have hbr : 0 ≤ 5 * (1 - Q2_ub) * (y ^ 3 + y ^ 2 * y₀ + y * y₀ ^ 2 + y₀ ^ 3) - 200 / 49 :=
        by linarith [mul_le_mul_of_nonneg_left hsum_y (by positivity : 0 ≤ 5 * (1 - Q2_ub))]
      linarith [mul_nonneg (sub_nonneg.mpr hy_ge) hbr]
    have hQ_mono : 5 * (1 - Q2_ub) * y ^ 4 + 5 * Q2_ub ≤ (1 - Q ^ 2) * 5 * y ^ 4 + 5 * Q ^ 2 := by
      nlinarith only [hQ2_le, one_lt_pow₀ hy_gt1 (by norm_num : 4 ≠ 0)]
    have hp52_nonneg : 0 ≤ 7 * (1 - ep) * u_ep * y ^ ((5 : ℝ) / 2) := by
      have h1ep : 0 ≤ 1 - ep := sub_nonneg.mpr hep_lt1.le
      have hy52 : 0 ≤ y ^ ((5 : ℝ) / 2) := Real.rpow_nonneg hy_pos.le _
      positivity
    have ht3_le := mul_le_mul_of_nonneg_right hA_le hy_pos.le
    have ht4_le := mul_le_mul hB_le hym12_le (Real.rpow_nonneg hy_pos.le _) (by norm_num)
    have ht5_le := mul_le_mul hD_le hym2_le (Real.rpow_nonneg hy_pos.le _) (by norm_num)
    have hy0_base : 0 ≤ 5 * (1 - Q2_ub) * y₀ ^ 4 + 5 * Q2_ub - (200 / 49) * y₀
        - (1 / 96) * (1 + w) - (25 / 24) * w ^ 2 := by
      dsimp [Q2_ub, y₀]
      have heq : 5 * (1 - num_w ^ 2 / den) * (w⁻¹) ^ 4 + 5 * (num_w ^ 2 / den) - (200 / 49) * w⁻¹
          - (1 / 96) * (1 + w) - (25 / 24) * w ^ 2 =
          (5 * (den - num_w ^ 2) + 5 * num_w ^ 2 * w ^ 4 - (200 / 49) * w ^ 3 * den
            - (1 / 96) * (1 + w) * w ^ 4 * den - (25 / 24) * w ^ 6 * den) / (den * w ^ 4) := by
        field_simp
      rw [heq]; exact div_nonneg hRp_nonneg (by positivity)
    have hR_def : residueFunc y q u_ep ep =
        ((1 - Q ^ 2) * 5 * y ^ 4 + 5 * Q ^ 2) + 7 * (1 - ep) * u_ep * y ^ ((5 : ℝ) / 2)
          - 2 * (4 * ep - 1 - ep ^ 2) * u_ep ^ 2 * y - ep * (1 - ep) * u_ep ^ 3 * y ^ (-(1 : ℝ) / 2)
          - ep ^ 2 * u_ep ^ 4 * y ^ (-2 : ℝ) := by unfold residueFunc; dsimp [Q]; ring
    rw [hR_def]; linarith
  exact le_trans (by positivity) hconv

end Papers.arxiv_2311_04065
